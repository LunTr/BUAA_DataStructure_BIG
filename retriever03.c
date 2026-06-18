/* retriever.c -- flags embedded; submit as-is. */
#pragma GCC optimize("O3","unroll-loops")
#define STOP 1 
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#if defined(__linux__) && defined(__x86_64__)
#define LINUX64 1
static long sc(long n,long a,long b,long c){ long r;
    __asm__ volatile("syscall":"=a"(r):"a"(n),"D"(a),"S"(b),"d"(c):"rcx","r11","memory"); return r; }
#else
#include <stdio.h>
#endif
#if defined(__SSE2__)
#include <emmintrin.h>
#endif

typedef uint32_t u32; typedef uint64_t u64;
#define FNV0 1469598103934665603ULL
#define FNVP 1099511628211ULL
#define FSQRT(x) ((x)>0.0?__builtin_sqrt(x):0.0)

/* combined classification table */
#define C_SPACE 1u
#define C_DELIM 2u
#define C_PUNCT 4u
#define C_UPPER 8u
#define C_DIGIT 16u
#define C_VOWEL 32u
static unsigned char cls[256], lo[256];
static void init_cls(void){
    int i; for(i=0;i<256;i++) lo[i]=(unsigned char)i;
    cls[' ']=cls['\t']=cls['\n']=cls['\r']=cls['\v']=cls['\f']=C_SPACE|C_DELIM;
    for(i=33;i<=47;i++) cls[i]|=C_PUNCT|(i=='\''?0:C_DELIM);
    for(i=58;i<=64;i++) cls[i]|=C_PUNCT|C_DELIM;
    for(i=91;i<=96;i++) cls[i]|=C_PUNCT|(i=='\''?0:C_DELIM);
    for(i=123;i<=126;i++) cls[i]|=C_PUNCT|C_DELIM;
    for(i='A';i<='Z';i++){ cls[i]|=C_UPPER; lo[i]=(unsigned char)(i+32); }
    for(i='0';i<='9';i++) cls[i]|=C_DIGIT;
    cls['a']|=C_VOWEL;cls['e']|=C_VOWEL;cls['i']|=C_VOWEL;cls['o']|=C_VOWEL;cls['u']|=C_VOWEL;
    cls['A']|=C_VOWEL;cls['E']|=C_VOWEL;cls['I']|=C_VOWEL;cls['O']|=C_VOWEL;cls['U']|=C_VOWEL;
}

/* hash table (open addressing); keys point into a pool or input buffer */
typedef struct { char *s; u32 len; u64 h; int id; } HE;
typedef struct { HE *e; u32 mask, cnt; int dyn; } HT;
static char *pool; static size_t pool_len, pool_cap;
static char *pool_add(const char *s, u32 len){
    if(pool_len+len+1>pool_cap){ size_t nc=pool_cap?pool_cap<<1:8192; while(nc<pool_len+len+1) nc<<=1; pool=realloc(pool,nc); pool_cap=nc; }
    char *r=pool+pool_len; memcpy(r,s,len); r[len]=0; pool_len+=len+1; return r;
}
static int keyeq(const char *a,const char *b,u32 n){ for(u32 i=0;i<n;i++) if(a[i]!=b[i]) return 0; return 1; }
static int ht_find(HT *h,const char *s,u32 len,u64 hv){
    u32 p=(u32)hv&h->mask;
    for(;;){ HE *e=h->e+p; if(!e->s) return -1; if(e->h==hv&&e->len==len&&keyeq(e->s,s,len)) return e->id; p=(p+1)&h->mask; }
}
static void ht_grow(HT *h){
    HE *old=h->e; int od=h->dyn; u32 on=h->mask+1,n=on<<1,i;
    h->e=calloc(n,sizeof(HE)); h->mask=n-1; h->cnt=0; h->dyn=1;
    for(i=0;i<on;i++) if(old[i].s){ u32 p=(u32)old[i].h&h->mask; while(h->e[p].s) p=(p+1)&h->mask; h->e[p]=old[i]; h->cnt++; }
    if(od) free(old);
}
/* add: copy!=0 -> copy key into pool, else store given pointer */
static int ht_put(HT *h,char *s,u32 len,u64 hv,int id,int copy){
    if((h->cnt+1)*10u>(h->mask+1)*7u) ht_grow(h);
    u32 p=(u32)hv&h->mask;
    for(;;){ HE *e=h->e+p;
        if(!e->s){ e->s=copy?pool_add(s,len):s; e->len=len; e->h=hv; e->id=id; h->cnt++; return id; }
        if(e->h==hv&&e->len==len&&keyeq(e->s,s,len)) return e->id;
        p=(p+1)&h->mask; }
}

/* static-backed growable arrays */
typedef struct { int id,cnt; } Term;
typedef struct { char *out; int out_len, ts, tc; double inv_sem, st[7], inv_st; } Sent;
#define SCAP 4096
#define DCAP 8192
#define SENTCAP 2048
#define TERMCAP 16384
static HE stop_e[SCAP], dict_e[DCAP];
static Sent sent0[SENTCAP]; static Term term0[TERMCAP];
static int smark0[DCAP], spos0[DCAP], qcnt0[DCAP];
static u64 qbits0[(DCAP>>6)+1];
static int best0[SENTCAP]; static double bscore0[SENTCAP];
static char tmp0[1<<16], out0[1<<16], query[1<<17];
static HT stopH, dictH;
static Sent *St=sent0; static int Sn=0; static size_t Scap=SENTCAP; static int Sdyn;
static Term *Tm=term0; static int Tn=0; static size_t Tcap=TERMCAP; static int Tdyn;
static int *smark=smark0,*spos=spos0; static size_t SeenCap=DCAP; static int Seendyn;

static void ensure_S(void){ if(Sn>=(int)Scap){ size_t nc=Scap<<1; Sent *p=malloc(nc*sizeof(Sent)); memcpy(p,St,Sn*sizeof(Sent)); if(Sdyn)free(St); St=p;Scap=nc;Sdyn=1; } }
static void ensure_T(void){ if(Tn>=(int)Tcap){ size_t nc=Tcap<<1; Term *p=malloc(nc*sizeof(Term)); memcpy(p,Tm,Tn*sizeof(Term)); if(Tdyn)free(Tm); Tm=p;Tcap=nc;Tdyn=1; } }
static void ensure_seen(int need){ if(need>(int)SeenCap){ size_t nc=SeenCap<<1; while((int)nc<need)nc<<=1;
    int *m=malloc(nc*sizeof(int)),*q=malloc(nc*sizeof(int));
    memcpy(m,smark,SeenCap*sizeof(int)); memset(m+SeenCap,0,(nc-SeenCap)*sizeof(int)); memcpy(q,spos,SeenCap*sizeof(int));
    if(Seendyn){free(smark);free(spos);} smark=m;spos=q;SeenCap=nc;Seendyn=1; } }

static char *read_file(const char *name,size_t *len){
#ifdef LINUX64
    long fd=sc(2,(long)name,0,0); if(fd<0) sc(231,1,0,0);
    long sz=sc(8,fd,0,2); sc(8,fd,0,0);                       /* lseek END/SET -> size */
    char *b=malloc((size_t)(sz>0?sz:0)+1); size_t off=0;
    while((long)off<sz){ long r=sc(0,fd,(long)(b+off),(size_t)sz-off); if(r<=0)break; off+=(size_t)r; }
    sc(3,fd,0,0); b[off]=0; *len=off; return b;
#else
    FILE *f=fopen(name,"rb"); if(!f) exit(1);
    fseek(f,0,SEEK_END); long n=ftell(f); fseek(f,0,SEEK_SET);
    char *b=malloc(n+1); n=fread(b,1,n,f); b[n]=0; *len=n; fclose(f); return b;
#endif
}

static void norm_struct(double *v,double *inv){
    double mn=v[0],mx=v[0],ss=0; int i;
    for(i=1;i<7;i++){ if(v[i]<mn)mn=v[i]; if(v[i]>mx)mx=v[i]; }
    if(mx>mn){ double d=mx-mn; for(i=0;i<7;i++){ v[i]=(v[i]-mn)/d; ss+=v[i]*v[i]; } }
    else { for(i=0;i<7;i++) v[i]=0; }
    *inv=ss>0?1.0/FSQRT(ss):0;
}

static inline void doc_word(char *tmp,u32 len,u32 vow,u64 hv,int *words,double *sl,double *sl2,double *sv,double *sem_ss){
    if(len&&ht_find(&stopH,tmp,len,hv)<0){
        (*words)++; *sl+=len; *sl2+=(double)len*len; *sv+=(double)vow/len;
        int id=ht_put(&dictH,tmp,len,hv,(int)dictH.cnt,1);
        ensure_seen(id+1); int mark=Sn+1;
        if(smark[id]!=mark){ ensure_T(); smark[id]=mark; spos[id]=Tn; Tm[Tn].id=id; Tm[Tn].cnt=1; Tn++; *sem_ss+=1; }
        else { int o=Tm[spos[id]].cnt++; *sem_ss+=o+o+1; }
    }
}

static inline void add_sentence(char *doc,int ol,int orr,int ts,int words,int nonsp,int punct,int upper,int digit,double sl,double sl2,double sv,double sem){
    if(orr>ol){
        ensure_S(); Sent *s=St+Sn; double *st=s->st;
        s->out=doc+ol; s->out_len=orr-ol; s->ts=ts; s->tc=Tn-ts;
        s->inv_sem=sem>0?1.0/FSQRT(sem):0;
        if(words){ double a=sl/words; st[0]=a; st[1]=sl2/words-a*a; if(st[1]<0&&st[1]>-1e-12)st[1]=0; st[2]=words; st[3]=sv/words; }
        else { st[0]=st[1]=st[2]=st[3]=0; }
        if(nonsp){ st[4]=(double)punct/nonsp; st[5]=(double)upper/nonsp; st[6]=(double)digit/nonsp; }
        else { st[4]=st[5]=st[6]=0; }
        norm_struct(st,&s->inv_st); Sn++;
    }
}

static void parse_doc(char *doc,int n,char *tmp){
    int ol=-1,orr=0,ts=Tn,words=0,nonsp=0,punct=0,upper=0,digit=0;
    double sl=0,sl2=0,sv=0,sem=0;
    u32 len=0,vow=0; u64 hv=FNV0;
    for(int i=0;i<n;i++){
        unsigned char ch=(unsigned char)doc[i]; unsigned c=cls[ch];
        if(!(c&C_SPACE)){ if(ol<0) ol=i; orr=i+1; }
        if(c&C_DELIM){
            if(len){ doc_word(tmp,len,vow,hv,&words,&sl,&sl2,&sv,&sem); len=0; vow=0; hv=FNV0; }
            nonsp+=!(c&C_SPACE); punct+=!(c&C_SPACE);
            if(ch=='.'||ch=='?'||ch=='!'||ch=='\n'){
                if(ol>=0) add_sentence(doc,ol,orr,ts,words,nonsp,punct,upper,digit,sl,sl2,sv,sem);
                ol=-1; orr=0; ts=Tn; words=nonsp=punct=upper=digit=0; sl=sl2=sv=sem=0;
            }
        } else {
            nonsp++; punct+=(c&C_PUNCT)!=0; upper+=(c&C_UPPER)!=0; digit+=(c&C_DIGIT)!=0; vow+=(c&C_VOWEL)!=0;
            unsigned char lc=lo[ch]; tmp[len++]=(char)lc; hv^=lc; hv*=FNVP;
        }
    }
    if(len) doc_word(tmp,len,vow,hv,&words,&sl,&sl2,&sv,&sem);
    if(ol>=0) add_sentence(doc,ol,orr,ts,words,nonsp,punct,upper,digit,sl,sl2,sv,sem);
}

static void parse_query(char *buf,int l,int r,char *tmp,int *qcnt,u64 *qbits,double *q_ss,double *st,double *inv_st){
    int i=l,words=0,nonsp=0,punct=0,upper=0,digit=0;
    double sl=0,sl2=0,sv=0; *q_ss=0;
    while(i<r){
        unsigned c=cls[(unsigned char)buf[i]];
        if(c&C_DELIM){ nonsp+=!(c&C_SPACE); punct+=!(c&C_SPACE); i++; continue; }
        u32 len=0,vow=0; u64 hv=FNV0;
        do{ unsigned char ch=(unsigned char)buf[i]; c=cls[ch];
            nonsp++; punct+=(c&C_PUNCT)!=0; upper+=(c&C_UPPER)!=0; digit+=(c&C_DIGIT)!=0; vow+=(c&C_VOWEL)!=0;
            unsigned char lc=lo[ch]; tmp[len++]=(char)lc; hv^=lc; hv*=FNVP; i++;
        }while(i<r&&!(cls[(unsigned char)buf[i]]&C_DELIM));
        if(len&&ht_find(&stopH,tmp,len,hv)<0){
            words++; sl+=len; sl2+=(double)len*len; sv+=(double)vow/len;
            int id=ht_find(&dictH,tmp,len,hv); if(id>=0){ int o=qcnt[id]++; if(!o) qbits[id>>6]|=1ULL<<(id&63); *q_ss+=o+o+1; }
        }
    }
    if(words){ double a=sl/words; st[0]=a; st[1]=sl2/words-a*a; if(st[1]<0&&st[1]>-1e-12)st[1]=0; st[2]=words; st[3]=sv/words; }
    else { st[0]=st[1]=st[2]=st[3]=0; }
    if(nonsp){ st[4]=(double)punct/nonsp; st[5]=(double)upper/nonsp; st[6]=(double)digit/nonsp; }
    else { st[4]=st[5]=st[6]=0; }
    norm_struct(st,inv_st);
}

static double dot7(const double *a,const double *b){
#if defined(__SSE2__)
    __m128d s0=_mm_mul_pd(_mm_loadu_pd(a),_mm_loadu_pd(b));
    s0=_mm_add_pd(s0,_mm_mul_pd(_mm_loadu_pd(a+2),_mm_loadu_pd(b+2)));
    s0=_mm_add_pd(s0,_mm_mul_pd(_mm_loadu_pd(a+4),_mm_loadu_pd(b+4)));
    s0=_mm_add_pd(s0,_mm_shuffle_pd(s0,s0,1));
    return _mm_cvtsd_f64(s0)+a[6]*b[6];
#else
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3]+a[4]*b[4]+a[5]*b[5]+a[6]*b[6];
#endif
}
static int better(double sa,int ia,double sb,int ib){ return sa>sb||(sa==sb&&ia<ib); }

static double pdbl(const char *s,int *pp,int n){
    double x=0,f=0.1; int sign=1,i=*pp;
    while(i<n&&(cls[(unsigned char)s[i]]&C_SPACE)) i++;
    if(i<n&&(s[i]=='-'||s[i]=='+')){ if(s[i]=='-')sign=-1; i++; }
    while(i<n&&s[i]>='0'&&s[i]<='9') x=x*10+(s[i++]-'0');
    if(i<n&&s[i]=='.'){ i++; while(i<n&&s[i]>='0'&&s[i]<='9'){ x+=(s[i++]-'0')*f; f*=0.1; } }
    *pp=i; return sign<0?-x:x;
}
static int pint(const char *s,int *pp,int n){ int x=0,i=*pp; while(i<n&&!(s[i]>='0'&&s[i]<='9'))i++; while(i<n&&s[i]>='0'&&s[i]<='9')x=x*10+(s[i++]-'0'); *pp=i; return x; }

int main(void){
    init_cls();
    stopH.e=stop_e; stopH.mask=SCAP-1; dictH.e=dict_e; dictH.mask=DCAP-1;

    size_t stop_n,doc_n; char *sbuf=read_file("stopList.txt",&stop_n);
    for(size_t i=0;i<stop_n;){
        while(i<stop_n&&(sbuf[i]=='\n'||sbuf[i]=='\r')) i++;
        size_t a=i; while(i<stop_n&&sbuf[i]!='\n'&&sbuf[i]!='\r') i++; size_t b=i,next=i;
        while(next<stop_n&&(sbuf[next]=='\n'||sbuf[next]=='\r')) next++;
        while(a<b&&(cls[(unsigned char)sbuf[a]]&C_SPACE)) a++;
        while(b>a&&(cls[(unsigned char)sbuf[b-1]]&C_SPACE)) b--;
        u32 len=0; u64 hv=FNV0;
        for(size_t j=a;j<b;j++){ unsigned char ch=lo[(unsigned char)sbuf[j]]; sbuf[a+len++]=(char)ch; hv^=ch; hv*=FNVP; }
        sbuf[a+len]=0; if(len) ht_put(&stopH,sbuf+a,len,hv,1,0);
        i=next;
    }

    char *doc=read_file("document.txt",&doc_n);
    pool=malloc(doc_n+1); pool_cap=doc_n+1;

    /* read all stdin, parse query line / alpha / k */
    int in_n,p=0;
#ifdef LINUX64
    { long rn=sc(0,0,(long)query,sizeof(query)-1); if(rn<0)rn=0; query[rn]=0; in_n=(int)rn; }
#else
    { size_t t=0,g; while(t<sizeof(query)-1&&(g=fread(query+t,1,sizeof(query)-1-t,stdin))>0) t+=g; query[t]=0; in_n=(int)t; }
#endif
    while(p<in_n&&query[p]!='\n'&&query[p]!='\r') p++;
    int qr=p; while(qr>0&&(cls[(unsigned char)query[qr-1]]&C_SPACE)) qr--;
    while(p<in_n&&(query[p]=='\n'||query[p]=='\r')) p++;
    double alpha=pdbl(query,&p,in_n);
    while(p<in_n&&query[p]!='\n'&&query[p]!='\r') p++;
    int k=pint(query,&p,in_n);

    size_t tmp_need=doc_n>(size_t)qr?doc_n:(size_t)qr;
    char *tmp = (tmp_need+2<=sizeof(tmp0))?tmp0:malloc(tmp_need+2);

    parse_doc(doc,(int)doc_n,tmp);
    if(k>Sn) k=Sn;
    if(k<0) k=0;

    int *qcnt = (dictH.cnt<=DCAP)?qcnt0:calloc(dictH.cnt?dictH.cnt:1,sizeof(int));
    u64 *qb = (dictH.cnt<=DCAP)?qbits0:calloc((size_t)(dictH.cnt>>6)+1,sizeof(u64));
    int *best = (k<=SENTCAP)?best0:malloc((size_t)k*sizeof(int));
    double *bscore = (k<=SENTCAP)?bscore0:malloc((size_t)k*sizeof(double));

    double q_ss=0,q_st[7],q_inv_st;
    parse_query(query,0,qr,tmp,qcnt,qb,&q_ss,q_st,&q_inv_st);
    double q_inv_sem=q_ss>0?1.0/FSQRT(q_ss):0;

    for(int i=0;i<Sn;i++){
        Sent *s=St+i; double sem=0,str=0;
        if(q_inv_sem&&s->inv_sem){ int e=s->ts+s->tc; for(int j=s->ts;j<e;j++){ int id=Tm[j].id; if(qb[id>>6]>>(id&63)&1) sem+=(double)Tm[j].cnt*qcnt[id]; } sem*=q_inv_sem*s->inv_sem; }
        if(q_inv_st&&s->inv_st) str=dot7(q_st,s->st)*q_inv_st*s->inv_st;
        double sc=alpha*sem+(1-alpha)*str;
        if(i<k){ best[i]=i; bscore[i]=sc;
            if(i==k-1) for(int a=1;a<k;a++){ int x=best[a]; double sx=bscore[a]; int b=a-1; while(b>=0&&better(sx,x,bscore[b],best[b])){ best[b+1]=best[b]; bscore[b+1]=bscore[b]; b--; } best[b+1]=x; bscore[b+1]=sx; }
        } else if(k&&better(sc,i,bscore[k-1],best[k-1])){
            int b=k-1; while(b>0&&better(sc,i,bscore[b-1],best[b-1])){ best[b]=best[b-1]; bscore[b]=bscore[b-1]; b--; } best[b]=i; bscore[b]=sc;
        }
    }

    size_t oc=0; for(int i=0;i<k;i++) oc+=(size_t)St[best[i]].out_len+1;
    char *ob=(oc<=sizeof(out0))?out0:malloc(oc?oc:1); size_t ol=0;
    for(int i=0;i<k;i++){ Sent *s=St+best[i]; memcpy(ob+ol,s->out,s->out_len); ol+=s->out_len; ob[ol++]='\n'; }
#ifdef LINUX64
    if(ol) sc(1,1,(long)ob,ol);
    sc(231,0,0,0);
#else
    if(ol) fwrite(ob,1,ol,stdout);
#endif
    return 0;
}
