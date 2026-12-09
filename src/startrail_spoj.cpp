#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <chrono>
#include <algorithm>
#include <map>
#define getenv(x) ((const char *)0)
#ifndef SPOJ_CAP
#define SPOJ_CAP 12
#endif
#define PHASE(t)
namespace qa{static const int r=1<<20;static const int p=65;static int x;static int o[p][p];static bool y[p];static int Za;static int s[p][p];static bool V=false;static double ld=0;static int Ka=1;static int wc=-1;static int fh
=1;static int kf=2;static int gh=400;static int Xd=0;static std::chrono::steady_clock::time_point Yd;static inline void Tb(){if(ld<=0)return;double ec=std::chrono::duration<double>(std::chrono::steady_clock::now(
)-Yd).count();if(ec>ld){;exit(4);}}static inline int ba(int g){return g<0?-g:g;}static const int md=3000000;static int xc[md],yc[md],zc[md];static std::unordered_map<long long,int>Ub;static int Eb;static int ca[p][p]
;static inline long long Zd(int a,int f,int l){return((long long)a*p+f)*p+l;}static inline void lf(int a,int f,int l){long long yb=Zd(a,f,l);if(Eb>=md||Ub.find(yb)!=Ub.end())return;int da=Eb++;xc[da]=a;yc[da]=f;zc[da]
=l;Ub[yb]=da;ca[a][f]++;ca[f][a]++;ca[a][l]++;ca[l][a]++;ca[f][l]++;ca[l][f]++;}static inline void mf(int a,int f,int l){long long yb=Zd(a,f,l);auto zb=Ub.find(yb);if(zb==Ub.end())return;int da=zb->second;int nd
=--Eb;if(da!=nd){xc[da]=xc[nd];yc[da]=yc[nd];zc[da]=zc[nd];Ub[Zd(xc[da],yc[da],zc[da])]=da;}Ub.erase(yb);ca[a][f]--;ca[f][a]--;ca[a][l]--;ca[l][a]--;ca[f][l]--;ca[l][f]--;}static inline void nf(int&a,int
&f,int&l){if(a>f){int i=a;a=f;f=i;}if(f>l){int i=f;f=l;l=i;}if(a>f){int i=a;a=f;f=i;}}static inline void of(int a,int f,int l){nf(a,f,l);int od=(o[a][f]>0)+(o[f][l]>0)+(o[a][l]>0);if(od==2)lf(a,f,l);else mf(a,f,
l);}static inline void Vb(int a,int f,int hh,int ih){if((hh>0)==(ih>0))return;for(int l=0;l<x;l++){if(!y[l]||l==a||l==f)continue;of(a,f,l);}}static void jh(int b){for(int g=0;g<x;g++){if(!y[g]||g==b)continue;for(
int q=g+1;q<x;q++){if(!y[q]||q==b)continue;int a=b,f=g,l=q;nf(a,f,l);mf(a,f,l);}}}static void kh(int b){for(int g=0;g<x;g++){if(!y[g]||g==b)continue;for(int q=g+1;q<x;q++){if(!y[q]||q==b)continue;of(b,g,q);}
}}static void Ac(){Eb=0;Ub.clear();for(int a=0;a<x;a++)for(int f=0;f<x;f++)ca[a][f]=0;for(int a=0;a<x;a++){if(!y[a])continue;for(int f=a+1;f<x;f++){if(!y[f])continue;for(int l=f+1;l<x;l++){if(!y[l])continue;
if((o[a][f]>0)+(o[f][l]>0)+(o[a][l]>0)==2)lf(a,f,l);}}}}static bool lh(int&ae,int&be,int&ce){if(Eb==0)return false;int a=xc[Eb-1],f=yc[Eb-1],l=zc[Eb-1];if(o[a][f]<=0){ae=l;be=a;ce=f;}else if(o[a][l]<=0){ae
=f;be=a;ce=l;}else{ae=a;be=f;ce=l;}return true;}static const int Ab=140000;static int Qa[Ab],ab[Ab],bb[Ab],hj[Ab];static int mh=1;static unsigned La=2463534242u;static inline void de(const int*n,int k){for(int d=0;d<
k;d++)for(int j=d+1;j<k;j++){int g=n[d],q=n[j];s[g][q]=s[q][g]=ba(o[g][q]);}}static int Aa[Ab];static std::vector<int>Ba[p][p];static int pd=4000;static double pf=10;static int qf=0;static int qd[4096];static long nh
=0,oh=0,ph=0;static long qh[8];static void rf(const int*n,int k,int D){for(int d=0;d<k;d++)for(int j=0;j<k;j++)Ba[n[d]][n[j]].clear();for(int i=0;i<D;i++){int c=Qa[i],b=ab[i],e=bb[i];Ba[c][b].push_back(i);Ba[b][
c].push_back(i);Ba[c][e].push_back(i);Ba[e][c].push_back(i);Ba[b][e].push_back(i);Ba[e][b].push_back(i);}}static int ee(int D,int ea,int L){if(D<=0)return ea;int lb=pd;if(pf>0){int Ca=(int)(D*pf);if(Ca<lb)lb=
Ca;}int sf=0,mb=0;for(int zb=0;zb<lb&&ea<=L;zb++){mb++;if(mb>=20&&5*sf<mb)break;La^=La<<13;La^=La>>17;La^=La<<5;int i=(int)(La%(unsigned)D);int c=Qa[i],b=ab[i],e=bb[i];int E=Aa[i];if(E>0){s[c][b]+=E;s[b][c
]+=E;s[c][e]+=E;s[e][c]+=E;s[b][e]+=E;s[e][b]+=E;Aa[i]=0;}int I=0;for(size_t a=0;a<Ba[c][b].size()&&I<4096;a++)qd[I++]=Ba[c][b][a];for(size_t a=0;a<Ba[c][e].size()&&I<4096;a++)qd[I++]=Ba[c][e][a];for(size_t
a=0;a<Ba[b][e].size()&&I<4096;a++)qd[I++]=Ba[b][e][a];static int tf[4096],uf[4096];int Wb=0,fe=0;int rh=qf==1?2:I;int vf=qf==1?1:(1<<29);for(int nb=0;nb<I&&Wb<rh;nb++){int h=qd[nb];if(h==i)continue;int ob=Qa[
h],fa=ab[h],pb=bb[h];int Da=s[ob][fa],Ea=s[ob][pb],Ra=s[fa][pb];int u=Da<Ea?Da:Ea;if(Ra<u)u=Ra;if(u>vf)u=vf;if(u<=0)continue;Aa[h]+=u;s[ob][fa]-=u;s[fa][ob]-=u;s[ob][pb]-=u;s[pb][ob]-=u;s[fa][pb]-=u;s[pb
][fa]-=u;fe+=u;if(Wb<4096){tf[Wb]=h;uf[Wb]=u;Wb++;}}nh++;if(fe<E){ph++;for(int a=0;a<Wb;a++){int h=tf[a],fc=uf[a];int ob=Qa[h],fa=ab[h],pb=bb[h];Aa[h]-=fc;s[ob][fa]+=fc;s[fa][ob]+=fc;s[ob][pb]+=fc;s[pb][
ob]+=fc;s[fa][pb]+=fc;s[pb][fa]+=fc;}if(E>0){s[c][b]-=E;s[b][c]-=E;s[c][e]-=E;s[e][c]-=E;s[b][e]-=E;s[e][b]-=E;Aa[i]=E;}}else{oh++;sf++;ea+=fe-E;qh[Wb<7?Wb:7]++;}}return ea;}struct Kc{int X;int Fa;int ra[p
];int sa;bool G;};static Kc gc[4096];static int rd;static int Lc[p][512],sd[p];static int ge=20;static inline bool sh(int g,int q){return o[g][q]>0&&s[g][q]>0;}static void he(int g,int q,int wf){s[g][q]-=wf;s[q][g]-=wf;}static
int ie(int X,const int*ra,int Fa,int sa){if(rd>=4096)return-1;int z=rd++;Kc&R=gc[z];R.X=X;R.Fa=Fa;R.sa=sa;R.G=false;for(int a=0;a<Fa;a++)R.ra[a]=ra[a];if(sd[X]<512)Lc[X][sd[X]++]=z;return z;}static int Xb(Kc&d,
Kc&j){if(d.G||j.G||d.sa<=0||j.sa<=0)return 0;int Mc=d.sa<j.sa?d.sa:j.sa;for(int a=0;a<d.Fa&&Mc>0;a++)for(int f=0;f<j.Fa&&Mc>0;f++){int g=d.ra[a],q=j.ra[f];if(o[g][q]>=0)return 0;if(s[g][q]<Mc)Mc=s[g][q];}int
k=Mc;if(k<=0)return 0;for(int a=0;a<d.Fa;a++)for(int f=0;f<j.Fa;f++)he(d.ra[a],j.ra[f],k);int je[p],ke=0;for(int a=0;a<d.Fa;a++)je[ke++]=d.ra[a];for(int a=0;a<j.Fa;a++)je[ke++]=j.ra[a];ie(d.X,je,ke,k);d.sa-=
k;if(d.sa==0)d.G=true;j.sa-=k;if(j.sa==0)j.G=true;return k;}static int th(Kc&R,int e){if(R.G||R.sa<=0)return 0;if(e==R.X||!sh(R.X,e))return 0;int Ca=R.sa;if(s[R.X][e]<Ca)Ca=s[R.X][e];for(int a=0;a<R.Fa&&Ca>0;
a++){int q=R.ra[a];if(o[q][e]>=0)return 0;if(s[q][e]<Ca)Ca=s[q][e];}int k=Ca;if(k<=0)return 0;he(R.X,e,k);for(int a=0;a<R.Fa;a++)he(R.ra[a],e,k);int le[p];for(int a=0;a<R.Fa;a++)le[a]=R.ra[a];le[R.Fa]=e;ie(R
.X,le,R.Fa+1,k);R.sa-=k;if(R.sa==0)R.G=true;return k;}static int uh(int D,int ea,int L,const int*n,int k){if(ge<=0)return ea;rd=0;for(int a=0;a<k;a++)sd[n[a]]=0;for(int i=0;i<D;i++){if(Aa[i]<=0)continue;int ra[2]
={ab[i],bb[i]};ie(Qa[i],ra,2,Aa[i]);}for(int Yb=0;Yb<ge&&ea<=L;Yb++){bool Bb=false;for(int nb=0;nb<k;nb++){int h=n[nb];int od=sd[h];for(int a=0;a<od;a++){if(gc[Lc[h][a]].G)continue;for(int f=a+1;f<od;f++){if
(gc[Lc[h][f]].G)continue;int cb=Xb(gc[Lc[h][a]],gc[Lc[h][f]]);if(cb>0){ea+=cb;Bb=true;}}}}for(int z=0;z<rd;z++){if(gc[z].G)continue;for(int me=0;me<k;me++){int cb=th(gc[z],n[me]);if(cb>0){ea+=cb;Bb=true;}
}}if(!Bb)break;}return ea;}struct ne{int X,b,e;};static ne Bc[Ab],Cc[Ab];static int xf[p+1],hc[p+1];static int yf(){int D=0;for(int i=0;i<Eb&&D<Ab;i++){int a=xc[i],f=yc[i],l=zc[i];int X,b,e;if(o[a][f]<=0){X=l;b=a;
e=f;}else if(o[a][l]<=0){X=f;b=a;e=l;}else{X=a;b=f;e=l;}Bc[D].X=X;Bc[D].b=b;Bc[D].e=e;D++;}for(int h=0;h<=x;h++)hc[h]=0;for(int i=0;i<D;i++)hc[Bc[i].X+1]++;for(int h=1;h<=x;h++)hc[h]+=hc[h-1];for(int h=0;h
<=x;h++)xf[h]=hc[h];for(int i=0;i<D;i++){int da=xf[Bc[i].X]++;Cc[da]=Bc[i];}for(int h=0;h<x;h++){int Sa=hc[h],ga=hc[h+1];if(ga-Sa>1)std::sort(Cc+Sa,Cc+ga,[](const ne&d,const ne&j){return d.b!=j.b?d.b<j.b:d.e
<j.e;});}for(int i=0;i<D;i++){Qa[i]=Cc[i].X;ab[i]=Cc[i].b;bb[i]=Cc[i].e;Aa[i]=0;}return D;}static inline void vh(int D){for(int i=0;i<D;i++){int c=Qa[i],b=ab[i],e=bb[i];s[c][b]=s[b][c]=ba(o[c][b]);s[c][e]=s[e
][c]=ba(o[c][e]);s[b][e]=s[e][b]=ba(o[b][e]);}}static bool qb=false;static long long wh=0,xh=0,zf=0,yh=0,zh=0,Ah=0;static long Af=0;static int Bf(int L){using ka=std::chrono::steady_clock;ka::time_point la,ha;int
n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;static int oe[p],pe[p],Dc[p],Cf[p];if(qb){Af++;la=ka::now();}int D=yf();if(qb){ha=ka::now();wh+=std::chrono::duration_cast<std::chrono::nanoseconds>(ha-la).count
();la=ha;}if(3*D<k*k/2)vh(D);else de(n,k);if(qb){ha=ka::now();xh+=std::chrono::duration_cast<std::chrono::nanoseconds>(ha-la).count();la=ha;}for(int d=0;d<k;d++)Cf[n[d]]=d;for(int d=0;d<k;d++){oe[d]=0;pe
[d]=0;}int ea=0;for(int i=0;i<D;i++){int c=Qa[i],b=ab[i],e=bb[i];int d=Cf[c];if(i==0||Qa[i-1]!=c)oe[d]=i;pe[d]=i+1;int Da=s[c][b];if(Da<=0)continue;int Ea=s[c][e];if(Ea<=0)continue;int Ra=s[b][e];if(Ra<=0)continue
;int u=Da<Ea?Da:Ea;if(Ra<u)u=Ra;ea+=u;Aa[i]=u;s[c][b]-=u;s[b][c]-=u;s[c][e]-=u;s[e][c]-=u;s[b][e]-=u;s[e][b]-=u;if(ea>L){if(qb){ha=ka::now();zf+=std::chrono::duration_cast<std::chrono::nanoseconds>(ha-
la).count();}return ea;}}int Z=ea;if(qb){ha=ka::now();zf+=std::chrono::duration_cast<std::chrono::nanoseconds>(ha-la).count();la=ha;}if(D>=Ab)return Z;if(V)return Z;if(pd>0){rf(n,k,D);ea=ee(D,ea,L);if(ea>
Z)Z=ea;}if(qb){ha=ka::now();yh+=std::chrono::duration_cast<std::chrono::nanoseconds>(ha-la).count();la=ha;}if(ge>0&&Z<=L){int Ta=uh(D,Z,L,n,k);if(Ta>Z)Z=Ta;}if(qb){ha=ka::now();zh+=std::chrono::duration_cast
<std::chrono::nanoseconds>(ha-la).count();la=ha;}if(Z>L)return Z;for(int d=0;d<k;d++)Dc[d]=d;for(int ma=1;ma<mh;ma++){for(int a=k-1;a>0;a--){La^=La<<13;La^=La>>17;La^=La<<5;int f=(int)(La%(unsigned)(a+1));
int i=Dc[a];Dc[a]=Dc[f];Dc[f]=i;}de(n,k);int Zb=0;for(int a=0;a<D;a++)Aa[a]=0;for(int nb=0;nb<k&&Zb<=L;nb++){int Df=Dc[nb];for(int i=oe[Df];i<pe[Df];i++){int c=Qa[i],b=ab[i],e=bb[i];int Da=s[c][b];if(Da<=0)continue
;int Ea=s[c][e];if(Ea<=0)continue;int Ra=s[b][e];if(Ra<=0)continue;int u=Da<Ea?Da:Ea;if(Ra<u)u=Ra;Zb+=u;Aa[i]=u;s[c][b]-=u;s[b][c]-=u;s[c][e]-=u;s[e][c]-=u;s[b][e]-=u;s[e][b]-=u;if(Zb>L)break;}}if(pd>0&&
Zb<=L)Zb=ee(D,Zb,L);if(Zb>Z)Z=Zb;if(Z>L)break;}if(qb){ha=ka::now();Ah+=std::chrono::duration_cast<std::chrono::nanoseconds>(ha-la).count();}return Z;}static int Xb(int c,int b,int*Ma){if(o[c][b]<=-r)return
-1;for(int e=0;e<x;e++){if(!y[e]||e==c||e==b)continue;int d=o[c][e],j=o[b][e];if((d>=r&&j<=-r)||(d<=-r&&j>=r))return-1;}int S=o[c][b]<0?-o[c][b]:0;for(int e=0;e<x;e++)Ma[e]=o[c][e];jh(b);y[b]=false;for(int
e=0;e<x;e++){if(!y[e]||e==c||e==b)continue;int d=o[c][e],j=o[b][e],db;if(d>=r||j>=r){db=r;if(d<r&&d<0)S+=-d;if(j<r&&j<0)S+=-j;}else if(d<=-r||j<=-r){db=-r;if(d>-r&&d>0)S+=d;if(j>-r&&j>0)S+=j;}else{db=d+
j;if((d>0)!=(j>0))S+=(ba(d)<ba(j)?ba(d):ba(j));}int E=o[c][e];o[c][e]=o[e][c]=db;Vb(c,e,E,db);}return S;}static void Ef(int c,int b,const int*Ma){for(int e=0;e<x;e++){if(e==c)continue;int E=o[c][e],db=Ma[e];o[
c][e]=Ma[e];o[e][c]=Ma[e];if(y[e]&&e!=b)Vb(c,e,E,db);}o[c][c]=0;y[b]=true;kh(b);}static int Ec=0;static long Bh=0,Ch=0;struct qe{int Fc;int c,b,td;};static std::vector<qe>ta;static std::vector<int>Q;static void
Ff(size_t Dh,size_t Eh){while(ta.size()>Dh){qe Ga=ta.back();ta.pop_back();if(Ga.Fc==1)Ef(Ga.c,Ga.b,&Q[Ga.td]);else{int E=o[Ga.c][Ga.b];o[Ga.c][Ga.b]=Ga.td;o[Ga.b][Ga.c]=Ga.td;Vb(Ga.c,Ga.b,E,Ga.td);}}Q.resize
(Eh);}static int Fh(){static int n[p];static long long Nc[p],re[p];int mb=0;bool Bb=true;while(Bb){Bb=false;int k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;for(int d=0;d<k;d++){int c=n[d];long long Y=0,v=0;for(int j=0;j
<k;j++){if(j==d)continue;int g=o[c][n[j]];if(g>0)Y+=g;v+=ba(g);}Nc[c]=Y;re[c]=v;}for(int d=0;d<k&&!Bb;d++){for(int j=d+1;j<k&&!Bb;j++){int c=n[d],b=n[j],g=o[c][b];if(g<=-r||g>=r)continue;if(g<=0){if(!(Ec&
1))continue;if((long long)(-g)>=Nc[c]||(long long)(-g)>=Nc[b]){ta.push_back({0,c,b,g});o[c][b]=o[b][c]=-r;Vb(c,b,g,-r);Bh++;Bb=true;}}else{bool Gh=(Ec&2)&&2LL*g>=re[c];bool Hh=(Ec&2)&&2LL*g>=re[b];bool Ih=
(Ec&4)&&3LL*g>=Nc[c]+Nc[b];if(!(Gh||Hh||Ih))continue;size_t ia=Q.size();Q.resize(ia+p);int S=Xb(c,b,&Q[ia]);if(S<0){Q.resize(ia);return-1;}ta.push_back({1,c,b,(int)ia});mb+=S;Ch++;Bb=true;}}}}return mb;}
static int Ha[p],se[p];static long long rb[p][p];static unsigned ic=0x9E3779B9u;static long long Gf(const int*n,int k,const int*Hf){long long S=0;for(int d=0;d<k;d++)for(int j=d+1;j<k;j++){int c=n[d],b=n[j],e=o[c][b];if
(Hf[c]==Hf[b]){if(e<0)S+=(e<=-r?(long long)r:-e);}else{if(e>0)S+=(e>=r?(long long)r:e);}}return S;}static bool Fb[p];static inline long long If(int g,int b){int e=o[g][b];return e>=r?(long long)r:(e<=-r?-(long long)
r:e);}static inline unsigned ud(){ic^=ic<<13;ic^=ic>>17;ic^=ic<<5;return ic;}static void Jf(const int*n,int k){for(int d=0;d<k;d++){Fb[n[d]]=false;for(int j=0;j<k;j++)rb[n[d]][n[j]]=0;}for(int d=0;d<k;d++){int b=
n[d];Fb[Ha[b]]=true;for(int j=0;j<k;j++){int g=n[j];if(g!=b)rb[g][Ha[b]]+=If(g,b);}}}static void Kf(const int*n,int k){static int aa[p];for(int d=0;d<k;d++)aa[d]=n[d];for(int a=k-1;a>0;a--){int f=(int)(ud()%(unsigned
)(a+1));int i=aa[a];aa[a]=aa[f];aa[f]=i;}bool te=true;int Jh=0;while(te&&Jh++<100){Tb();te=false;for(int d=0;d<k;d++){int b=aa[d],fa=Ha[b];long long vd=rb[b][fa];int Gc=fa;for(int j=0;j<k;j++){int h=n[j];if(!Fb
[h]||h==fa)continue;if(rb[b][h]>vd){vd=rb[b][h];Gc=h;}}if(0>vd&&!Fb[b]){vd=0;Gc=b;}if(Gc==fa)continue;for(int v=0;v<k;v++){int g=n[v];if(g==b)continue;long long e=If(g,b);rb[g][fa]-=e;rb[g][Gc]+=e;}Ha[b]=
Gc;Fb[Gc]=true;bool empty=true;for(int v=0;v<k;v++)if(Ha[n[v]]==fa){empty=false;break;}if(empty)Fb[fa]=false;te=true;}}}static int Lf(int Kh){int n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;if(k==0)return 0
;static long long Cb[p][p];for(int d=0;d<k;d++)Ha[n[d]]=n[d];Jf(n,k);for(int d=0;d<k;d++)for(int j=0;j<k;j++)Cb[n[d]][n[j]]=rb[n[d]][n[j]];while(true){Tb();long long Mf=0;int ac=-1,Gb=-1;for(int d=0;d<k;d++){int
wd=n[d];if(!Fb[wd])continue;for(int j=d+1;j<k;j++){int jc=n[j];if(!Fb[jc])continue;if(Cb[wd][jc]>Mf){Mf=Cb[wd][jc];ac=wd;Gb=jc;}}}if(ac<0)break;for(int v=0;v<k;v++)if(Ha[n[v]]==Gb)Ha[n[v]]=ac;for(int v=0;
v<k;v++){rb[n[v]][ac]+=rb[n[v]][Gb];rb[n[v]][Gb]=0;}for(int v=0;v<k;v++){int h=n[v];Cb[ac][h]+=Cb[Gb][h];Cb[h][ac]+=Cb[h][Gb];Cb[Gb][h]=0;Cb[h][Gb]=0;}Cb[ac][ac]=0;Fb[Gb]=false;}Kf(n,k);long long Z=Gf(n,k
,Ha);for(int d=0;d<k;d++)se[n[d]]=Ha[n[d]];for(int ma=1;ma<Kh;ma++){for(int d=0;d<k;d++)Ha[n[d]]=se[n[d]];int Lh=k/8<2?2:k/8;for(int l=0;l<Lh;l++){int b=n[ud()%(unsigned)k];int i=n[ud()%(unsigned)k];Ha[b]=(ud
()%4==0)?b:Ha[i];}Jf(n,k);Kf(n,k);long long S=Gf(n,k,Ha);if(S<=Z){Z=S;for(int d=0;d<k;d++)se[n[d]]=Ha[n[d]];}}return Z>=r?r:(int)Z;}static long Na=0;struct xa{int h;std::vector<int>m;int e;bool G;};static std::vector
<xa>w;static std::vector<int>ua[p];static std::vector<int>va[p];static std::unordered_map<unsigned long long,int>sb;static int na[p][p];static int N[p][p];static int F;static unsigned kc=0x2545F491u;static long long
xd=0;static long long ue=60000000LL;static int yd=3;static int zd=24;static inline unsigned Oc(){kc^=kc<<13;kc^=kc>>17;kc^=kc<<5;return kc;}static inline bool Ua(int c,int b){return o[c][b]>0&&N[c][b]>0;}static inline bool
Va(int c,int b){return o[c][b]<0&&N[c][b]>0;}static void ve(const char*ij){static bool Mh=getenv("SBCHECK")!=nullptr;if(!Mh)return;int Pc=0;for(size_t a=0;a<w.size();a++)if(!w[a].G)Pc+=((int)w[a].m.size()-1)*w[
a].e;if(Pc!=F){;exit(9);}}static inline unsigned long long Nf(unsigned long long g){g^=g>>33;g*=0xff51afd7ed558ccdULL;g^=g>>33;g*=0xc4ceb9fe1a85ec53ULL;g^=g>>33;return g;}static inline unsigned long long Qc(int h,const
std::vector<int>&m){unsigned long long Hc=Nf((unsigned long long)h*0x9E3779B97F4A7C15ULL+12345);for(size_t a=0;a<m.size();a++)Hc+=Nf((unsigned long long)m[a]*0x9E3779B97F4A7C15ULL+777)*0x100000001B3ULL;return
Hc^((unsigned long long)m.size()<<56);}static inline bool Nh(const xa&t,int h,const std::vector<int>&m){if(t.h!=h||t.m.size()!=m.size())return false;for(size_t a=0;a<m.size();a++){bool C=false;for(size_t f=0;f<t.
m.size();f++)if(t.m[f]==m[a]){C=true;break;}if(!C)return false;}return true;}struct we{int da,B;};static std::vector<we>ya;static bool Oa=false;static void Ad(int z,int B){if(Oa)ya.push_back({z,B});xa&t=w[z];int
h=t.h;for(size_t a=0;a<t.m.size();a++){int T=t.m[a];N[h][T]-=B;N[T][h]-=B;na[h][T]+=B;na[T][h]+=B;for(size_t f=a+1;f<t.m.size();f++){int v=t.m[f];N[T][v]-=B;N[v][T]-=B;na[T][v]+=B;na[v][T]+=B;}}F+=((int)t
.m.size()-1)*B;if(t.G){t.G=false;ua[h].push_back(z);for(size_t a=0;a<t.m.size();a++)va[t.m[a]].push_back(z);sb[Qc(h,t.m)]=z;}t.e+=B;ve("after sbRestore");}static int Oh(int h,const std::vector<int>&m){int Ca
=r;for(size_t a=0;a<m.size();a++){if(N[h][m[a]]<Ca)Ca=N[h][m[a]];for(size_t f=a+1;f<m.size();f++)if(N[m[a]][m[f]]<Ca)Ca=N[m[a]][m[f]];}return Ca;}static int bc(int h,const std::vector<int>&m,int B=-1){if(B<0)
B=Oh(h,m);if(B<=0)B=1;unsigned long long yb=Qc(h,m);auto zb=sb.find(yb);int z;if(zb!=sb.end()&&!w[zb->second].G&&Nh(w[zb->second],h,m))z=zb->second;else{z=(int)w.size();w.push_back({h,m,0,true});}Ad(z,B);return
z;}static const char*lc="?";static int Hb(int z,int B=1){xa&t=w[z];int h=t.h;if(t.G){;if(getenv("SBCHECK"))exit(9);return 0;}if(B>t.e)B=t.e;if(Oa)ya.push_back({z,-B});for(size_t a=0;a<t.m.size();a++){int T=t.m[
a];N[h][T]+=B;N[T][h]+=B;na[h][T]-=B;na[T][h]-=B;for(size_t f=a+1;f<t.m.size();f++){int v=t.m[f];N[T][v]+=B;N[v][T]+=B;na[T][v]-=B;na[v][T]-=B;}}F-=((int)t.m.size()-1)*B;t.e-=B;if(t.e==0){t.G=true;std::
vector<int>&b=ua[h];for(size_t a=0;a<b.size();a++)if(b[a]==z){b[a]=b.back();b.pop_back();break;}for(size_t i=0;i<t.m.size();i++){std::vector<int>&e=va[t.m[i]];for(size_t a=0;a<e.size();a++)if(e[a]==z){e[
a]=e.back();e.pop_back();break;}}sb.erase(Qc(h,t.m));}ve("after sbRemove");return B;}static bool Of(int h,const std::vector<int>&m){for(size_t a=0;a<m.size();a++){if(m[a]==h||!Ua(h,m[a]))return false;for(size_t
f=a+1;f<m.size();f++)if(m[a]==m[f]||!Va(m[a],m[f]))return false;}return true;}struct tb{int Fc,h,z,oa;int d,j;int Bd;};static int Wa(int g,int q){return ca[g][q];}static void xe(int Y,int v,const int*n,int k,std::vector
<tb>&Rc){xd+=k;if(Ua(Y,v)){for(int a=0;a<k;a++){int q=n[a];if(q==Y||q==v)continue;if(Ua(Y,q)&&Va(v,q))Rc.push_back({0,Y,-1,-1,v,q,Wa(Y,v)+Wa(Y,q)+Wa(v,q)});if(Ua(v,q)&&Va(Y,q))Rc.push_back({0,v,-1,-1,Y,
q,Wa(Y,v)+Wa(v,q)+Wa(Y,q)});}for(int Xa=0;Xa<2;Xa++){int h=Xa?v:Y,oa=Xa?Y:v;for(size_t l=0;l<ua[h].size();l++){int z=ua[h][l];const xa&t=w[z];bool pa=true;int Sc=Wa(h,oa);for(size_t i=0;i<t.m.size()&&pa;i++){
if(t.m[i]==oa||!Va(oa,t.m[i]))pa=false;else Sc+=Wa(oa,t.m[i]);}if(pa)Rc.push_back({1,h,z,oa,-1,-1,Sc});}}}else if(Va(Y,v)){for(int a=0;a<k;a++){int q=n[a];if(q==Y||q==v)continue;if(Ua(q,Y)&&Ua(q,v))Rc.push_back
({0,q,-1,-1,Y,v,Wa(q,Y)+Wa(q,v)+Wa(Y,v)});}for(int Xa=0;Xa<2;Xa++){int oa=Xa?v:Y,Pf=Xa?Y:v;for(size_t l=0;l<va[Pf].size();l++){int z=va[Pf][l];const xa&t=w[z];int h=t.h;if(h==oa||!Ua(h,oa))continue;bool pa=true
;int Sc=Wa(h,oa);for(size_t i=0;i<t.m.size()&&pa;i++){if(t.m[i]==oa||!Va(oa,t.m[i]))pa=false;else Sc+=Wa(oa,t.m[i]);}if(pa)Rc.push_back({1,h,z,oa,-1,-1,Sc});}}}}static bool Tc(const tb&H){xd++;if(H.Fc==0)return
H.d!=H.j&&H.d!=H.h&&H.j!=H.h&&Ua(H.h,H.d)&&Ua(H.h,H.j)&&Va(H.d,H.j);const xa&t=w[H.z];if(t.G||t.h!=H.h||!Ua(H.h,H.oa))return false;for(size_t i=0;i<t.m.size();i++)if(t.m[i]==H.oa||!Va(H.oa,t.m[i]))return
false;return true;}static int Uc(const tb&H,int*B){if(H.Fc==0){std::vector<int>m={H.d,H.j};int Ib=F;int z=bc(H.h,m);*B=(F-Ib);return z;}std::vector<int>m=w[H.z].m;m.push_back(H.oa);lc="apply-ext";Hb(H.z,1);int
Ib=F;int z=bc(H.h,m);*B=(F-Ib)/((int)m.size()-1);return z;}static void Qf(const tb&H,int Ph,int B){lc="unapply";Hb(Ph,B);if(H.Fc==1)Ad(H.z,1);}static void Rf(int z,const int*n,int k){if(w[z].G)return;ve("enter tryImprove"
);int h=w[z].h;{std::vector<int>Sf=ua[h];for(size_t l=0;l<Sf.size();l++){int f=Sf[l];if(f==z||w[f].G)continue;const std::vector<int>&Cd=w[z].m,&Vc=w[f].m;bool pa=true;for(size_t g=0;g<Cd.size()&&pa;g++)for(
size_t q=0;q<Vc.size()&&pa;q++)if(Cd[g]==Vc[q]||!Va(Cd[g],Vc[q]))pa=false;if(pa){std::vector<int>m=Cd;m.insert(m.end(),Vc.begin(),Vc.end());lc="merge";Hb(z);Hb(f);bc(h,m);return;}}}std::vector<int>ra=w
[z].m;int A=z;for(size_t ye=0;ye<ra.size();ye++){int b=ra[ye];if(w[A].G)return;std::vector<int>m=w[A].m;bool ze=m.size()==2;lc="dropleaf";Hb(A);std::vector<std::pair<int,int>>eb;if(ze){eb.push_back({h,m[0
]});eb.push_back({h,m[1]});eb.push_back({m[0],m[1]});A=-1;}else{std::vector<int>Dd;for(size_t i=0;i<m.size();i++)if(m[i]!=b)Dd.push_back(m[i]);A=bc(h,Dd,1);eb.push_back({h,b});for(size_t i=0;i<Dd.size()
;i++)eb.push_back({b,Dd[i]});}std::vector<std::vector<tb>>P(eb.size());for(size_t C=0;C<eb.size();C++){xe(eb[C].first,eb[C].second,n,k,P[C]);if(zd>0&&(int)P[C].size()>zd){std::nth_element(P[C].begin(),
P[C].begin()+zd,P[C].end(),[](const tb&d,const tb&j){return d.Bd<j.Bd;});P[C].resize(zd);}}bool Ic=false;for(size_t C=0;C<eb.size()&&!Ic;C++){for(size_t a=0;a<P[C].size()&&!Ic;a++){if(!Tc(P[C][a]))continue;
int Tf=0;int Qh=Uc(P[C][a],&Tf);for(size_t cb=0;cb<eb.size()&&!Ic;cb++){if(cb==C)continue;for(size_t f=0;f<P[cb].size();f++)if(Tc(P[cb][f])){int Rh=0;Uc(P[cb][f],&Rh);Ic=true;break;}}if(!Ic)Qf(P[C][a],Qh,Tf
);}}if(Ic)return;std::vector<tb>Wc;for(size_t C=0;C<eb.size();C++)Wc.insert(Wc.end(),P[C].begin(),P[C].end());std::vector<tb>Jb;for(size_t a=0;a<Wc.size();a++)if(Tc(Wc[a]))Jb.push_back(Wc[a]);if(!Jb.empty
()){size_t mc;if((Oc()%100)<80){mc=0;for(size_t a=1;a<Jb.size();a++)if(Jb[a].Bd<Jb[mc].Bd)mc=a;}else mc=Oc()%Jb.size();int Sh=0;int Xc=Uc(Jb[mc],&Sh);if(Jb[mc].Fc==1&&Jb[mc].z==A)A=Xc;}else{if(ze){bc(h,m,1
);return;}lc="putback";Hb(A);A=bc(h,m,1);}if(ze)return;}}static int nc=0;static double Uf=0;static long Th=0;static int Vf(const int*n,int k,int L){static int Kb[p],Ed[p];for(int d=0;d<k;d++){int c=n[d];Kb[c]=0;for(
int j=0;j<k;j++)if(o[c][n[j]]>0)Kb[c]++;Ed[d]=c;}std::sort(Ed,Ed+k,[](int g,int q){return Kb[g]>Kb[q];});static int J[p],Lb[p],oc[p],ub[p];for(int d=0;d<k;d++){int c=Ed[d];int I=0;for(int j=0;j<k;j++){int g=n[j]
;if(g!=c&&Ua(c,g))J[I++]=g;}if(I<2)continue;for(int a=0;a<I;a++){Lb[a]=0;for(int f=0;f<I;f++)if(a!=f&&!Va(J[a],J[f]))Lb[a]++;ub[a]=a;}std::sort(ub,ub+I,[](int g,int q){return Lb[g]>Lb[q];});int Mb=0;for(int
Nb=0;Nb<I;Nb++){int a=ub[Nb];static bool pc[p];for(int l=0;l<=Mb;l++)pc[l]=false;for(int qc=0;qc<Nb;qc++){int f=ub[qc];if(!Va(J[a],J[f]))pc[oc[f]]=true;}int l=0;while(pc[l])l++;oc[a]=l;if(l==Mb)Mb++;}for(int
l=0;l<Mb;l++){std::vector<int>m;for(int a=0;a<I;a++)if(oc[a]==l)m.push_back(J[a]);if(m.size()>=2&&Of(c,m))bc(c,m);if(F>L)return F;}}return F;}static int cc(int L,int Uh,bool Vh=true){int n[p],k=0;for(int a=0;a<
x;a++)if(y[a])n[k++]=a;if(Vh){for(int d=0;d<k;d++)for(int j=0;j<k;j++){na[n[d]][n[j]]=0;N[n[d]][n[j]]=ba(o[n[d]][n[j]]);}w.clear();sb.clear();for(int d=0;d<k;d++){ua[n[d]].clear();va[n[d]].clear();}F=0;}
Th++;static bool Wh=getenv("SBTRACE")!=nullptr;auto jj=std::chrono::steady_clock::now();if(Vf(n,k,L)>L)return F;int lb=0,Wf=0,E=-1;int kj=F;auto Xh=std::chrono::steady_clock::now();double Ae=Uf>0?Uf:(ld>0?ld*
250.0:0);long long Yh=xd;while(5*Wf>=lb&&lb<Uh){Tb();if(ue>0){long long ec=xd-Yh;bool Be=L<(1<<28)&&L-F<=yd;if(ec>2*ue||(ec>ue&&(!Be||lb==0||F==E)))break;}else if(Ae>0){double ec=std::chrono::duration<double
,std::milli>(std::chrono::steady_clock::now()-Xh).count();bool Be=L<(1<<28)&&L-F<=yd;if(ec>2*Ae||(ec>Ae&&(!Be||lb==0||F==E)))break;}E=F;std::vector<int>aa;for(size_t a=0;a<w.size();a++)if(!w[a].G)aa.push_back
((int)a);for(size_t a=aa.size();a>1;a--){size_t f=Oc()%a;std::swap(aa[a-1],aa[f]);}for(size_t a=0;a<aa.size();a++){if(w[aa[a]].G)continue;Rf(aa[a],n,k);if(F>L)return F;}lb++;if(F>E)Wf++;if(L<(1<<28)&&F>=L
)break;}if(Wh){int Yc=0;for(size_t a=0;a<w.size();a++)Yc+=!w[a].G;;}if(getenv("SBCHECK")){int Zc=0,Pc=0;for(size_t a=0;a<w.size();a++){const xa&t=w[a];if(t.G)continue;Pc+=((int)t.m.size()-1)*t.e;for(size_t
g=0;g<t.m.size();g++){if(t.m[g]==t.h||o[t.h][t.m[g]]<=0){Zc++;;}for(size_t q=g+1;q<t.m.size();q++)if(t.m[g]==t.m[q]||o[t.m[g]][t.m[q]]>=0){Zc++;;}}}for(int d=0;d<k;d++)for(int j=d+1;j<k;j++){int c=n[d],b=
n[j];if(na[c][b]>ba(o[c][b])){Zc++;;}if(N[c][b]!=ba(o[c][b])-na[c][b]){Zc++;;}}int Zh=0,ai=0,bi=0;for(int d=0;d<k;d++)for(size_t l=0;l<ua[n[d]].size();l++){const xa&t=w[ua[n[d]][l]];Zh+=((int)t.m.size()-1
)*t.e;bi++;if(t.G);}for(size_t a=0;a<w.size();a++)if(!w[a].G)ai++;if(Pc!=F){Zc++;;};}return F;}static long ci=0;static void Ce(){std::vector<xa>Fd;for(size_t a=0;a<w.size();a++)if(!w[a].G)Fd.push_back(w[a]);
w.swap(Fd);for(int a=0;a<x;a++){ua[a].clear();va[a].clear();}sb.clear();for(size_t a=0;a<w.size();a++){ua[w[a].h].push_back((int)a);for(size_t i=0;i<w[a].m.size();i++)va[w[a].m[i]].push_back((int)a);sb[Qc
(w[a].h,w[a].m)]=(int)a;}}struct rc{size_t De,di;};static long ei=0,fi=0,gi=0;static int Xf=0;static std::vector<xa>Yf;static std::unordered_map<unsigned long long,int>Zf;static std::vector<int>ag[p],bg[p];static
int cg[p][p],dg[p][p];static int eg;static void fg(){Yf=w;Zf=sb;eg=F;for(int a=0;a<x;a++){ag[a]=ua[a];bg[a]=va[a];for(int f=0;f<x;f++){cg[a][f]=na[a][f];dg[a][f]=N[a][f];}}}static void gg(){w=Yf;sb=Zf;F=eg;ya.
clear();for(int a=0;a<x;a++){ua[a]=ag[a];va[a]=bg[a];for(int f=0;f<x;f++){na[a][f]=cg[a][f];N[a][f]=dg[a][f];}}}static rc Gd(){return{ya.size(),w.size()};}static void hg(int z){xa&t=w[z];if(t.G)return;lc="inc-kill"
;Hb(z,t.e);ei++;}static void ig(int g){std::vector<int>J=ua[g];J.insert(J.end(),va[g].begin(),va[g].end());for(size_t l=0;l<J.size();l++)hg(J[l]);}static void hi(int c,int b){std::vector<int>J=ua[c];J.insert(
J.end(),va[c].begin(),va[c].end());for(size_t l=0;l<J.size();l++){int a=J[l];const xa&t=w[a];if(t.G)continue;bool sc=t.h==b;for(size_t i=0;i<t.m.size()&&!sc;i++)if(t.m[i]==b)sc=true;if(sc)hg(a);}}static inline
void Hd(int c){for(int e=0;e<x;e++)if(e!=c){N[c][e]=N[e][c]=ba(o[c][e])-na[c][e];}}static void Id(int c,int b){if(!V)return;ig(b);ig(c);Hd(c);}static void Jd(int c,int b,int E){if(!V)return;if(E>0)hi(c,b);N[c][b]
=N[b][c]=r-na[c][b];}static void ad(const rc&vb,int c,int b){if(!V)return;bool tc=Oa;Oa=false;lc="inc-undo";for(size_t a=ya.size();a>vb.De;a--){const we l=ya[a-1];if(l.B>0)Hb(l.da,l.B);else Ad(l.da,-l.B);}ya.resize
(vb.De);Oa=tc;w.resize(vb.di);if(c>=0)Hd(c);if(b>=0)Hd(b);}static int ii(int L,int lb){int n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;if(Vf(n,k,L)>L)return F;for(int ma=0;ma<lb;ma++){int E=F;std::vector<int
>aa;for(size_t a=0;a<w.size();a++)if(!w[a].G)aa.push_back((int)a);for(size_t a=aa.size();a>1;a--){size_t f=Oc()%a;std::swap(aa[a-1],aa[f]);}for(size_t a=0;a<aa.size();a++){if(w[aa[a]].G)continue;Rf(aa[a],
n,k);if(F>L)return F;}fi++;if(F==E)break;}return F;}static void jg(int c){int n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;static int J[p],Lb[p],oc[p],ub[p];int I=0;for(int j=0;j<k;j++){int g=n[j];if(g!=c&&Ua(c,
g))J[I++]=g;}if(I<2)return;for(int a=0;a<I;a++){Lb[a]=0;for(int f=0;f<I;f++)if(a!=f&&!Va(J[a],J[f]))Lb[a]++;ub[a]=a;}std::sort(ub,ub+I,[](int g,int q){return Lb[g]>Lb[q];});int Mb=0;for(int Nb=0;Nb<I;Nb++){int
a=ub[Nb];static bool pc[p];for(int l=0;l<=Mb;l++)pc[l]=false;for(int qc=0;qc<Nb;qc++){int f=ub[qc];if(!Va(J[a],J[f]))pc[oc[f]]=true;}int l=0;while(pc[l])l++;oc[a]=l;if(l==Mb)Mb++;}for(int l=0;l<Mb;l++){std::
vector<int>m;for(int a=0;a<I;a++)if(oc[a]==l)m.push_back(J[a]);if(m.size()>=2&&Of(c,m))bc(c,m);}}static long long ji=0,ki=0,kg=0;static long li=0,mi=0;static long ni=0;static int za=-1;static int oi=8;static int Ee
(int O,const int*fb,const int*gb,const int*hb,int K,int*Pa,bool wb);static int pi(int K,int*Pa,bool wb){using ka=std::chrono::steady_clock;int n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;ka::time_point la=ka::now
();bool lg=V&&Xf;if(lg)gi++;int xb=cc(K,nc>0?nc:1000000,!lg);Ce();ya.clear();if(Xf)V=true;if(qb)ji+=std::chrono::duration_cast<std::chrono::nanoseconds>(ka::now()-la).count();za=-1;if(xb>K){Na++;return-
1;}if(xb==K){ni++;za=xb;return 0;}la=ka::now();static int fb[p*p/2+1],gb[p*p/2+1],hb[p*p/2+1];int O=0;std::vector<tb>P;struct qi{tb h;int z,B;};std::vector<qi>ib;std::vector<std::pair<int,int>>bd;for(int d=0;
d<k;d++){Tb();for(int j=d+1;j<k;j++){int c=n[d],b=n[j];int W=o[c][b];if(W>=r||W<=-r)continue;for(int Ia=0;Ia<2;Ia++){int Kd=0;if(Ia==0&&W<0)Kd=-W;if(Ia==1&&W>0)Kd=W;bool ri=(Ia==0&&W<0)||(Ia==1&&W>0);bd.clear
();if(ri&&na[c][b]>0){std::vector<int>J=ua[c];J.insert(J.end(),va[c].begin(),va[c].end());for(size_t l=0;l<J.size();l++){int a=J[l];xa&t=w[a];if(t.G)continue;bool sc=t.h==b;for(size_t i=0;i<t.m.size()&&!sc
;i++)if(t.m[i]==b)sc=true;if(sc){int e=t.e;bd.push_back({a,e});Hb(a,e);}}}int si=o[c][b],ti=N[c][b];o[c][b]=o[b][c]=Ia==0?r:-r;N[c][b]=N[b][c]=r;ib.clear();P.clear();xe(c,b,n,k,P);for(size_t a=0;a<P.size
();a++)if(Tc(P[a])){int cd=0;int Xc=Uc(P[a],&cd);ib.push_back({P[a],Xc,cd});}int dd=Kd+F;if(yd&&dd<=K&&dd>K-yd){li++;for(int Xa=0;Xa<2;Xa++){int Ya=Xa?b:c;static int Fe[p],ed[p];int D=0;for(int v=0;v<k;v++){int
g=n[v];if(g==c||g==b||!Ua(Ya,g))continue;int Ge=ca[Ya][g];if(D<oi){Fe[D]=g;ed[D]=Ge;D++;}else{int e=0;for(int a=1;a<D;a++)if(ed[a]<ed[e])e=a;if(Ge>ed[e]){Fe[e]=g;ed[e]=Ge;}}}for(int a=0;a<D;a++){P.clear()
;xe(Fe[a],Ya,n,k,P);for(size_t l=0;l<P.size();l++)if(Tc(P[l])){int cd=0;int Xc=Uc(P[l],&cd);ib.push_back({P[l],Xc,cd});}}}dd=Kd+F;if(dd>K)mi++;}for(size_t a=ib.size();a>0;a--)Qf(ib[a-1].h,ib[a-1].z,ib[a-1
].B);o[c][b]=o[b][c]=si;N[c][b]=N[b][c]=ti;for(size_t a=bd.size();a>0;a--)Ad(bd[a-1].first,bd[a-1].second);if(dd>K&&O<p*p/2){fb[O]=c;gb[O]=b;hb[O]=Ia==0?1:0;O++;}}}}if(qb)ki+=std::chrono::duration_cast
<std::chrono::nanoseconds>(ka::now()-la).count();if(O==0){za=xb;return 0;}int Db=Ee(O,fb,gb,hb,K,Pa,wb);if(Db<0)return-1;ci+=Db;return Db;}static int Ee(int O,const int*fb,const int*gb,const int*hb,int K,int*Pa
,bool wb){int Db=0,Ib=*Pa;static int He[p];for(int a=0;a<O;a++){int c=fb[a],b=gb[a];if(!y[c]||!y[b])continue;int A=o[c][b];if(hb[a]==1){if(A<=-r)continue;if(A>=r){Na++;return-1;}if(A>0)*Pa+=A;if(wb)ta.push_back
({0,c,b,A});o[c][b]=o[b][c]=-r;Vb(c,b,A,-r);Jd(c,b,A);}else{if(A>=r)continue;if(A<=-r){Na++;return-1;}int h;if(wb){size_t ia=Q.size();Q.resize(ia+p);h=Xb(c,b,&Q[ia]);if(h<0){Q.resize(ia);Na++;return-1;}
ta.push_back({1,c,b,(int)ia});}else{h=Xb(c,b,He);if(h<0){Na++;return-1;}}Id(c,b);*Pa+=h;}Db++;if(*Pa-Ib>K){Na++;return-1;}}return Db;}static int ui=0;static int mg=1;static long Ie=0;static long vi=0;static int
ng=0;static int og=0;static long wi=0;static long long pg(){bool tc=Oa;Oa=false;fg();cc(1<<29,nc>0?nc:1000000);long long j=F;gg();Oa=tc;return j;}static void qg(const rc&vb,int c,int b){static int rg[p],Je=0,Kb[p];Je++
;std::vector<int>fd;auto Ld=[&](int g){if(g>=0&&y[g]&&rg[g]!=Je){rg[g]=Je;fd.push_back(g);}};Ld(c);Ld(b);for(size_t a=vb.De;a<ya.size();a++)if(ya[a].B<0){const xa&t=w[ya[a].da];Ld(t.h);for(int T:t.m)Ld(T);
}for(int g:fd){Kb[g]=0;for(int q=0;q<x;q++)if(y[q]&&q!=g&&o[g][q]>0)Kb[g]++;}std::sort(fd.begin(),fd.end(),[](int d,int j){return Kb[d]>Kb[j];});for(int g:fd)jg(g);}static int xi(int c,int b,int*Ma){if(o[c][b]<=
-r)return-1;for(int e=0;e<x;e++){if(!y[e]||e==c||e==b)continue;int d=o[c][e],j=o[b][e];if((d>=r&&j<=-r)||(d<=-r&&j>=r))return-1;}int S=o[c][b]<0?-o[c][b]:0;for(int e=0;e<x;e++)Ma[e]=o[c][e];y[b]=false;for
(int e=0;e<x;e++){if(!y[e]||e==c)continue;int d=o[c][e],j=o[b][e],db;if(d>=r||j>=r){db=r;if(d<r&&d<0)S+=-d;if(j<r&&j<0)S+=-j;}else if(d<=-r||j<=-r){db=-r;if(d>-r&&d>0)S+=d;if(j>-r&&j>0)S+=j;}else{db=d+j;
if((d>0)!=(j>0))S+=(ba(d)<ba(j)?ba(d):ba(j));}o[c][e]=o[e][c]=db;}return S;}static void Ke(int c,int b,const int*Ma){for(int e=0;e<x;e++){if(e==c)continue;o[c][e]=o[e][c]=Ma[e];}o[c][c]=0;y[b]=true;}static int
yi(int K,int*Pa,bool wb){using ka=std::chrono::steady_clock;ka::time_point la=ka::now();int xb=cc(K,nc>0?nc:1000000);Ce();ya.clear();za=-1;if(xb>K){Na++;return-1;}if(xb==K){za=xb;return 0;}std::vector<std::
pair<int,int>>Ob;for(int c=0;c<x;c++)if(y[c])for(int b=c+1;b<x;b++)if(y[b]&&ca[c][b]>0&&o[c][b]<r&&o[c][b]>-r)Ob.push_back({c,b});if(Ie>0&&(long)Ob.size()>Ie){for(size_t a=Ob.size();a>1;a--)std::swap(Ob[
a-1],Ob[Oc()%a]);Ob.resize(Ie);}bool Yc=V,tc=Oa;V=true;Oa=true;static int fb[p*p/2+1],gb[p*p/2+1],hb[p*p/2+1];static int Ma[p];int O=0;long zi=0,Ai=0;long long sg=-(1LL<<40);bool Le=false;for(size_t l=0;l<Ob.size
()&&!Le;l++){if((l&63)==0)Tb();int c=Ob[l].first,b=Ob[l].second,W=o[c][b];long long dc,uc;{rc vb=Gd();int h=xi(c,b,Ma);if(h<0)dc=1LL<<40;else if(og&&(long long)h+xb<=K){dc=(long long)h+xb;Ke(c,b,Ma);wi++;}else
if(ng){dc=(long long)h+pg();Ke(c,b,Ma);}else{Id(c,b);if(mg)qg(vb,c,-1);dc=(long long)h+F;Ke(c,b,Ma);ad(vb,c,b);}}if(og)uc=-(1LL<<40);else{rc vb=Gd();o[c][b]=o[b][c]=-r;if(ng){uc=(long long)(W>0?W:0)+pg();
o[c][b]=o[b][c]=W;}else{Jd(c,b,W);if(mg)qg(vb,c,b);uc=(long long)(W>0?W:0)+F;o[c][b]=o[b][c]=W;ad(vb,c,b);}}long long ga=dc>uc?dc:uc;if(ga-K>sg)sg=ga-K;if(dc>K&&uc>K)Le=true;else if(dc>K){fb[O]=c;gb[O]=b;
hb[O]=1;O++;zi++;}else if(uc>K){fb[O]=c;gb[O]=b;hb[O]=0;O++;Ai++;}}Oa=tc;ya.clear();if(getenv("ROOTTRACE"));if(Le){V=Yc;Na++;return-1;}if(O==0){V=Yc;za=xb;return 0;}int Db=Ee(O,fb,gb,hb,K,Pa,wb);V=Yc;if(
Db>0)vi+=Db;return Db;}static long tg=0,ug=0;static int vg=0;static int wg=0;static int Bi=160;static int xg(int K,int*Pa,bool wb){int n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;int D=yf();if(D>=Ab)return 0;de(n,k)
;int gd=0;for(int i=0;i<D;i++){int c=Qa[i],b=ab[i],e=bb[i];int Da=s[c][b],Ea=s[c][e],Ra=s[b][e];int u=Da<Ea?Da:Ea;if(Ra<u)u=Ra;Aa[i]=u;if(u<=0)continue;gd+=u;s[c][b]-=u;s[b][c]-=u;s[c][e]-=u;s[e][c]-=u;s[b
][e]-=u;s[e][b]-=u;}rf(n,k,D);if(pd>0)gd=ee(D,gd,K);if(gd>K){Na++;return-1;}static int fb[p*p/2+1],gb[p*p/2+1],hb[p*p/2+1];int O=0;for(int d=0;d<k;d++){Tb();for(int j=d+1;j<k;j++){int c=n[d],b=n[j];int W=o[c
][b];if(W>=r||W<=-r)continue;int Me=-1,Md=0;for(size_t a=0;a<Ba[c][b].size();a++){int i=Ba[c][b][a];if(Aa[i]>0){Md++;Me=i;}}int yg=gd,zg=0;if(Md==1){int i=Me,u=Aa[i];int g=Qa[i],q=ab[i],Ya=bb[i];yg-=u;s[g][
q]+=u;s[q][g]+=u;s[g][Ya]+=u;s[Ya][g]+=u;s[q][Ya]+=u;s[Ya][q]+=u;}else if(Md>1){zg=ba(W)-s[c][b];}for(int Ia=0;Ia<2;Ia++){long long Nd=-zg;if(Ia==0&&W<0)Nd+=-W;if(Ia==1&&W>0)Nd+=W;for(int v=0;v<k;v++){int g
=n[v];if(g==c||g==b)continue;int Da=o[c][g],Ea=o[b][g];bool Ag=Da>0,Bg=Ea>0;bool Ci=Ia==0?(Ag!=Bg):(Ag&&Bg);if(!Ci)continue;int Cg=s[c][g],Dg=s[b][g];int u=Cg<Dg?Cg:Dg;if(u>0)Nd+=u;}if(yg+Nd>K){if(O<p*p/2)
{fb[O]=c;gb[O]=b;hb[O]=Ia==0?1:0;O++;}}}if(Md==1){int i=Me,u=Aa[i];int g=Qa[i],q=ab[i],Ya=bb[i];s[g][q]-=u;s[q][g]-=u;s[g][Ya]-=u;s[Ya][g]-=u;s[q][Ya]-=u;s[Ya][q]-=u;}}}if(O==0)return 0;int ib=0,Ib=*Pa;static
int He[p];for(int a=0;a<O;a++){int c=fb[a],b=gb[a];if(!y[c]||!y[b])continue;int A=o[c][b];if(hb[a]==1){if(A<=-r)continue;if(A>=r){Na++;return-1;}if(A>0)*Pa+=A;if(wb)ta.push_back({0,c,b,A});o[c][b]=o[b][c]
=-r;Vb(c,b,A,-r);Jd(c,b,A);}else{if(A>=r)continue;if(A<=-r){Na++;return-1;}int h;if(wb){size_t ia=Q.size();Q.resize(ia+p);h=Xb(c,b,&Q[ia]);if(h<0){Q.resize(ia);Na++;return-1;}ta.push_back({1,c,b,(int)ia
});Id(c,b);}else{h=Xb(c,b,He);if(h<0){Na++;return-1;}}*Pa+=h;}ib++;if(*Pa-Ib>K){Na++;return-1;}}if(wb)ug+=ib;else tg+=ib;return ib;}static int Di=0;static long long Ei=0,Fi=0;static long Eg=0,Gi=0,Hi=0;static long
Ne=0;static long Fg=0;static bool Oe(int A,int ja);static int Pe=0;static bool Ii=false;static bool Qe(int A,int ja){Ne++;if(ja>Pe){Pe=ja;if(Ii&&(Pe&63)==0);}if((Ne&255)==0)Tb();if(Fg&&Ne>Fg){;if(Eg);if(qb&&Af>0){double
lj=1e-3;;}exit(3);}int hd=0;if(wg)for(int a=0;a<x;a++)hd+=y[a];bool Gg=wg&&hd<=Bi;if(!Ec&&!Gg)return Oe(A,ja);size_t Re=ta.size(),Se=Q.size();rc Od=Gd();int Pb=Ec?Fh():0;int Pd=0;bool Te=Pb>=0&&A+Pb<=Za;if(Te&&
Gg){for(int Yb=0;Yb<50;Yb++){int C=xg(Za-A-Pb-Pd,&Pd,true);if(C<0){Te=false;break;}if(C==0)break;}}bool pa=Te&&A+Pb+Pd<=Za&&Oe(A+Pb+Pd,ja);if(!pa){Ff(Re,Se);if(V){ad(Od,-1,-1);for(int a=0;a<x;a++)if(y[a])
Hd(a);}}return pa;}static int Hg=1;static int Jc=1;static int Ji=1;static int Ki=1;static int Li=200;static long Ig=0,Mi=0,Ni=0;static bool Oe(int A,int ja){int c,b,e;if(!lh(c,b,e))return true;int Qd=Bf(Za-A);if(A+Qd>Za)
return false;if(Jc>=0){int hd=0;for(int a=0;a<x;a++)hd+=y[a];if(hd<=Li){Ig++;int Ta=V?ii(Za-A,Jc):cc(Za-A,Jc);if(Di&&V&&Ig<=400){int Ue=Ta;std::vector<xa>Fd=w;std::vector<we>Oi=ya;int Pi=F;static int Jg[p][p]
,Kg[p][p];for(int a=0;a<x;a++)for(int f=0;f<x;f++){Jg[a][f]=na[a][f];Kg[a][f]=N[a][f];}int Ve=cc(1<<29,3);Ei+=Ue;Fi+=Ve;Eg++;if(Ve>Ue)Gi++;if(Ue>Ve)Hi++;w=Fd;ya=Oi;F=Pi;for(int a=0;a<x;a++)for(int f=0;f<x;
f++){na[a][f]=Jg[a][f];N[a][f]=Kg[a][f];}for(int a=0;a<x;a++){ua[a].clear();va[a].clear();}sb.clear();for(size_t a=0;a<w.size();a++)if(!w[a].G){ua[w[a].h].push_back((int)a);for(size_t i=0;i<w[a].m.size()
;i++)va[w[a].m[i]].push_back((int)a);sb[Qc(w[a].h,w[a].m)]=(int)a;}}if(Ta>Qd){Mi++;Qd=Ta;}if(A+Qd>Za){Ni++;return false;}}}int wa=-1,Ja=-1;if(Hg==0){int Z=-1;int J[3][2]={{c,b},{c,e},{b,e}};for(int a=0;a<3
;a++){int g=J[a][0],q=J[a][1],d=ba(o[g][q]);if(d>=r)continue;if(d>Z){Z=d;wa=g;Ja=q;}}}else{long long Lg=-1;for(int g=0;g<x;g++){if(!y[g])continue;for(int q=g+1;q<x;q++){if(!y[q]||ca[g][q]<=0)continue;int Rd
=o[g][q];if(Rd>=r||Rd<=-r)continue;long long yb=Hg==1?((long long)(Rd+r)<<24)|ca[g][q]:((long long)ca[g][q]<<24)|(long long)(Rd+r);if(yb>Lg){Lg=yb;wa=g;Ja=q;}}}}if(wa<0)return false;size_t ia=Q.size();Q.resize
(ia+x);rc Od=Gd();int h=Xb(wa,Ja,&Q[ia]);if(getenv("BTRACE"));if(h>=0){Id(wa,Ja);if(V&&Ki)jg(wa);if(A+h<=Za&&Qe(A+h,ja+1))return true;Ef(wa,Ja,&Q[ia]);ad(Od,wa,Ja);}Q.resize(ia);int E=o[wa][Ja];if(E<r){int
jc=E>0?E:0;o[wa][Ja]=o[Ja][wa]=-r;Vb(wa,Ja,E,-r);Jd(wa,Ja,E);if(A+jc<=Za&&Qe(A+jc,ja+1))return true;o[wa][Ja]=o[Ja][wa]=E;Vb(wa,Ja,-r,E);ad(Od,wa,Ja);}return false;}static int Mg[p][p];static bool Ng[p];static
int Og=1;static int Pg=8;static int Qi=1;static int Ri=200;static int Si=1;static long Ti=0;}static int We[660][660];static int id[660],Xe[660],Ye[660];static char Ze[1<<16];static size_t af=0,bf=0;static int Pb(){if(af==
bf){bf=fread(Ze,1,sizeof(Ze),stdin);af=0;if(!bf)return-1;}return Ze[af++];}static int cf(){int h=Pb();while(h!=-1&&(h<'0'||h>'9'))h=Pb();int g=0;while(h>='0'&&h<='9'){g=g*10+h-'0';h=Pb();}return g;}static void
Ui(int&Sd){Sd=cf();}static int Vi(){int Qb=cf();for(int a=0;a<Qb;a++)for(int f=0;f<Qb;f++){int g=cf();We[a][f]=(a==f)?0:(g?1:-1);}return Qb;}namespace qa{static int df(int k,int ja);static int Qg=20;static long Wi=0;
static int Xi(int ja){if(Qg<=0||ja>6)return 0;static int jd[p],ef[p];int n[p],k=0;for(int a=0;a<x;a++)if(y[a])n[k++]=a;for(int a=0;a<x;a++)jd[a]=-1;int I=0;std::vector<std::vector<int>>ff;for(int d=0;d<k;d++){int
ma=n[d];if(jd[ma]!=-1)continue;std::vector<int>H;int Rb=0;ef[Rb++]=ma;jd[ma]=I;while(Rb){int g=ef[--Rb];H.push_back(g);for(int j=0;j<k;j++){int q=n[j];if(jd[q]==-1&&o[g][q]>0){jd[q]=I;ef[Rb++]=q;}}}ff.push_back
(H);I++;}if(I<=1)return 0;int Rg=0,K=I;for(int h=0;h<I&&K>1;h++){if((int)ff[h].size()>Qg)continue;K--;const std::vector<int>&Td=ff[h];int l=(int)Td.size();int S=0;if(l>=3){int jb=x;std::vector<int>Sg((size_t
)jb*jb);for(int a=0;a<jb;a++)for(int f=0;f<jb;f++)Sg[(size_t)a*jb+f]=o[a][f];std::vector<char>Tg(jb);for(int a=0;a<jb;a++)Tg[a]=y[a];std::vector<qe>Yi=ta;std::vector<int>Zi=Q;std::vector<int>Ug((size_t)l
*l);for(int d=0;d<l;d++)for(int j=0;j<l;j++)Ug[(size_t)d*l+j]=(d==j)?0:o[Td[d]][Td[j]];x=l;for(int d=0;d<l;d++)for(int j=0;j<l;j++)o[d][j]=Ug[(size_t)d*l+j];for(int a=0;a<l;a++)y[a]=true;ta.clear();Q.clear
();Ac();S=df(l,ja+1);x=jb;for(int a=0;a<jb;a++)for(int f=0;f<jb;f++)o[a][f]=Sg[(size_t)a*jb+f];for(int a=0;a<jb;a++)y[a]=Tg[a];ta=Yi;Q=Zi;}for(int d=0;d<l;d++)y[Td[d]]=false;Rg+=S;Wi++;}Ac();return Rg;}static
inline double mj(){return std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-Yd).count();}static bool nj=false;static int df(int k,int ja){Za=1<<29;int U=r,M=0;long long vc=0;double gf=-1;int
Vg=0,Wg=0,Xg=0,Yg=0;long long Zg=0;static int ah[p][p];static bool bh[p];aj:za=-1;V=false;PHASE("start");if(Og){auto bj=std::chrono::steady_clock::now();if(U>=r)U=Lf(Pg);PHASE("ub");kg+=std::chrono::duration_cast
<std::chrono::nanoseconds>(std::chrono::steady_clock::now()-bj).count();if(U<r){auto Ud=[&](){return U-M-(Xd?Ka:0);};for(int Yb=0;Yb<Ri;Yb++){int Ib=M;size_t Re=ta.size(),Se=Q.size();Tb();int C=Xi(ja);PHASE
("  smallcomp");if(C>0){M+=C;vg++;za=-1;V=false;if(M>=U)break;continue;}if(Xd&&Ud()<0){ta.clear();Q.clear();V=false;return U;}C=Qi?pi(Ud(),&M,true):0;PHASE("  starforce");if(C==0&&za>=0&&za>=U-M)break;
if(C==0)C=xg(Ud(),&M,true);PHASE("  p3force");if(C==0&&ui){C=yi(Ud(),&M,true);PHASE("  probe");}if(C<0&&Xd){ta.clear();Q.clear();V=false;return U;}if(C<0){Ff(Re,Se);M=Ib;za=-1;break;}if(C==0)break;za=-
1;vg++;tg+=C;ug-=C;if(M>=U)break;if(Si){auto cj=std::chrono::steady_clock::now();int Hc=Lf(Pg);kg+=std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now()-cj).count();if(Hc
<r&&M+Hc<U){U=M+Hc;Ti++;}}PHASE("  ubrefresh");}ta.clear();Q.clear();}}bool hf=V&&za>=0;if(hf)fg();V=false;PHASE("rootloop");int kd=0;for(int a=0;a<x;a++)kd+=y[a];if(kd==0)return M<U?M:U;int kb=Bf(1<<29);PHASE
("p3bound");if(ja==0&&(getenv("BTRACE")||getenv("ROOTTRACE"))){int oj=cc(1<<29,1000000);;}if(nc>=0){int Ta=za>=0?za:cc(U<r?U-M:(1<<29),1000000);if(Ta>kb)kb=Ta;}PHASE("starlb");if(U<r){if((long long)M+kb>
vc)vc=(long long)M+kb;if(vc-M>kb)kb=(int)(vc-M);}if(U<r&&kb>U-M-Ka)return U;if(ja==0&&wc>=0&&(long long)M+kb>(long long)wc*Ka)return(wc+1)*Ka;if(ja==0&&Og&&U<r&&kf>1){double ch=(double)(U-M-kb)/Ka;if(getenv
("ROOTTRACE"));bool dj=gf<0||ch<=0.9*gf||kd<=0.95*Vg;if(!dj){Ka/=2;memcpy(o,ah,sizeof(o));memcpy(y,bh,sizeof(y));U=Wg;M=Xg;kb=Yg;vc=Zg;Ac();za=-1;hf=false;}else if(Ka*2<=kf&&kd<=gh&&(long long)x*(x-1)/2*
Ka*2<r){memcpy(ah,o,sizeof(o));memcpy(bh,y,sizeof(y));Wg=U;Xg=M;Yg=kb;Zg=vc;gf=ch;Vg=kd;for(int a=0;a<x;a++)for(int f=0;f<x;f++)if(o[a][f]<r&&o[a][f]>-r)o[a][f]*=2;Ka*=2;U*=2;M*=2;vc*=2;Ac();goto aj;}}memcpy
(Mg,o,sizeof(o));memcpy(Ng,y,sizeof(y));int Vd=-1;auto Wd=[&](int T){memcpy(o,Mg,sizeof(o));memcpy(y,Ng,sizeof(y));Ac();Za=T;V=false;if(Jc>=0&&Ji){int Ta;if(hf){gg();Ta=F;}else{Ta=cc(T,Jc>0?Jc:1);Ce();ya.
clear();}if(Ta>T)return false;V=true;}bool tc=Oa;Oa=V;bool pa=Qe(0,0);Oa=tc;V=false;return pa;};if(ja==0)if(const char*ej=getenv("DUAL_FIXLEVEL")){int T=atoi(ej);bool pa=Wd(T);;return M+T;}const long long Sb=Ka;
long long Sa=((long long)kb+Sb-1)/Sb-1;long long ga;if(U<r){ga=(U-M)/Sb;if(ga<=Sa)ga=Sa+1;if(ja==0&&wc>=0){long long dh=wc-M/Sb+1;if(ga>dh)ga=dh;}}else if(getenv("IDALINEAR")){for(long long c=Sa+1;;c++)if(Wd((int
)(Sb*c))){Vd=(int)(Sb*c);break;}return M+Vd;}else{long long eh=1;ga=Sa+1;while(!Wd((int)(Sb*ga))){Sa=ga;eh*=2;ga=Sa+eh;}}while(ga-Sa>1){long long jf=Sa+(ga-Sa)/2;if(Wd((int)(Sb*jf)))ga=jf;else Sa=jf;}Vd=(int
)(Sb*ga);PHASE("search");return M+Vd;}}static int fj(int Qb){for(int a=0;a<Qb;a++)id[a]=-1;int mb=0;for(int ma=0;ma<Qb;ma++){if(id[ma]!=-1)continue;int Rb=0,k=0;Xe[Rb++]=ma;id[ma]=1;while(Rb){int g=Xe[--Rb];Ye
[k++]=g;for(int q=0;q<Qb;q++)if(id[q]==-1&&q!=g&&We[g][q]>0){id[q]=1;Xe[Rb++]=q;}}if(k<3)continue;if(k>qa::p){;exit(2);}qa::Ka=qa::fh;if((long long)k*(k-1)/2*qa::Ka>=qa::r){;exit(2);}qa::x=k;memset(qa::
o,0,sizeof(qa::o));for(int d=0;d<k;d++)for(int j=0;j<k;j++)if(d!=j)qa::o[d][j]=We[Ye[d]][Ye[j]]*qa::Ka;if(getenv("BTRACE")){;for(int d=0;d<k;d++);;}for(int a=0;a<k;a++)qa::y[a]=true;qa::Ac();qa::wc=SPOJ_CAP
-mb;int gj=qa::df(k,0);mb+=gj/qa::Ka;if(mb>SPOJ_CAP)return-1;}return mb;}int main(){qa::Yd=std::chrono::steady_clock::now();int Sd;Ui(Sd);while(Sd--){int Qb=Vi();printf("%d\n",fj(Qb));}return 0;}
