import{chmodSync,mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';

const C=8,INF=1e6,I32=Int32Array,F64=Float64Array,U8=Uint8Array,{abs,exp,log,max,min,imul}=Math;
const pE=new I32(75),rF=new I32(75),nF=new I32(75),mnS=new I32(40),mxS=new I32(40),mnE=new I32(40);
const vS=new U8(3000),dF=new I32(75),cE=new U8(75),tM=new I32(75),oL=new U8(75);
const w0=new F64(72),w1=new F64(72),pP=new F64(72),zC=new I32(72),fw=new F64(2736),bw=new F64(2774);
const pC=new I32(75),dpF=new I32(2850),dpB=new I32(2850),cFl=new I32(75),cEm=new I32(75),qI=new I32(75),qV=new I32(75);
const wRD=new I32(5000),wCD=new I32(5000),wRC=new I32(75),wCC=new I32(75),wRW=new I32(75),wCW=new I32(75),wTb=new I32(5000),wBr=new I32(150);
let work=0;

function sl(L,cl,g,o,d){
const k=cl.length;
if(!k){for(let i=0;i<L;i++){if(g[o+i*d]===1)return 0;oL[i]=2;}return 1;}
let s=0;
for(let j=0;j<k;j++){mnS[j]=s;s+=cl[j]+1;}
if(s-1>L)return 0;
s=L;
for(let j=k-1;j>=0;j--){s-=cl[j];mxS[j]=s;s--;}
pE[0]=rF[0]=0;
for(let i=0;i<L;i++){const v=g[o+i*d];pE[i+1]=pE[i]+(v===2?1:0);rF[i+1]=v===1?i+1:rF[i];}
nF[L]=L;
for(let i=L-1;i>=0;i--)nF[i]=g[o+i*d]===1?i:nF[i+1];
for(let j=0;j<k;j++){
const l=cl[j],lo=mnS[j],hi=mxS[j],rO=j*75,pO=rO-75,pL=j?cl[j-1]:0;
let mP=-1,ok=0;
for(let i=lo;i<=hi;i++){
if(j){const ps=i-1-pL;if(ps>=mnS[j-1]&&ps<=mxS[j-1]&&vS[pO+ps])mP=ps+pL;}
const e=i+l,v=(j?mP>=rF[i]:!rF[i])&&pE[e]===pE[i]&&(e===L||g[o+e*d]!==1)&&(j<k-1||nF[e]===L)?1:0;
vS[rO+i]=v;ok|=v;
}
if(!ok)return 0;
}
dF.fill(0,0,L+1);cE.fill(0,0,L);
let mLE=L+1,xFS=-1;
for(let j=k-1;j>=0;j--){
const l=cl[j],lo=mnS[j],hi=mxS[j],rO=j*75,nO=rO+75;
let mN=L+1,ok=0,pt=j<k-1?mxS[j+1]:-1;
for(let i=hi;i>=lo;i--){
const e=i+l;
if(j<k-1)while(pt>=e+1&&pt>=mnS[j+1]){if(vS[nO+pt])mN=pt;pt--;}
if(vS[rO+i]){
if(j<k-1&&mN>nF[e])vS[rO+i]=0;
else{ok=1;dF[i]++;dF[e]--;if(!j&&i>xFS)xFS=i;if(j===k-1&&e<mLE)mLE=e;}
}
}
if(!ok)return 0;
}
for(let c=0;c<xFS;c++)if(!rF[c])cE[c]=1;
for(let c=mLE;c<L;c++)if(nF[c+1]===L)cE[c]=1;
for(let j=0;j<k-1;j++){
const l=cl[j],rO=j*75,nO=rO+75;
let xE=-1,mN=L+1;
for(let c=0;c<L;c++){const s0=c-l;if(s0>=mnS[j]&&s0<=mxS[j]&&vS[rO+s0])xE=c;tM[c]=xE;}
for(let c=L-1;c>=0;c--){
if(c+1>=mnS[j+1]&&c+1<=mxS[j+1]&&vS[nO+c+1])mN=c+1;
if(g[o+c*d]!==1&&tM[c]>=rF[c]&&mN<=nF[c+1])cE[c]=1;
}
}
for(let c=0,a=0;c<L;c++){
a+=dF[c];
const v=g[o+c*d],cf=a>0&&v!==2,ce=cE[c]&&v!==1;
if(!cf&&!ce)return 0;
oL[c]=cf&&!ce?1:!cf&&ce?2:0;
}
return 1;
}

function bp(L,cl,g,o,d,inM,bi,outM,dm){
const k=cl.length;
if(!k)return 0;
pP[0]=1;zC[0]=0;
for(let i=0;i<L;i++){
const u=o+i*d,v=g[u];
if(v===1){w1[i]=1;w0[i]=0;}
else if(v===2){w1[i]=0;w0[i]=1;}
else{const l=max(-C,min(C,inM[u]+bi[u]));if(l>=0){w1[i]=1;w0[i]=exp(-l);}else{w1[i]=exp(l);w0[i]=1;}}
zC[i+1]=zC[i]+(w1[i]===0?1:0);
pP[i+1]=w1[i]===0?pP[i]:pP[i]*w1[i];
}
for(let j=0,a=0;j<k;j++){mnS[j]=a;a+=cl[j];mnE[j+1]=a;a++;}
for(let j=k-1,a=L;j>=0;j--){a-=cl[j];mxS[j]=a;a--;}
const W1=L+1,W2=L+2,lR=k*W2;
fw[0]=1;
for(let i=1;i<=L;i++)fw[i]=fw[i-1]*w0[i-1];
for(let j=1;j<=k;j++){
const l=cl[j-1],rO=j*W1,pO=rO-W1,lo=mnE[j],ms=mxS[j-1];
fw.fill(0,rO,rO+lo);
for(let i=lo;i<=L;i++){
let s=fw[rO+i-1]*w0[i-1];
const st=i-l;
if(st<=ms&&zC[i]===zC[st]){const b=pP[i]/pP[st];if(j===1)s+=fw[st]*b;else if(w0[st-1]>0)s+=fw[pO+st-1]*w0[st-1]*b;}
fw[rO+i]=s;
}
}
const tot=fw[k*W1+L];
if(!(tot>0))return -1;
bw[lR+L]=bw[lR+L+1]=1;
for(let i=L-1;i>=0;i--)bw[lR+i]=w0[i]*bw[lR+i+1];
for(let j=k-1;j>=0;j--){
const l=cl[j],rO=j*W2,nO=rO+W2,hi=mxS[j],ms=mnS[j];
bw.fill(0,rO+hi+1,rO+W2);
for(let i=hi;i>=0;i--){
let s=w0[i]*bw[rO+i+1];
const e=i+l;
if(i>=ms&&zC[e]===zC[i]){const b=pP[e]/pP[i];if(j===k-1)s+=b*bw[lR+e];else if(w0[e]>0)s+=b*w0[e]*bw[nO+e+1];}
bw[rO+i]=s;
}
}
let mD=0;
for(let c=0;c<L;c++){
const u=o+c*d;
if(g[u])continue;
let z0=0;
for(let j=0;j<=k;j++){if(j>0&&c<mnE[j])break;if(j<k&&c+1>mxS[j])continue;z0+=fw[j*W1+c]*bw[j*W2+c+1];}
const z1=max(0,tot-w0[c]*z0)/w1[c],ex=z0<=0?12:z1<=0?-12:max(-12,min(12,log(z1/z0)));
const pv=outM[u],nx=dm*pv+(1-dm)*ex,df=abs(nx-pv);
if(df>mD)mD=df;
outM[u]=nx;
}
return mD;
}

function mp(L,cl,g,o,d,oD){
work+=2;
const k=cl.length;
if(!k){let s=0;for(let i=0;i<L;i++){const u=o+i*d;if(g[u]===1)s++;oD[u]=g[u]===1?-1:1;}return s;}
pC[0]=0;
for(let i=0;i<L;i++)pC[i+1]=pC[i]+(g[o+i*d]===2?1:0);
const W1=L+1,W2=L+2,lO=k*W2;
dpF[0]=0;
for(let i=1;i<=L;i++)dpF[i]=dpF[i-1]+(g[o+(i-1)*d]===1?1:0);
for(let j=1;j<=k;j++){
const l=cl[j-1],rO=j*W1,pO=rO-W1;
for(let i=0;i<l;i++)dpF[rO+i]=INF;
for(let i=l;i<=L;i++){
const b=dpF[rO+i-1]+(g[o+(i-1)*d]===1?1:0),s=i-l,bC=pC[i]-pC[s];
const c=j===1?dpF[s]+bC:(s>=1?dpF[pO+s-1]+(g[o+(s-1)*d]===1?1:0)+bC:INF);
dpF[rO+i]=c<b?c:b;
}
}
const bs=dpF[k*W1+L];
dpB[lO+L]=dpB[lO+L+1]=0;
for(let i=L-1;i>=0;i--)dpB[lO+i]=dpB[lO+i+1]+(g[o+i*d]===1?1:0);
for(let j=k-1;j>=0;j--){
const l=cl[j],rO=j*W2,nO=rO+W2;
dpB[rO+L]=dpB[rO+L+1]=INF;
for(let i=L-1;i>=0;i--){
let b=dpB[rO+i+1]+(g[o+i*d]===1?1:0);
const e=i+l;
if(e<=L){const bC=pC[e]-pC[i],c=j===k-1?bC+dpB[lO+e]:(e<L?bC+(g[o+e*d]===1?1:0)+dpB[nO+e+1]:INF);if(c<b)b=c;}
dpB[rO+i]=b;
}
}
for(let c=0;c<L;c++){let bE=INF;for(let j=0;j<=k;j++){const v=dpF[j*W1+c]+dpB[j*W2+c+1];if(v<bE)bE=v;}cEm[c]=bE;cFl[c]=INF;}
for(let j=0;j<k;j++){
const l=cl[j],mx=L-l;
let hd=0,tl=0;
for(let c=0;c<L;c++){
if(c<=mx){
const e=c+l,lf=!j?dpF[c]:(c>=1?dpF[j*W1+c-1]+(g[o+(c-1)*d]===1?1:0):INF);
const rt=j===k-1?dpB[lO+e]:(e<L?(g[o+e*d]===1?1:0)+dpB[(j+1)*W2+e+1]:INF),v=lf+pC[e]-pC[c]+rt;
if(v<INF){while(tl>hd&&qV[tl-1]>=v)tl--;qI[tl]=c;qV[tl++]=v;}
}
while(hd<tl&&qI[hd]<c-l+1)hd++;
if(hd<tl&&qV[hd]<cFl[c])cFl[c]=qV[hd];
}
}
for(let c=0;c<L;c++){const u=o+c*d,f=g[u]===1,d0=cEm[c],d1=cFl[c]-(f?0:1);oD[u]=(f?min(d0,d1+1):min(d1,d0+1))-bs;}
return bs;
}

function ws(W,H,rs,cs,fx,cd,stps,sd){
const N=W*H;
for(let i=0;i<N;i++)if(fx[i])cd[i]=fx[i];
wTb.fill(0,0,N);wRW.fill(1,0,H);wCW.fill(1,0,W);
let tot=0;
for(let y=0;y<H;y++)tot+=(wRC[y]=mp(W,rs[y],cd,y*W,1,wRD));
for(let x=0;x<W;x++)tot+=(wCC[x]=mp(H,cs[x],cd,x,W,wCD));
if(!tot||tot>26)return tot;
let bst=tot,rg=(sd*0x9e3779b9+0x1234567)>>>0;
const rn=()=>{rg^=rg<<13;rg^=rg>>>17;rg^=rg<<5;return rg>>>0;};
for(let st=1;st<=stps;st++){
let bL=0;
for(let y=0;y<H;y++)if(wRC[y]>0)wBr[bL++]=y;
for(let x=0;x<W;x++)if(wCC[x]>0)wBr[bL++]=H+x;
if(!bL)return 0;
let pk=-1,bW=1e9,ts=0;
for(let b=0;b<bL;b++){
const l=wBr[b],R=l<H,ln=R?W:H;
for(let t=0;t<ln;t++){
const y=R?l:t,x=R?t:l-H,u=y*W+x;
if(fx[u])continue;
const rd=wRD[u],cd0=wCD[u];
if((R?rd:cd0)>=0||(tot+rd+cd0>=bst&&wTb[u]>st))continue;
const wd=rd*wRW[y]+cd0*wCW[x];
if(wd<bW){bW=wd;pk=u;ts=1;}else if(wd===bW&&!(rn()%++ts))pk=u;
}
}
if(bW>=0||pk<0||!(rn()%10)){
if(bW>=0){
for(let b=0;b<bL;b++){const l=wBr[b];if(l<H)wRW[l]++;else wCW[l-H]++;}
if(!(st&255)){for(let y=0;y<H;y++)wRW[y]=(wRW[y]+1)>>1;for(let x=0;x<W;x++)wCW[x]=(wCW[x]+1)>>1;}
}
const l=wBr[rn()%bL],R=l<H,ln=R?W:H;
let fB=1e9,fT=0,fC=-1;
for(let t=0;t<ln;t++){
const u=R?l*W+t:t*W+l-H;
if(fx[u]||(R?wRD[u]:wCD[u])>=0)continue;
const rw=wRD[u]+wCD[u];
if(wTb[u]>st&&fC>=0&&tot+rw>=bst)continue;
if(rw<fB){fB=rw;fC=u;fT=1;}else if(rw===fB&&!(rn()%++fT))fC=u;
}
if(fC>=0)pk=fC;
}
if(pk<0)continue;
const y=(pk/W)|0,x=pk-y*W;
cd[pk]=cd[pk]===1?2:1;wTb[pk]=st+5+(rn()&7);
const nr=mp(W,rs[y],cd,y*W,1,wRD),nc=mp(H,cs[x],cd,x,W,wCD);
tot+=nr-wRC[y]+nc-wCC[x];wRC[y]=nr;wCC[x]=nc;
if(!tot)return 0;
if(tot<bst)bst=tot;
}
return bst;
}

function solve(W,H,rs,cs,stop){
const N=W*H,g=new U8(N),rt=new U8(N),dp=new U8(N),cd=new U8(N),tr=new I32(N+8);
const rU=new I32(H).fill(W),cU=new I32(W).fill(H),rW=new F64(H).fill(1),cW=new F64(W).fill(1);
const rD=new U8(H),cD=new U8(W),rQ=new I32(H+4),cQ=new I32(W+4),mR=new F64(N),mC=new F64(N),bi=new F64(N),bl=new F64(N);
let unk=N,mnU=N+1,top=0,rq=0,cq=0;
const mR0=(y)=>{if(!rD[y]){rD[y]=1;rQ[rq++]=y;}},mC0=(x)=>{if(!cD[x]){cD[x]=1;cQ[cq++]=x;}};
const st=(x,y,v)=>{const i=y*W+x;g[i]=v;tr[top++]=(i<<2)|v;unk--;rU[y]--;cU[x]--;};
const un=(m)=>{while(top>m){const e=tr[--top],i=e>>>2,y=(i/W)|0;g[i]=0;unk++;rU[y]++;cU[i-y*W]++;}};
const prp=()=>{
while(rq>0||cq>0){
let R=0,b=-1,s=1e9;
for(let i=0;i<rq;i++){const y=rQ[i];if(rU[y]<s){s=rU[y];b=i;R=1;}}
for(let i=0;i<cq;i++){const x=cQ[i];if(cU[x]<s){s=cU[x];b=i;R=0;}}
work++;
if(R){
const y=rQ[b];rQ[b]=rQ[--rq];rD[y]=0;
if(!sl(W,rs[y],g,y*W,1)){rW[y]++;while(rq>0)rD[rQ[--rq]]=0;while(cq>0)cD[cQ[--cq]]=0;return 0;}
for(let x=0;x<W;x++)if(oL[x]&&!g[y*W+x]){st(x,y,oL[x]);mC0(x);}
}else{
const x=cQ[b];cQ[b]=cQ[--cq];cD[x]=0;
if(!sl(H,cs[x],g,x,W)){cW[x]++;while(rq>0)rD[rQ[--rq]]=0;while(cq>0)cD[cQ[--cq]]=0;return 0;}
for(let y=0;y<H;y++)if(oL[y]&&!g[y*W+x]){st(x,y,oL[y]);mR0(y);}
}
}
return 1;
};
const rBP=(sw,dm=0.45,tl=2e-3)=>{
for(let it=0;it<sw;it++){
let mx=0;
for(let y=0;y<H;y++)if(rU[y]){work+=3;const d=bp(W,rs[y],g,y*W,1,mC,bi,mR,dm);if(d<0)return 0;if(d>mx)mx=d;}
for(let x=0;x<W;x++)if(cU[x]){work+=3;const d=bp(H,cs[x],g,x,W,mR,bi,mC,dm);if(d<0)return 0;if(d>mx)mx=d;}
if(mx<tl)break;
}
for(let i=0;i<N;i++)bl[i]=mR[i]+mC[i]+bi[i];
return 1;
};
const prb=(K)=>{
const cI=new I32(K).fill(-1),cS=new F64(K).fill(-1e18);
for(let i=0;i<N;i++){
if(g[i])continue;
const y=(i/W)|0,x=i-y*W,sc=(rW[y]/(rU[y]+1)+cW[x]/(cU[x]+1))*(1+0.3*abs(bl[i]));
if(sc>cS[K-1]){let p=K-1;while(p>0&&sc>cS[p-1]){cS[p]=cS[p-1];cI[p]=cI[p-1];p--;}cS[p]=sc;cI[p]=i;}
}
for(let k=0;k<K;k++){
const c=cI[k];
if(c<0||g[c])continue;
const y=(c/W)|0,x=c-y*W,bs=top;
st(x,y,1);mR0(y);mC0(x);
const o1=prp();
if(o1&&!unk)return 1;
const t1=o1&&top>bs+1?tr.slice(bs+1,top):null;
un(bs);
if(!o1){st(x,y,2);mR0(y);mC0(x);if(!prp())return -1;if(!unk)return 1;continue;}
st(x,y,2);mR0(y);mC0(x);
const o2=prp();
if(o2&&!unk)return 1;
let cm=null;
if(o2&&t1&&top>bs+1)for(const e of t1)if(g[e>>>2]===(e&3))(cm??=[]).push(e);
un(bs);
if(!o2){st(x,y,1);mR0(y);mC0(x);if(!prp())return -1;if(!unk)return 1;continue;}
if(cm){
for(const e of cm){const u=e>>>2;if(!g[u]){const cy=(u/W)|0,cx=u-cy*W;st(cx,cy,e&3);mR0(cy);mC0(cx);}}
if(!prp())return -1;
if(!unk)return 1;
}
}
return 0;
};
const dpll=(mN)=>{
let nd=0;mnU=N+1;
const sn=()=>{if(unk<mnU){mnU=unk;for(let i=0;i<N;i++)dp[i]=g[i]||(bl[i]>=0?1:2);}};
const dfs=(lv)=>{
if(!unk)return 1;
sn();
if(++nd>mN||work>stop)return 0;
if(unk<=220){const p=prb(unk<=100?28:12);if(p===1)return 1;if(p<0)return 0;}
if(!rBP(!lv?3:(unk>500?4:3),0.45,3e-3))return 0;
sn();
if(unk>70){
const ul=[];
for(let i=0;i<N;i++)if(!g[i]&&abs(bl[i])>7.5)ul.push(i);
if(ul.length>=2){
ul.sort((a,b)=>abs(bl[b])-abs(bl[a]));
const tk=min(ul.length,max(2,(unk*0.09)|0)),mk=top,sR=mR.slice(),sC=mC.slice();
let ok=1;
for(let k=0;k<tk&&unk>0;k++){const u=ul[k];if(g[u])continue;const y=(u/W)|0,x=u-y*W;st(x,y,bl[u]>=0?1:2);mR0(y);mC0(x);if(!prp()){ok=0;break;}}
if(ok&&dfs(lv+1))return 1;
un(mk);mR.set(sR);mC.set(sC);rBP(2,0.45,5e-3);
if(nd>mN||work>stop)return 0;
}
}
let bc=-1,bs=-1e18,bv=1;
for(let i=0;i<N;i++){
if(g[i])continue;
const y=(i/W)|0,x=i-y*W,sc=abs(bl[i])+2*(rW[y]/(rU[y]+2)+cW[x]/(cU[x]+2));
if(sc>bs){bs=sc;bc=i;bv=bl[i]>=0?1:2;}
}
if(bc<0)return !unk?1:0;
const y=(bc/W)|0,x=bc-y*W,v2=bv===1?2:1,mk=top,sR=mR.slice(),sC=mC.slice();
st(x,y,bv);mR0(y);mC0(x);
if(prp()&&dfs(lv+1))return 1;
un(mk);mR.set(sR);mC.set(sC);
if(nd>mN||work>stop)return 0;
st(x,y,v2);mR0(y);mC0(x);
if(prp()&&dfs(lv+1))return 1;
un(mk);mR.set(sR);mC.set(sC);
return 0;
};
return dfs(0);
};
for(let y=0;y<H;y++)mR0(y);
for(let x=0;x<W;x++)mC0(x);
if(!prp()||!unk)return g;
rt.set(g);
const rM=top;
if(unk<=60&&prb(60)===1)return g;
if(!rBP(36,0.45,1.5e-3))return g;
const bR=mR.slice(),bC=mC.slice();
for(let i=0;i<N;i++)cd[i]=rt[i]||(bl[i]>=0?1:2);
if(!ws(W,H,rs,cs,rt,cd,3500,1))return cd;
if(dpll(85))return g;
cd.set(dp);
if(!ws(W,H,rs,cs,rt,cd,6000,2))return cd;
for(let r=1;r<=24&&work<stop;r++){
un(rM);mR.set(bR);mC.set(bC);bi.fill(0);
let h=(r*0x9e3779b9)>>>0;
for(let i=0;i<N;i++){h=imul(h^(h>>>16),0x85ebca6b)>>>0;if(abs(bR[i]+bC[i])<4.2)bi[i]=(((h>>>16)/65536)-0.5)*(r===1?0.08:0.55);}
const dm=[0.45,0.35,0.55,0.4][(r-1)&3],mG=[0.26,0.16,0.34,0.1][(r-1)&3];
for(let it=0;it<52;it++){
const gm=min(mG,0.02+it*0.005),cp=min(5.5,0.6+it*0.1);
for(let i=0;i<N;i++)if(!rt[i])bi[i]=max(-cp,min(cp,bi[i]*(1-gm)+gm*(mR[i]+mC[i])));
for(let y=0;y<H;y++)if(rU[y]>0){work+=3;bp(W,rs[y],rt,y*W,1,mC,bi,mR,dm);}
for(let x=0;x<W;x++)if(cU[x]>0){work+=3;bp(H,cs[x],rt,x,W,mR,bi,mC,dm);}
}
for(let i=0;i<N;i++){bl[i]=mR[i]+mC[i]+bi[i];cd[i]=rt[i]||(bl[i]>=0?1:2);}
if(!ws(W,H,rs,cs,rt,cd,7500,100+r*2))return cd;
if(work>=stop)break;
bi.fill(0);
if(dpll(90))return g;
cd.set(dp);
if(!ws(W,H,rs,cs,rt,cd,7500,101+r*2))return cd;
}
return g;
}

const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ids=readdirSync(IN).sort(),B=1_900_000,cl=(l)=>{const t=l.trim();return!t||t==='0'?new I32(0):I32.from(t.split(/\s+/).map(Number));};
for(let i=0;i<ids.length;i++){
const id=ids[i],ls=readFileSync(join(IN,id,'puzzle.txt'),'utf8').trim().split('\n'),[W,H]=ls[0].trim().split(/\s+/).map(Number);
const rm=max(1,ids.length-i),rB=max(80_000,B-work),al=rm===1?rB:max((rB/rm)|0,(rB*0.55)|0);
const g=solve(W,H,ls.slice(1,1+H).map(cl),ls.slice(1+H,1+H+W).map(cl),min(B,work+al));
let o='';
for(let y=0;y<H;y++){for(let x=0;x<W;x++)o+=g[y*W+x]===1?'#':'.';o+='\n';}
const dr=join(OUT,id),fl=join(dr,'solution.txt');
mkdirSync(dr,{recursive:true,mode:0o755});writeFileSync(fl,o,{mode:0o644});
try{chmodSync(dr,0o755);chmodSync(fl,0o644);}catch{}
}
