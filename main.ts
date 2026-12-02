import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';

const C=8,INF=1e6,TI=(n)=>new Int32Array(n),TF=(n)=>new Float64Array(n),TU=(n)=>new Uint8Array(n),{abs,exp,log,max,min,imul}=Math;
const nS=TI(40),xS=TI(40),dF=TI(76),oL=TU(76),pC=TI(76),cF=TI(76),w0=TF(76),w1=TF(76),pP=TF(76),zC=TI(76);
const fw=TF(3000),bw=TF(3000),dA=TI(3000),dB=TI(3000),wR=TI(5000),wC=TI(5000),wL=TI(150),wW=TI(150),wT=TI(5000),wB=TI(150);
let wk=0;

function bp(L,cl,g,o,d,iM,bi,oM,dm,md){
const k=cl.length,LL=L+1,W=L+2;let a=0;
for(let j=0;j<k;j++){nS[j]=a;a+=cl[j]+1;}if(a>LL)return md?-1:0;
a=LL;for(let j=k-1;j>=0;j--){a-=cl[j]+1;xS[j]=a;}
pP[0]=1;zC[0]=0;
for(let i=0;i<L;i++){
const u=o+i*d,v=g[u];
if(v===1){w1[i]=1;w0[i]=0;}else if(v===2){w1[i]=0;w0[i]=1;}else if(!md)w1[i]=w0[i]=1;
else{const l=max(-C,min(C,iM[u]+bi[u]));w1[i]=l>=0?1:exp(l);w0[i]=l>=0?exp(-l):1;}
zC[i+1]=zC[i]+(w1[i]?0:1);pP[i+1]=w1[i]?pP[i]*w1[i]:pP[i];
}
w0[L]=1;w1[L]=0;zC[LL]=zC[L]+1;pP[LL]=pP[L];fw[0]=1;
for(let i=0;i<LL;i++)fw[i+1]=fw[i]*w0[i];
for(let j=1;j<=k;j++){
const l=cl[j-1],rO=j*W,pO=rO-W,lo=nS[j-1]+l+1,ms=xS[j-1];fw.fill(0,rO,rO+lo);
for(let i=lo;i<=LL;i++){const w=w0[i-1],t=i-1-l;fw[rO+i]=w>0?(fw[rO+i-1]+(t<=ms&&zC[i-1]===zC[t]?fw[pO+t]*(pP[i-1]/pP[t]):0))*w:0;}
}
const tt=fw[k*W+LL];if(!(tt>0))return md?-1:0;
bw[k*W+LL]=1;for(let i=L;i>=0;i--)bw[k*W+i]=w0[i]*bw[k*W+i+1];
if(!md)dF.fill(0,0,LL);
for(let j=k-1;j>=0;j--){
const l=cl[j],rO=j*W,nO=rO+W,hi=xS[j],ms=nS[j];bw.fill(0,rO+hi+1,rO+W);
for(let i=hi;i>=0;i--){
let s=w0[i]*bw[rO+i+1],e=i+l,r=w0[e]*bw[nO+e+1];
if(i>=ms&&zC[e]===zC[i]&&r>0){s+=(pP[e]/pP[i])*r;if(!md&&fw[rO+i]>0){dF[i]++;dF[e]--;}}
bw[rO+i]=s;
}
}
let mD=0,ac=0;
for(let c=0;c<L;c++){
const u=o+c*d;let eW=0;
if(!md||!g[u])for(let j=0;j<=k;j++){if(j&&c<nS[j-1]+cl[j-1])break;if(j<k&&c>xS[j])continue;eW+=fw[j*W+c+1]*bw[j*W+c+1];}
if(!md){ac+=dF[c];const cf=ac>0&&g[u]!==2,ce=eW>0;if(!cf&&!ce)return 0;oL[c]=cf&&!ce?1:!cf&&ce?2:0;}
else if(!g[u]){
const z0=eW/w0[c],z1=max(0,tt-eW)/w1[c],ex=z0<=0?12:z1<=0?-12:max(-12,min(12,log(z1/z0)));
const pv=oM[u],nx=dm*pv+(1-dm)*ex,df=abs(nx-pv);if(df>mD)mD=df;oM[u]=nx;
}
}
return md?mD:1;
}

function mp(L,cl,g,o,d,oD){
wk+=2;const k=cl.length,LL=L+1,W=L+2;pC[0]=dA[0]=0;
for(let i=0;i<LL;i++){const v=i<L?g[o+i*d]:2;pC[i+1]=pC[i]+(v===2?1:0);dA[i+1]=dA[i]+(v===1?1:0);}
for(let j=1;j<=k;j++){
const l=cl[j-1],rO=j*W,pO=rO-W;dA.fill(INF,rO,rO+l+1);
for(let i=l+1;i<=LL;i++){const t=i-1-l;dA[rO+i]=min(dA[rO+i-1],dA[pO+t]+pC[i-1]-pC[t])+(i-1<L&&g[o+(i-1)*d]===1?1:0);}
}
const bs=dA[k*W+LL];dB[k*W+LL]=0;
for(let i=L;i>=0;i--)dB[k*W+i]=dB[k*W+i+1]+(i<L&&g[o+i*d]===1?1:0);
for(let j=k-1;j>=0;j--){
const l=cl[j],rO=j*W,nO=rO+W;dB[rO+LL]=INF;
for(let i=L;i>=0;i--){
let b=dB[rO+i+1]+(i<L&&g[o+i*d]===1?1:0),e=i+l;
if(e<=L)b=min(b,pC[e]-pC[i]+(e<L&&g[o+e*d]===1?1:0)+dB[nO+e+1]);
dB[rO+i]=b;
}
}
cF.fill(INF,0,L);
for(let j=0;j<k;j++){
const l=cl[j],rO=j*W,nO=rO+W;
for(let s=0;s<=L-l;s++){
const e=s+l,v=dA[rO+s]+pC[e]-pC[s]+(e<L&&g[o+e*d]===1?1:0)+dB[nO+e+1];
if(v<INF)for(let u=s;u<e;u++)if(v<cF[u])cF[u]=v;
}
}
for(let c=0;c<L;c++){
let mE=INF;for(let j=0;j<=k;j++)mE=min(mE,dA[j*W+c+1]+dB[j*W+c+1]);
const u=o+c*d,f=g[u]===1;oD[u]=min(mE+(f?-1:1),cF[c]+(f?1:-1))-bs;
}
return bs;
}

function solve(W,H,cs,stop){
const N=W*H,M=H+W,g=TU(N),rt=TU(N),dp=TU(N),cd=TU(N),tr=TI(N+8),lL=TI(M),lO=TI(M),lD=TI(M),lU=TI(M),lW=TF(M).fill(1),qD=TU(M),Q=TI(M+4),mR=TF(N),mC=TF(N),bi=TF(N),bl=TF(N);
for(let i=0;i<M;i++){const R=i<H;lL[i]=lU[i]=R?W:H;lO[i]=R?i*W:i-H;lD[i]=R?1:W;}
let unk=N,mnU=N+1,top=0,qL=0;
const mk=(i)=>{if(!qD[i]){qD[i]=1;Q[qL++]=i;}},un=(m)=>{while(top>m){const u=tr[--top]>>>2,y=(u/W)|0;g[u]=0;unk++;lU[y]++;lU[H+u-y*W]++;}};
const st=(u,v)=>{const y=(u/W)|0,c=H+u-y*W;g[u]=v;tr[top++]=(u<<2)|v;unk--;lU[y]--;lU[c]--;mk(y);mk(c);};
const prp=()=>{
while(qL>0){
let b=0;for(let i=1;i<qL;i++)if(lU[Q[i]]<lU[Q[b]])b=i;
const i=Q[b];Q[b]=Q[--qL];qD[i]=0;wk++;
const L=lL[i],o=lO[i],d=lD[i];
if(!bp(L,cs[i],g,o,d,mC,bi,mR,0,0)){lW[i]++;while(qL>0)qD[Q[--qL]]=0;return 0;}
for(let t=0;t<L;t++){const u=o+t*d;if(oL[t]&&!g[u])st(u,oL[t]);}
}
return 1;
};
const rBP=(sw,dm=0.45,tl=2e-3)=>{
for(let it=0;it<sw;it++){
let mx=0;
for(let i=0;i<M;i++)if(lU[i]){wk+=3;const R=i<H,d=bp(lL[i],cs[i],g,lO[i],lD[i],R?mC:mR,bi,R?mR:mC,dm,1);if(d<0)return 0;if(d>mx)mx=d;}
if(mx<tl)break;
}
for(let i=0;i<N;i++)bl[i]=mR[i]+mC[i]+bi[i];
return 1;
};
const ws=(stps,sd)=>{
for(let i=0;i<N;i++)if(rt[i])cd[i]=rt[i];
wT.fill(0,0,N);wW.fill(1,0,M);
let tot=0;for(let i=0;i<M;i++)tot+=(wL[i]=mp(lL[i],cs[i],cd,lO[i],lD[i],i<H?wR:wC));
if(!tot||tot>65)return tot;
let bst=tot,rg=(sd*0x9e3779b9+0x1234567)>>>0;
const rn=()=>{rg^=rg<<13;rg^=rg>>>17;rg^=rg<<5;return rg>>>0;};
const sc=(lo,hi,wt,s)=>{
let pk=-1,bV=1e9,ts=0;
for(let b=lo;b<hi;b++){
const i=wB[b],R=i<H,L=lL[i],o=lO[i],d=lD[i];
for(let t=0;t<L;t++){
const u=o+t*d,rd=wR[u],cd0=wC[u],rw=rd+cd0;
if(rt[u]||(R?rd:cd0)>=0||(wT[u]>s&&(wt||pk>=0)&&tot+rw>=bst))continue;
const y=(u/W)|0,v=wt?rd*wW[y]+cd0*wW[H+u-y*W]:rw;
if(v<bV){bV=v;pk=u;ts=1;}else if(v===bV&&!(rn()%++ts))pk=u;
}
}
return[pk,bV];
};
for(let s=1;s<=stps;s++){
let bL=0;for(let i=0;i<M;i++)if(wL[i]>0)wB[bL++]=i;if(!bL)return 0;
let[pk,bW]=sc(0,bL,1,s);
if(bW>=0||pk<0||!(rn()%10)){
if(bW>=0){for(let b=0;b<bL;b++)wW[wB[b]]++;if(!(s&255))for(let i=0;i<M;i++)wW[i]=(wW[i]+1)>>1;}
const k=rn()%bL,[fC]=sc(k,k+1,0,s);if(fC>=0)pk=fC;
}
if(pk<0)continue;
const y=(pk/W)|0,x=pk-y*W,cx=H+x;cd[pk]^=3;wT[pk]=s+5+(rn()&7);
const nr=mp(W,cs[y],cd,y*W,1,wR),nc=mp(H,cs[cx],cd,x,W,wC);
tot+=nr-wL[y]+nc-wL[cx];wL[y]=nr;wL[cx]=nc;if(!tot)return 0;if(tot<bst)bst=tot;
}
return bst;
};
const scU=(u,p)=>{const y=(u/W)|0,c=H+u-y*W;return lW[y]/(lU[y]+p)+lW[c]/(lU[c]+p);};
const tryV=(u,v)=>{const b=top;st(u,v);const ok=prp();if(ok&&!unk)return[2,null];const t=ok?tr.slice(b+1,top):null;un(b);return[ok,t];};
const prb=(K)=>{
const cs0=[];for(let u=0;u<N;u++)if(!g[u])cs0.push(u);
cs0.sort((a,b)=>scU(b,1)*(1+0.3*abs(bl[b]))-scU(a,1)*(1+0.3*abs(bl[a])));
for(let k=0;k<min(K,cs0.length);k++){
const u=cs0[k];if(g[u])continue;
const[o1,t1]=tryV(u,1);if(o1>1)return 1;
if(!o1){st(u,2);if(!prp())return -1;if(!unk)return 1;continue;}
const[o2,t2]=tryV(u,2);if(o2>1)return 1;
if(!o2){st(u,1);if(!prp())return -1;if(!unk)return 1;continue;}
const s2=new Set(t2);for(const e of t1)if(s2.has(e)&&!g[e>>>2])st(e>>>2,e&3);
if(qL&&!prp())return -1;if(!unk)return 1;
}
return 0;
};
const rst=(m,a,b)=>{un(m);mR.set(a);mC.set(b);};
const dpll=(mN)=>{
let nd=0;mnU=N+1;
const sn=()=>{if(unk<mnU){mnU=unk;for(let i=0;i<N;i++)dp[i]=g[i]||(bl[i]>=0?1:2);}};
const dfs=(lv)=>{
if(!unk)return 1;sn();if(++nd>mN||wk>stop)return 0;
if(unk<=220){const p=prb(unk<=100?28:12);if(p===1)return 1;if(p<0)return 0;}
if(!rBP(!lv?3:(unk>500?4:3),0.45,3e-3))return 0;sn();
if(unk>70){
const ul=[];for(let i=0;i<N;i++)if(!g[i]&&abs(bl[i])>7.5)ul.push(i);
if(ul.length>=2){
ul.sort((a,b)=>abs(bl[b])-abs(bl[a]));
const tk=min(ul.length,max(2,(unk*0.09)|0)),m0=top,sR=mR.slice(),sC=mC.slice();let ok=1;
for(let k=0;k<tk&&unk>0;k++){const u=ul[k];if(!g[u]){st(u,bl[u]>=0?1:2);if(!prp()){ok=0;break;}}}
if(ok&&dfs(lv+1))return 1;
rst(m0,sR,sC);rBP(2,0.45,5e-3);if(nd>mN||wk>stop)return 0;
}
}
let bc=-1,bs=-1e18,bv=1;
for(let u=0;u<N;u++)if(!g[u]){const s=abs(bl[u])+2*scU(u,2);if(s>bs){bs=s;bc=u;bv=bl[u]>=0?1:2;}}
if(bc<0)return!unk?1:0;
const m0=top,sR=mR.slice(),sC=mC.slice();
for(const v of[bv,bv^3]){if(nd>mN||wk>stop)return 0;st(bc,v);if(prp()&&dfs(lv+1))return 1;rst(m0,sR,sC);}
return 0;
};
return dfs(0);
};
for(let i=0;i<M;i++)mk(i);if(!prp()||!unk)return g;
rt.set(g);const rM=top;
if(unk<=60&&prb(60)===1)return g;
if(!rBP(36,0.45,1.5e-3))return g;
const bR=mR.slice(),bC=mC.slice();
for(let r=0;wk<stop;r++){
if(r){
rst(rM,bR,bC);bi.fill(0);let h=(r*0x9e3779b9)>>>0;
for(let i=0;i<N;i++){h=imul(h^(h>>>16),0x85ebca6b)>>>0;if(abs(bR[i]+bC[i])<5)bi[i]=(((h>>>16)/65536)-0.5)*(r<2?0.08:0.4+0.15*(r&3));}
const dm=[0.45,0.35,0.55,0.4][(r-1)&3],mG=[0.26,0.16,0.34,0.1][(r-1)&3];
for(let it=0;it<52;it++){
const gm=min(mG,0.02+it*0.005),cp=min(5.5,0.6+it*0.1);
for(let i=0;i<N;i++)if(!rt[i])bi[i]=max(-cp,min(cp,bi[i]*(1-gm)+gm*(mR[i]+mC[i])));
for(let i=0;i<M;i++)if(lU[i]>0){wk+=3;const R=i<H;bp(lL[i],cs[i],rt,lO[i],lD[i],R?mC:mR,bi,R?mR:mC,dm,1);}
}
for(let i=0;i<N;i++)bl[i]=mR[i]+mC[i]+bi[i];
}
for(let i=0;i<N;i++)cd[i]=rt[i]||(bl[i]>=0?1:2);
if(!ws(r?7500:3500,r?100+r*2:1))return cd;
if(wk>=stop)break;bi.fill(0);
if(dpll(r?90:85))return g;
cd.set(dp);if(!ws(r?7500:6000,r?101+r*2:2))return cd;
}
return g;
}

const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ids=readdirSync(IN).sort(),B=1_900_000,cl=(l)=>{const t=l.trim();return!t||t==='0'?TI(0):Int32Array.from(t.split(/\s+/).map(Number));};
for(let i=0;i<ids.length;i++){
const id=ids[i],ls=readFileSync(join(IN,id,'puzzle.txt'),'utf8').trim().split('\n'),[W,H]=ls[0].trim().split(/\s+/).map(Number);
const rm=max(1,ids.length-i),rB=max(80_000,B-wk),al=rm===1?rB:max((rB/rm)|0,(rB*0.55)|0);
const g=solve(W,H,ls.slice(1,1+H+W).map(cl),min(B,wk+al)),dr=join(OUT,id);
let o='';for(let y=0;y<H;y++){for(let x=0;x<W;x++)o+=g[y*W+x]===1?'#':'.';o+='\n';}
mkdirSync(dr,{recursive:true});writeFileSync(join(dr,'solution.txt'),o);
}
