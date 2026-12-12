"use strict";
function finiteReplay() {
 const must=(ok,label)=>{if(!ok)throw Error(label)};
 const pop=n=>{let k=0;for(;n;n&=n-1)k++;return k};
 const pairs=r=>{let a=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)a.push((1<<i)|(1<<j));return a};
 const loads=(r,C)=>pairs(r).map(p=>C.filter(c=>(c&p)===p).length);
 const valid=(r,C,l)=>loads(r,C).every(x=>x<=l);
 const edges=C=>C.reduce((a,c)=>a+pop(c),0);
 const dist=(C,R)=>C.reduce((a,c,i)=>a+pop(c^R[i]),0);
 function repair(r,C,l,rot=0){
  const P=pairs(r),B=l*P.length,s=C.length,Z=C.filter(c=>c===0).length;
  const T=C.reduce((a,c)=>a+(pop(c)>0?(pop(c)-1)*(pop(c)-2)/2:0),0);
  const D=C.reduce((a,c)=>a+Math.max(0,pop(c)-2),0),U=B-loads(r,C).reduce((a,x)=>a+x,0),delta=s+B-edges(C);
  must(r>=1&&s>=B&&valid(r,C,l),"hypotheses");must(delta===Z+T+U&&D<=T,"defects");
  const R=C.map(c=>{const a=P.filter(p=>(c&p)===p);return pop(c)<=2?c:a[rot%a.length]});
  const missing=[];loads(r,R).forEach((q,i)=>{for(let j=q;j<l;j++)missing.push(P[i])});
  const free=R.flatMap((c,i)=>pop(c)<=1?[i]:[]);
  must(missing.length===U+T+D&&free.length>=missing.length,"slots");
  free.forEach((b,i)=>{R[b]=i<missing.length?missing[i]:R[b]||1});
  must(loads(r,R).every(q=>q===l)&&R.every(c=>pop(c)>=1&&pop(c)<=2)&&edges(R)===s+B,"output");
  const d=dist(C,R);must(d<=Z+3*U+7*T&&Z+3*U+7*T<=7*delta,"edits");return{d,delta};
 }
 function* all(r,s,C=[]){if(C.length===s){yield C;return}for(let c=0;c<(1<<r);c++)yield*all(r,s,[...C,c])}
 function* perm(a){if(!a.length){yield [];return}for(let i=0;i<a.length;i++)for(const b of perm(a.filter((_,j)=>i!==j)))yield[a[i],...b]}
 let n=0;for(const[r,s]of[[2,1],[2,2],[2,3],[3,3],[3,4]])for(const C of all(r,s))if(valid(r,C,1)){for(let k=0;k<3;k++)repair(r,C,1,k);n++}
 let boundary=0;for(const[r,l]of[[1,13],[2,0]])for(let s=0;s<=4;s++)for(const C of all(r,s))if(valid(r,C,l)){let o=repair(r,C,l);must(o.d===o.delta,"boundary");boundary++}
 let sharp=0;for(let r=4;r<=7;r++)for(let l=1;l<=3;l++)for(const extra of[0,1,10]){
  const s=l*pairs(r).length+extra,C=[7];for(const p of pairs(r))for(let j=0;j<l-((p&7)===p?1:0);j++)C.push(p);while(C.length<s)C.push(8);
  for(let k=0;k<3;k++)must(repair(r,C,l,k).d===7,"sharp");sharp++;
 }
 let minimum=Infinity,targets=0;for(const R of perm(pairs(4))){minimum=Math.min(minimum,dist([7,9,10,12,8,8],R));targets++}
 let zMin=Infinity,zTargets=0,uMin=Infinity,uTargets=0;
 for(const R of all(2,2))if(valid(2,R,1)&&edges(R)===3){zMin=Math.min(zMin,dist([3,0],R));zTargets++}
 for(const R of all(3,3))if(valid(3,R,1)&&edges(R)===6){uMin=Math.min(uMin,dist([5,6,4],R));uTargets++}
 must(zMin===1&&zTargets===4&&uMin===3&&uTargets===6,"coefficient falsifiers");
 let below=0;for(const C of all(3,2))if(valid(3,C,1))below=Math.max(below,edges(C));
 must(n===2359&&sharp===36&&targets===720&&minimum===7&&below===4,"expected results");
 return{status:"PASS",feasible_inputs:n,trimming_runs:3*n,boundary_inputs:boundary,sharp_family_inputs:sharp,sharp_trimming_runs:3*sharp,extremizers:targets,minimum_edit_distance:minimum,below_threshold_maximum:below,below_threshold_target:5,coefficient_falsifiers:{Z:{minimum:zMin,targets:zTargets},U:{minimum:uMin,targets:uTargets},T:{minimum:minimum,targets:targets}},scope:"Finite computational checks; not a kernel proof."};
}
console.log(JSON.stringify(finiteReplay(),null,2));
