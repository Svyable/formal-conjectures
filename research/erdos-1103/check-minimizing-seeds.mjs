// Exact arithmetic witness for the squarefree extension-pressure research branch.
// Run: node research/erdos-1103/check-minimizing-seeds.mjs
const small=[1,29,57,85];
const nested=[1,1577,3153,4729,5005,6581,8157,9733,10009,11585,13161,14737,19801,27677];
function prime(p){
 if(p<2)return false;
 for(let d=2;d*d<=p;d++)if(p%d===0)return false;
 return true;
}
function squarefree(n){
 if(n<1)return false;
 for(let d=2;d*d<=n;d++)if(n%(d*d)===0)return false;
 return true;
}
function verify(A){
 if(!A.every((x,i)=>Number.isSafeInteger(x)&&x>0&&(!i||A[i-1]<x)))throw Error("not an increasing positive seed");
 let pairs=0, primeChecks=0;
 for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++){
  if(!squarefree(A[i]+A[j]))throw Error("pair sum is not squarefree");
  pairs++;
 }
 const M=A[A.length-1];
 // Above this cutoff all residues are distinct, and the local bound is k.
 for(let p=3;p*p<=2*M;p+=2)if(prime(p)){
  const q=p*p;
  if(new Set(A.map(a=>a%q)).size!==Math.min(A.length,(q-1)/2))
   throw Error("not a saturated projection");
  primeChecks++;
 }
 return {k:A.length,max:M,pairs,primeChecks};
}
const cases=[verify(small),...nested.map((_,i)=>verify(nested.slice(0,i+1)))];
console.log(JSON.stringify({cases},null,2));
