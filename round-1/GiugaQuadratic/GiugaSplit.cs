// Integer certificate for quadratic splitting restrictions on Giuga counterexamples.
// Build with csc /optimize+ /checked+ GiugaSplit.cs, then run
// GiugaSplit.exe 100000000 d   and   GiugaSplit.exe 1000000000 t
// Each computation includes a reciprocal allowance of 1/20 for exceptions.
using System;
using System.Collections.Generic;
using System.Threading.Tasks;

class GiugaSplit {
    const int H = 1600000, Small = 32000;
    static bool byT;
    const long B = 1000000000000L, Cost = 31250L;
    static int[] core = {5,7,13,17,19};
    static int[] prime;
    static int[][] parents;
    static byte[][] squares;
    static long[] wt, tail;
    static long fixedBound;

    // Jacobi symbol (a/m) for m an odd prime. Both inputs are positive.
    static int Symbol(int a, int m) {
        int s = 1;
        a %= m;
        while (a != 0) {
            while ((a & 1)==0) {
                a >>= 1;
                if ((m&7)==3 || (m&7)==5) s = -s;
            }
            if ((a&3)==3 && (m&3)==3) s = -s;
            int r = m % a; m = a; a = r;
        }
        return m==1 ? s : 0;
    }

    // For r | n/q and d the squarefree part of t(t-4), either d is
    // a nonzero square mod r or r | d and -2(d/r) is a square mod r.
    static bool Allowed(int d,int r) {
        if (byT) {
            int a=d%r;
            if(a==0) return false;
            if(a==4) return ((d-4)/r+8)%r==0;
            return Symbol((int)((long)a*(a+r-4)%r),r)==1;
        }
        if (d%r != 0) return Symbol(d,r)==1;
        return Symbol(r - (2*(d/r))%r, r)==1;
    }
    static long Recip(int r) { return (B+r-1)/r; }
    static void Init() {
        bool[] composite = new bool[H+1];
        for (int p=2;p*p<=H;p++) if(!composite[p])
            for(int j=p*p;j<=H;j+=p) composite[j]=true;
        var ps = new List<int>();
        for (int r=23;r<H;r+=2) {
            if (composite[r]) continue;
            bool ok=true;
            foreach(int s in core) if ((r-1)%s==0) ok=false;
            if (ok) ps.Add(r);
        }
        prime=ps.ToArray(); int count=prime.Length;
        parents=new int[count][]; squares=new byte[count][];
        wt=new long[count]; tail=new long[count+1];
        int[] index=new int[H+1];
        for(int i=0;i<count;i++) index[prime[i]]=i+1;
        var edge = new List<int>[count];
        for(int i=0;i<count;i++) {
            int r=prime[i]; int log=0;
            for(int j=r;j>1;j>>=1) log++;
            wt[i]=Math.Max(0L,Recip(r)-Cost*log);
            if(r<Small) {
                byte[] tab=new byte[r];
                for(int x=1;x<r;x++) tab[(x*x)%r]=1;
                if(byT) {
                    var values = new byte[r];
                    for(int t=1;t<r;t++) values[t]=tab[t*(t+r-4)%r];
                    tab=values;
                }
                squares[i]=tab;
            }
            for(int j=2*r+1;j<H;j+=2*r) if(index[j]!=0) {
                int k=index[j]-1;
                if(edge[k]==null) edge[k]=new List<int>();
                edge[k].Add(i);
            }
        }
        // Price edges again for each suffix, starting at its largest
        // vertices. Subtract an edge only at its smaller endpoint.
        long[] spare=(long[])wt.Clone();
        for(int i=count-1;i>=0;i--) {
            parents[i]=edge[i]==null ? new int[0] : edge[i].ToArray();
            for(int j=2*prime[i]+1;j<H;j+=2*prime[i]) if(index[j]!=0) {
                int k=index[j]-1;
                long e=Math.Min(spare[i],spare[k]);
                spare[i]-=e; spare[k]-=e;
            }
            tail[i]=tail[i+1]+spare[i];
        }
        fixedBound=785664L*Cost+B/20;
        foreach(int s in core) fixedBound+=Recip(s);
    }

    // A vertex pays at most its own weight. The sum of edge prices
    // is a lower bound on weight omitted from an independent set.
    static long Check(int d, long[] left, out int end) {
        long score=fixedBound;
        for(int i=0;i<prime.Length;i++) {
            if((i&63)==0 && score+tail[i]<B) { end=i; return score+tail[i]; }
            int r=prime[i]; left[i]=0;
            bool good = r<Small && d%r!=(byT?4:0) ? squares[i][d%r]!=0 : Allowed(d,r);
            if (!good) continue;
            long w=wt[i];
            foreach(int j in parents[i]) {
                long e=Math.Min(w,left[j]);
                left[j]-=e; w-=e;
                if(w==0) break;
            }
            left[i]=w; score+=w;
        }
        end=prime.Length;
        return score;
    }

    // Independent bound for the count in [50000,2500000).
    // Prime divisors >=2500000 contribute no positive residual weight.
    static void Interval() {
        const int lo=50000;
        const long c=19048;
        long score=785664L*c;
        foreach(int s in core) score+=Recip(s);
        long[] spare = new long[lo];
        foreach(int r in prime) {
            if(r>=lo) break;
            int log=0;
            for(int j=r;j>1;j>>=1) log++;
            spare[r]=Math.Max(0L,Recip(r)-c*log);
            score+=spare[r];
        }
        foreach(int r in prime) {
            if(r>=lo) break;
            for(int j=2*r+1;j<lo;j+=2*r) {
                long e=Math.Min(spare[r],spare[j]);
                spare[r]-=e; spare[j]-=e; score-=e;
            }
        }
        long each=Recip(lo)-15*c;
        long need=(B-score)/each+1;
        Console.WriteLine("intervalBase={0} each={1} required={2}",score,each,need);
        if(need<1500) throw new Exception("Interval bound failed.");
    }

    static void Main(string[] args) {
        int limit=args.Length>0 ? int.Parse(args[0]) : 100000000;
        byT=args.Length>1 && args[1]=="t";
        if(limit<2 || limit>1000000000) throw new ArgumentOutOfRangeException();
        if(args.Length>1 && !byT && args[1]!="d") throw new ArgumentException();
        Init();
        Interval();
        bool[] repeated = new bool[byT?1:limit+1];
        if(!byT) for(int a=2;a<=limit/a;a++) for(int j=a*a;j<=limit;j+=a*a) repeated[j]=true;
        var candidates=new List<int>();
        for(int d=byT?1:2;d<=limit;d++) {
            if(!byT && repeated[d]) continue;
            bool ok=true;
            foreach(int r in core) if(!Allowed(d,r)) {ok=false; break;}
            if(ok) candidates.Add(d);
        }
        long[] scores=new long[candidates.Count];
        int[] ends=new int[candidates.Count];
        var opts=new ParallelOptions {MaxDegreeOfParallelism=6};
        Parallel.For(0,6,opts,part=>{
            long[] left=new long[prime.Length];
            for(int k=part;k<candidates.Count;k+=6)
                scores[k]=Check(candidates[k],left,out ends[k]);
        });
        long max=0,total=0; int worst=0, open=0, last=0;
        for(int k=0;k<candidates.Count;k++) {
            total+=ends[k]; last=Math.Max(last,ends[k]);
            if(scores[k]>max) {max=scores[k];worst=candidates[k];}
            if(scores[k]>=B) {
                if(open<20) Console.WriteLine("unresolved parameter={0} bound={1}",candidates[k],scores[k]);
                open++;
            }
        }
        Console.WriteLine("mode={0} limit={1} primes={2} base={3} candidates={4}",byT?"t":"d",limit,prime.Length,fixedBound,candidates.Count);
        Console.WriteLine("maxBound={0} at parameter={1} scale={2} unresolved={3}",max,worst,B,open);
        Console.WriteLine("vertices examined={0} max per parameter={1}",total,last);
        if(open>0) Environment.ExitCode=1;
    }
}
