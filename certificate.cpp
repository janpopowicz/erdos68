// Build with g++ -O3 -std=c++17 certificate.cpp -lgmpxx -lgmp -o certificate
// All certification uses integers. Floating point only suggests loop bounds.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <ctime>
#include <cstdio>
#include <string>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z=mpz_class;
using U=unsigned long;
static void check(bool ok) {
    if (!ok) throw std::runtime_error("certificate check failed");
}
static U bits(const Z &x) { return mpz_sizeinbase(x.get_mpz_t(),2); }
static Z power(const Z &x,U k) {
    Z y;
    mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),k);
    return y;
}
static Z fac(U n) {
    Z y;
    mpz_fac_ui(y.get_mpz_t(),n);
    return y;
}
static double seconds() { return double(clock())/CLOCKS_PER_SEC; }
struct Pair { Z a,b; };
// Finite sum of 1/(j!-1) with j! in a contiguous slice of f.
static Pair head(const std::vector<Z> &f,U l,U r) {
    if (r-l==1) return {1, f[l]-1};
    U t=(l+r)/2;
    auto x=head(f,l,t), y=head(f,t,r);
    return {x.a*y.b + x.b*y.a,x.b*y.b};
}
// b = (r!/l!)^k, a = sum_{j=l+1}^r (r!/j!)^k.
static Pair column(U l,U r,U k) {
    if (r-l==1) return {1,power(Z(r),k)};
    U t=(l+r)/2;
    auto x=column(l,t,k), y=column(t,r,k);
    return {x.a*y.b+y.a,x.b*y.b};
}
// Returns A,E such that A < 2^p S < A+E.
static Pair enclose(U p,U m) {
    Z X=Z(1)<<p, F=1, A=0;
    U blocks=0;
    std::vector<Z> f;
    U cost=0;
    for (U j=2;j<=m;++j) {
        F*=j;
        f.push_back(F);
        cost+=bits(F);
        if (cost>=p || j==m) {
            auto h=head(f,0,f.size());
            A+=(h.a<<p)/h.b;
            ++blocks;
            f.clear(); cost=0;
        }
    }
    std::cerr<<"head "<<blocks<<" blocks in "<<seconds()<<" s\n";
    U k=1;
    for (;;++k) {
        if (power(F*(m+1),k)>=X) break;
        U l=m+1,r=p+1;
        while (l<r) {
            U t=(l+r)/2;
            if (k*std::lgamma(t+1.)<p*std::log(2.)) l=t+1;
            else r=t;
        }
        auto h=column(m,l,k);
        Z D=h.b*power(F,k);
        check(D>=X);
        A+=(h.a<<p)/D;
        if (k%20==0 || k==1) std::cerr<<"power "<<k<<" through n="<<l<<" at "<<seconds()<<" s\n";
    }
    // Each floor costs < 1 unit and each column tail < 1 unit.
    // The omitted powers k and above cost < 4 units.
    std::cerr<<"columns "<<k-1<<" done at "<<seconds()<<" s\n";
    return {A,Z(blocks+2*(k-1)+4)};
}
struct Matrix { Z a=1,b=0,c=0,d=1; };
// Generate a candidate by batched Euclidean division. Only the exact
// certificate below matters, so the high-word shortcuts need no error bound.
static Matrix reduce(Z a,Z b,U depth) {
    U n=bits(a);
    if (n>2*depth+128) {
        U shift=n-2*depth-128;
        a>>=shift; b>>=shift;
    }
    check(a>=b && b>0 && bits(a)>depth);
    if (depth<=256) {
        U target=bits(a)-depth;
        Matrix t;
        while (bits(a)>target && b!=0) {
            Z q=a/b;
            a-=q*b; a.swap(b);
            t.a-=q*t.c; t.b-=q*t.d;
            t.a.swap(t.c); t.b.swap(t.d);
        }
        return t;
    }
    U h=depth/2;
    auto x=reduce(a,b,h);
    Z u=x.a*a+x.b*b, v=x.c*a+x.d*b;
    check(u>=v && v>0);
    U remain=bits(u)+depth-bits(a);
    check(remain>0 && remain<depth);
    auto y=reduce(u,v,remain);
    return {y.a*x.a+y.b*x.c, y.a*x.b+y.b*x.d,
            y.c*x.a+y.d*x.c, y.c*x.b+y.d*x.d};
}
// x lies strictly between lo / D and (lo+width) / D.
// Find and then verify a witness excluding reduced denominators <= 10^digits.
static void exclude(const Z &lo,const Z &width,const Z &D,U digits) {
    Z B=power(Z(10),digits);
    check(lo>D && lo+width<2*D && bits(B)*2+128<bits(D));
    auto t=reduce(lo,D,bits(B)+48);
    Z s=abs(t.a), r=abs(t.b);
    if (s<=B) { s=abs(t.c); r=abs(t.d); }
    Z g;
    mpz_gcd(g.get_mpz_t(),s.get_mpz_t(),r.get_mpz_t());
    Z left=abs(s*lo-r*D), right=abs(s*(lo+width)-r*D);
    Z err=std::max(left,right);
    check(g==1 && s>B && B*err<D);
    std::cout<<"coprime witness bits(s) "<<bits(s)<<" bits(max error) "<<bits(err)
             <<" bits(B*max error) "<<bits(B*err)<<"\n";
    std::cout<<"PASS reduced denominator > 10^"<<digits<<"\n";
}
int main(int argc,char **argv) {
    U p=argc>1?std::stoul(argv[1]):20000000;
    U m=argc>2?std::stoul(argv[2]):10500;
    U digits=argc>3?std::stoul(argv[3]):3000000;
    U N=argc>4?std::stoul(argv[4]):1000000;
    U extra=argc>5?std::stoul(argv[5]):220000;
    check(p>1000 && p<=50000000 && m>=2 && m<=30000 && digits<p && N<=3000000 && extra<p);
    auto [A,E]=enclose(p,m);
    Z X=Z(1)<<p;
    std::cout<<"p "<<p<<" m "<<m<<" width "<<E<<"\n";
    Z scaled=(A*power(Z(10),60))>>p;
    check(scaled==(((A+E)*power(Z(10),60))>>p));
    std::cout<<"floor(10^60 S) "<<scaled<<"\n";
    std::cout<<"lower numerator mod 10^20 "<<A%power(Z(10),20)<<"\n";
    if (argc>7) {
        U b=std::stoul(argv[6]);
        check(b<p);
        Z z=A>>(p-b);
        check(z==((A+E)>>(p-b)));
        FILE* file=std::fopen(argv[7],"wb");
        check(file && mpz_out_raw(file,z.get_mpz_t())>0 && std::fclose(file)==0);
        std::cout<<"certified floor(2^"<<b<<" S) written\n";
    }
    std::cout<<"For S\n";
    exclude(A,E,X,digits);
    Z fact=fac(N);
    Z rem=(A*fact)%X;
    check(rem+E*fact<X);
    std::cout<<"PASS q does not divide "<<N<<"!  fractional part x 10^12 in ["
             <<((rem*power(Z(10),12))>>p)<<", "
             <<(((rem+E*fact)*power(Z(10),12))>>p)+1<<"]\n";
    if (extra) {
        std::cout<<"For "<<N<<"! times S\n";
        // Adding an integer preserves the denominator. Round outwards to
        // discard low bits of the numerator for faster Euclidean division.
        U shift=bits(fact)-1;
        check(shift<p);
        Z D=X>>shift;
        Z lo=(rem>>shift)+D;
        Z hi=((rem+E*fact)>>shift)+D+1;
        exclude(lo,hi-lo,D,extra);
    }
    std::cerr<<"total "<<seconds()<<" s\n";
}
