// Enumerate A=x^2 y^3 with y squarefree. Recover the odd squarefree tail
// by removing the greatest prime in the reduced denominator first.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using N = std::uint64_t;
using Wide = __uint128_t;

N floor_sqrt(N n) {
    N root=static_cast<N>(std::sqrt(static_cast<long double>(n)));
    while ((root+1)*(root+1)<=n) ++root;
    while (root*root>n) --root;
    return root;
}

class FactorTable {
    std::vector<std::uint16_t> least;
    std::vector<std::uint32_t> primes;

public:
    explicit FactorTable(N limit) : least(limit+1) {
        for (N p=2;p<=limit;++p) {
            if (least[p]) continue;
            primes.push_back(static_cast<std::uint32_t>(p));
            for (N q=p*p;q<=limit;q+=p) {
                if (!least[q]) least[q]=static_cast<std::uint16_t>(p);
            }
        }
    }

    N first(N n) const { return least.at(n) ? least[n] : n; }

    N largest(N n) const {
        if (n<least.size()) {
            N greatest=1;
            while (n>1) {
                N p=first(n);
                greatest=std::max(greatest,p);
                do { n/=p; } while (n%p==0);
            }
            return greatest;
        }
        for (N p:primes) {
            if (p>97) break;
            if (n%p==0) {
                do { n/=p; } while (n%p==0);
                return std::max(p,largest(n));
            }
        }
        if (is_prime(n)) return n;
        N factor=split(n);
        if (factor==1) {
            for (N p:primes) {
                if (p*p>n) break;
                if (n%p==0) { factor=p; break; }
            }
            if (factor==1) throw std::logic_error("composite had no proper divisor");
        }
        return std::max(largest(factor),largest(n/factor));
    }

private:
    static N mulmod(N a,N b,N n) { return static_cast<N>(Wide(a)*b%n); }

    static N power_mod(N a,N e,N n) {
        N result=1;
        while (e) {
            if (e%2) result=mulmod(result,a,n);
            a=mulmod(a,a,n);
            e/=2;
        }
        return result;
    }

    // The first twelve prime bases determine primality for all 64-bit
    // inputs (Sorenson and Webster, https://doi.org/10.1090/mcom/3134).
    static bool is_prime(N n) {
        constexpr std::array<N,12> bases{2,3,5,7,11,13,17,19,23,29,31,37};
        if (n<2) return false;
        for (N a:bases) if (n%a==0) return n==a;
        N d=n-1, s=0;
        while (d%2==0) { d/=2; ++s; }
        for (N a:bases) {
            N x=power_mod(a,d,n);
            if (x==1 || x==n-1) continue;
            for (N i=1;i<s && x!=n-1;++i) x=mulmod(x,x,n);
            if (x!=n-1) return false;
        }
        return true;
    }

    // Each successful gcd is an actual divisor. Trial division handles
    // any composite for which these bounded Pollard-rho attempts fail.
    static N split(N n) {
        for (N c=1;c<=4;++c) {
            auto next=[n,c](N x){return (mulmod(x,x,n)+c)%n;};
            N x=2, y=2;
            for (unsigned j=0;j<10000;++j) {
                x=next(x); y=next(next(y));
                N g=std::gcd(x>y ? x-y : y-x,n);
                if (g==n) break;
                if (g>1) return g;
            }
        }
        return 1;
    }

};

struct Witness {
    N core;
    N sigma;
    std::vector<N> simple;
};

class Enumeration {
    N bound;
    FactorTable table;
    N checked=0;
    std::vector<Witness> results;

    // At most k odd primes can supply k factors of two in a reduced
    // numerator. The first k odd primes give the largest possible ratio.
    std::array<N,8> max_num{1};
    std::array<N,8> max_den{1};

    void recover(N core,N sigma,bool include_two) {
        N top=(include_two?4:2)*core;
        N bottom=(include_two?3:1)*sigma;
        std::vector<N> simple;
        if (include_two) simple.push_back(2);
        N ceiling=bottom+2;
        while (true) {
            N divisor=std::gcd(top,bottom);
            top/=divisor;
            bottom/=divisor;
            if (bottom==1) {
                if (top==1) results.push_back({core,sigma,simple});
                return;
            }
            if (top<=bottom || bottom%2==0 || std::gcd(bottom,core)>1) return;
            N k=__builtin_ctzll(top);
            if (k==1 && top!=bottom+1) return;
            if (k<max_num.size() && Wide(top)*max_den[k]>Wide(bottom)*max_num[k]) return;
            N p=table.largest(bottom);
            if (p>=ceiling || core%p==0) return;
            ceiling=p;
            simple.push_back(p);
            // p is odd and the preceding ratio bound rules out an odd top.
            top/=2;
            bottom=(bottom/p)*((p+1)/2);
        }
    }

public:
    explicit Enumeration(N limit) : bound(limit),table(floor_sqrt(6*limit)+1) {
        constexpr std::array<N,7> odd{3,5,7,11,13,17,19};
        for (std::size_t i=0;i<odd.size();++i) {
            max_num[i+1]=max_num[i]*(odd[i]+1);
            max_den[i+1]=max_den[i]*odd[i];
        }
    }

    void run() {
        for (N y=1;y*y*y<=bound;++y) {
            N rem=y, sigma_y=1;
            while (rem>1) {
                N p=table.first(rem);
                rem/=p;
                if (rem%p==0) break;
                sigma_y*=1+p*p*p;
            }
            if (rem!=1) continue;
            N cube=y*y*y;
            N xmax=floor_sqrt(bound/cube);
            for (N x=1;x<=xmax;++x) {
                N sigma=sigma_y;
                for (N t=x;t>1;) {
                    N p=table.first(t),power=1;
                    do { t/=p; power*=p*p; } while (t%p==0);
                    if (y%p==0) {
                        N p3=p*p*p;
                        sigma/=p3+1;
                        power*=p3;
                    }
                    sigma*=power+1;
                }
                N core=x*x*cube;
                ++checked;
                recover(core,sigma,false);
                if (core%2) recover(core,sigma,true);
            }
        }
        std::sort(results.begin(),results.end(),[](auto& a,auto& b){return a.core<b.core;});
        std::cout<<"{\"core_bound\":"<<bound<<",\"cores_checked\":"<<checked<<",\"witnesses\":[";
        for (std::size_t i=0;i<results.size();++i) {
            const auto& w=results[i];
            if (i) std::cout<<',';
            std::cout<<"{\"core\":"<<w.core<<",\"sigma_core\":"<<w.sigma<<",\"simple_primes\":[";
            for (std::size_t j=0;j<w.simple.size();++j) {
                if (j) std::cout<<',';
                std::cout<<w.simple[j];
            }
            std::cout<<"]}";
        }
        std::cout<<"]}\n";
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    try {
        std::string s(argv[1]);
        std::size_t used=0;
        N bound=std::stoull(s,&used);
        if (used!=s.size() || bound<1 || bound>10000000000000000ULL) return 2;
        Enumeration(bound).run();
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 1;
    }
}
