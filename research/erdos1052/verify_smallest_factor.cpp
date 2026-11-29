// Independently enumerate unitary perfect numbers by their powerful part.
// Build with c++ -O3 -std=c++17 verify_smallest_factor.cpp -o verify_smallest_factor
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Integer = std::uint64_t;
using Wide = __uint128_t;

Integer checked_product(Integer x, Integer y) {
    if (y && x > std::numeric_limits<Integer>::max()/y) {
        throw std::overflow_error("integer product outside the supported range");
    }
    return x*y;
}

// Decimal limbs are needed only when a solution has already been recovered.
std::string decimal_product(const std::vector<Integer>& factors) {
    constexpr Integer radix = 1000000000;
    std::vector<Integer> digits{1};
    for (Integer factor : factors) {
        Wide carry = 0;
        for (Integer& digit : digits) {
            Wide v = Wide(digit)*factor + carry;
            digit = Integer(v%radix);
            carry = v/radix;
        }
        while (carry) {
            digits.push_back(Integer(carry%radix));
            carry /= radix;
        }
    }
    std::string number = std::to_string(digits.back());
    for (std::size_t i = digits.size()-1; i>0; --i) {
        std::string block = std::to_string(digits[i-1]);
        number += std::string(9-block.size(), '0') + block;
    }
    return number;
}

std::vector<std::uint32_t> primes_through(Integer limit) {
    std::vector<bool> composite(limit+1);
    std::vector<std::uint32_t> primes;
    for (Integer p=2; p<=limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(static_cast<std::uint32_t>(p));
        if (p<=limit/p) {
            for (Integer n=p*p; n<=limit; n+=p) composite[n]=true;
        }
    }
    return primes;
}

class Search {
    Integer bound;
    std::vector<std::uint32_t> primes;
    Integer count = 0;
    std::vector<std::pair<Integer,std::string>> solutions;

    Integer smallest_factor(Integer n) const {
        for (Integer p : primes) {
            if (p*p>n) return n;
            if (n%p==0) return p;
        }
        // Every potential divisor through sqrt(n) has been tested.
        return n;
    }

    void recover(Integer core, Integer sigma, bool simple_two) {
        // Remove the optional factor (2+1)/2 first. Every remaining
        // squarefree prime is odd, so each removal consumes a numerator 2.
        Integer v=checked_product(simple_two ? 4 : 2,core);
        Integer u=checked_product(simple_two ? 3 : 1,sigma);
        std::vector<Integer> chosen;
        if (simple_two) chosen.push_back(2);
        while (true) {
            Integer common=std::gcd(v,u);
            v/=common;
            u/=common;
            if (v==1 && u==1) break;
            if (v<u || v%2 || u%2==0 || u==1) return;
            // The largest remaining odd prime cannot cancel against any
            // factor q+1. Thus a nonempty remaining support has u>1.
            // Any prime divisor of this reduced denominator must occur.
            Integer p=smallest_factor(u);
            if (core%p==0 || std::find(chosen.begin(),chosen.end(),p)!=chosen.end()) return;
            chosen.push_back(p);
            v/=2;
            u=checked_product(u/p,(p+1)/2);
        }
        std::vector<Integer> lhs{sigma};
        std::vector<Integer> rhs{2,core};
        std::vector<Integer> all{core};
        for (Integer p : chosen) {
            lhs.push_back(p+1);
            rhs.push_back(p);
            all.push_back(p);
        }
        if (decimal_product(lhs)!=decimal_product(rhs)) {
            throw std::logic_error("unitary divisor sum identity failed");
        }
        solutions.emplace_back(core,decimal_product(all));
    }

    void visit(std::size_t first, Integer core, Integer sigma) {
        ++count;
        recover(core,sigma,false);
        if (core%2==1) recover(core,sigma,true);
        Integer left=bound/core;
        for (std::size_t i=first; i<primes.size(); ++i) {
            Integer p=primes[i];
            if (p*p>left) break;
            for (Integer power=p*p;; power*=p) {
                visit(i+1,core*power,checked_product(sigma,power+1));
                if (power>left/p) break;
            }
        }
    }

public:
    explicit Search(Integer n) : bound(n) {
        if (bound==0 || bound>10000000000000000ULL) throw std::range_error("supported bound: 1 through 10^16");
        // For powerful A, sigma*(A)/A <= product(1+1/p^2) < sum(1/k^2) < 2.
        // Hence each initial denominator is below 6*bound, and it then decreases.
        Integer lo=0, hi=1;
        while (hi<=6*bound/hi) hi*=2;
        while (hi-lo>1) {
            Integer mid=(lo+hi)/2;
            if (mid*mid<=6*bound) lo=mid;
            else hi=mid;
        }
        primes=primes_through(lo+1);
    }

    void run() {
        visit(0,1,1);
        std::sort(solutions.begin(),solutions.end());
        std::cout<<"{\"core_bound\":"<<bound<<",\"cores_checked\":"<<count<<",\"solutions\":[";
        for (std::size_t i=0;i<solutions.size();++i) {
            if (i) std::cout<<',';
            std::cout<<'['<<solutions[i].first<<','<<solutions[i].second<<']';
        }
        std::cout<<"]}\n";
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    try {
        std::string value(argv[1]);
        std::size_t consumed=0;
        Integer bound=std::stoull(value,&consumed);
        if (consumed!=value.size()) return 2;
        Search(bound).run();
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 1;
    }
}
