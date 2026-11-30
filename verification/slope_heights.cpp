#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = int64_t;
using W = __int128_t;
constexpr I grid = I(1) << 30;
constexpr I stride = I(1) << 16;
constexpr I unit = I(1) << 40;

I read(I lower, I upper) {
    I v;
    if (!(std::cin >> v) || v < lower || v > upper) throw std::runtime_error("invalid height input");
    return v;
}
I ceil_positive(W n, W d) { return I((n+d-1)/d); }

// The numerical square-root guess only sets a starting index. The following
// two integer inequalities certify floor(sqrt(n/d)) exactly. Bound the root
// at 35, where the payoff vanishes for T<=8, m>=1/2 and n<=2.
I root_floor(W n, W d) {
    const I ceiling = 35*grid;
    W quotient = n/d;
    if (W(ceiling)*ceiling <= quotient) return ceiling;
    I k = std::min<I>(ceiling-1, I(std::sqrt(double(quotient))));
    while (W(k)*k > quotient) --k;
    while (W(k+1)*(k+1) <= quotient) ++k;
    return k;
}
int main() {
    try {
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        const int n=read(1,720), bands=read(1,128);
        const int first=read(0,n-1), end=read(first+1,n);
        std::vector<std::vector<I>> h(bands,std::vector<I>(n+1));
        for (auto &line:h) for (auto &v:line) v=read(1,100000000);
        std::vector<I> time(n+1);
        for (auto &v:time) v=read(0,8*grid);
        std::vector<I> parent_slope(n),child_slope(n+1);
        for (auto &v:parent_slope) v=read(grid/2,2*grid);
        for (auto &v:child_slope) v=read(grid/2,2*grid);
        const int exp_n=read(1,8*grid/stride+1);
        std::vector<I> expo(exp_n+1);
        for (auto &v:expo) v=read(1,3*unit);
        if (I(exp_n)*stride < *std::max_element(time.begin(),time.end()))
            throw std::runtime_error("exponential table does not cover time range");
        std::vector<I> lo(bands*bands),hi(bands*bands);
        for (size_t i=0;i<lo.size();++i) {
            lo[i]=read(1,10*unit); hi[i]=read(lo[i],10*unit);
        }
        for (int slab=first;slab<end;++slab) {
            const I m=parent_slope[slab];
            // For fixed t the unconstrained w maximizing the envelope is
            // (1+n*t)/(2*m). Optimize that value over t in [0,T] first.
            std::vector<I> critical_lo(n+1),critical_hi(n+1);
            for (int k=0;k<=n;++k) {
                I slope=child_slope[k], T=time[k];
                W numerator=W(2)*slope*grid-grid*grid;
                I opt_lo=std::min<I>(T,numerator/slope);
                I opt_hi=std::min(T,ceil_positive(numerator,slope));
                critical_lo[k]=I((W(grid)*grid+W(slope)*opt_lo)/(2*m));
                critical_hi[k]=ceil_positive(W(grid)*grid+W(slope)*opt_hi,2*m);
            }
            for (int z=0;z<bands;++z) {
                for (int j=0;j<bands;++j) {
                    W pl=W(lo[z*bands+j])*h[z][slab]*(grid*grid/unit);
                    W pu=W(hi[z*bands+j])*h[z][slab+1]*(grid*grid/unit);
                    I prev=1;
                    for (int k=0;k<=n;++k) {
                        const I lower=root_floor(pl,h[j][std::min(n,k+1)]);
                        const I upper=std::min(35*grid,root_floor(pu,h[j][std::max(0,k-1)])+1);
                        const I slope=child_slope[k], T=time[k];
                        I wl=std::clamp(critical_lo[k],lower,upper);
                        I wh=std::clamp(critical_hi[k],lower,upper);
                        // t(w)=clip(1+(m*w-1)/n,0,T) is nondecreasing.
                        W tl_num=std::max<W>(0,W(slope)*grid+W(m)*wl-W(grid)*grid);
                        W tu_num=std::max<W>(0,W(slope)*grid+W(m)*wh-W(grid)*grid);
                        I t=std::min<I>(T,tl_num/slope);
                        I tu=std::min(T,ceil_positive(tu_num,slope));
                        W tail_num=std::max<W>(0,W(grid)*grid+W(slope)*tu-W(m)*wl);
                        I tail=ceil_positive(tail_num,grid), at=wh;
                        I i=t/stride, rem=t%stride;
                        I exp_upper=expo[i];
                        if (rem) exp_upper=ceil_positive(W(stride-rem)*expo[i]+W(rem)*expo[i+1],stride);
                        // Sequential ceiling keeps all intermediate products
                        // in signed 128-bit range and can increase the result
                        // by less than four units of the 2^-40 coefficient grid.
                        I f=ceil_positive(W(exp_upper)*at,grid);
                        f=ceil_positive(W(f)*tail,grid);
                        I image=ceil_positive(W(f)*h[j][k],unit);
                        prev=std::max(prev,image);
                        if (k) std::cout.put(' ');
                        std::cout<<prev;
                    }
                    std::cout.put('\n');
                }
            }
        }
        if (std::cin >> std::ws && !std::cin.eof()) throw std::runtime_error("unexpected trailing data");
    } catch (std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
