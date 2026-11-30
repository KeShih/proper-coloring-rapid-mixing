// Cover the fixed-point certificate domain 0 <= x <= 1, 0 <= c <= 1-x,
// c <= d <= c+x. Each input row gives the endpoint coefficients of
// a0 + a1*r + a2*r^2 + a3*x*c + x*F(d), plus clipped subset bounds. Each
// F(d) uses the lower and upper child caps. The three-coordinate
// grid uses segments * slab_grid units per unit interval. The weights,
// coefficients and tabulated basis endpoints use units of 1/scale.
// Compile with c++ -O3 -std=c++17. Optional arguments restrict work to
// [first_slab, end_slab), useful for independent parallel certificate checks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <cmath>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer scale = 100000000;
constexpr Integer margin = 20;
constexpr Integer slab_grid = 1 << 21;
struct ClippedPlane {
    Integer ceiling, constant, x, xt;
};
struct Row : std::vector<Integer> {
    std::vector<ClippedPlane> planes;
};
struct Interval {
    Integer lo, hi;
};
using Basis = std::vector<Interval>;
struct Box {
    Interval x, d, c;
};

Integer read_bounded(Integer lo, Integer hi) {
    Integer v;
    if (!(std::cin >> v) || v < lo || v > hi) {
        throw std::runtime_error("Missing or out-of-range input");
    }
    return v;
}
Integer floor_div(Wide a, Wide b) {
    return static_cast<Integer>(a >= 0 ? a / b : -((-a + b - 1) / b));
}
Integer ceil_div(Wide a, Wide b) {
    return -floor_div(-a, b);
}

// Every term here is a coefficient times a nonnegative monomial.
// Fixed-point products on this fast path fit int64 by the checks below.
Integer term(Integer a, Interval b) {
    return floor_div(Wide(a) * (a >= 0 ? b.lo : b.hi), scale);
}

struct Table {
    int segments, bands, bins, first_slab, end_slab;
    bool occupation_weights, subset_weights;
    Integer grid;
    std::vector<std::vector<Integer>> heights, prefix;
    std::vector<Row> rows;
    // Consecutive knot values on the psi grid, two functions per child band.
    std::vector<std::vector<std::array<Interval,2>>> nodes;
    Integer curvature;
    std::vector<std::vector<Basis>> basis;
    Table() {
        segments = static_cast<int>(read_bounded(1, 720));
        bands = static_cast<int>(read_bounded(1, 128));
        bins = static_cast<int>(read_bounded(1, 1000000));
        first_slab = static_cast<int>(read_bounded(0, segments - 1));
        end_slab = static_cast<int>(read_bounded(first_slab + 1, segments));
        occupation_weights = true;
        subset_weights = true;
        grid = segments * slab_grid;
        int height_rows = (end_slab - first_slab) * bands * bands;
        heights.assign(height_rows, std::vector<Integer>(segments + 1));
        prefix = heights;
        for (int band = 0; band < height_rows; ++band) {
            for (int knot = 0; knot <= segments; ++knot) {
                heights[band][knot] = read_bounded(knot == 0 ? 1 : heights[band][knot - 1], 4*scale);
                if (knot) {
                    prefix[band][knot] =
                        prefix[band][knot - 1] + heights[band][knot - 1] + heights[band][knot];
                }
            }
        }
        rows.resize(2 * (end_slab - first_slab) * bands * bands);
        for (auto &r : rows) {
            r.resize(6);
            for (auto &v : r) {
                v = read_bounded(-500 * scale, 500 * scale);
            }
            if (subset_weights) {
                int size = static_cast<int>(read_bounded(0, 64));
                for (int j = 0; j < size; ++j) {
                    ClippedPlane p;
                    p.ceiling = read_bounded(0, 500 * scale);
                    p.constant = read_bounded(-500 * scale, 500 * scale);
                    p.x = read_bounded(-500 * scale, 500 * scale);
                    p.xt = read_bounded(-500 * scale, 500 * scale);
                    r.planes.push_back(p);
                }
            }
        }
        for(const auto &r:rows){
            if(r[2]>0)throw std::runtime_error("Expected concave removed mass.");
            for(auto const&p:r.planes)if(p.xt>0)throw std::runtime_error("Expected nonpositive pressure weight.");
        }
        basis.assign(bands, std::vector<Basis>(bins));
        for (auto &by_band : basis) {
            for (auto &cell : by_band) {
                cell.resize(2);
                for (auto &u : cell) {
                    u.lo = read_bounded(-10000 * scale, 10000 * scale);
                    u.hi = read_bounded(u.lo, 10000 * scale);
                }
            }
        }
        curvature=read_bounded(1,256);
        nodes.assign(bands,std::vector<std::array<Interval,2>>(bins+1));
        for(int j=0;j<bands;j++) for(int k=0;k<=bins;k++) for(int col=0;col<2;col++){
            Integer low = k==bins ? read_bounded(scale,10*scale) : basis[j][k][col].lo;
            Integer high= k==0 ? scale : basis[j][k-1][col].hi;
            if(low>high || high-low>4 || low<scale || high>10*scale) throw std::runtime_error("Bad knot enclosure.");
            nodes[j][k][col]={low,high};
        }
        std::string extra;
        if (std::cin >> extra) {
            throw std::runtime_error("Unexpected trailing input");
        }
    }
    const Row &row(int segment_index, int band, int child_band) const {
        return rows[((segment_index - 2*first_slab) * bands + band) * bands + child_band];
    }
    Interval scaled(Interval v) const {
        return {floor_div(v.lo * scale, grid), ceil_div(v.hi * scale, grid)};
    }
    int segment(Integer u) const { return std::min(segments - 1, static_cast<int>(u / slab_grid)); }
    // Integral 0..u/grid times 2*segments*slab_grid²*scale.
    Wide primitive(int band, Integer u) const {
        int segment_index = segment(u);
        Integer rem = u - segment_index * slab_grid;
        return Wide(prefix[band][segment_index]) * slab_grid * slab_grid +
               Wide(2 * heights[band][segment_index]) * rem * slab_grid +
               Wide(heights[band][segment_index + 1] - heights[band][segment_index]) * rem * rem;
    }
    Integer average_upper(int band, Integer c, Integer d) const {
        Integer upper = grid - c, lower = grid - d;
        if (c == d) {
            int segment_index = segment(upper);
            return heights[band][segment_index] +
                   ceil_div(Wide(heights[band][segment_index + 1] - heights[band][segment_index]) *
                                (upper - segment_index * slab_grid),
                            slab_grid);
        }
        return ceil_div(primitive(band, upper) - primitive(band, lower),
                        Wide(2) * slab_grid * (d - c));
    }
};

struct Cover {
    const Table &table;
    int slab, parent, child;
    const Row &left;
    const Row &right;
    // Sparse min/max table for interpolation slopes of the child-height envelope.
    std::vector<std::vector<Interval>> slopes;
    int height_row;
    Cover(const Table &tbl, int slab_index, int parent_type, int child_type)
        : table(tbl), slab(slab_index), parent(parent_type), child(child_type),
          left(table.row(2 * slab, parent, child)), right(table.row(2 * slab + 1, parent, child)) {
        height_row=((slab-table.first_slab)*table.bands+parent)*table.bands+child;
        const auto &hh=table.heights[height_row];
        slopes.emplace_back();
        for(int k=0;k<table.segments;k++){
           Integer derivative=table.segments*(hh[k+1]-hh[k]);
           slopes[0].push_back({derivative,derivative});
        }
        for(int w=2;w<=table.segments;w*=2){
            auto &prev=slopes.back(); std::vector<Interval> next;
            for(int k=0;k+w<=table.segments;k++)
                next.push_back({std::min(prev[k].lo,prev[k+w/2].lo),std::max(prev[k].hi,prev[k+w/2].hi)});
            slopes.push_back(std::move(next));
        }
    }
    Interval pressure(Integer pos,int col) const {
        Integer id=table.bins*pos/table.grid;if(id==table.bins) return table.nodes[child][id][col];
        Integer rem=table.bins*pos-id*table.grid;
        auto left=table.nodes[child][id][col],right=table.nodes[child][id+1][col];
        Integer lo=left.lo+floor_div(Wide(rem)*(right.lo-left.lo),table.grid);
        Integer hi=left.hi+ceil_div(Wide(rem)*(right.hi-left.hi),table.grid);
        if(rem) hi+=ceil_div(Wide(table.curvature)*scale,Wide(8)*table.bins*table.bins);
        return {lo,hi};
    }
    Interval slope_range(Integer ymin,Integer ymax) const{
        int a=table.segment(ymin),b=table.segment(ymax);
        if(ymax>ymin && ymax%slab_grid==0) b=std::max(a,static_cast<int>(ymax/slab_grid)-1);
        int n=b-a+1,k=31-__builtin_clz(static_cast<unsigned>(n));auto l=slopes[k][a],r=slopes[k][b+1-(1<<k)];
        return {std::min(l.lo,r.lo),std::max(l.hi,r.hi)};
    }
    // Return a certified floor of the interpolation gain on the full rectangular hull.
    Integer lower(const Box &box) const {
        Integer grid=table.grid, dx=box.x.hi-box.x.lo,dd=box.d.hi-box.d.lo,dc=box.c.hi-box.c.lo;
        // A height chord may lie below the curve. Along each coordinate its
        // worst deficit is at most width * slope oscillation / 4.
        auto slopes0=slope_range(grid-std::max(box.c.hi,box.d.hi),grid-std::min(box.c.lo,box.d.lo));
        Integer h_error=ceil_div(Wide(slopes0.hi-slopes0.lo)*(dd+dc),8*grid);
        Integer ret=std::numeric_limits<Integer>::max();
        Integer lerp_a=box.x.lo-slab*slab_grid,lerp_b=box.x.hi-slab*slab_grid;
        // F_j(d) has second derivative at most curvature times its negative weight.
        // The positive psi terms and kink of each clipped affine plane are concave.
        auto err=[&](const Row &r){
            Integer neg_d=std::max<Integer>(0,-r[4])+std::max<Integer>(0,-r[5]),neg_t=0;
            for(auto &p:r.planes) neg_t+=std::max<Integer>(0,-p.xt);
            // Apply separate univariate interpolation twice. t=d-c enters
            // each direction with coefficient +1 or -1.
            return ceil_div(Wide(table.curvature)*(Wide(neg_d+neg_t)*dd*dd+Wide(neg_t)*dc*dc),Wide(8)*grid*grid);
        };
        Integer eL=err(left),eR=err(right);
        auto mix=[&](Integer a,Integer b,Integer w){return a+floor_div(Wide(w)*(b-a),slab_grid);};
        for(Integer c:{box.c.lo,box.c.hi})for(Integer d:{box.d.lo,box.d.hi}){
            auto pdlo=pressure(d,0),pdhi=pressure(d,1),pt=pressure(std::max<Integer>(0,d-c),1);
            Integer rhs=table.average_upper(height_row,std::min(c,d),std::max(c,d))+h_error;
            auto endpoint=[&](const Row &r,Integer x,Integer er){
                 Interval a=table.scaled({x,x}),b=table.scaled({grid-x,grid-x}),cs=table.scaled({c,c});
                 Interval bsq={floor_div(Wide(b.lo)*b.lo,scale),ceil_div(Wide(b.hi)*b.hi,scale)};
                 Integer f=term(r[4],pdlo)+term(r[5],pdhi)-rhs-er;
                 Integer total=r[0]+term(r[1],b)+term(r[2],bsq)+term(f+term(r[3],cs),a);
                 for(auto &p:r.planes)total+=std::min(p.ceiling,p.constant+term(p.x+term(p.xt,pt),a));
                 return total;
            };
            Integer a0=endpoint(left,box.x.lo,eL),a1=endpoint(left,box.x.hi,eL);
            Integer b0=endpoint(right,box.x.lo,eR),b1=endpoint(right,box.x.hi,eR);
            Integer q0=mix(a0,b0,lerp_a), q2=mix(a1,b1,lerp_b);
            // Polarized Bernstein coefficient of the product of two affine functions.
            Integer q1=floor_div(Wide(mix(a0,b0,lerp_b))+mix(a1,b1,lerp_a),2);
            ret=std::min({ret,q0,q1,q2});
        }
        return ret;
    }
    Integer count(Box box, int depth = 0) const {
        if (box.c.lo > table.grid - box.x.lo || box.c.lo > box.d.hi ||
            box.d.lo > box.c.hi + box.x.hi) {
            return 0;
        }
        // Intersect with simple feasible interval projections before splitting.
        box.c.hi = std::min({box.c.hi, table.grid - box.x.lo, box.d.hi});
        box.c.lo = std::max(box.c.lo, box.d.lo - box.x.hi);
        box.d.lo = std::max(box.d.lo, box.c.lo);
        box.d.hi = std::min(box.d.hi, box.c.hi + box.x.hi);
        box.x.hi = std::min(box.x.hi, table.grid - box.c.lo);
        box.x.lo = std::max(box.x.lo, box.d.lo - box.c.hi);
        if (box.c.lo > box.c.hi || box.d.lo > box.d.hi || box.x.lo > box.x.hi) {
            return 0;
        }
        Integer gap = lower(box);
        if (gap > margin) {
            return 1;
        }
        Interval Box::*dimension = &Box::x;
        auto width = [&](Interval Box::*coordinate) {
            return (box.*coordinate).hi - (box.*coordinate).lo;
        };
        if (width(&Box::d) > width(dimension)) {
            dimension = &Box::d;
        }
        if (width(&Box::c) > width(dimension)) {
            dimension = &Box::c;
        }
        if (width(dimension) < 2 || depth >= 90) {
            std::cerr << std::setprecision(13) << "Uncertified slab " << slab << ", types "
                      << parent << "," << child << ", x d c " << double(box.x.lo) / table.grid
                      << " " << double(box.d.lo) / table.grid << " "
                      << double(box.c.lo) / table.grid << " gap bound " << double(gap) / scale
                      << "\n";
            throw std::runtime_error("Cover could not certify the requested margin");
        }
        Box other = box;
        Integer mid = ((box.*dimension).lo + (box.*dimension).hi) / 2;
        (box.*dimension).hi = mid;
        (other.*dimension).lo = mid;
        return count(box, depth + 1) + count(other, depth + 1);
    }
};

int main(int argc, char **argv) {
    try {
        if (argc != 1 && argc != 3) {
            throw std::runtime_error("Expected optional first and end slab indices");
        }
        const Table table;
        int begin = table.first_slab, end = table.end_slab;
        if (argc == 3) {
            begin = std::stoi(argv[1]);
            end = std::stoi(argv[2]);
        }
        if (begin < table.first_slab || begin >= end || end > table.end_slab) {
            throw std::runtime_error("Invalid slab range");
        }
        Integer total = 0;
        for (int i = begin; i < end; ++i) {
            for (int z = 0; z < table.bands; ++z) {
                for (int j = 0; j < table.bands; ++j) {
                    const Box whole = {{i * slab_grid, (i + 1) * slab_grid},
                                       {0, table.grid},
                                       {0, table.grid - i * slab_grid}};
                    total += Cover(table, i, z, j).count(whole);
                }
            }
        }
        std::cout << "Certified " << total << " boxes on slabs [" << begin << "," << end
                  << ") with margin >2e-7.\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
