//! Throwaway prototype behind the transit record on automation curves (issue #654): flattening and
//! fitting only, not transit code.
//!   rustc -O --edition 2024 main.rs
//!   ./main                     the tolerance and fitting tables
//!   ./main attack CLASS SEED   random segments; CLASS is tiny, short, long or huge
use std::time::Instant;
#[derive(Clone, Copy, Debug)]
struct H {
    dx: i64,
    dv: f32,
}
#[derive(Clone, Copy, Debug)]
struct P {
    at: i64,
    v: f32,
    i: Option<H>,
    o: Option<H>,
}
fn pt(at: i64, v: f32) -> P {
    P {
        at,
        v,
        i: None,
        o: None,
    }
}
type C = [(f64, f64); 4];
/// Control polygon, times relative to the segment start; handles scaled into the segment.
fn hull(a: &P, b: &P, lo: f64, hi: f64) -> C {
    let l = (b.at - a.at) as f64;
    let h = |h: Option<H>, v: f64| match h {
        None => (0., 0.),
        Some(h) => {
            let (d, y) = (h.dx.max(0) as f64, h.dv as f64);
            let mut k = 1f64;
            if d > l {
                k = l / d
            }
            let room = if y > 0. { hi - v } else { v - lo };
            if y.abs() * k > room {
                k = room / y.abs()
            }
            ((d * k).min(l), y * k)
        }
    };
    let (v, w) = (a.v as f64, b.v as f64);
    let (o, i) = (h(a.o, v), h(b.i, w));
    [(0., v), (o.0, v + o.1), (l - i.0, w + i.1), (l, w)]
}
fn split(c: &C) -> (C, C) {
    let m = |a: (f64, f64), b: (f64, f64)| ((a.0 + b.0) * 0.5, (a.1 + b.1) * 0.5);
    let (ab, bc, cd) = (m(c[0], c[1]), m(c[1], c[2]), m(c[2], c[3]));
    let (x, y) = (m(ab, bc), m(bc, cd));
    let z = m(x, y);
    ([c[0], ab, x, z], [z, y, cd, c[3]])
}
/// Bernstein bound of the vertical distance to the chord: 3s(1-s) <= 3/4.
fn dev(c: &C) -> f64 {
    let w = c[3].0 - c[0].0;
    if w <= 0. {
        return 0.;
    }
    let k = (c[3].1 - c[0].1) / w;
    let d = |p: (f64, f64)| (p.1 - (c[0].1 + k * (p.0 - c[0].0))).abs();
    0.75 * d(c[1]).max(d(c[2]))
}
/// Split at the time t (strictly inside): the parameter by bisection on the piece's own cubic.
fn cut(c: &C, t: f64) -> (C, C) {
    let (mut a, mut b) = (0f64, 1f64);
    let mut s = 0.5;
    for _ in 0..48 {
        s = (a + b) * 0.5;
        let r = 1. - s;
        let x = r * r * r * c[0].0
            + 3. * s * r * r * c[1].0
            + 3. * s * s * r * c[2].0
            + s * s * s * c[3].0;
        if x < t { a = s } else { b = s }
    }
    let m = |p: (f64, f64), q: (f64, f64)| (p.0 + (q.0 - p.0) * s, p.1 + (q.1 - p.1) * s);
    let (ab, bc, cd) = (m(c[0], c[1]), m(c[1], c[2]), m(c[2], c[3]));
    let (x, y) = (m(ab, bc), m(bc, cd));
    let mut z = m(x, y);
    z.0 = t;
    ([c[0], ab, x, z], [z, y, cd, c[3]])
}
fn flat(a: &P, b: &P, div: f64, out: &mut Vec<P>) {
    let c = hull(a, b, -144., 12.);
    let (mn, mx) = c
        .iter()
        .fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
    let tol = (mx - mn) / div;
    let mut st = vec![(c, 0i64, b.at - a.at)];
    while let Some((c, t0, t1)) = st.pop() {
        if t1 - t0 > 1 && dev(&c) > tol {
            let t = t0 + (t1 - t0) / 2;
            let (l, r) = cut(&c, t as f64);
            st.push((r, t, t1));
            st.push((l, t0, t));
        } else if !st.is_empty() {
            out.push(pt(a.at + t1, c[3].1 as f32))
        }
    }
}
/// Reference: solve x(s)=t by bisection.
fn exact(c: &C, t: f64) -> f64 {
    let e = |s: f64, j: usize| {
        let r = 1. - s;
        let g = |p: (f64, f64)| if j == 0 { p.0 } else { p.1 };
        r * r * r * g(c[0])
            + 3. * s * r * r * g(c[1])
            + 3. * s * s * r * g(c[2])
            + s * s * s * g(c[3])
    };
    let (mut a, mut b) = (0., 1.);
    for _ in 0..60 {
        let m = (a + b) * 0.5;
        if e(m, 0) < t { a = m } else { b = m }
    }
    e((a + b) * 0.5, 1)
}
fn lin(p: &[P], t: i64) -> f64 {
    let n = p.partition_point(|q| q.at < t);
    if n < p.len() && p[n].at == t {
        return p[n].v as f64;
    }
    let (a, b) = (&p[n - 1], &p[n]);
    a.v as f64 + (b.v as f64 - a.v as f64) * ((t - a.at) as f64 / (b.at - a.at) as f64)
}
fn lane(ps: &[P], div: f64) -> Vec<P> {
    let mut o = vec![pt(ps[0].at, ps[0].v)];
    for w in ps.windows(2) {
        if w[0].o.is_some() || w[1].i.is_some() {
            flat(&w[0], &w[1], div, &mut o)
        }
        o.push(pt(w[1].at, w[1].v))
    }
    o
}
/// Fit y (cubic in time, handles at thirds); first-handle slope fixed when `m` is given.
fn fit(q: &[P], m: Option<f64>) -> Option<(P, P)> {
    let (a, b) = (q[0], q[q.len() - 1]);
    let l = (b.at - a.at) as f64;
    if l < 3. {
        return None;
    }
    let (mut aa, mut ab, mut bb, mut ra, mut rb) = (0., 0., 0., 0., 0.);
    for p in &q[1..q.len() - 1] {
        let s = (p.at - a.at) as f64 / l;
        let r = 1. - s;
        let (u, w) = (3. * s * r * r, 3. * s * s * r);
        let y = p.v as f64 - (r * r * r + u) * a.v as f64 - (s * s * s + w) * b.v as f64;
        aa += u * u;
        ab += u * w;
        bb += w * w;
        ra += u * y;
        rb += w * y
    }
    let (o, i) = match m {
        Some(m) => {
            let o = m * l / 3.;
            (o, if bb > 0. { (rb - ab * o) / bb } else { 0. })
        }
        None => {
            let d = aa * bb - ab * ab;
            if d.abs() < 1e-12 {
                (0., 0.)
            } else {
                ((ra * bb - rb * ab) / d, (rb * aa - ra * ab) / d)
            }
        }
    };
    let dx = (b.at - a.at) / 3;
    let mut a2 = pt(a.at, a.v);
    let mut b2 = pt(b.at, b.v);
    a2.o = Some(H { dx, dv: o as f32 });
    b2.i = Some(H { dx, dv: i as f32 });
    Some((a2, b2))
}
fn ok(q: &[P], a: &P, b: &P, tol: f64) -> bool {
    let f = lane(&[*a, *b], 16384.);
    q.iter().all(|p| (lin(&f, p.at) - p.v as f64).abs() <= tol)
        && f.iter().all(|p| (lin(q, p.at) - p.v as f64).abs() <= tol)
}
fn simplify(q: &[P], tol: f64) -> Vec<P> {
    let mut out = vec![pt(q[0].at, q[0].v)];
    let mut i = 0;
    let mut m: Option<f64> = None;
    while i + 1 < q.len() {
        let tr = |j: usize| -> Option<(P, P)> {
            let s = &q[i..=j];
            if j == i + 1 {
                return Some((q[i], q[j]));
            }
            for mm in [m, None] {
                if let Some((a, b)) = fit(s, mm) {
                    if ok(s, &a, &b, tol) {
                        return Some((a, b));
                    }
                }
            }
            None
        };
        let (mut good, mut step) = (i + 1, 2);
        let mut best = tr(i + 1).unwrap();
        while i + step < q.len() {
            if let Some(r) = tr(i + step) {
                good = i + step;
                best = r;
                step *= 2
            } else {
                break;
            }
        }
        let (mut lo, mut hi) = (good, (i + step).min(q.len()));
        while hi - lo > 1 {
            let k = (lo + hi) / 2;
            if let Some(r) = tr(k) {
                lo = k;
                best = r
            } else {
                hi = k
            }
        }
        let n = out.len();
        out[n - 1].o = best.0.o;
        out.push(best.1);
        m = best.1.i.map(|h| -(h.dv as f64) / h.dx as f64);
        i = lo
    }
    out
}
fn figures() {
    println!(
        "FLATTEN shape span div vertices maxerr/hull(any sample, value) (the same, allowing half a sample of shift)  ns"
    );
    let sh: [(&str, H, H, f32, f32); 5] = [
        (
            "ease in-out, thirds .42/.58",
            H { dx: 42, dv: 0. },
            H { dx: 42, dv: 0. },
            0.,
            -24.,
        ),
        (
            "ease in .42",
            H { dx: 42, dv: 0. },
            H { dx: 0, dv: 0. },
            0.,
            -24.,
        ),
        (
            "steep: both x at far end",
            H { dx: 100, dv: 0. },
            H { dx: 0, dv: 0. },
            0.,
            -24.,
        ),
        (
            "S, handles full length",
            H { dx: 100, dv: 0. },
            H { dx: 100, dv: 0. },
            0.,
            -24.,
        ),
        (
            "overshoot",
            H { dx: 33, dv: 20. },
            H { dx: 33, dv: -20. },
            0.,
            -24.,
        ),
    ];
    for (n, o, i, v0, v1) in sh {
        for span in [480i64, 48000, 1440000] {
            for div in [4096., 16384., 65536.] {
                let s = |h: H| H {
                    dx: h.dx * span / 100,
                    dv: h.dv,
                };
                let mut a = pt(0, v0);
                let mut b = pt(span, v1);
                a.o = Some(s(o));
                b.i = Some(s(i));
                let mut r = vec![];
                let t = Instant::now();
                for _ in 0..200 {
                    r = lane(&[a, b], div)
                }
                let ns = t.elapsed().as_nanos() / 200;
                let c = hull(&a, &b, -144., 12.);
                let (mn, mx) = c
                    .iter()
                    .fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
                let (mut e, mut e2) = (0f64, 0f64);
                let st = (span / 5000).max(1);
                let mut t = 0;
                while t <= span {
                    let y = lin(&r, t);
                    let x = exact(&c, t as f64);
                    e = e.max((y - x).abs());
                    let (p, q) = (
                        exact(&c, (t as f64 - 0.5).max(0.)),
                        exact(&c, (t as f64 + 0.5).min(span as f64)),
                    );
                    let (l, h) = (x.min(p).min(q), x.max(p).max(q));
                    e2 = e2.max((l - y).max(y - h).max(0.));
                    t += st
                }
                println!(
                    "{n:28} {span:8} {div:6} {:5} {:.2e} {:.2e} (tol {:.2e}) {ns}",
                    r.len() - 2,
                    e / (mx - mn),
                    e2 / (mx - mn),
                    1. / div
                )
            }
        }
    }
    println!("FIT ride seconds in-points bound(dB) -> thin points / curve points, max err");
    let mut seed = 7u64;
    let mut rnd = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % 10000) as f64 / 10000. - 0.5
    };
    let rides: [(&str, f64, Box<dyn Fn(f64) -> f64>, f64); 4] = [
        (
            "slow fade, S",
            8.,
            Box::new(|u: f64| -24. * (u * u * (3. - 2. * u))),
            0.,
        ),
        (
            "slow fade, hand jitter .1",
            8.,
            Box::new(|u: f64| -24. * (u * u * (3. - 2. * u))),
            0.1,
        ),
        (
            "vocal ride",
            20.,
            Box::new(|u: f64| -6. + 3. * (u * 23.).sin() + 1.5 * (u * 61.).sin()),
            0.1,
        ),
        ("straight ramp", 8., Box::new(|u: f64| -24. * u), 0.),
    ];
    for (n, sec, f, j) in &rides {
        let k = (sec * 50.) as i64;
        let q: Vec<P> = (0..=k)
            .map(|i| {
                pt(
                    i * 960,
                    (((f(i as f64 / k as f64) + j * rnd()) * 100.).round() / 100.) as f32,
                )
            })
            .collect();
        for tol in [0.1, 0.25, 0.5] {
            let t = Instant::now();
            let r = simplify(&q, tol);
            let us = t.elapsed().as_micros();
            let fl = lane(&r, 16384.);
            let e = q
                .iter()
                .map(|p| (lin(&fl, p.at) - p.v as f64).abs())
                .chain(fl.iter().map(|p| (lin(&q, p.at) - p.v as f64).abs()))
                .fold(0., f64::max);
            println!(
                "{n:26} {sec} s {} pts bound {tol}: thin {} curve {} err {e:.3} joints smooth {} {us} us",
                q.len(),
                thin(&q, tol),
                r.len(),
                r.iter().filter(|p| p.i.is_some() && p.o.is_some()).count()
            )
        }
    }
}
fn thin(q: &[P], tol: f64) -> usize {
    let (mut n, mut last, mut lo, mut hi) = (q.len(), 0usize, f64::NEG_INFINITY, f64::INFINITY);
    for i in 1..q.len() - 1 {
        let (a, b, c) = (q[last], q[i], q[i + 1]);
        let dt = (b.at - a.at) as f64;
        let r = b.v as f64 - a.v as f64;
        lo = lo.max((r - tol) / dt);
        hi = hi.min((r + tol) / dt);
        let s = (c.v as f64 - a.v as f64) / (c.at - a.at) as f64;
        if s >= lo && s <= hi {
            n -= 1
        } else {
            last = i;
            lo = f64::NEG_INFINITY;
            hi = f64::INFINITY
        }
    }
    n
}

/// The exact least and greatest value of the curve over the times [t0, t1]: its ends and its extremes.
fn range(c: &C, t0: f64, t1: f64) -> (f64, f64) {
    let e = |s: f64, j: usize| {
        let r = 1. - s;
        let g = |p: (f64, f64)| if j == 0 { p.0 } else { p.1 };
        r * r * r * g(c[0])
            + 3. * s * r * r * g(c[1])
            + 3. * s * s * r * g(c[2])
            + s * s * s * g(c[3])
    };
    let at = |t: f64, up: bool| {
        if t <= 0. && !up {
            return 0.;
        }
        let (mut a, mut b) = (0f64, 1f64);
        for _ in 0..54 {
            let m = (a + b) * 0.5;
            let x = e(m, 0);
            if x < t || (up && x <= t) {
                a = m
            } else {
                b = m
            }
        }
        if up { b } else { a }
    };
    let (s0, s1) = (at(t0, false), at(t1, true));
    let (a, b, d) = (c[1].1 - c[0].1, c[2].1 - c[1].1, c[3].1 - c[2].1);
    let (qa, qb, qc) = (a - 2. * b + d, 2. * (b - a), a);
    let mut l = e(s0, 1).min(e(s1, 1));
    let mut h = e(s0, 1).max(e(s1, 1));
    let mut see = |s: f64| {
        if s > s0 && s < s1 {
            let v = e(s, 1);
            l = l.min(v);
            h = h.max(v)
        }
    };
    if qa.abs() > 1e-9 {
        let q = qb * qb - 4. * qa * qc;
        if q >= 0. {
            see((-qb + q.sqrt()) / (2. * qa));
            see((-qb - q.sqrt()) / (2. * qa))
        }
    } else if qb != 0. {
        see(-qc / qb)
    }
    (l, h)
}
fn attack() {
    let mut z = 0x9E3779B97F4A7C15u64;
    let mut rnd = || {
        z ^= z << 13;
        z ^= z >> 7;
        z ^= z << 17;
        (z >> 11) as f64 / (1u64 << 53) as f64
    };
    let which = std::env::args().nth(2).unwrap_or_default();
    let seed: u64 = std::env::args()
        .nth(3)
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    for _ in 0..seed * 7 {
        rnd();
    }
    for (name, maxspan, n) in [
        ("tiny", 40f64, 20000usize),
        ("short", 2000f64, 4000),
        ("long", 3e6, 8000),
        ("huge", 1e12, 8000),
    ]
    .into_iter()
    .filter(|x| x.0 == which)
    {
        let (mut mv, mut one, mut bad) = (0usize, 0f64, 0usize);
        for _ in 0..n {
            let span = (2. + rnd() * maxspan) as i64;
            let e = |r: f64| {
                if r < 0.25 {
                    0.
                } else if r < 0.5 {
                    1.
                } else {
                    (r - 0.5) * 2.
                }
            };
            let (x1, x2) = (e(rnd()), e(rnd()));
            let mut a = pt(0, (rnd() * 156. - 144.) as f32);
            let mut b = pt(span, (rnd() * 156. - 144.) as f32);
            a.o = Some(H {
                dx: (x1 * span as f64 * 1.3) as i64,
                dv: ((rnd() - 0.5) * 200.) as f32,
            });
            b.i = Some(H {
                dx: (x2 * span as f64 * 1.3) as i64,
                dv: ((rnd() - 0.5) * 200.) as f32,
            });
            let c = hull(&a, &b, -144., 12.);
            let (mn, mx) = c
                .iter()
                .fold((f64::MAX, f64::MIN), |m, p| (m.0.min(p.1), m.1.max(p.1)));
            let w = mx - mn;
            let r = lane(&[a, b], 16384.);
            mv = mv.max(r.len() - 2);
            if r.windows(2).any(|w| w[0].at >= w[1].at) {
                bad += 1
            }
            let st = if span < 2001 { 1 } else { span / 499 + 1 };
            let mut t = 0;
            while t <= span {
                let d = (lin(&r, t) - exact(&c, t as f64)).abs() - 7.7e-6;
                one = one.max(d / w * 16384.);
                t += st
            }
        }
        println!(
            "{name}: {n} random segments, most points {mv}, times not increasing {bad}, worst error {one:.3} tolerances"
        );
    }
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("attack") {
        attack()
    } else {
        figures()
    }
}
