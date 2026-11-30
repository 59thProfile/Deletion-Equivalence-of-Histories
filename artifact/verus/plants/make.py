import sys, os
D=os.path.dirname(os.path.abspath(__file__)); R=os.path.dirname(D)
P=[
("pk_p1_nodedup","polyk.rs","    if u.len() == 0 { dd(d) } else { dd(pre_dnf(back_dd(u.drop_first(), d), u[0])) }","    if u.len() == 0 { d } else { pre_dnf(back_dd(u.drop_first(), d), u[0]) }"),
("pk_p2_bound2n","polyk.rs","    ensures d.len() <= cnt(n, k), cnt(n, k) <= pw(2 * n + 1, k),","    ensures d.len() <= cnt(n, k), cnt(n, k) <= pw(2 * n, k),"),
("pk_p3_bcells_drop3","polyk.rs","    seq![y.a, y.b, if z.a == y.a || z.a == y.b { z.b } else { z.a }]","    seq![y.a, y.b, y.b]"),
("pk_p4_Bwidth2","polyk.rs","        wf_dnf(bad_dnf(y, z, n), n, 3),","        wf_dnf(bad_dnf(y, z, n), n, 2),"),
("pk_p5_noskip","polyk.rs","    if u.len() == 0 { eval_dnf(d, s) } else { reach(s, u.drop_first(), d) || reach(apply(u[0], s), u.drop_first(), d) }","    if u.len() == 0 { eval_dnf(d, s) } else { reach(apply(u[0], s), u.drop_first(), d) }"),
("pk_p6_cover_droppin","polyk.rs","seq![(Option::None, Option::Some(false))] } else if g1 { seq![(Option::None, Option::Some(true))] }","seq![] } else if g1 { seq![(Option::None, Option::Some(true))] }"),
("cl_p1_noW","closure.rs","    requires fp_ok(sq, k), f_ok(f, k, d), w_crit(f, k, d), in_d(p, w, d),","    requires fp_ok(sq, k), f_ok(f, k, d), in_d(p, w, d),"),
("cl_p2_Wplus1","closure.rs","    ldom(pi, k) && pi.dom.len() <= al.dom.len() && lin(pi, x)","    ldom(pi, k) && pi.dom.len() <= al.dom.len() + 1 && lin(pi, x)"),
("cl_p3_noskip","closure.rs","    |s: State| p(s) || p(apply(sq, f, s))","    |s: State| p(apply(sq, f, s))"),
("cl_p4_and_is_W","closure.rs","    ensures !w_crit(and_f(), 3, 2),","    ensures w_crit(and_f(), 3, 2),"),
("cl_p5_onlyif_noclosed","closure.rs","    requires fp_ok(sq, k), f_ok(f, k, d), closed_all(sq, f, d),","    requires fp_ok(sq, k), f_ok(f, k, d),"),
("cl_p6_W_includes_empty_only","closure.rs","ldom(al, k) && 0 < al.dom.len() < k && lvalid(x, k, d)","ldom(al, k) && 0 < al.dom.len() < 1 && lvalid(x, k, d)"),
("bb_p1_nochecks","bubble.rs","        checks(g, s0, a, y, b) && bubble(g, s0, a + b, h2.drop_last())","        bubble(g, s0, a + b, h2.drop_last())"),
("bb_p2_prefix_a_only","bubble.rs","    forall|t: int| 0 <= t < b.len() ==> !#[trigger] reach(g, s0, a + b.take(t), y, b[t])","    forall|t: int| 0 <= t < b.len() ==> !#[trigger] reach(g, s0, a, y, b[t])"),
("bb_p3_nodup_dropped","bubble.rs","    h1.no_duplicates() && h2.no_duplicates() && h1.len() == h2.len()","    h1.len() == h2.len()"),
("bb_p4_wrongB","bubble.rs","pub open spec fn bad<S>(g: spec_fn(int) -> spec_fn(S) -> S, y: int, z: int, x: S) -> bool { g(z)(g(y)(x)) != g(y)(g(z)(x)) }","pub open spec fn bad<S>(g: spec_fn(int) -> spec_fn(S) -> S, y: int, z: int, x: S) -> bool { g(z)(g(y)(x)) != g(z)(x) }"),
("bb_p5_last_of_h1","bubble.rs","        let y = h2.last();\n        let i = idx(h1, y);\n        let a = h1.take(i);\n        let b = h1.skip(i + 1);\n        checks","        let y = h2.first();\n        let i = idx(h1, y);\n        let a = h1.take(i);\n        let b = h1.skip(i + 1);\n        checks"),
]
for name,src,old,new in P:
    s=open(os.path.join(R,src)).read()
    c=s.count(old)
    if c!=1: print("PLANT-MISS",name,c); continue
    t=s.replace(old,new)
    assert t!=s
    open(os.path.join(D,name+".rs"),"w").write(t)
    print("planted",name)
