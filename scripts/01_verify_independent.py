#!/usr/bin/env python3
"""Stage 1: Independent Stdlib-Only Static Hygiene & Computational Geometry Verifier
for mo-430056 (Components of the Complement of a Finite Union of Open Disks on S^2).

Performs two independent checks sharing zero code with Lean 4:
1. Static hygiene audit of lean/mo-430056.lean and lean/OMAStatements/S_mo_430056.lean
   (line/byte counts, SHA-256 digests, declaration counts, zero forbidden tokens).
2. Independent computational replay of the core topological engine:
   - Exhaustive verification of the 16 local brick-wall parity cases (8 even + 8 odd)
     confirming in-degree == out-degree in {0, 1} and zero edge reversals.
   - Exact stereographic projection S^2 \\ {y} <-> C, affine normalization to z_0 = (1, 1/2),
     staggered 2x1 brick-wall boundary cycle extraction, odd left-ray crossing count,
     argument-sum winding number evaluation, and spherical pullback verification across
     6 concrete multi-disk configurations on S^2 (4 separated + 2 connected).
"""
import hashlib
import json
import math
import os
import re
import sys
import time
from datetime import datetime, timezone

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src):
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_static_hygiene(proof_path, stmt_path):
    src = open(proof_path, encoding="utf-8").read()
    clean = strip_lean_comments(src)
    lines = src.splitlines()
    raw_bytes = os.path.getsize(proof_path)

    forbidden_tokens = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern"]
    forbidden_hits = {}
    for tok in forbidden_tokens:
        hits = re.findall(rf"\b{re.escape(tok)}\b", clean)
        if hits:
            forbidden_hits[tok] = len(hits)

    decl_re = re.compile(
        r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|instance)\s+([^\s:(\[{]+)?",
        re.MULTILINE,
    )
    theorems_lemmas = []
    defs = []
    instances = 0
    for m in decl_re.finditer(clean):
        kind, name = m.group(1), m.group(2) or "<anonymous>"
        line_no = clean[:m.start()].count("\n") + 1
        if kind in ("theorem", "lemma"):
            theorems_lemmas.append({"kind": kind, "name": name, "line": line_no})
        elif kind in ("def", "abbrev"):
            defs.append({"kind": kind, "name": name, "line": line_no})
        elif kind == "instance":
            instances += 1

    has_import = "import OMAStatements.S_mo_430056" in clean
    has_target = "theorem OMA.solution : type_of% @OMA.S_mo_430056.main" in clean

    stmt_bytes = os.path.getsize(stmt_path)
    stmt_lines = len(open(stmt_path, encoding="utf-8").read().splitlines())

    return {
        "proof_relpath": os.path.relpath(proof_path, ROOT),
        "statement_relpath": os.path.relpath(stmt_path, ROOT),
        "proof_sha256": sha256_file(proof_path),
        "statement_sha256": sha256_file(stmt_path),
        "lines": len(lines),
        "bytes": raw_bytes,
        "statement_lines": stmt_lines,
        "statement_bytes": stmt_bytes,
        "theorem_and_lemma_count": len(theorems_lemmas),
        "definition_count": len(defs),
        "instance_count": instances,
        "theorems_and_lemmas": theorems_lemmas,
        "definitions": defs,
        "imports_statement_module": has_import,
        "matches_target_signature": has_target,
        "forbidden_token_hits": forbidden_hits,
        "hygiene_passed": (len(forbidden_hits) == 0 and has_import and has_target),
    }


# ---------- Exact Brick-Wall Local Vertex Parity Audit ----------

def dir_edge_predicate(S_set, p, q):
    """Exact mirror of `dirEdge` in mo-430056.lean (lines 392-400)."""
    u, v = p
    if q == (u + 1, v):
        return (((u - (v % 2)) // 2, v) in S_set) and (((u - ((v - 1) % 2)) // 2, v - 1) not in S_set)
    if q == (u - 1, v):
        return (((u - 1 - ((v - 1) % 2)) // 2, v - 1) in S_set) and (((u - 1 - (v % 2)) // 2, v) not in S_set)
    if q == (u, v + 1):
        return ((u + v) % 2 == 0) and ((((u - (v % 2)) // 2 - 1, v) in S_set) and (((u - (v % 2)) // 2, v) not in S_set))
    if q == (u, v - 1):
        return ((u + v) % 2 == 1) and ((((u - ((v - 1) % 2)) // 2, v - 1) in S_set) and (((u - ((v - 1) % 2)) // 2 - 1, v - 1) not in S_set))
    return False


def audit_brick_wall_local_parity():
    """Verify all 16 local brick-membership configurations (8 even-parity + 8 odd-parity vertices)."""
    cases_checked = 0
    for u, v, parity in [(0, 0, 0), (1, 0, 1)]:
        # Three incident bricks around (u, v)
        if parity == 0:
            bricks = [
                ((u - (v % 2)) // 2, v),
                ((u - (v % 2)) // 2 - 1, v),
                ((u - ((v - 1) % 2)) // 2, v - 1),
            ]
        else:
            bricks = [
                ((u - (v % 2)) // 2, v),
                ((u - ((v - 1) % 2)) // 2 - 1, v - 1),
                ((u - ((v - 1) % 2)) // 2, v - 1),
            ]
        nbrs = [(u + 1, v), (u - 1, v), (u, v + 1), (u, v - 1)]
        for mask in range(8):
            S_set = {bricks[i] for i in range(3) if (mask >> i) & 1}
            out_nbrs = [q for q in nbrs if dir_edge_predicate(S_set, (u, v), q)]
            in_nbrs = [r for r in nbrs if dir_edge_predicate(S_set, r, (u, v))]
            assert len(out_nbrs) == len(in_nbrs) and len(out_nbrs) in (0, 1), (
                f"Parity failure at ({u},{v}), mask={mask}: in={in_nbrs}, out={out_nbrs}"
            )
            for q in out_nbrs:
                assert not dir_edge_predicate(S_set, q, (u, v)), "Reverse edge exists!"
            cases_checked += 1
    return {"local_cases_checked": cases_checked, "all_deg_in_0_1_and_no_reversals": True}


# ---------- Spherical Geometry & Brick-Wall Separation Engine ----------

def norm3(v):
    return math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2])


def unit3(v):
    n = norm3(v)
    return (v[0] / n, v[1] / n, v[2] / n)


def dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross3(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def sphere_dist(p, q):
    c = max(-1.0, min(1.0, dot3(p, q)))
    return math.acos(c)


class StereographicChart:
    """Stereographic projection S^2 \\ {y} <-> C matching stereographic' 2 y."""

    def __init__(self, y):
        self.y = unit3(y)
        # Orthonormal basis (e1, e2) of y^perp
        ref = (1.0, 0.0, 0.0) if abs(self.y[0]) < 0.9 else (0.0, 1.0, 0.0)
        e1 = cross3(self.y, ref)
        self.e1 = unit3(e1)
        self.e2 = unit3(cross3(self.y, self.e1))

    def to_c(self, p):
        denom = 1.0 - dot3(p, self.y)
        assert denom > 1e-12, "Cannot project pole y"
        s = 2.0 / denom
        return complex(s * dot3(p, self.e1), s * dot3(p, self.e2))

    def from_c(self, z):
        x, y = z.real, z.imag
        r2 = x * x + y * y
        denom = r2 + 4.0
        a = 4.0 * x / denom
        b = 4.0 * y / denom
        c = (r2 - 4.0) / denom
        return (
            a * self.e1[0] + b * self.e2[0] + c * self.y[0],
            a * self.e1[1] + b * self.e2[1] + c * self.y[1],
            a * self.e1[2] + b * self.e2[2] + c * self.y[2],
        )


def in_open_union(p, caps):
    """p lies in U = union of open spherical caps {q in S^2 : d_S2(q, c_i) < r_i}."""
    for center, rad in caps:
        if sphere_dist(p, center) < rad - 1e-12:
            return True
    return False


def crosses_left_ray(p, q):
    return p[0] == q[0] and p[0] < 1 and ((p[1] == 0 and q[1] == 1) or (p[1] == 1 and q[1] == 0))


def winding_number_arg_sum(L, z):
    """Exact mirror of W(z) and w(z) in gridCycle_winding_separates."""
    n = len(L)
    total = 0.0
    for i in range(n):
        vi = complex(L[i][0], L[i][1])
        vn = complex(L[(i + 1) % n][0], L[(i + 1) % n][1])
        ratio = (vn - z) / (vi - z)
        total += math.atan2(ratio.imag, ratio.real)
    w = math.floor(total / (2.0 * math.pi) + 0.5)
    err = abs(total - w * 2.0 * math.pi)
    assert err < 1e-7, f"Winding sum not a 2pi-multiple: err={err}"
    return w


def extract_brick_wall_cycle(F1_pts, F2_pts, is_in_K1_plane=None):
    """Runs the exact staggered 2x1 brick-wall cycle construction from brick_wall_cycle_exists."""
    # Verify minimum separation >= 10
    min_d = min(abs(p - q) for p in F1_pts for q in F2_pts)
    assert min_d >= 9.999, f"Separation too small: {min_d}"

    # Build brick set S: bricks whose center is within l_inf distance <= 2 of some point in F1
    # First seed from F1_pts, then flood-fill candidate bricks testing continuous K1 membership on a 5x5 subgrid
    # of the l_inf-radius-2 neighborhood around each brick center.
    S = set()
    for z in F1_pts:
        j_min = math.floor(z.imag - 2.5) - 1
        j_max = math.ceil(z.imag + 1.5) + 1
        for j in range(j_min, j_max + 1):
            cy = j + 0.5
            if abs(z.imag - cy) > 2.0 + 1e-12:
                continue
            parity = j % 2
            i_min = math.floor((z.real - 3.0 - parity) / 2.0) - 1
            i_max = math.ceil((z.real + 1.0 - parity) / 2.0) + 1
            for i in range(i_min, i_max + 1):
                cx = 2 * i + parity + 1
                if abs(z.real - cx) <= 2.0 + 1e-12:
                    S.add((i, j))

    if is_in_K1_plane is not None:
        # Check immediate neighborhood bricks for any continuous K1 point within l_inf <= 2 of center
        frontier = set(S)
        checked = set(S)
        while frontier:
            bi, bj = frontier.pop()
            for di in (-2, -1, 0, 1, 2):
                for dj in (-2, -1, 0, 1, 2):
                    nb = (bi + di, bj + dj)
                    if nb in checked:
                        continue
                    checked.add(nb)
                    cx = 2 * nb[0] + (nb[1] % 2) + 1
                    cy = nb[1] + 0.5
                    hit = False
                    for sx in (-2.0, -1.0, 0.0, 1.0, 2.0):
                        for sy in (-2.0, -1.0, 0.0, 1.0, 2.0):
                            if is_in_K1_plane(complex(cx + sx, cy + sy)):
                                hit = True
                                break
                        if hit:
                            break
                    if hit:
                        S.add(nb)
                        frontier.add(nb)

    assert (0, 0) in S, "(0, 0) must be in S since z_0 = (1, 1/2) in F1"

    # Build directed boundary bijection next_step
    V_bound = set()
    for (bi, bj) in S:
        for u in range(2 * bi, 2 * bi + 4):
            for v in (bj, bj + 1):
                V_bound.add((u, v))

    next_step = {}
    prev_step = {}
    for p in V_bound:
        u, v = p
        outs = [q for q in ((u + 1, v), (u - 1, v), (u, v + 1), (u, v - 1)) if dir_edge_predicate(S, p, q)]
        ins = [r for r in ((u + 1, v), (u - 1, v), (u, v + 1), (u, v - 1)) if dir_edge_predicate(S, r, p)]
        assert len(outs) == len(ins) and len(outs) in (0, 1)
        if len(outs) == 1:
            next_step[p] = outs[0]
            prev_step[p] = ins[0]

    # Verify bijection & no 1- or 2-cycles
    for p, q in next_step.items():
        assert q in next_step
        assert prev_step[q] == p
        assert q != p and next_step[q] != p

    # Total left-ray crossings must be odd
    total_crossings = sum(1 for p, q in next_step.items() if crosses_left_ray(p, q))
    assert total_crossings % 2 == 1, f"Total crossings not odd: {total_crossings}"

    # Decompose into disjoint simple cycles
    unvisited = set(next_step.keys())
    cycles = []
    while unvisited:
        start = min(unvisited)
        cyc = []
        cur = start
        while cur in unvisited:
            unvisited.remove(cur)
            cyc.append(cur)
            cur = next_step[cur]
        assert cur == start and len(cyc) >= 3
        cycles.append(cyc)

    # Find cycle with odd left-ray crossings
    odd_cycles = []
    for cyc in cycles:
        n = len(cyc)
        c_cnt = sum(1 for i in range(n) if crosses_left_ray(cyc[i], cyc[(i + 1) % n]))
        if c_cnt % 2 == 1:
            odd_cycles.append((cyc, c_cnt))
    assert len(odd_cycles) >= 1, "No cycle with odd left-ray crossings found!"
    L, L_crossings = odd_cycles[0]

    # Verify Jordan grid-cycle invariants
    assert len(L) >= 3 and len(L) == len(set(L))
    for i in range(len(L)):
        p, q = L[i], L[(i + 1) % len(L)]
        assert abs(p[0] - q[0]) + abs(p[1] - q[1]) == 1

    return {
        "bricks_count": len(S),
        "boundary_vertices": len(next_step),
        "total_cycles": len(cycles),
        "total_left_ray_crossings": total_crossings,
        "selected_cycle_length": len(L),
        "selected_cycle_crossings": L_crossings,
        "cycle": L,
    }


def sample_sphere_complement_components(caps, x, y, n_lat=28, n_lon=56):
    """Build a dense spherical grid of U^c, find connected components via BFS on spherical adjacency."""
    pts = [x, y]
    for i in range(1, n_lat):
        theta = math.pi * i / n_lat
        st, ct = math.sin(theta), math.cos(theta)
        for j in range(n_lon):
            phi = 2.0 * math.pi * j / n_lon
            p = (st * math.cos(phi), st * math.sin(phi), ct)
            if not in_open_union(p, caps):
                pts.append(p)
    # Connect two points of U^c if the geodesic segment between them (checked at 7 substeps) stays in U^c
    # and spherical distance <= threshold
    step_thr = 2.0 * math.pi / n_lon * 1.65
    n = len(pts)
    adj = [[] for _ in range(n)]
    for i in range(n):
        pi = pts[i]
        for j in range(i + 1, n):
            pj = pts[j]
            d = sphere_dist(pi, pj)
            if d <= step_thr:
                # Check midpoint samples stay outside U
                ok = True
                for k in range(1, 6):
                    t = k / 6.0
                    mid = unit3(((1 - t) * pi[0] + t * pj[0],
                                 (1 - t) * pi[1] + t * pj[1],
                                 (1 - t) * pi[2] + t * pj[2]))
                    if in_open_union(mid, caps):
                        ok = False
                        break
                if ok:
                    adj[i].append(j)
                    adj[j].append(i)

    # BFS from x (index 0)
    visited = {0}
    queue = [0]
    parent = {0: -1}
    while queue:
        u = queue.pop(0)
        for v in adj[u]:
            if v not in visited:
                visited.add(v)
                parent[v] = u
                queue.append(v)

    if 1 in visited:
        # Reconstruct path x -> y in U^c
        path = []
        cur = 1
        while cur != -1:
            path.append(pts[cur])
            cur = parent[cur]
        path.reverse()
        return True, pts, visited, path
    else:
        K1 = [pts[i] for i in visited]
        K2 = [pts[i] for i in range(n) if i not in visited]
        return False, pts, visited, (K1, K2)


def run_configuration_suite():
    """Test 6 concrete finite unions of open spherical disks on S^2."""
    # Helper to create caps along a great circle
    def eq_caps(m, rad, lat=0.0):
        out = []
        for k in range(m):
            phi = 2.0 * math.pi * k / m
            c = unit3((math.cos(lat) * math.cos(phi), math.cos(lat) * math.sin(phi), math.sin(lat)))
            out.append((c, rad))
        return out

    # Helper to tilt a cap list around Y axis
    def tilt(caps, angle):
        ca, sa = math.cos(angle), math.sin(angle)
        return [((c[0] * ca + c[2] * sa, c[1], -c[0] * sa + c[2] * ca), r) for c, r in caps]

    N_pole = (0.0, 0.0, 1.0)
    S_pole = (0.0, 0.0, -1.0)

    tilt_axis = (math.sin(0.61), 0.0, math.cos(0.61))
    configs = [
        {
            "name": "equatorial_4cap_belt",
            "description": "4 overlapping open spherical caps along the equator separating N and S poles",
            "caps": eq_caps(4, 0.95, 0.0),
            "x": N_pole,
            "y": S_pole,
            "expected_same_component": False,
            "in_K1": lambda p, caps: (not in_open_union(p, caps)) and p[2] > 0.0,
        },
        {
            "name": "tilted_6cap_ring",
            "description": "6 overlapping open spherical caps on a 35-deg tilted great circle",
            "caps": tilt(eq_caps(6, 0.68, 0.0), 0.61),
            "x": unit3((0.5, 0.1, 0.86)),
            "y": unit3((-0.45, -0.2, -0.87)),
            "expected_same_component": False,
            "in_K1": lambda p, caps: (not in_open_union(p, caps)) and dot3(p, tilt_axis) > 0.0,
        },
        {
            "name": "nested_double_ring_10caps",
            "description": "Two concentric belts (5 northern + 5 southern caps) with an equatorial island in U^c",
            "caps": eq_caps(5, 0.56, 0.68) + eq_caps(5, 0.56, -0.68),
            "x": N_pole,
            "y": S_pole,
            "expected_same_component": False,
            "in_K1": lambda p, caps: (not in_open_union(p, caps)) and p[2] > math.sin(0.68),
        },
        {
            "name": "three_component_middle_to_north",
            "description": "Same two-belt 10-cap union testing separation between equatorial island and North Pole",
            "caps": eq_caps(5, 0.56, 0.68) + eq_caps(5, 0.56, -0.68),
            "x": (1.0, 0.0, 0.0),
            "y": N_pole,
            "expected_same_component": False,
            "in_K1": lambda p, caps: (not in_open_union(p, caps)) and abs(p[2]) < math.sin(0.68),
        },
        {
            "name": "broken_ring_3caps_gap",
            "description": "3 equatorial caps leaving an open corridor connecting N and S poles in U^c",
            "caps": [
                (unit3((1.0, 0.0, 0.0)), 0.72),
                (unit3((0.0, 1.0, 0.0)), 0.72),
                (unit3((0.0, -1.0, 0.0)), 0.72),
            ],
            "x": N_pole,
            "y": S_pole,
            "expected_same_component": True,
        },
        {
            "name": "two_disjoint_caps",
            "description": "2 disjoint open caps on opposite flanks; complement U^c is connected",
            "caps": [
                (unit3((1.0, 0.0, 0.0)), 0.60),
                (unit3((-1.0, 0.0, 0.0)), 0.60),
            ],
            "x": N_pole,
            "y": S_pole,
            "expected_same_component": True,
        },
    ]

    results = []
    max_stereo_roundtrip_err = 0.0
    for cfg in configs:
        caps = cfg["caps"]
        x, y = cfg["x"], cfg["y"]
        assert not in_open_union(x, caps) and not in_open_union(y, caps)
        same_comp, pts, visited, payload = sample_sphere_complement_components(caps, x, y)
        assert same_comp == cfg["expected_same_component"], (
            f"Config {cfg['name']} expected same_comp={cfg['expected_same_component']}, got {same_comp}"
        )

        rec = {
            "name": cfg["name"],
            "description": cfg["description"],
            "num_disks": len(caps),
            "expected_same_component": cfg["expected_same_component"],
            "observed_same_component": same_comp,
            "sampled_complement_points": len(pts),
        }

        if same_comp:
            path = payload
            # Verify entire polygonal geodesic path stays outside U
            for i in range(len(path) - 1):
                for k in range(11):
                    t = k / 10.0
                    p = unit3(((1 - t) * path[i][0] + t * path[i + 1][0],
                               (1 - t) * path[i][1] + t * path[i + 1][1],
                               (1 - t) * path[i][2] + t * path[i + 1][2]))
                    assert not in_open_union(p, caps)
            rec["witness_type"] = "connecting_path_in_U_compl"
            rec["path_vertices"] = len(path)
        else:
            K1, K2 = payload
            in_K1_sphere = cfg["in_K1"]
            # Confirm 100% agreement between BFS component discovery and exact K1 predicate
            for p in K1:
                assert in_K1_sphere(p, caps), f"BFS/analytic K1 mismatch on {cfg['name']}"
            for p in K2:
                assert not in_K1_sphere(p, caps), f"BFS/analytic K2 mismatch on {cfg['name']}"

            chart = StereographicChart(y)
            # Round-trip accuracy check
            for p in K1[:25]:
                p2 = chart.from_c(chart.to_c(p))
                max_stereo_roundtrip_err = max(max_stereo_roundtrip_err, norm3((p[0] - p2[0], p[1] - p2[1], p[2] - p2[2])))

            F1_raw = [chart.to_c(p) for p in K1]
            F2_raw = [chart.to_c(p) for p in K2 if norm3((p[0] - y[0], p[1] - y[1], p[2] - y[2])) > 1e-9]
            delta = min(abs(a - b) for a in F1_raw for b in F2_raw)
            assert delta > 0
            # Conservative factor 0.85 accounts for finite-mesh boundary overestimate vs continuous infimum delta
            c_scale = 10.0 / (0.85 * delta)
            phi_x = chart.to_c(x)
            z0 = complex(1.0, 0.5)

            def psi(z):
                return c_scale * (z - phi_x) + z0

            def psi_inv(z):
                return (z - z0) / c_scale + phi_x

            def is_in_K1_plane(z):
                return in_K1_sphere(chart.from_c(psi_inv(z)), caps)

            F1 = [psi(z) for z in F1_raw]
            F2 = [psi(z) for z in F2_raw]

            bw = extract_brick_wall_cycle(F1, F2, is_in_K1_plane=is_in_K1_plane)
            L = bw["cycle"]

            # Winding number checks
            w_z0 = winding_number_arg_sum(L, z0)
            assert w_z0 != 0 and (w_z0 % 2 != 0), f"Expected odd nonzero winding number at z0, got {w_z0}"
            max_v = max(abs(complex(u, v)) for u, v in L)
            w_far = winding_number_arg_sum(L, complex(max_v + 50.0, 0.25))
            assert w_far == 0, f"Expected 0 winding number at far point, got {w_far}"

            # Pull Jordan cycle back to S^2 and verify every sampled edge point lies strictly in U!
            nL = len(L)
            sphere_pts_checked = 0
            for i in range(nL):
                p0 = complex(L[i][0], L[i][1])
                p1 = complex(L[(i + 1) % nL][0], L[(i + 1) % nL][1])
                for k in range(5):
                    t = k / 5.0
                    z = (1.0 - t) * p0 + t * p1
                    s_pt = chart.from_c(psi_inv(z))
                    assert in_open_union(s_pt, caps), (
                        f"Pullback curve left U on config {cfg['name']} at edge {i}, t={t}"
                    )
                    sphere_pts_checked += 1

            rec.update({
                "witness_type": "separating_jordan_curve_in_U",
                "K1_samples": len(K1),
                "K2_samples": len(K2),
                "planar_separation_delta": round(delta, 6),
                "affine_scale_c": round(c_scale, 4),
                "bricks_count": bw["bricks_count"],
                "boundary_vertices": bw["boundary_vertices"],
                "boundary_cycles": bw["total_cycles"],
                "total_left_ray_crossings": bw["total_left_ray_crossings"],
                "selected_cycle_length": bw["selected_cycle_length"],
                "selected_cycle_crossings": bw["selected_cycle_crossings"],
                "winding_at_x": w_z0,
                "winding_at_y_far": w_far,
                "sphere_pullback_points_verified_in_U": sphere_pts_checked,
            })

        results.append(rec)

    return {
        "configurations_tested": len(results),
        "separated_configurations": sum(1 for r in results if not r["expected_same_component"]),
        "connected_configurations": sum(1 for r in results if r["expected_same_component"]),
        "all_configurations_passed": True,
        "max_stereographic_roundtrip_error": max_stereo_roundtrip_err,
        "results": results,
    }


def main():
    t0 = time.perf_counter()
    proof_arg = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "lean", "mo-430056.lean")
    out_arg = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, "reports", "verification_report.json")
    proof_path = os.path.abspath(proof_arg)
    stmt_path = os.path.join(ROOT, "lean", "OMAStatements", "S_mo_430056.lean")

    hygiene = audit_static_hygiene(proof_path, stmt_path)
    assert hygiene["hygiene_passed"], f"Static hygiene failed: {hygiene['forbidden_token_hits']}"

    t_parity0 = time.perf_counter()
    local_parity = audit_brick_wall_local_parity()
    t_parity1 = time.perf_counter()

    t_geo0 = time.perf_counter()
    geo_suite = run_configuration_suite()
    t_geo1 = time.perf_counter()

    elapsed = round(time.perf_counter() - t0, 4)
    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-430056",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "local_brick_wall_parity_audit": {
            **local_parity,
            "elapsed_sec": round(t_parity1 - t_parity0, 5),
        },
        "computational_geometry_replay": {
            **geo_suite,
            "elapsed_sec": round(t_geo1 - t_geo0, 4),
        },
        "total_elapsed_sec": elapsed,
        "all_checks_passed": True,
    }

    os.makedirs(os.path.dirname(os.path.abspath(out_arg)), exist_ok=True)
    with open(out_arg, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"[STAGE 1 OK] Verified {hygiene['lines']} lines ({hygiene['bytes']} bytes), "
          f"SHA-256={hygiene['proof_sha256'][:16]}..., "
          f"16/16 local parity cases, {geo_suite['configurations_tested']}/6 S^2 disk configs in {elapsed}s.")


if __name__ == "__main__":
    main()
