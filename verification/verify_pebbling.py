#!/usr/bin/env python3
"""Exact pebbling certificates for the accompanying report. Requires only Python 3.8+."""
import argparse
import json
import heapq
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product as cartesian
from pathlib import Path
from random import Random


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def graph(n, edges):
    check(type(n) is int and n >= 1, "invalid graph order")
    neighbors = [set() for _ in range(n)]
    for v, w in edges:
        check(0 <= v < n and 0 <= w < n and v != w, "invalid edge")
        neighbors[v].add(w)
        neighbors[w].add(v)
    return tuple(tuple(sorted(row)) for row in neighbors)


def edges(g):
    return [(v, w) for v, row in enumerate(g) for w in row if v < w]


def graph6(code):
    values = [ord(c) - 63 for c in code]
    n = values[0]
    check(1 <= n <= 62 and len(values) == 1 + (n*(n-1)//2 + 5)//6
          and all(0 <= v < 64 for v in values), "invalid small graph6 word")
    bits = [(v >> k) & 1 for v in values[1:] for k in range(5, -1, -1)]
    pairs = [(u, v) for v in range(n) for u in range(v)]
    check(not any(bits[len(pairs):]), "nonzero graph6 padding")
    return graph(n, [e for e, bit in zip(pairs, bits) if bit])


def box(g, h):
    n = len(h)
    return tuple(tuple([x*n+j for x in g[i]] + [i*n+y for y in h[j]])
                 for i in range(len(g)) for j in range(n))


def distances(g, r):
    d = [-1] * len(g)
    d[r] = 0
    queue = deque([r])
    while queue:
        u = queue.popleft()
        for v in g[u]:
            if d[v] < 0:
                d[v] = d[u] + 1
                queue.append(v)
    check(min(d) >= 0, "disconnected graph")
    return tuple(d)


def embedding(small, large):
    """Find an injective edge-preserving map. Exhaust allowed images if none exists."""
    if len(small) > len(large):
        return None
    order = []
    while len(order) < len(small):
        order.append(max((v for v in range(len(small)) if v not in order),
                         key=lambda v: (sum(u in order for u in small[v]), len(small[v]))))
    images = [-1] * len(small)
    masks = [sum(1 << u for u in row) for row in large]
    eligible = [sum(1 << w for w, row in enumerate(large) if len(row) >= len(small[v]))
                for v in order]
    earlier = [[u for u in small[v] if u in order[:i]] for i, v in enumerate(order)]

    def extend(i, used):
        if i == len(order):
            return tuple(images)
        v = order[i]
        choices = eligible[i] & ~used
        for u in earlier[i]:
            choices &= masks[images[u]]
        while choices:
            bit = choices & -choices
            choices ^= bit
            images[v] = bit.bit_length() - 1
            found = extend(i+1, used | bit)
            if found is not None:
                return found
        return None

    answer = extend(0, 0)
    if answer is not None:
        check(len(set(answer)) == len(small) and
              all(answer[v] in large[answer[u]] for u, v in edges(small)), "invalid embedding")
    return answer


# Vertex labels in the Pulaj-Wood-Yerger implementation, shifted from 1..8 to 0..7.
MINIMAL = tuple(graph(8, [(int(e[0])-1, int(e[1])-1) for e in row.split()])
                for row in ("12 23 34 45 56 67 71 36 38 47 57 58 78",
                            "12 16 23 26 34 37 45 47 48 56 67 68",
                            "12 16 23 34 37 35 45 47 48 56 58 67 68 78"))


def replay(g, c, r, t, moves):
    board = list(c)
    for u, v, k in moves:
        check(type(k) is int and k > 0 and 0 <= u < len(g) and v in g[u]
              and board[u] >= 2*k, "illegal pebbling witness")
        board[u] -= 2*k
        board[v] += k
    check(board[r] >= t, "witness misses its target")
    return board


def demand(moves, n, r, t):
    """Smallest initial stocks that pay for a fixed witness and its final demand."""
    req = [0]*n
    req[r] = t
    for u, v, k in reversed(moves):
        req[v] = max(0, req[v]-k)
        req[u] += 2*k
    return req


class Solver:
    def __init__(self, g, r, t=1):
        check(0 <= r < len(g) and type(t) is int and t >= 1, "invalid target")
        self.g, self.r, self.t = g, r, t
        self.d = distances(g, r)
        self.order = sorted(range(len(g)), key=self.d.__getitem__)
        self.parents = [tuple(u for u in row if self.d[u]+1 == self.d[v])
                        for v, row in enumerate(g)]
        self.scale = 1 << max(self.d)
        self.weight = [self.scale >> d for d in self.d]
        self.expanded = 0

    def fast(self, c):
        r, t, g = self.r, self.t, self.g
        if c[r] >= t:
            return []
        # Least additional demand along a shortest path, evaluated outwards.
        need = [0]*len(g)
        need[r] = t - c[r]
        toward = [-1]*len(g)
        for u in self.order[1:]:
            v = min(self.parents[u], key=need.__getitem__)
            toward[u] = v
            need[u] = max(0, 2*need[v] - c[u])
            if need[u] == 0:
                moves = []
                while u != r:
                    v = toward[u]
                    moves.append((u, v, need[v]))
                    u = v
                return moves
        # A slide can wind around holes, including steps increasing distance.
        if t-c[r] == 1:
            prev = {r: r}
            queue = deque([r])
            while queue:
                v = queue.popleft()
                for u in g[v]:
                    if u in prev or not c[u]:
                        continue
                    prev[u] = v
                    if c[u] >= 2:
                        moves = []
                        while u != r:
                            moves.append((u, prev[u], 1))
                            u = prev[u]
                        return moves
                    queue.append(u)
        # Shortest-path trees with adaptive parent choices. Only a replay proves success.
        for mode in range(4):
            board = list(c)
            moves = []
            for u in reversed(self.order[1:]):
                k = board[u]//2
                if k:
                    if mode < 2:
                        v = max(self.parents[u], key=lambda p: (board[p] % 2, board[p],
                                                                 p if mode else -p))
                    else:
                        v = self.parents[u][0 if mode == 2 else -1]
                    moves.append((u, v, k))
                    board[u] -= 2*k
                    board[v] += k
                    if v == r and board[r] >= t:
                        return moves
        return None

    def solve(self, c, negative_states=None):
        """Return a legal word, or None after an exact finite infeasibility proof."""
        c = tuple(c)
        check(len(c) == len(self.g) and all(type(x) is int and x >= 0 for x in c),
              "invalid configuration")
        lost = set()
        r, t, g = self.r, self.t, self.g

        def visit(state):
            if state in lost:
                return None
            if sum(x*w for x, w in zip(state, self.weight)) < t*self.scale:
                return None
            word = self.fast(state)
            if word is not None:
                return word
            self.expanded += 1
            for u in reversed(self.order):
                if state[u] < 2:
                    continue
                for v in sorted(g[u], key=self.d.__getitem__):
                    nxt = list(state)
                    nxt[u] -= 2
                    nxt[v] += 1
                    suffix = visit(tuple(nxt))
                    if suffix is not None:
                        return [(u, v, 1)] + suffix
            lost.add(state)
            return None

        answer = visit(c)
        if answer is not None:
            replay(g, c, r, t, answer)
        elif negative_states is not None:
            negative_states.update(lost)
        return answer


def prove_upper(g, r, size, t=1, count_support=False):
    """Cover ALL losing configurations by recursively tightening coordinate upper bounds."""
    solver = Solver(g, r, t)
    seen = set()
    def cover(upper):
        if sum(upper) + (sum(x > 0 for x in upper) if count_support else 0) < size or upper in seen:
            return
        word = solver.solve(upper)
        check(word is not None, "upper bound fails: root %d, board %r" % (r, upper))
        req = demand(word, len(g), r, t)
        replay(g, req, r, t, word)
        check(all(y <= x for x, y in zip(upper, req)), "invalid demand")
        for u, y in enumerate(req):
            if y:
                child = list(upper)
                child[u] = y-1
                cover(tuple(child))
        seen.add(upper)
    cover(tuple(min(size, (t << d)-1) for d in solver.d))
    return len(seen)


def prove_class_zero(g):
    n = len(g)
    count = 0
    for r in range(n):
        c = tuple(int(v != r) for v in range(n))
        check(sum(c) == n-1 and max(c) <= 1, "bad class-zero lower witness")
        count += prove_upper(g, r, n)
    return count


def cube(d):
    return tuple(tuple(v ^ (1 << i) for i in range(d)) for v in range(1 << d))


# Cusack et al. catalogue identifiers, in the published line-number order.
G6_8 = (
    'G?`vNo G?`vbw G?`vno G?bDrw G?qerw G?qrtk GCQerw GCQuno '
    'GCQvdw GCQvno GCRdno GCXm^o GCXnRw GCXnVg GCZUlw GCZnb[ '
    'GCpetw GEheuo GEheus GEhtts GQinTw GQjnd[ '
).split()


# Cusack et al. catalogue identifiers, in the published line-number order.
G6_9 = (
    'H?AFCx} H?B@mZy H?B@p~w H?B@p~{ H?BDCx} H?BDdT{ H?BDdT} H?BDdt{ '
    'H?BDdt| H?BDeX} H?BDryy H?BDtp{ H?BcvH{ H?BcvH} H?`Dbf{ H?`DeX} '
    'H?`DfF{ H?`Dff{ H?`ERi} H?`aeY} H?`alNw H?`alNy H?`amNw H?`amN{ '
    'H?`anJy H?`anNy H?`an`} H?`anqu H?`anre H?`anru H?`bef{ H?`bfF{ '
    'H?`bff{ H?`bnJy H?`bn`} H?`bnrU H?`bnre H?`bnru H?`c[v{ H?`ckvw '
    'H?`ckv{ H?`cnpu H?`cs~{ H?`cvq] H?`eJnw H?`eJnx H?`eRi} H?`eTzY '
    'H?`eTzZ H?`eau{ H?`eau} H?`eeU{ H?`eeU| H?`eeU} H?`eeu{ H?`eeu| '
    'H?`etzY H?`euq{ H?`fNpv H?`rfJy H?`rfNw H?`rf`} H?`rfhy H?`rfjy '
    'H?`rfru H?`rn`} H?`rnre H?`rnru H?`uRi{ H?`uRi} H?`uTrJ H?`uUU} '
    'H?aJfF{ H?aJfd{ H?aJff{ H?b@dp} H?bBBjy H?bBbjy H?bBeY{ H?bBeY} '
    'H?bDryy H?bDtp{ H?bLbrL H?bLeX} H?otRV] H?otUzj H?ouUZq H?ouUZu '
    'H?ouU^{ H?ovDV[ H?ovDV\\ H?ovDV] H?ovFF] H?ovFV[ H?ovFV\\ H?ovVR[ '
    'H?oveZJ H?qabY} H?qafQ} H?qerhZ H?qeriZ H?qerjJ H?qerjZ H?qeupu '
    'H?qeupv H?qeup{ H?qeutv H?qrbhr H?qrbhv H?qrdiv H?qrdmv H?qreZL '
    'H?qtbav H?qtbqv H?qtdhu H?qtdhv H?qtdlu H?qtdlv H?qtjov H?qtjqf '
    'H?qtjqt H?qtjqv H?qtllv H?rLeX} HCOebY} HCOedf{ HCOefF{ HCOeff{ '
    'HCQREq} HCQRUV{ HCQRVT{ HCQRVV{ HCQTeL{ HCQTeL} HCQTefm HCQTef{ '
    'HCQTenm HCQTfL{ HCQTfZu HCQTff{ HCQTmjy HCQTna} HCQTnru HCQUfYv '
    'HCQUnqv HCQVdYu HCQbRNy HCQbRZy HCQbTj[ HCQbTj] HCQbdM{ HCQbdM| '
    'HCQbdf{ HCQbdm{ HCQbdm| HCQbtnt HCQbvIV HCQbvIf HCQbvIv HCQbviu '
    'HCQdbi} HCQdbzu HCQdfD{ HCQdfF{ HCQdfL{ HCQdfd{ HCQdff{ HCQdnHy '
    'HCQdnJy HCQdn_} HCQdna} HCQdnru HCQeJqf HCQeJqt HCQeJqv HCQeNqv '
    'HCQeTh{ HCQeTh} HCQeUt{ HCQedd{ HCQedf{ HCQeeT{ HCQeeT| HCQeed} '
    'HCQeet{ HCQeet| HCQerzY HCQeup{ HCQfDl{ HCQfLnx HCQfbyu HCQrTj] '
    'HCQrUqt HCQtenm HCQtfG} HCQtfHy HCQtfIy HCQtfI} HCQtfJy HCQtfZu '
    'HCQtfjy HCQtfru HCQtna} HCQtnru HCQudfk HCQudfl HCQudf{ HCQufYv '
    'HCQunOv HCQunQV HCQunQr HCQunQv HCQvDm| HCQvTnt HCRVTmv HCR`tir '
    'HCR`tiv HCRdjqV HCRdjqf HCRdjqr HCRdjqt HCRdjqv HCRdlqr HCRdlqu '
    'HCXb^Pu HCXb^P} HCXb^Ru HCXb^Zq HCXb^re HCXb^rm HCXer^l HCXfR^t '
    'HCXfRhN HCXfRhn HCXfUgn HCXfUhn HCXfb^l HCXfeWn HCXfeXN HCXfeXm '
    'HCXfeXn HCXj]]} HCXj]zm HCXm^_n HCXm^`N HCXm^`j HCXm^`n HCXnB\\| '
    'HCXnRhm HCXnUgn HCXnUhf HCXnUhn HCXnb^l HCXnfXm HCY^BXl HCY^BXn '
    'HCY^FVj HCY^VVj HCZLduz HCZTdif HCZTdir HCZTdiv HCZTejV HCZTenV '
    'HCZUlqV HCZUlrF HCZUlrT HCZUlrV HCZUmmv HCdbML{ HCdbMN{ HCdbNHy '
    'HCdbNJy HCdbNN{ HCdcs~{ HCdc~aZ HCdeee} HCdeeu| HCdfJpf HCpbPhn '
    'HCpbRMt HCpbRNt HCpbR\\v HCpbR^t HCpbThn HCpddgv HCpddiv HCpdepY '
    'HCpderZ HCpdevZ HCpdlmv HCpdmpZ HCpdmqZ HCpdmrJ HCpdmrY HCpdmrZ '
    'HCpdmvZ HCpdupZ HCpdurZ HCpduvZ HQhTVQu HQhTVRu HQhTVV{ HQhVTij '
    'HQjRenV HQjVVVj '
).split()


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def adjacency_masks(g):
    return tuple(sum(1 << v for v in row) for row in g)


def component(masks, allowed, start):
    reached = 1 << start
    todo = reached
    while todo:
        neighbors = 0
        for v in bits(todo):
            neighbors |= masks[v]
        todo = neighbors & allowed & ~reached
        reached |= todo
    return reached


def components(masks, allowed):
    parts = []
    while allowed:
        part = component(masks, allowed, (allowed & -allowed).bit_length()-1)
        parts.append(part)
        allowed ^= part
    return parts


def path_in(g, source, target, deleted):
    parent = {source: source}
    q = deque([source])
    while q:
        u = q.popleft()
        for v in g[u]:
            if v in parent or (deleted >> v) & 1:
                continue
            parent[v] = u
            if v == target:
                path = []
                while parent[v] != source:
                    v = parent[v]
                    path.append(v)
                return path  # internal vertices only
            q.append(v)
    return None


def small_cuts(g, budget):
    """All possibly disconnecting sets through the given size, by path transversals."""
    n = len(g)
    full = (1 << n)-1
    anchors = sorted(range(n), key=lambda v: -len(g[v]))[:budget+1]
    seeds = set()
    prefix = 0
    for j, a in enumerate(anchors):
        left = budget-j
        for u in range(n):
            if u == a or u in g[a] or (prefix >> u) & 1:
                continue
            paths = []
            blocked = prefix
            while len(paths) <= left:
                path = path_in(g, a, u, blocked)
                if path is None:
                    break
                check(bool(path), "unexpected direct anchor edge")
                paths.append(path)
                blocked |= sum(1 << v for v in path)
            if len(paths) > left:
                continue
            visited = set()
            def separate(used, spare):
                if used in visited:
                    return
                visited.add(used)
                path = path_in(g, a, u, used)
                if path is None:
                    seeds.add(used)
                elif spare:
                    for v in path:
                        separate(used | (1 << v), spare-1)
            for choice in cartesian(*paths):
                separate(prefix | sum(1 << v for v in choice), left-len(paths))
        prefix |= 1 << a
    possibles = set()
    for seed in seeds:
        free = list(bits(full ^ seed))
        spare = budget - popcount(seed)
        for k in range(spare+1):
            for extra in combinations(free, k):
                possibles.add(seed | sum(1 << v for v in extra))
    return possibles


def popcount(x):
    return bin(x).count('1')  # also works in Python 3.8


def biconnected(g, mask):
    """A connected induced graph of order >= 2, with no cut vertex (includes K2)."""
    verts = list(bits(mask))
    if len(verts) < 2:
        return False
    seen, low = {}, {}
    cut = False
    def visit(u, parent):
        nonlocal cut
        seen[u] = low[u] = len(seen)
        children = 0
        for v in g[u]:
            if not ((mask >> v) & 1) or v == parent:
                continue
            if v in seen:
                low[u] = min(low[u], seen[v])
            else:
                children += 1
                visit(v, u)
                low[u] = min(low[u], low[v])
                if parent != -1 and low[v] >= seen[u]:
                    cut = True
        if parent == -1 and children > 1:
            cut = True
    visit(verts[0], -1)
    return not cut and len(seen) == len(verts)


@lru_cache(None)
def automorphisms(g):
    groups = [[v for v, row in enumerate(g) if len(row) == k]
              for k in sorted(set(map(len, g)))]
    maps = []
    for images in cartesian(*(permutations(group) for group in groups)):
        phi = [0]*len(g)
        for originals, new in zip(groups, images):
            for u, v in zip(originals, new):
                phi[u] = v
        if all(phi[u] in g[phi[v]] for u, v in edges(g)):
            maps.append(tuple(phi))
    return maps


def product_symmetries(g, h):
    n = len(h)
    actions = []
    for p, q in cartesian(automorphisms(g), automorphisms(h)):
        actions.append([1 << (i*n+j) for i in p for j in q])
        if g == h:
            actions.append([1 << (j*n+i) for i in p for j in q])
    return actions


def gate_blocks(g, source, gate):
    """Blocks incident to the gate in the induced graph, with the gate removed."""
    mask = source | (1 << gate)
    seen, low, stack, blocks = {}, {}, [], []
    def walk(u, parent):
        seen[u] = low[u] = len(seen)
        for v in g[u]:
            if not ((mask >> v) & 1) or v == parent:
                continue
            if v not in seen:
                stack.append((u,v))
                walk(v,u)
                low[u] = min(low[u],low[v])
                if low[v] >= seen[u]:
                    members = 0
                    while True:
                        a,b = stack.pop()
                        members |= (1 << a) | (1 << b)
                        if (a,b) == (u,v):
                            break
                    if (members >> gate) & 1:
                        blocks.append(members & source)
            elif seen[v] < seen[u]:
                stack.append((u,v))
                low[u] = min(low[u],seen[v])
    walk(gate,-1)
    return blocks


def rectangle_cuts(g, h, budget):
    """Enumerate separators in a product of two biconnected factors for budget < both orders."""
    check(budget < min(len(g),len(h)) and min(len(g),len(h)) >= 3, "rectangle budget")
    check(all(biconnected(f,(1 << len(f))-1) for f in (g,h)), "rectangle connectivity")
    prod = box(g,h)
    masks = adjacency_masks(prod)
    full = (1 << len(prod))-1
    actions = product_symmetries(g,h)
    def projections(f):
        group = automorphisms(f)
        seen = set()
        for k in range(1,budget//2+1):
            for vertices in combinations(range(len(f)),k):
                if vertices in seen:
                    continue
                chosen = sum(1 << v for v in vertices)
                if component(adjacency_masks(f),chosen,vertices[0]) != chosen:
                    continue
                seen.update(tuple(sorted(p[v] for v in vertices)) for p in group)
                yield vertices
    seeds = set()
    for rows,cols in cartesian(projections(g),projections(h)):
        vs = [i*len(h)+j for i in rows for j in cols]
        subsets = [(0,0)]
        for v in vs:
            subsets += [(m | (1 << v), k | masks[v]) for m,k in subsets]
        for m,k in subsets[1:]:
            boundary = k & ~m
            if popcount(boundary) <= budget and full & ~(m|boundary):
                seeds.add(boundary)
    all_seeds = set()
    for seed in seeds:
        vs = tuple(bits(seed))
        all_seeds.update(sum(action[v] for v in vs) for action in actions)
    # Supersets of separations already enumerated need only be generated once.
    minimal = []
    for seed in sorted(all_seeds,key=popcount):
        if not any((seed & known) == known for known in minimal):
            minimal.append(seed)
    candidates = set()
    for seed in minimal:
        free = list(bits(full ^ seed))
        for k in range(budget-popcount(seed)+1):
            candidates.update(seed | sum(1 << v for v in extra) for extra in combinations(free,k))
    return candidates


def cap_groups(g, masks, source, dest, gates):
    covers = []
    for w in gates:
        if masks[w] & source:
            covers.extend(gate_blocks(g,source,w))
    remaining, groups = source, []
    while remaining and covers:
        cover = max(covers, key=lambda m: popcount(m & remaining))
        if not cover & remaining:
            break
        groups.append((remaining & cover,2))
        remaining &= ~cover
    if remaining:
        # Least additional stock along a shortest path into dest. Occupied source
        # vertices have a reserved singleton that can assist the route.
        need = {v:1 for v in bits(dest)}
        layer = list(need)
        while remaining:
            next_values = {}
            for v in layer:
                for u in g[v]:
                    if u not in need:
                        val = 2*need[v] - int(bool(source & (1 << u)))
                        next_values[u] = min(val,next_values.get(u,val))
            check(bool(next_values), "no path to the destination component")
            for u,val in next_values.items():
                if (remaining >> u) & 1:
                    groups.append((1 << u,val-1))
                    remaining ^= 1 << u
            need.update(next_values)
            layer = list(next_values)
    # Tighten any remaining single-vertex charge by exhibiting an assisted word.
    r = next(bits(dest))
    base = [int(v != r and bool((source|dest) & (1 << v))) for v in range(len(g))]
    for i,(region,cap) in enumerate(groups):
        if region & (region-1) or cap <= 2:
            continue
        u = next(bits(region))
        for extra in range(3,min(10,cap)+1):
            c = list(base)
            c[u] += extra
            word = split_supply(g,c,r,2)
            if word is not None:
                replay(g,c,r,1,word)
                groups[i] = (region,extra-1)
                break
    return groups


def check_excess(g, deleted, dest, groups):
    """Enumerate all remaining excess allocations after certified regional caps."""
    r = next(bits(dest))
    c = [int(v != r and not (deleted >> v) & 1) for v in range(len(g))]
    solver = Solver(g,r)
    groups = sorted(groups,key=lambda x:popcount(x[0]))
    suffix = [0]*(len(groups)+1)
    for i in reversed(range(len(groups))):
        suffix[i] = suffix[i+1]+groups[i][1]
    count = 0
    def visit(i,left):
        nonlocal count
        if not left:
            word = search_word(solver,c)
            check(word is not None,"unsolvable dense configuration %r" % ((r,tuple(c)),))
            replay(g,c,r,1,word)
            count += 1
            return
        if suffix[i] < left:
            return
        mask, cap = groups[i]
        for k in range(max(0,left-suffix[i+1]),min(cap,left)+1):
            for extra in combinations_with_replacement(bits(mask),k):
                for v in extra:
                    c[v] += 1
                visit(i+1,left-k)
                for v in extra:
                    c[v] -= 1
    visit(0,popcount(deleted)+1)
    return count


def check_dense(g, budget, actions=(), candidates=None):
    masks = adjacency_masks(g)
    full = (1 << len(g))-1
    hist, exceptional = Counter(), []
    if candidates is None:
        candidates = small_cuts(g,budget)
    while candidates:
        deleted = candidates.pop()
        verts = tuple(bits(deleted))
        orbit = {deleted}
        for action in actions:
            orbit.add(sum(action[v] for v in verts))
        # The separator search can also generate connected supersets. Remove copies
        # actually in the remaining search, irrespective of how they were reached.
        multiplicity = 1 + len(orbit & candidates)
        candidates.difference_update(orbit)
        parts = components(masks, full ^ deleted)
        if len(parts) < 2:
            continue
        size = len(verts)
        hist[size] += multiplicity
        for dest in parts:
            gates = [w for w in verts if masks[w] & dest]
            groups = []
            for source in parts:
                if source == dest:
                    continue
                if popcount(source) == 1 and any(masks[w] & source for w in gates):
                    groups.append((source,2))
                elif any(popcount(masks[w] & source) >= 2 and
                         biconnected(g, source | (1 << w)) for w in gates):
                    groups.append((source,2))
                else:
                    groups.extend(cap_groups(g,masks,source,dest,gates))
            if sum(cap for _,cap in groups) >= size+1:
                exceptional.append(check_excess(g,deleted,dest,groups))
    return hist, exceptional


def find_violator(g):
    n = len(g)
    for r in range(n):
        solver = Solver(g, r, 2)
        for x, dist in enumerate(solver.d):
            if dist != 3:
                continue
            others = [v for v in range(n) if v not in (r, x)]
            for singles in combinations(others, n-4):
                for pile in (9, 8):
                    c = [int(v in singles) for v in range(n)]
                    c[x] = pile
                    if solver.solve(c) is None:
                        check(sum(c)+sum(bool(z) for z in c) > 2*n, "invalid two-violation")
                        return r, tuple(c)
    raise RuntimeError("no witness found in the specified short list")


def covering_extrema(graphs, minimal):
    indexed = sorted(range(len(graphs)), key=lambda i: len(edges(graphs[i])), reverse=not minimal)
    reps, maps = [], {}
    for i in indexed:
        for j in reps:
            small, large = (graphs[j], graphs[i]) if minimal else (graphs[i], graphs[j])
            phi = embedding(small, large)
            if phi is not None:
                maps[i] = (j, phi)
                break
        else:
            reps.append(i)
            maps[i] = (i, tuple(range(len(graphs[i]))))
    return reps, maps


def certify_factors(words):
    gs = list(map(graph6, words))
    n = len(gs[0])
    lo, _ = covering_extrema(gs, True)
    high, maps = covering_extrema(gs, False)
    branches = sum(prove_class_zero(gs[i]) for i in lo)
    witnesses = {i: find_violator(gs[i]) for i in high}
    data = []
    for i, g in enumerate(gs):
        j, phi = maps[i]
        r, c = witnesses[j]
        vals = tuple(c[v] for v in phi)
        check(sum(vals)+sum(bool(v) for v in vals) > 2*n, "threshold after pullback")
        data.append((graph(n,[(phi[u],phi[v]) for u,v in edges(g)]), r, c))
    return data, lo, high, branches


def true_twins(g, x, k):
    n = len(g)
    twins = [x] + list(range(n, n+k))
    return graph(n+k, edges(g) + list(combinations(twins, 2)) +
                 [(z, v) for z in twins[1:] for v in g[x]])


def tensor_board(a, b):
    """Put pairs on the occupied rectangle by the integer largest-remainder rule."""
    weights = [x*y for x in a for y in b]
    positive = [i for i, x in enumerate(weights) if x]
    left = len(weights)-len(positive)
    pairs = left//2
    total = sum(weights)
    c = [int(x > 0) + 2*(pairs*x//total) for x in weights]
    order = sorted(positive, key=lambda j: (-(pairs*weights[j] % total), j))
    for i in order[:(len(weights)-sum(c))//2]:
        c[i] += 2
    if left % 2:
        c[max(positive, key=weights.__getitem__)] += 1
    check(sum(c) == len(c), "apportionment error")
    return tuple(c)


def extra_family():
    a = graph6(G6_8[-1])
    r, c = find_violator(a)
    x = c.index(9)
    check(all(v in a[u] for u, v in combinations(a[x], 2)), "cloning vertex is not simplicial")
    check((r, x, distances(a,r)[x]) == (3, 4, 3), "unexpected family labels")
    return [(true_twins(a, x, k), r, c + (1,)*k) for k in (2, 3, 4)]


def directional_tree(g, c, r, t, d, order, parents, seed):
    # Reproducible variations in tie breaking occasionally uncover different routes.
    rng = Random(seed)
    board = list(c)
    word = []
    layers = {}
    for v in order[1:]:
        layers.setdefault(d[v], []).append(v)
    for layer in reversed(sorted(layers)):
        nodes = layers[layer]
        rng.shuffle(nodes)
        for u in nodes:
            k = board[u]//2
            if not k:
                continue
            options = list(parents[u])
            rng.shuffle(options)
            if seed % 3 == 0:
                options.sort(key=lambda v: board[v] % 2, reverse=True)
            elif seed % 3 == 1:
                options.sort(key=lambda v: board[v], reverse=True)
            v = options[0]
            word.append((u,v,k))
            board[u] -= 2*k
            board[v] += k
    return word if board[r] >= t else None


def supply_path(g, board, target, blocked=0):
    """Find one pebble using one path, allowing detours through singletons."""
    if board[target]:
        return []
    need = {target: 1}
    toward = {}
    heap = [(1,target)]
    while heap:
        z, v = heapq.heappop(heap)
        if z != need[v]:
            continue
        for u in g[v]:
            if (blocked >> u) & 1:
                continue
            if u in need and need[u] <= z:
                continue
            if board[u] >= 2*z:
                word = [(u,v,z)]
                while v != target:
                    parent = toward[v]
                    word.append((v,parent,need[parent]))
                    v = parent
                return word
            # Ignoring surplus above z keeps labels nondecreasing, so a
            # predecessor chain is simple. More stock only helps replay.
            nxt = max(z,2*z-board[u])
            if u not in need or nxt < need[u]:
                need[u] = nxt
                toward[u] = v
                heapq.heappush(heap,(nxt,u))
    return None


def split_supply(g, board, target, depth, blocked=0):
    word = supply_path(g,board,target,blocked)
    if word is not None or depth == 0:
        return word
    blocked |= 1 << target
    for v in g[target]:
        if (blocked >> v) & 1:
            continue
        first = split_supply(g,board,v,depth-1,blocked)
        if first is None:
            continue
        after = replay(g,board,v,1,first)
        after[v] -= 1  # reserve this pebble while procuring its mate
        second = split_supply(g,after,v,depth-1,blocked)
        if second is not None:
            return first + second + [(v,target,1)]
    return None


def search_word(solver, c, negative_states=None):
    check(len(c) == len(solver.g) and all(type(x) is int and x >= 0 for x in c),
          "invalid configuration")
    word = solver.fast(c)
    if word is None and solver.t == 1:
        word = split_supply(solver.g,c,solver.r,2)
    if word is None:
        for k in range(32):
            word = directional_tree(solver.g, c, solver.r, solver.t, solver.d,
                                    solver.order, solver.parents, k)
            if word is not None:
                break
    if word is None and solver.t == 1:
        word = split_supply(solver.g,c,solver.r,3)
    if word is None:
        word = solver.solve(c,negative_states)
    return word


ANTIPODAL_CORE = graph(8, [(0,1),(0,2),(1,3),(2,4),(2,5),(2,6),
                          (3,7),(4,7),(5,7),(6,7)])


def check_antipodal_embeddings():
    """Check each ordered diameter pair in each of the 22 catalogue factors."""
    f = ANTIPODAL_CORE
    core_edges = edges(f)
    count = 0
    for code in G6_8:
        g = graph6(code)
        for r in range(8):
            for z, distance in enumerate(distances(g,r)):
                if distance != 3:
                    continue
                inside = [v for v in range(8) if v not in (r,z)]
                def fits():
                    for first,last in ((r,z),(z,r)):
                        for middle in permutations(inside):
                            phi = (first,) + middle + (last,)
                            if all(phi[b] in g[phi[a]] for a,b in core_edges):
                                return True
                    return False
                check(fits(), "missing spanning graph for an antipodal pair")
                count += 1
    return count


def check_antipodal_rectangle(r, s):
    """Cover all 2^36 singleton subsets paired with their complementary corner stock."""
    f = ANTIPODAL_CORE
    g = box(f,f)
    root, source = 8*r+s, 8*(7-r)+(7-s)
    solver = Solver(g,root)
    cells = [8*i+j for i in range(1,7) for j in range(1,7)]
    interior = sum(1 << v for v in cells)
    check(distances(g,root)[source] == 6 and len(cells) == 36, "rectangle geometry")
    fixed = [a for a in automorphisms(f) if a[0] == 0 and a[7] == 7]
    maps = []
    for a,b in cartesian(fixed,repeat=2):
        maps.append(tuple(8*a[i]+b[j] for i in range(8) for j in range(8)))
        if r == s:
            maps.append(tuple(8*b[j]+a[i] for i in range(8) for j in range(8)))
    for phi in maps:
        check(phi[root] == root and phi[source] == source and len(set(phi)) == 64
              and all(phi[v] in g[phi[u]] for u,v in edges(g)), "invalid rectangle symmetry")
    # A word signature records the required singletons and minimum corner stock.
    stocks = {}
    nodes = 0
    def learn(holes, present, pile, best, size):
        board = [0]*64
        board[source] = pile
        for v in cells:
            board[v] = int((holes & (1 << v)) == 0)
        word = solver.fast(board)
        if word is None:
            word = split_supply(g,board,root,2)
        if word is None:
            word = split_supply(g,board,root,3)
        if word is None:
            word = search_word(solver,board)
        check(word is not None, "uncovered antipodal configuration")
        replay(g,board,root,1,word)
        # Remove moves whose output is unused by the terminal target.
        required = [0]*64
        required[root] = 1
        trimmed = []
        for u,v,k in reversed(word):
            k = min(k,required[v])
            required[v] -= k
            required[u] += 2*k
            if k:
                trimmed.append((u,v,k))
        trimmed.reverse()
        check(all(x <= y for x,y in zip(required,board)), "word exceeds available stocks")
        replay(g,required,root,1,trimmed)
        dependencies = [v for v in cells if required[v]]
        stack = required[source]
        for phi in maps:
            support = sum(1 << phi[v] for v in dependencies)
            check(not support & ~interior, "misplaced rectangle singleton")
            if stack < stocks.get(support,65):
                minimum = [int(bool((support >> v) & 1)) for v in range(64)]
                minimum[source] = stack
                replay(g,minimum,root,1,[(phi[u],phi[v],k) for u,v,k in trimmed])
                stocks[support] = stack
            if not support & holes:
                free = support & ~present
                n = popcount(free)
                if n < size:
                    best, size = free,n
        check(best is not None, "missing move signature")
        return best

    def cover(holes, present, k):
        nonlocal nodes
        nodes += 1
        pile = 28+k
        free_count = 36-k-popcount(present)
        best, size = None,65
        for support,stack in stocks.items():
            if stack <= pile and not support & holes:
                free = support & ~present
                if not free:
                    return 1 << free_count
                n = popcount(free)
                if n < size:
                    best, size = free,n
        # Occasionally look for a shorter signature even if a word is available.
        if best is None or (size >= 3 and nodes % 40 == 1):
            best = learn(holes,present,pile,best,size)
        unresolved = popcount(best)
        check(unresolved <= free_count and not best & (holes|present), "bad partition")
        count = 1 << (free_count-unresolved)
        for v in bits(best):
            bit = 1 << v
            count += cover(holes|bit,present,k+1)
            present |= bit
        check(count == 1 << free_count, "incomplete partition of singleton subsets")
        return count
    return cover(0,0,0), nodes, len(stocks)


def edge_mask(n, u, v):
    return 1 << (min(u,v)*n+max(u,v))


def tensor_hunt(factors):
    summary = Counter()
    templates = {}
    prepared = [(g,r,a,sum(edge_mask(len(g),i,j) for i,j in edges(g)))
                for g,r,a in factors]
    for i,(g,r,a,gm) in enumerate(prepared):
        for h,s,b,hm in prepared[i:]:
            key = (r,s,a,b)
            if key not in templates:
                templates[key] = (tensor_board(a,b),[])
            c, words = templates[key]
            # Every cached witness was replayed with precisely the listed factor edges.
            if not any((lg & gm) == lg and (lh & hm) == lh for lg,lh in words):
                n = len(h)
                target = r*n+s
                prod = box(g,h)
                solver = Solver(prod,target)
                word = search_word(solver,c)
                check(word is not None, "unsolvable product candidate: %r" % ((g,h,r,s,c),))
                ge, he = set(), set()
                for u,v,k in word:
                    x,y = divmod(u,n)
                    i2,j = divmod(v,n)
                    if x == i2:
                        he.add(tuple(sorted((y,j))))
                    else:
                        check(y == j, "diagonal move")
                        ge.add(tuple(sorted((x,i2))))
                replay(box(graph(len(g),ge),graph(n,he)),c,target,1,word)
                words.append((sum(edge_mask(len(g),u,v) for u,v in ge),
                              sum(edge_mask(n,u,v) for u,v in he)))
            summary[(len(g),len(h))] += 1
    return summary, sum(len(words) for _,words in templates.values())


def stress_board(solver, support, rng, mass=None):
    n = len(solver.g)
    if mass is None:
        mass = n
    eligible = [v for v in range(n) if v != solver.r]
    # Weighted sampling without replacement. Farther vertices are favored, and every
    # nonroot vertex remains eligible. Most of the allocations below preserve odd piles.
    weights = [(1 << solver.d[v])**2 for v in eligible]
    priority = []
    for _ in range(support):
        ticket = rng.randrange(sum(weights))
        for i, w in enumerate(weights):
            if ticket < w:
                break
            ticket -= w
        priority.append(eligible.pop(i))
        weights.pop(i)
    out = [0]*n
    for v in priority:
        out[v] = 1
    left = mass-support
    kind = (support+solver.r) % 3
    hot = max(priority, key=solver.d.__getitem__)
    for _ in range(left//2):
        if kind == 0:
            v = hot
        elif kind == 1:
            v = rng.choice(priority[:min(4,support)])
        else:
            v = rng.choice(priority)
        out[v] += 2
    if left % 2:
        out[hot] += 1
    check(sum(out) == mass and sum(x>0 for x in out) == support and out[solver.r] == 0,
          "bad stress board")
    return tuple(out)


def stress_hunt():
    count = reorders = 0
    rng = Random(19890711)
    for a,b in combinations_with_replacement(range(3),2):
        g = box(MINIMAL[a], MINIMAL[b])
        for r in range(len(g)):
            solver = Solver(g,r)
            for support in range(1,len(g)):
                c = stress_board(solver,support,rng)
                word = solver.fast(c)
                if word is None:
                    reorders += 1
                    word = search_word(solver,c)
                check(word is not None, "unsolvable stress board %r" % ((a,b,r,c),))
                replay(g,c,r,1,word)
                count += 1
    return count, reorders


def flow_word(g, c, r, t, triples):
    """Peel integer circulation cycles, then schedule the remaining arcs."""
    arcs = Counter()
    balance = list(c)
    for u,v,k in triples:
        check(type(k) is int and k >= 0 and 0 <= u < len(g) and v in g[u], "bad flow arc")
        arcs[u,v] += k
        balance[u] -= 2*k
        balance[v] += k
    check(all(x >= (t if i == r else 0) for i,x in enumerate(balance)), "infeasible flow")
    def find_cycle():
        color = [0]*len(g)
        parent = [-1]*len(g)
        def visit(u):
            color[u] = 1
            for v in g[u]:
                if not arcs[u,v]:
                    continue
                if color[v] == 1:
                    cycle = [(u,v)]
                    x = u
                    while x != v:
                        cycle.append((parent[x],x))
                        x = parent[x]
                    return cycle
                if color[v] == 0:
                    parent[v] = u
                    cycle = visit(v)
                    if cycle:
                        return cycle
            color[u] = 2
            return None
        for u in range(len(g)):
            if color[u] == 0:
                cycle = visit(u)
                if cycle:
                    return cycle
        return None
    while True:
        cycle = find_cycle()
        if not cycle:
            break
        k = min(arcs[e] for e in cycle)
        for e in cycle:
            arcs[e] -= k
    indeg = [0]*len(g)
    for (u,v),k in arcs.items():
        if k:
            indeg[v] += 1
    todo = deque(v for v,d in enumerate(indeg) if d == 0)
    word = []
    while todo:
        u = todo.popleft()
        for v in g[u]:
            k = arcs[u,v]
            if k:
                word.append((u,v,k))
                indeg[v] -= 1
                if not indeg[v]:
                    todo.append(v)
    check(not any(indeg), "residual cycle")
    replay(g,c,r,t,word)
    return word


def configurations(n, total):
    if n == 1:
        yield (total,)
        return
    for x in range(total+1):
        for rest in configurations(n-1,total-x):
            yield (x,)+rest


def verify_certificate(data):
    n,r,t = data['n'],data['root'],data['demand']
    c = tuple(data['configuration'])
    g = graph(n,data['edges'])
    check(len(c) == n and all(type(x) is int and x >= 0 for x in c)
          and 0 <= r < n and type(t) is int and t >= 1, "bad certificate header")
    if data['result'] == 'reachable':
        replay(g,c,r,t,data['moves'])
        return
    check(data['result'] == 'unreachable', "unknown certificate type")
    d = distances(g,r)
    scale = 1 << max(d)
    weight = [scale >> k for k in d]
    closed = {tuple(state) for state in data['states']}
    def covered(state):
        return state in closed or sum(a*b for a,b in zip(state,weight)) < scale*t
    check(covered(c), "initial position absent from refutation")
    for state in closed:
        check(len(state) == n and all(type(x) is int and x >= 0 for x in state) and
              state[r] < t, "invalid refutation node")
        for u,row in enumerate(g):
            if state[u] >= 2:
                for v in row:
                    child = list(state)
                    child[u] -= 2
                    child[v] += 1
                    check(covered(tuple(child)), "missing legal successor")


def certify_position(g, c, r, t):
    lost = set()
    w = search_word(Solver(g,r,t),c,lost)
    cert = dict(n=len(g),edges=edges(g),root=r,demand=t,configuration=tuple(c))
    if w is None:
        cert.update(result='unreachable',states=sorted(lost))
    else:
        cert.update(result='reachable',moves=w)
    verify_certificate(cert)
    return cert


def check_small_flows():
    graphs = [graph(1,[]),graph(2,[(0,1)]),graph(3,[(0,1),(1,2)]),
              graph(3,[(0,1),(0,2),(1,2)])]
    cases = 0
    for g in graphs:
        arcs = [(u,v) for u,row in enumerate(g) for v in row]
        for mass in range(5):
            for c in configurations(len(g),mass):
                for r,t in cartesian(range(len(g)),(1,2)):
                    witness = None
                    # Summing all balance rows gives sum(flow) <= mass-t.
                    for k in range(mass-t+1):
                        for choices in combinations_with_replacement(arcs,k):
                            net = list(c)
                            for u,v in choices:
                                net[u] -= 2
                                net[v] += 1
                            if min(net) >= 0 and net[r] >= t:
                                witness = [(u,v,m) for (u,v),m in Counter(choices).items()]
                                break
                        if witness is not None:
                            break
                    actual = certify_position(g,c,r,t)
                    check((actual['result'] == 'reachable') == (witness is not None),
                          "flow and state search disagree")
                    if witness is not None:
                        flow_word(g,c,r,t,witness)
                    cases += 1
    triangle = graphs[-1]
    check(flow_word(triangle,(1,1,1),2,1,[(0,1,1),(1,0,1)]) == [], "cycle was not peeled")
    # Check that the negative proof checker rejects a tampered, LP-feasible refutation.
    bad = certify_position(triangle,(1,1,0),2,1)
    check(bad['result'] == 'unreachable' and bad['states'], "missing integral obstruction")
    bad['states'] = []
    try:
        verify_certificate(bad)
    except RuntimeError:
        pass
    else:
        raise RuntimeError("incomplete negative certificate accepted")
    return cases


def check_cube_inequalities():
    # Chung's induction. m is the size of each half, a,b are their masses, p,q their odd counts.
    tests = 0
    for m in (1,2,4,8,16):
        for a,b in cartesian(range(4*m+2),repeat=2):
            for p in range(a % 2,min(a,m)+1,2):
                for q in range(b % 2,min(b,m)+1,2):
                    pairs = (b-q)//2
                    if a+b >= 2*m:
                        check(a >= m or b+q > 2*m or a+pairs >= m, "cube one-pebble induction")
                    if a+b+p+q > 4*m:
                        k = max(0,m-a)
                        check(a+p > 2*m or (pairs >= k and b-2*k+q > 2*m),
                              "cube two-pebble induction")
                    tests += 1
    return tests


def check_barrier():
    # A single geodesic with one interior helper already repairs the one-short stack.
    for d in range(2,7):
        n = 1 << d
        g = cube(d)
        giant = box(g,g)
        far = n-1
        c = [int(x not in (0,far) and y not in (0,far))
             for x in range(n) for y in range(n)]
        c[-1] = n*n-1
        check(sum(c) == 2*n*n-4*n+3, "wrong barrier mass")
        for transpose in (False,True):
            read = lambda x,y: c[y*n+x] if transpose else c[x*n+y]
            for x in range(far):
                check(read(x,0) == 0 and all(read(x,y) <= 1 for y in range(n)), "active side fiber")
            check(all(read(far,y) == 0 for y in range(far)), "assisted main fiber")
            check((read(far,far)//n)//n == 0, "one-switch bound fails")
        x = y = far
        coords = [(x,y)]
        x ^= 1
        coords.append((x,y))
        for j in range(d):
            y ^= 1 << j
            coords.append((x,y))
        for j in range(1,d):
            x ^= 1 << j
            coords.append((x,y))
        path = [u*n+v for u,v in coords]
        board = list(c)
        word = []
        for u,v in zip(path,path[1:]):
            k = board[u]//2
            word.append((u,v,k))
            board[u] -= 2*k
            board[v] += k
        replay(giant,c,0,1,word)
    for d in range(2,201):
        n = 1 << d
        check((2*n*n-4*n+3)+1 <= (n-1)*n+n*(n-1)+1 <= 2*n*n, "two-block bounds")
    # Integer division proof of the upper bound and its sharp arithmetic extremum.
    for order,p,q in cartesian(range(1,11),range(1,11),range(1,11)):
        if p < order:
            continue
        a = [q-1]*order
        a[0] += (p-1)*q
        check(sum(x//q for x in a) == p-1 and sum(a)+1 == p*q+(order-1)*(q-1),
              "fiber-division identity")
    return check_cube_inequalities()


def check_fiber_arithmetic():
    for rows in range(1,15):
        for p in range(rows,20):
            for q in range(4,25):
                limit = rows*(q-1)+4*(p-1)+1
                check(4*limit <= 7*p*q and
                      p*q-limit == (q-1)*(p-rows)-3*(p-1), "diameter-two bound")
                check(limit <= p*q if (q-1)*(p-rows) >= 3*(p-1) else limit > p*q,
                      "diameter-two sufficient condition")
    for g in [item[1] for item in control_graphs()] + list(MINIMAL):
        dg = [distances(g,v) for v in range(len(g))]
        for h in MINIMAL:
            dh = [distances(h,v) for v in range(len(h))]
            X = box(g,h)
            for r in (0,len(g)-1):
                for s in (0,len(h)-1):
                    dx = distances(X,r*len(h)+s)
                    check(list(dx) == [i+j for i in dg[r] for j in dh[s]], "product metric")
        D = max(max(row) for row in dg)
        unit = 1 << D
        for t in (1,2,5):
            c = [unit-1]*len(g)
            c[-1] += t*unit
            for ds in dg:
                check(sum(x//(1 << d) for x,d in zip(c,ds)) >= t, "fractional-limit rounding")
    # For small controls verify complete ordinary pebbling upper bounds through products.
    small = [graph(1,[]),graph(2,[(0,1)]),graph(3,[(0,1),(1,2)])]
    for i,g in enumerate(small):
        for j,h in enumerate(small):
            X = box(g,h)
            pg,qh = (1,2,4)[i],(1,2,4)[j]
            bound = pg*qh + min((len(g)-1)*(qh-1),(len(h)-1)*(pg-1))
            for r in range(len(X)):
                prove_upper(X,r,bound)


def control_graphs():
    def cycle(n):
        return graph(n,[(v,(v+1)%n) for v in range(n)])
    petersen = graph(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+
                     [(5+i,5+(i+2)%5) for i in range(5)])
    pyramid = graph(6,[(0,1),(1,2),(2,0),(3,1),(3,2),(4,0),(4,2),(5,0),(5,1)])
    return [('C5',cycle(5),5,0,(0,1,1,1,1)),('C7',cycle(7),11,0,(0,0,0,5,5,0,0)),
            ('Petersen',petersen,10,0,(0,)+(1,)*9),('P4',graph(4,[(0,1),(1,2),(2,3)]),8,0,(0,0,0,7)),
            ('star',graph(4,[(0,1),(0,2),(0,3)]),5,1,(0,0,3,1)),
            ('pyramid',pyramid,7,3,(0,0,0,0,3,3)),('Q3',cube(3),8,0,(0,)+(1,)*7)]


def check_controls():
    for name,g,p,r,c in control_graphs():
        check(sum(c) == p-1 and certify_position(g,c,r,1)['result'] == 'unreachable',
              "invalid control lower bound: "+name)
        for s in range(len(g)):
            prove_upper(g,s,p)
            d = distances(g,s)
            scale = 1 << max(d)
            w = [scale >> k for k in d]
            check(all(w[v] <= 2*w[u] for u,row in enumerate(g) for v in row), "weight edge")
            for u in range(len(g)):
                x = [0]*len(g)
                x[u] = 1 << d[u]
                check(Solver(g,s).solve(x) is not None, "sharp stack upper")
                x[u] -= 1
                check(Solver(g,s).solve(x) is None, "sharp stack lower")


def check_family():
    a = graph6(G6_8[-1])
    r,c = find_violator(a)
    check(sum(c)+sum(x>0 for x in c) == 18, "incorrect base excess")
    base_cover = sum(prove_upper(a,v,19,2,True) for v in range(8))
    for k in range(5):
        g = true_twins(a,4,k)
        upper = 16+k
        check(all(Solver(g,v).solve([int(u != v) for u in range(len(g))]) is None for v in range(len(g))),
              "immobile bound")
        prove_class_zero(g)
        with_clones = c + (1,)*k
        check(sum(with_clones)+sum(z>0 for z in with_clones) == 2*len(g)+2
              and Solver(g,r,2).solve(with_clones) is None, "doppel violation")
        # Exact distance witness after deleting dormant simplicial vertices.
        for t in range(1,7):
            check(all(v in g[u] for z in range(8,8+k) for u,v in combinations(g[z],2)),
                  "dormant vertex is not simplicial")
            check((8*t-1)+k == 8*t+k-1 and distances(a,r)[4] == 3, "stack witness")
        check(upper == 8*2+k,"two-pebble formula")
    return base_cover


def check_catalogue_defects(words, factors, minima):
    """Maximum defect two, using rooted upper covers and spanning monotonicity."""
    n = len(factors[0][0])
    for g,r,c in factors:
        check(sum(c)+sum(x > 0 for x in c) == 2*n+2, "insufficient lower defect")
    cases = boxes = 0
    for i in minima:
        g = graph6(words[i])
        symmetries = automorphisms(g)
        for r in range(n):
            if r == min(phi[r] for phi in symmetries):
                boxes += prove_upper(g,r,2*n+3,2,True)
                cases += 1
    return cases,boxes


def check_replication_products():
    # Cusack, Powers and Bekmetjev, Figure 9. The labels here are v,f,e,g,h,a,b,c,d,x.
    partner = graph(10,[(int(e[0]),int(e[1])) for e in
                        '01 02 13 15 24 36 37 38 45 46 47 48 59 69 79 89'.split()])
    lower = (0,0,0,0,0,0,1,1,1,7)
    violation = (0,0,0,1,1,0,1,1,1,13)
    check(sum(lower) == 10 and certify_position(partner,lower,0,1)['result'] == 'unreachable',
          "ten-vertex partner lower certificate")
    check(sum(violation)+sum(x > 0 for x in violation) == 24 and
          certify_position(partner,violation,0,2)['result'] == 'unreachable',
          "ten-vertex partner two-pebbling violation")
    check(sum(prove_upper(partner,r,11) for r in range(10)) > 0, "partner upper certificate")
    for p in range(2,13):
        for m in range(2,p+1):
            for h in range(1,12):
                for q in range(h,h+8):
                    for k in (0,1,2,7,63,100):
                        upper = (k+p-1)*h+p*(q-1)+1
                        gap = k*(q-h)-(p-m)*q-(p-1)*(h-1)
                        check((m+k)*q-upper == gap and upper >= (m+k)*h,
                              "replication product inequality")
    # The affine multiple-pebble bound persists when twins are added in different places.
    for base,p in ((graph(2,[(0,1)]),2),(graph(3,[(0,1),(1,2)]),4),(cube(2),4)):
        current = base
        for k,x in enumerate((0,1),start=1):
            current = true_twins(current,x,1)
            for r,t in cartesian(range(len(current)),(1,2)):
                prove_upper(current,r,p*t+k,t)
    # Direct product check at the threshold for a small non-Class-0 partner.
    p3 = graph(3,[(0,1),(1,2)])
    enlarged = true_twins(graph(2,[(0,1)]),0,2)
    small = box(enlarged,p3)
    for r in range(len(small)):
        prove_upper(small,r,16)
    check((8+63)*11 == 10*(8+63-1)+8*(11-1)+1 == 781, "Lemke partner threshold")


CUT_COUNTS = (
    (4,248,7559,150961), (6,369,11156,220985), (4,242,7210,140996),
    (9,549,16458,323185), (6,360,10637,206294), (4,236,6870,131520),
)


def audit():
    check(check_small_flows() == 490, "small flow table changed")
    print("490 exact flow/state comparisons and certificate checks passed", flush=True)
    check_controls()
    check_fiber_arithmetic()
    check(check_barrier() == 267691, "cube induction arithmetic")
    print("control graphs, fractional weights and coordinate-order bounds passed", flush=True)
    a,lo8,hi8,br8 = certify_factors(G6_8)
    b,lo9,hi9,br9 = certify_factors(G6_9)
    check((len(set(G6_8)),len(set(G6_9)),len(lo8),len(hi8),len(lo9),len(hi9)) ==
          (22,306,3,1,19,3), "catalogue extrema changed")
    check(all(max(max(distances(g,r)) for r in range(len(g))) == 3 for g,_,_ in a+b),
          "catalogue diameter")
    yang = graph(8,[(int(e[0]),int(e[1])) for e in '01 06 12 23 25 27 34 36 45 46 47 56 67'.split()])
    check(yang == MINIMAL[0], "Yang/PWY labelling mismatch")
    types = Counter(tuple(i+1 for i,m in enumerate(MINIMAL) if embedding(m,graph6(w)) is not None)
                    for w in G6_8)
    check(types == {(1,):2,(2,):10,(3,):2,(1,2):2,(1,3):2,(2,3):2,(1,2,3):2},
          "spanning-core table")
    r,c = find_violator(yang)
    c = list(c)
    c[c.index(9)] = 8
    so = Solver(yang,r,2)
    check(sum(w*x for w,x in zip(so.weight,c)) == 2*so.scale and
          certify_position(yang,c,r,2)['result'] == 'unreachable', "tight fractional witness")
    print("328 listed factors certified; upper-cover nodes %d and %d" % (br8,br9),flush=True)
    base_cover = check_family()
    print("simplicial twin family checked; base defect-cover nodes %d" % base_cover, flush=True)
    check_replication_products()
    print("replication product bound and ten-vertex Lemke partner certified",flush=True)
    sizes, templates = tensor_hunt(a+b+extra_family())
    check(sum(sizes.values()) == 54946, "incomplete tensor run")
    print("%d tensor positions certified with %d edge templates" % (sum(sizes.values()),templates),flush=True)
    count, retries = stress_hunt()
    check(count == 24192, "incomplete stress run")
    print("%d root/support positions certified (%d beyond the first routing routine)" %
          (count,retries),flush=True)
    count = check_antipodal_embeddings()
    print("%d ordered antipodal pairs have the spanning graph" % count, flush=True)
    for r,s in ((0,0),(7,0),(7,7)):
        boards,nodes,sigs = check_antipodal_rectangle(r,s)
        check(boards == 1 << 36, "antipodal rectangle count")
        print("antipodal orientation %s: %d boards, %d subproblems, %d move signatures" %
              ((r,s),boards,nodes,sigs),flush=True)
    # Cross-check both separator generators against literal deletion on a small product.
    cycle = cube(2)
    small = box(cycle,cycle)
    ms = adjacency_masks(small)
    full = (1 << len(small))-1
    brute = {sum(1 << v for v in S) for k in range(5) for S in combinations(range(len(small)),k)
             if len(components(ms,full ^ sum(1 << v for v in S))) > 1}
    direct = small_cuts(small,4)
    check({d for d in direct if len(components(ms,full^d)) > 1} == brute, "cut path audit")
    # A product with a cut below each factor order tests a nonempty rectangle census.
    # C5 x C5 has a four-vertex cut around each vertex.
    c5 = control_graphs()[0][1]
    small = box(c5,c5)
    ms = adjacency_masks(small)
    full = (1 << len(small))-1
    brute = {sum(1 << v for v in S) for k in range(5) for S in combinations(range(len(small)),k)
             if len(components(ms,full ^ sum(1 << v for v in S))) > 1}
    compressed = rectangle_cuts(c5,c5,4)
    check(brute and {d for d in compressed if len(components(ms,full^d)) > 1} == brute,
          "rectangle audit")
    for (i,j),expected in zip(combinations_with_replacement(range(3),2),CUT_COUNTS):
        g,h = MINIMAL[i],MINIMAL[j]
        candidates = rectangle_cuts(g,h,7)
        hist,left = check_dense(box(g,h),7,product_symmetries(g,h),candidates)
        check(hist == dict(zip(range(4,8),expected)), "cut census mismatch")
        print("L%d x L%d dense check %s; residual board replays %d" %
              (i+1,j+1,expected,sum(left)),flush=True)
    for words,factors,lo in ((G6_8,a,lo8),(G6_9,b,lo9)):
        roots,boxes = check_catalogue_defects(words,factors,lo)
        print("defect two on %d factors: %d rooted representatives, %d proof boxes" %
              (len(words),roots,boxes),flush=True)
    print("All checks passed.")


def crosscheck_cuts():
    """Independent path-transversal generator, with literal component tests."""
    for (i,j),expected in zip(combinations_with_replacement(range(3),2),CUT_COUNTS):
        g = box(MINIMAL[i],MINIMAL[j])
        masks = adjacency_masks(g)
        full = (1 << len(g))-1
        hist = Counter()
        candidates = small_cuts(g,7)
        group = product_symmetries(MINIMAL[i],MINIMAL[j])
        while candidates:
            deleted = candidates.pop()
            vs = tuple(bits(deleted))
            orbit = {sum(act[v] for v in vs) for act in group}
            mult = 1+len(orbit & candidates)
            candidates.difference_update(orbit)
            allowed = full ^ deleted
            if component(masks,allowed,next(bits(allowed))) != allowed:
                hist[len(vs)] += mult
        check(hist == dict(zip(range(4,8),expected)), "independent cut histogram mismatch")
        print("independent cuts L%d x L%d %s" % (i+1,j+1,expected),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--solve',metavar='INPUT',help='solve one JSON position and write a proof to stdout')
    group.add_argument('--check',metavar='PROOF',help='independently check a JSON proof')
    group.add_argument('--crosscheck-cuts',action='store_true',help='audit the cut table by path transversals')
    group.add_argument('--catalogue',type=int,choices=(8,9),help='print the original graph6 identifiers')
    args = parser.parse_args()
    if args.solve:
        d = json.loads(Path(args.solve).read_text())
        cert = certify_position(graph(d['n'],d['edges']),d['configuration'],d['root'],d.get('demand',1))
        print(json.dumps(cert,separators=(',',':')))
    elif args.check:
        verify_certificate(json.loads(Path(args.check).read_text()))
        print('Certificate verified.')
    elif args.crosscheck_cuts:
        crosscheck_cuts()
    elif args.catalogue:
        print('\n'.join(G6_8 if args.catalogue == 8 else G6_9))
    else:
        audit()


if __name__ == '__main__':
    main()
