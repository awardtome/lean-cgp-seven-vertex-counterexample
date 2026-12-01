# A Seven-Vertex Counterexample to the Rhombus Conjecture for Chordal Graph Polytopes（弦图多面体菱形猜想的七顶点反例）

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

We refute [Linusson–Restadh, Conjecture 3.4](https://arxiv.org/html/2305.05275) on seven graph vertices. For a chordal graph $G$ and a subset $S$ of size at least two, let $c_G(S)$ be 1 when $S$ is a clique and 0 otherwise. The chordal graph polytope is the convex hull of these vectors. Each distinct binary generator is extreme, since a binary coordinate of a convex combination forces the same value in all positively weighted summands.

## Construction

On vertices 0 through 6, partition the edges we use into the following disjoint blocks. The notation 01 denotes the edge between 0 and 1:
 
- a = {01, 02, 12, 15, 25}
- b = {03, 05, 35}
- c = {06}
- d = {13, 14, 34}
- e = {16}
- f = {23}
- g = {24, 26, 46}

A word such as `acd` means the graph containing exactly those blocks.

| Graph | Edge code (lexicographic bits) | Blocks | Maximal cliques of size at least 2 | Perfect elimination order |
| --- | --- | --- | --- | --- |
| A | 41955 | acd | 012, 125, 134, 06 | 3, 4, 5, 1, 2, 0, 6 |
| B | 613396 | befg | 035, 246, 16, 23 | 0, 1, 4, 5, 3, 2, 6 |
| Z | 555587 | afg | 012, 125, 246, 23 | 0, 1, 3, 4, 5, 2, 6 |
| W | 101780 | bdef | 035, 134, 16, 23 | 0, 2, 4, 5, 3, 1, 6 |
| T | 611380 | bceg | 035, 246, 06, 16 | 1, 2, 3, 4, 5, 0, 6 |

## The endpoint segment is not an edge

Each listed order certifies chordality: the later neighbors of each vertex form a clique. The maximal-clique table shows that for these five graphs every clique coordinate is either always zero or is the indicator of one block. Counting each block on both sides gives

$$c_Z+c_W+c_T=c_A+2c_B.$$

Divide by 3. The resulting point on the endpoint segment is a positive convex combination of $c_Z,c_W,c_T$. On the entire endpoint segment the coordinates 01 and 06 agree (both 1 at $A$, both 0 at $B$), but at $Z$ they take values 1 and 0. Therefore $c_Z$ is not on the segment. If the endpoint segment were a face, every positively weighted summand would have to lie on it. The segment is thus not an edge.

## There is no rhombus witness

If $c_D+c_E=c_A+c_B$ for two chordal graphs, their edge coordinates require them to partition the union of the endpoint edges. Each endpoint clique is wholly in one partner because its clique coordinate sums to 1. The cliques 012 and 125 share edge 12, forcing block a to stay together; the triangles 035, 134 and 246 do the same for b, d and g, respectively. The singleton blocks are immediate. Thus $D,E$ partition the seven blocks.

An unexpected triangle has coordinate zero in both endpoints, so neither partner can contain it. Neither partner can contain an induced cycle of length at least four. The obstruction table below lists the conditions under which each indicated configuration appears. For the first two cycles the only possible chord in the union is 02 or 01 respectively, both in a. The last cycle has no possible chord in the union.

| Local obstruction | Blocks required present | Blocks required absent |
| --- | --- | --- |
| Triangle 015 | ab | |
| Triangle 123 | adf | |
| Triangle 016 | ace | |
| Triangle 146 | deg | |
| Triangle 026 | acg | |
| Triangle 126 | aeg | |
| Triangle 124 | adg | |
| Induced cycle 0–3–2–6–0 | bcfg | a |
| Induced cycle 0–3–1–6–0 | bcde | a |
| Induced cycle 0–3–4–6–0 | bcdg | |

Triangle 015 puts a and b in opposite partners. Name the partner containing a as $D$.

1. If c is in $D$, triangles 016 and 026 put e and g in $E$. Triangle 146 then puts d in $D$. Triangle 123 puts f in $E$. Thus $D=A$ and $E=B$.
2. If c is in $E$, the three induced cycles in $E$ respectively require at least one of f or g, d or e, and d or g in $D$. If g is in $D$, triangles 126 and 124 force e and d both out of $D$, contradicting the second condition. So g is in $E$. The first and third conditions now put f and d in $D$, creating triangle 123 there, a contradiction.

The original endpoint pair is therefore the only unordered pair with that sum, which proves the counterexample.

## Size threshold

[Section 5 of the original paper](https://arxiv.org/html/2305.05275#S5) reports a computational verification of the rhombus criterion for six vertices. Adding isolated vertices preserves any counterexample: a face containing only the lifted segment would restrict to a face in the embedded smaller polytope, and any alternate pair with the same sum must also have all new edge coordinates zero. Thus the published six-vertex check rules out smaller examples too. Combined with that check, the seven-vertex example establishes the minimum. The Lean result in this repository proves the seven-vertex counterexample, not the six-vertex computation.

