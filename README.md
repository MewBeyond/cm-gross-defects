# Gross defects in the space of $\mathbb{Z}_p$-extensions

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成

[Read the paper](paper/main.pdf) · [Main Lean statements](lean/Article.lean) · [Verification guide](AUDIT.md) · [Scope and related work](SCOPE.md)

Which extensions have positive Gross defect? Even over a single octic CM field, the answer changes with the prime. At one completely split prime the exceptional set is empty. At another it consists of two projective lines, each missing four points. The answer can even change between two arithmetically equivalent fields at the same prime. We prove a general closure theorem, construct rational families in larger degree and count cyclic extensions by their class group coinvariants.

The starting point is [Maksoud, Proposition 3.3 and the question on p. 1444](https://doi.org/10.4171/DM/935). A direction is a nonzero continuous additive character up to scalar. Its Gross defect is the rank of the coinvariants of the Galois group of the maximal unramified abelian pro-p extension split completely above $p$ in the corresponding tower.

## Main theorems

### A. Closure and levels

For every number field, prime $p$ and integer $r\ge 1$, the $p$-adic closure of the locus of $\mathbb{Z}_p$-extensions with Gross defect at least $r$ consists of directions in $(r+1)$-dimensional character subspaces whose local images have dimension at most one. For $r=1$ this means wedge nullity at least two. If defect $r$ occurs, each integer $0\le m\le r-1$ occurs at a limit of directions of defect exactly $r$.

### B. Generic CM defect, pencils and loss of equations

Let $K$ be CM of degree $2d$. For any prime $p$ the generic defect on each nonempty support of minus unit coordinates is $\max(0,h-1)$, where $h$ counts active places of $K^+$ that do not split in $K$. Now suppose $p$ splits completely in $K$. For each integer $k\ge 2$ with $d\ge 1+(k-1)2^k$, an anticyclotomic projective line has defect at least $k-1$ off a finite set. For every $d$, some direction of defect zero has wedge nullity at least $\lfloor(d-1)/2\rfloor$.

### C. Support formula

In this split CM setting, assume plus unit rank $d-1$ and nonsingular minus regulator $R$. Every direction with nonzero cyclotomic component has defect zero. For a nonzero minus vector $x$, defect plus one is the nullity on its support of the principal block of $R$ minus the diagonal of local slopes, with the silent rows of $R$ appended on the same columns.

### D. Relative transcendence degrees

Still in the split CM setting, assume independent sign changes in the normal closure and the weak logarithm hypothesis of LG, Theorem 1.1. Then the plus unit rank is $d-1$ and $R$ is nonsingular. For a nonzero minus vector $x$ of support size $s$ with $z$ silent pairs and wedge nullity $w$, put $k=1+\delta(x)$ and $Q=k(k+z)+(w-z)(w-k)$. Then $w\ge\max(k,z)$ and $Q\le s$. Take as base the field of ordinary unit logarithms of the normal closure or its extension by the logarithms of all nonzero elements of $\mathbb{Q}_p$ of degree below $2d$ over $\mathbb{Q}$. The $d^2$ entries of $R$ are algebraically independent over this field. Fix the support, silent set, $k$ and $w$. In every nonempty relatively open set of such projective minus directions, the transcendence degrees of the slopes, the direction and their union range over exactly the integer triples $(a,b,c)$ with $Q\le a\le s$, $Q-k\le b\le s-1$ and $s+Q-k\le c\le a+b$. For $d\ge5$ the largest wedge nullity among all directions is $\lfloor(d-1)/2\rfloor$, attained at defect zero.

### E. Two completely split primes

For the octic CM field defined by $X^8+9X^6+27X^4+31X^2+11$, every direction at $509$ has defect zero. At $1619$ the positive locus consists of two disjoint projective lines with four points removed from each. The defect there is one. Neither calculation uses LG.

### F. The missing diagonal in order nine

For real matrices of order nine with the diagonal missing, two is a typical completion corank. Around the given example with entries in $\lbrace -1,0,1\rbrace$, every entrywise perturbation of the specified data by at most $1/20000$ has minimum completion rank seven.

### G. Arithmetic equivalence

The octic CM fields defined by $X^8+21X^6+150X^4+417X^2+388$ and $X^8+63X^6+483X^4+702X^2+97$ are arithmetically equivalent and their permutation modules on embeddings are isomorphic over $\mathbb{Z}[1/3]$. At the completely split prime $101$ the first has no positive Gross defect. In the second the positive locus consists of two disjoint projective lines with four points removed from each, all of defect one.

### H. Cyclic layers

For the fields in G let $p=101$. In cyclic extensions of degree $p^r$, $r\ge1$, unramified away from $p$, take the $p$-part of the class group modulo primes above $p$. It always vanishes over the first field. Over the second its Galois coinvariants are cyclic of order at most $p^r$, attaining this order in exactly $196p^{r-1}$ extensions.

### I. Hasse norm principle

For the fields in G let $p=101$. Among finite abelian $p$-extensions unramified away from $p$, the least degrees for failure of the Hasse norm principle are $p^4$ and $p^2$, attained by exactly one and two extensions, respectively.

### J. Ordinary class groups in three variables

For the fields in G let $p=101$ and $r\ge1$. Among $(\mathbb{Z}/p^r\mathbb{Z})^3$-extensions unramified away from $p$ containing the cyclotomic layer of degree $p^r$, the ordinary $p$-class group has minimum order $p^{3r}$. It is then $(\mathbb{Z}/p^r\mathbb{Z})^3$. The numbers attaining this minimum are $p^{4(r-1)}$ times $p(p+1)(p^2+1)$ and $p(p-1)(p^2-1)$, respectively.

## What changes when the prime does not split completely?

Fix a CM field and any prime, including two. Choose the places of the real subfield at which the minus unit coordinate is nonzero. This set is the support. Let $h$ count the chosen places that remain single in the CM extension, including ramified places. On a dense open part of every nonempty support the [generic defect](paper/places.tex) is exactly

$$
\max(0,h-1).
$$

This uses no rank or independence hypothesis. With no split pairs the defect is the support size minus one at every point. On the full support the generic value is preserved at every prime under arithmetic equivalence, even in the example in G. In contrast, the [other pair](paper/partner.tex) has the same signed representation but its generic values differ on a set of primes of density $1/4$. Exactly one value is positive on a set of density $3/16$.

**Which primes admit at least one positive direction?** For degree $2d\ge10$ the [place criterion](paper/which.tex) is sufficient without any rank hypothesis.

1. At least two places of the real subfield lie over $p$.
2. No place of local degree $d-1$ in that subfield splits in the CM extension.

Then a whole anticyclotomic projective line works off finitely many points. Five or more places of the CM field over $p$ always suffice. The [formal proof of the linear criterion](lean/Gross/ChoiceLaw.lean) works with blocks of different dimensions. The two conditions are also necessary under the [two rank assumptions](paper/capacities.tex). The logarithm hypothesis of LG Theorem 1.1 on algebraic arguments in $\mathbb{C}_p$ gives those ranks for every CM field.

If the real subfield is Galois, the first condition alone is necessary and sufficient at every prime unramified in it. This is unconditional and also covers ramified primes when the real subfield is abelian. For the [degree-eighteen example](paper/higher.tex) the density of primes admitting positive defect is $1/3$. The density for which generic minus defect is positive is only $1014/4608$.

The [finer classification](paper/capacities.tex) assumes two ranks and independent block entries. These follow from LG Theorem 1.1 on algebraic arguments in $\mathbb{C}_p$ and absolute irreducibility of the signed action. Let $s$ be the support size, $z$ the number of silent split pairs, and $k=1+\delta$. For a place on the support, let $f_j$ be its local degree in the real field, reduced by one at a nonsplit place. Put $m=k+z-h$. Over an algebraic closure the exact test is

$$
1\le k\le s,\qquad m\ge0,\qquad \sum_j\min(f_j,m)\ge km.
$$

Over $\mathbb{Q}_p$ every nonempty stratum has dimension $\sum_j f_j-km+k-1$. On it the least transcendence degree of a projective direction over the indicated unit logarithm field is $z+(k-1)m$. The paper gives simultaneous degrees of the local unit lines, the full local restrictions up to proportionality, the global direction and their union. A separate index formula records possible degrees of closed points through a gcd of Kostka numbers.

Write $H$ for the number of all nonsplit real places over $p$, and set $k=1+\delta$. Under these independence and rank hypotheses the [closures](paper/which.tex) in the projective minus space have two forms. For $1\le k\le H$, the closure at level $k$ is the union of the subspaces on which any $H-k$ entire local restrictions vanish. For $k\ge\max(1,H)$, each nonempty level has closure of codimension $(k-1)(k-H)$. The largest geometric level is preserved by arithmetic equivalence away from ramification. The rational levels can distinguish the two fields in G.

### Can the sets of primes differ at exactly one prime?

Yes, unconditionally. Write $\mathcal P(K)$ for the primes admitting at least one direction of positive defect. Take the totally real septics $F_1,F_2$ of discriminant $670188544$ in the order of the [polynomials and proof](paper/ramified.tex). For every imaginary quadratic field $M$, the CM fields $K_i=F_iM$ are nonisomorphic and arithmetically equivalent. Their sets $\mathcal P(K_i)$ agree at every odd prime. If $2$ does not split in $M$ they agree everywhere. If $2$ splits in $M$, then

$$
\mathcal P(K_2)=\mathcal P(K_1)\cup\lbrace 2\rbrace,\qquad 2\notin\mathcal P(K_1).
$$

At $2$ the real local degrees are $1,6$ and $3,4$. In the split case the second positive locus is a projective four-space minus a line and a disjoint plane, all of defect one. In G the same real quartic on both sides has local degrees $1,3$ at $59$. The larger place splits only on the first side. The first field has no positive direction there. The second positive locus is a projective plane minus a line and one further point, all of defect one.

These are the two ways in which the place test can distinguish arithmetically equivalent fields. For a switch at unchanged degrees $1,d-1$, the integer $d-1$ must be odd, with $p$ of even order modulo every prime divisor other than $p$. If the degrees themselves change, the half-degree must be $1+q+\cdots+q^t$ with $q$ a positive power of $p$ and $t\ge2$. The [local argument](paper/ramified.tex) realizes all the indicated degree patterns as permutation actions of local Galois groups. The global constructions above use specific fields. The [audit](audit/ramified.py) checks the arithmetic identities and the finite models.

## Can one recover the largest defect from finite layers?

Yes. Fix **any number field** and prime. Let $\Delta$ be the largest defect. At level $r$ take all cyclic extensions of degree $p^r$ unramified away from $p$ and infinity. In each extension $E$, remove the classes of primes above $p$ from its primary class group and take Galois coinvariants $B(E)$. Then

$$
\max_E\log_p |B(E)|=r\Delta+O(1).
$$

A single well-chosen tower gives this slope. The maximum allows layers which cannot be embedded in any tower. The [proof](paper/detection.tex) gives a sharper test. Sort the cyclic factors by decreasing order and pad by trivial factors. For each $j$ maximize the exponent index at position $j$. For $j\le\Delta$ this maximum is eventually $r$ plus a fixed integer, attained along one tower for all sufficiently large $r$. For $j\gt\Delta$ it is bounded. On a fixed tower of defect $\delta$ the entire group eventually consists of the torsion subgroup of the infinite coinvariants and $\delta$ cyclic factors of orders $p^{r+s_i}$. The integers $s_i$ are elementary divisor exponents of an explicit pair of lattices. The [finite checks](audit/detection.py) include nonliftable characters, torsion and nonsaturated local images.

The [bounded correction](paper/optimum.tex) is eventually periodic. It is eventually constant if at most $p+\Delta+1$ places have nontrivial image in the maximal abelian pro-p extension unramified outside $p$ and infinity. The paper also gives a rational counting series for the layers attaining the maximum. With one dyadic place of finite decomposition index at $p=2$, the gap between the two maxima of $\log_2|B(E)|$ over all layers and over layers in towers is eventually the signature deficiency of the units outside two. For $\mathbb{Q}(\sqrt{7})$ the two maxima are one and zero at **every** level.

## A class number formula for fields that need not form a tower

Let $K_\infty/K$ be any $\mathbb Z_p$-extension with generator $\gamma$. Fix a disjoint cyclic extension $M/K$ of degree $p^t$ with generator $\sigma$. In the compositum let $E_r$ be the field fixed by $\sigma\gamma^{p^{r-t}}$. These fields have degree $p^r$ over $K$. For $t\gt 0$, no $E_r$ is contained in $E_{r+1}$.

For all sufficiently large $r$ the full ordinary $p$-class group satisfies the [elementary divisor formula](paper/moving.tex)

$$
C(E_r)\simeq\bigoplus_{i=1}^{\lambda_K} D_{r+b_i}\oplus\bigoplus_{h\ge1}D_h^{m_h p^{r-t}+c_h},\qquad D_j=\mathbb{Z}/p^j\mathbb{Z}.
$$

The shifts $b_i,c_h$ are fixed integers, with only finitely many nonzero $c_h$. The long factors use the original tower's $\lambda_K$. The multiplicities $m_h$ of the Iwasawa factors $\Lambda/(p^h)$ come from the tower after base change to $M$. In particular

$$
\log_p|C(E_r)|=\mu_M p^{r-t}+\lambda_K r+\nu.
$$

This holds without assuming either invariant vanishes. At $t=0$ the last equation is the classical Iwasawa formula. The [module tests](audit/moving.py) include nonzero $\mu$-parts and finite torsion, where dropping a finite error could change an elementary divisor.

## When do the full groups stay bounded?

For a totally real $F$ satisfying Leopoldt at $p$, finitely many choices of the character in this construction account for **every** sufficiently deep cyclic extension unramified outside $p$ and infinity. Use cyclotomic invariants and put $F^\ast=F$ for odd $p$ and $F^\ast=F(i)$ for $p=2$.

- The ranks of the ordinary $p$-class groups are bounded exactly when $\mu_{F^\ast}=0$.
- Their orders are bounded exactly when also $\lambda_F=0$.
- For abelian $F$ the ranks are bounded unconditionally. The order bound is equivalent to Greenberg's conjecture for $F$ at $p$. The group formed by the bounded factors eventually depends only on the real places becoming complex.

Let $F$ be totally real with one dyadic place and odd ordinary class number. Assume Leopoldt at two. Among **all** cyclic extensions of $F$ of $2$-power degree unramified outside two and infinity, boundedness of the orders of the ordinary $2$-class groups is equivalent to vanishing of the cyclotomic Iwasawa $\mu$ of $F(i)$. It is also equivalent to equality of the signature deficiencies of the ordinary units at two consecutive layers of the real cyclotomic tower, starting anywhere. These conditions hold for every abelian $F$ with the stated splitting and class number. In the bounded case, eventually the whole group with its action is a quotient of a fixed narrow class group. The real places that become complex determine the quotient.

The [explicit family and proof](paper/dyadic.tex) use primes $q\equiv3$ and $\ell\equiv7$ modulo eight. Put $n=2^j$, $j\ge0$, and

$$
L_n=\mathbb{Q}(\zeta_{4n})^+(\sqrt{q\ell}),\qquad m=2^{v_2(\ell+1)-2},\qquad h=\min(n,m).
$$

At every level the maximum of $\log_2|B(E)|$ over $L_n$ is $h$ and the only tower gives zero. A single finite torsion module at $L_{2m}$ determines all the counts. At sufficiently deep levels the ordinary $2$-class group is the direct sum of $a$ copies of the regular binary module for the cyclic group of order $m/h$. For a uniformly chosen extension the distribution of $a$ is binomial with $h$ trials and success probability $2^{-2n/h}$.

**Example.** For every $r\ge4$ there are eight cyclic extensions of $\mathbb{Q}(\sqrt{21})$ of degree $2^r$ unramified outside two and infinity. Six have odd class number. For each of the other two the ordinary $2$-class group is $(\mathbb{Z}/2\mathbb{Z})^2$ and the Hilbert $2$-class field is

$$
E\left(\sqrt{5+4\sqrt{2}},\sqrt{5-4\sqrt{2}}\right).
$$

The independent checks use [units and local powers](audit/dyadic.py), [finite character enumeration](audit/binary.py) and [real signs, actions and radicals](audit/realclasses.py).

## Distribution at a fixed prime

In the CM case assume the two ranks and the independence of the block entries as in the finer classification above. Let $H$ count nonsplit places above $p$ in the real field. Put $u=\max(0,H-1)$ and $b=|H-1|$. Choose a direction from primitive characters with normalized Haar measure. Use $\eta=0$ for anticyclotomic directions and $\eta=1$ for all directions. For $1\le j\le\Delta$ set

$$
c_0=0,\qquad c_j=\eta+v_j(v_j+b),\qquad v_j=\max(0,j-u).
$$

The probability that the coinvariants have a quotient $(\mathbb{Z}/p^m\mathbb{Z})^j$ is bounded above and below by positive constants times $p^{-m c_j}$. This holds for infinite towers and for layers with $r\ge m+C_0$ for a fixed $C_0$. It also holds for the uniform choice of **all** cyclic layers when $\eta=1$. The [distribution theorem](paper/laws.tex) gives joint tails, a finite mixture of rectangular Haar matrix laws on the anticyclotomic space and the exact growth exponents of all positive moments at finite levels.

For example, suppose $p$ splits completely, $d\ge5$ and the hypotheses of D hold. For infinite towers the order of the coinvariants then has finite mean but infinite second moment among anticyclotomic directions. Among all directions the second moment is finite but the third is infinite. The [matrix checks](audit/laws.py) compute elementary divisors using minors and compare the resulting counts with the probability law.

### What if just two primes have full decomposition?

Let $K$ be totally imaginary with exactly two primes over $p$. Suppose the image of each decomposition group in the maximal abelian pro-p extension unramified away from $p$ is the whole Galois group. Every direction has defect zero. In every finite Galois $p$-extension $E/K$ unramified away from $p$, the ordinary $p$-class group is cyclic, and its norm to the maximal abelian subextension is an isomorphism. The [two-prime formulas](paper/twoplaces.tex) determine the group, the norm and extension maps, and the counts for abelian layers.

For example, take $p=2$ and $K=\mathbb Q(\sqrt{-q})$ for any prime $q\equiv 7\pmod{16}$. Among the abelian extensions of degree $2^n$ unramified away from two, the number with ordinary $2$-class group of order $2^a$ is

$$
(5(n-a)+1)\varphi(2^a),\qquad 0\le a\le n.
$$

For $a\gt 0$ the least relative degree principalizing this group within the same abelian family is $2^a$. There are exactly **one or five** such minimal overfields. The [finite checks](audit/twoplaces.py) enumerate subgroups and inclusions independently of the generating functions.

## How much does the zeta function determine?

The [two fields](paper/equivalent.tex) share a real quartic field and have the same Dedekind zeta function. The minus regulators are conjugate by a rational matrix. They even have the same scaled determinant modulo $101^5$, namely $5244507208$. Their individual local restrictions distinguish them.

| Field in G | Scaled determinant modulo 101 | Chart discriminant modulo 101 | Cyclic extensions of degree 101 with nonzero group in H |
| --- | --- | --- | --- |
| First | 95 | 94 | 0 |
| Second | 95 | 96 | 196 |

Both ordinary ideal class groups are isomorphic to $\mathbb{Z}/24\mathbb{Z}\oplus\mathbb{Z}/4\mathbb{Z}$. After quotienting by the classes of all primes above $101$, their orders are **6 and 2**, respectively. These are orders of the full quotient groups, before taking primary parts. The [class number computation](paper/class.tex) includes an independent [interval calculation](audit/analytic.py) and [ideal certificates](audit/classgroups.py).

For every finite set of rational primes the class group after inverting them in the first field surjects onto the corresponding one in the second. The kernel has order one or three. When a single rational prime varies, the set where the kernel has order three has natural density $23/243$. Among completely split primes the relative density is $8/81$. The [proof](paper/density.tex) uses a second prime, $419$, to compute the image of the cubic characters. An [enumeration](audit/density.py) checks both tests on all 3,888 group elements.

In the common cyclotomic tower the ordinary and split primary class groups match at all levels, compatibly with the Galois action and norm maps. In contrast, over the second field the [first layer with a nonzero group](paper/finite.tex) can be prescribed arbitrarily. The group here is the primary class group with the classes of primes above $p$ removed. Over the first field this group is zero throughout every tower.

Put $p=101$. Over the second field, for $1\le m\le r$ the number of cyclic extensions in H with coinvariant order at least $p^m$ is

$$
2p^{r-1}\left((p-3)p^{3(r-m)}+4(p-1)\sum_{e=1}^{r-m}p^{3(r-m-e)}\right).
$$

The four deleted residue points account for the sum. The [class number bound](paper/class.tex) uses integer sixth powers to bound an Euler product. The [local checks](audit/layers.py) compute elementary divisors directly from the local kernels. The coinvariant orders do not give the full class numbers.

There is also a classification of the whole tower. Write $X'$ for the Galois group in the definition of defect and $A$ for its coinvariants. Over the second field, whenever $X'$ is nonzero there is a unique delay $e\ge0$ and a unique $n$ in the positive integers or infinity such that

$$
|B_r|=p^{\min(n,\max(0,r-e))},\qquad A\simeq\mathbb{Z}_p/p^n\mathbb{Z}_p.
$$

Here $B_r$ is the finite coinvariant group in H and $p^\infty\mathbb{Z}_p=0$. Every pair occurs. Normalize Haar measure on primitive characters to mass one and project to directions. The probability that $X'$ is nonzero equals

$$
\frac{2}{p^4+p^3+p^2+p+1}\left(p-3+\frac{4(p-1)}{p^3-1}\right)=\frac{2019396}{1082855654515}.
$$

Conditional on nonvanishing, the delay and the final order are independent. The probability that $n\ge m$ then equals $p^{-3(m-1)}$ for $m\ge1$. The eight deleted points in G form the intersection of the boundaries of all the loci $|A|\ge p^m$. See the [proofs](paper/finite.tex) and [finite tests](audit/layers.py).

## Ordinary class groups in three-variable towers

Consider the extensions in J at level one. For each field there are 105,111,206 extensions. Write $P$ for the Galois group of the Hilbert $p$-class field over the ground field. The table counts extensions by the dimension of the ordinary $p$-class group modulo the fourth term of the lower central series of $P$.

| Ground field | Dimension 3 | Dimension 4 | Dimension 5 | Dimension 6 |
| --- | ---: | ---: | ---: | ---: |
| First | 105,101,004 | 0 | 0 | 10,202 |
| Second | 103,020,000 | 2,080,800 | 2 | 10,404 |

In the first column the quotient is the full group. The remaining columns give lower bounds for its rank. The [three-step calculation](paper/triples.tex) determines the elementary divisors of the quotient and their frequencies at every exponent. One ingredient is the action of complex conjugation. It allows the local commutator errors at eight places to be corrected simultaneously while keeping the extension abelian over the specified layer. The [audit](audit/triples.py) checks the relations before reducing to the two projections.

For every three-variable tower containing the cyclotomic tower and attaining the minimum in J already at level one, the [full unramified module](paper/augmentation.tex) is $\mathbb{Z}_p^3$ with an explicit nontrivial action. We determine the ordinary primary class group of **every finite intermediate field** of that tower. Even outside such towers the paper gives a test for triviality of the action in a cyclic extension. Over the first field this action is always trivial.

For **either field** there is a [vanishing criterion](paper/vanishing.tex) with no cyclotomic condition. Write $X(E)$ for the ordinary unramified abelian pro-p group over $E$. At finite levels this is the ordinary primary class group. In the table, $E/K$ is unramified away from $p=101$. For $C=\mathbb{Z}/p^r\mathbb{Z}$ at any $r\ge1$, or for $C=\mathbb{Z}_p$, the same row counts the extensions with group $C^t$.

| Rank $t$ | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Extensions with $X(E)=0$ | 20 | 38 | 28 | 8 | 0 |

Among the twenty cyclic cases at each level, all eight places above $p$ are retained in the definition of the class group. In H their classes are removed. The [enumeration](audit/inertia.py) checks all inertia profiles with exponents up to three.

For the compositum of all $\mathbb{Z}_p$-extensions of either field, the unramified module has support of codimension at least three. We characterize the rank two direct summands of the minus part over whose completed group rings two generators suffice. The corresponding codimension bound for the general matrices of D is local at the augmentation prime and uses Log.

## When do all the classes become principal?

For each good three-variable tower $F$ of J let $E_r$ be the fixed field of $p^r\operatorname{Gal}(F/K)$. For $1\le r\le s$ **every ordinary primary class at level $r$ becomes principal at level $s$ if and only if $2s\ge3r$**. More precisely, with $Y=X(F)$, the [control and transfer formulas](paper/residual.tex) are

$$
C(E_r)=Y/p^rY,\qquad N_{s,r}(u)=u\bmod p^rY,\qquad \iota_{r,s}(u)=p^{3(s-r)}u\bmod p^sY.
$$

Here $N$ is the ideal norm and $\iota$ is extension of ideals. The formula for $\iota$ works for any lift of $u$ to $Y$. The proof handles torsion in $Y$.

The same threshold holds for a large family over the degree-eighteen field at [all seven primes](paper/higher.tex). To obtain $F$, quotient the minus lattice by a direct summand of rank seven, keeping the cyclotomic direction. Test the two-dimensional annihilator of the summand modulo $p$. Its whole projective line over the algebraic closure must avoid the points of increased wedge nullity. This is a [rank test](audit/sections.py) on a single matrix with 63 rows and 72 columns. Each of the 36 coordinate pairs works and at least a proportion $(1-27/p)^2$ of all residue planes work. At every lift of each successful plane,

$$
p^{18r}\le |C(E_r)|\le p^{28r}.
$$

The ordinary unramified module over the full compositum needs between 32 and 42 generators over the completed group ring of the seven-dimensional summand. This proves **global codimension at least three** at the seven primes. These computations and the [finite group checks](audit/capitulation.py) use no logarithm-independence assumption.

The [arbitrary-layer formula](paper/transfer.tex) also works without cyclotomic containment. For $K\subseteq E\subseteq E'\subset F$ finite, put $[E':E]=p^m$. Let $B_E$ be the lattice fixing $E$ in the Galois group of the full compositum. Let $N'$ be generated by the inertia vectors multiplied by their respective orders over $K$ in the target layer $E'$. Then

$$
\exp\operatorname{im}\big(C(E)\to C(E')\big)=\exp\big((p^m B_E+N')/N'\big).
$$

Here $\exp$ denotes the exponent of a finite abelian group, with value one for the trivial group. If all inertia orders are equal to the exponent $p^t$ of the target Galois group, all classes become principal precisely when $m\ge t$. The proof gives the group structure of the image as well. In particular for the two octic fields at 101 it determines that structure throughout each good three-variable tower.

How small can a target field be? Fix the lower field and try every basis chosen from the inertia vectors. In each basis take the smallest diagonal lattice containing $B_E$. Let $p^{a_1},p^{a_2},p^{a_3}$ be the elementary divisors of its quotient by $B_E$, in increasing order with ones allowed. The least relative degree giving total capitulation is $p^{m_0}$, where

$$
m_0=\min_{\text{bases}}\max\left(a_3,\left\lceil(a_1+a_2+a_3)/2\right\rceil\right).
$$

This minimum in $F$ stays the same among all finite abelian $p$-extensions of $K$ containing $E$, unramified away from $p$ and with Galois group **over the ground field** generated by at most three elements. The [minimum theorem](paper/least.tex) also gives the smallest possible image exponent for each prescribed relative Galois group.

Among the minimizers in J, the numbers admitting total capitulation in **one cyclic step** within this range are

$$
12p(p+1)p^{2(r-1)}-50,\qquad 12p(p-1)p^{2(r-1)}-50
$$

for the first and second field respectively. Here $p=101$. Whenever this is possible the least cyclic degree is $p^r$. The [independent tests](audit/least.py) check all pairs of the twelve marked points on both sides and compare the minimum formulas with direct enumeration of target lattices.

## Hasse norms in every abelian extension ramified only at 101

Let $C_j=\mathbb{Z}/p^j\mathbb{Z}$ with $p=101$. The Hasse norm obstruction consists of everywhere local norms modulo global norms. For a fixed tower $T$ let $m(T)$ be the largest $j$ for which the extension contains the entire level $j$ of $T$. Level zero is the ground field.

- Over the first field take the full anticyclotomic tower $T$ of rank four. The obstruction is $C_{m(T)}^2$. It can be nonzero even when the norm principle holds in every bicyclic subextension.
- Over the second field let $T_1,T_2$ be the rank two towers corresponding to the two unpunctured lines. The obstruction is $C_{m(T_1)}\oplus C_{m(T_2)}$.

The [proof](paper/norms.tex) uses [Tate's theorem and the alternating form calculation](https://arxiv.org/pdf/1508.02518v4#page=34). Among all abelian extensions of degree $p^n$ unramified away from $p$, the limiting proportions with nonzero obstruction as $n$ increases are $p^{-16}$ and $2p^{-8}-p^{-16}$.

A tower is locally cyclic when all finite layers have cyclic decomposition groups at every place. For any number field and prime, the closure in A consists exactly of directions belonging to locally cyclic towers of rank $r+1$. The relation with finite layers gives a second count for H. Over the second field, each of the two planes gives 105,090,702 extensions of type $C_2\oplus C_1$ whose norm one torus satisfies weak approximation. Exactly 100,969,902 of these are locally cyclic. The [tests](audit/norms.py) compare the ten-column restriction matrix with the two projections and check the incidence counts.

## How many parameters do subfield logarithms determine?

Assume Log as in D. Consider the action on differences of conjugate embeddings. When this action is absolutely irreducible, adjoining the normalized logarithms of **all** nonzero algebraic elements of $\mathbb{Q}_p$ of degree less than $2d$ leaves all $d^2$ regulator entries algebraically independent. At degree $2d$ the logarithms already generate every entry. The same transition holds when bounding the degree of each input field's intersection with the normal closure.

More generally let $n_\nu$ be the dimensions of the distinct irreducible constituents over an algebraic closure. For any family of subfields of the normal closure let $r_\nu$ be the dimension of the sum of the corresponding fixed spaces in constituent $\nu$. Adjoin the logarithms of the nonzero elements of those subfields to the field generated by logarithms of algebraic elements in $\mathbb{Q}_p$ that are units at every place over $p$. The [subfield calculation](paper/degrees.tex) gives the remaining transcendence degree of the regulator over the enlarged logarithm field as

$$
\sum_\nu n_\nu(n_\nu-r_\nu).
$$

It also identifies the intersection of the two fields. The [finite tests](audit/orbits.py) compare averaging operators with functions on cosets for all 4,753 unordered pairs of different subgroups of the signed permutation group in dimension three.

For **every CM field of degree at most 30** at a completely split prime, assume Log. A direction whose projective coordinates are algebraic over the field of logarithms of elements that are units at **every** place above $p$ then has defect zero and wedge nullity one. This [exclusion theorem](paper/multiplicity.tex) needs no hypothesis on the sign changes. It also holds in any prime half-degree and when some subgroup transitive on the pairs has all multiplicities at most two. For each present constituent of multiplicity $m$ in the minus space the wedge bound for such a minus direction is $\max(1,m-1)$. The proof compares poles of a matrix identity and reduces the low degrees to one regular action of the alternating group on four letters. For arbitrary signs the same exclusion holds in half-degrees $q,2q,q^2,2q^2$ for any prime $q$. For prime half-degree one has more. Write $E$ for the algebraic closure of the all-places unit logarithm field in an algebraic closure of the local field. Let $b$ be the projective transcendence degree over $E$. For **every minus direction**, including points with zero coordinates, the [two Fourier transforms](paper/orbit.tex) give

$$
w+\tau_{E(R)}([x])\le b+1.
$$

Here $\tau$ denotes transcendence degree. The [first parameter](paper/firstcost.tex) gives a stricter result. **For every prime half-degree at least five, the least projective transcendence degree over the all-places unit logarithm field of a positive direction is exactly two.** The same answer holds for its closure. A common irreducible factor of the rank tests would restrict on each pair of frequencies to a linear factor with a simple root. Examining the remaining coefficients forces a relation over the algebraic numbers. For attainment, five consecutive positions give a smooth ruled surface on which two normalized coordinates can be chosen rationally.

Under just the numerical part of Exp the same minimum of two holds for the exponential cost over this field. In prime half-degree $w$ is at most one plus the exponential cost. At cost zero the small-degree and Sylow subgroup exclusions also persist.

Take the [cyclotomic field of conductor 163](paper/periodic.tex) at $p=8803$. A projective line has precisely **18 positive directions** and a further point with defect zero and $w=27$. These counts are unconditional. Under Log all 19 points have projective transcendence degree one over the all-places unit logarithm field. Here 27 is the exact maximum of $w$ at that cost.

The [interpolation proof](paper/recovery.tex) gives a finite recovery procedure. Extend the spectral projectors of a signed cycle to a basis of the matrix algebra. If $1\le r\lt w$, discard the coefficients of any $r$ projectors detected by the direction, in prime half-degree. They are jointly algebraic over the field of the direction and the remaining coefficients, with degree at most

$$
\left\lfloor \binom{d-1}{r}\bigg/\binom{w-1}{r}\right\rfloor .
$$

The proof constructs simultaneous eigenvectors on a space of degree $r$ forms. An interpolation example attains the bound for the auxiliary matrix problem.

### How many fields at the threshold are needed?

In the absolutely irreducible split case under Log, allow the logarithms of all nonzero elements of $\mathbb{Q}_p$ algebraic over $\mathbb{Q}$ that are units at every prime over $p$, and of all those of degree below $2d$. Then supply the logarithms of each of $h$ further embedded fields of degree at most $2d$ separately.

For $d\ge5$ the minimum $h$ for a positive direction **rational over the resulting field** is [five](paper/supply.tex). The same holds over odd degree extensions. If algebraic coordinates in $\mathbb{Q}_p$ are allowed, four suffice precisely when some principal four-position Gram determinant is a square there. Otherwise the minimum is five.

There is a sharp [bound outside a supplied subspace](paper/offspace.tex). Give the values of $R$ on any rational subspace $U$ over the base of logarithms of algebraic elements that are units at all places over $p$. Call the resulting field $B$ and write $\tau_B$ for transcendence degree over it. On a fixed stratum as in D, for $x\notin U$ one still has

$$
\tau_B([x])\ge Q-k+\tau_{B(R)}([x]).
$$

In each nonempty relatively open part outside the subspace all values from $Q-k$ to $s-1$ occur, with Hausdorff dimension $b-(Q-k)$ at value $b$. This holds even when only one column remains unknown. The paper gives a joint version with exponential cost under Exp.

### All 1,024 patterns in a single field

In the [degree-ten example](paper/scroll.tex) a ruling is a line of minus directions on which each pair of local forms $x_i,(Mx)_i$ has rank one, with $M=R/p$. At each of five indices ask if there is a rational ruling on which the first form vanishes identically. Ask the same question about the second. The [prime certificates](audit/periods11.json) realize every list of ten answers, unconditionally. Each yes gives exactly two rulings. For the four-field question under Log, an index in the first set can be omitted. At $617$ one needs all five conjugate fields even for algebraic coordinates. At $2663$ four suffice.

At these **1,024 completely split primes** the closure of the positive locus is a smooth scroll of degree five parametrized by an elliptic curve $C$. Delete five plane cubic sections to get the positive locus. The [order distribution](paper/scroll.tex) for cyclic layers in the sense of H detects both the point count $N$ of the reduced curve and the size of the second set. For layers of degree $p^r$ the number with coinvariant order $p^r$ is

$$
p^{2(r-1)}\big((p-4)N+10\big).
$$

At $617$ the curve has 573 points and 351,259 layers attain the maximum for $r=1$. The [arithmetic check](audit/decic.py) computes the curve counts in the paper on two distinct plane models each. A [separate check](audit/scroll.py) tests the order formula at crossings and at horizontal rulings.

## Why points are deleted

Write $L_v$ for local restriction and $x$ for a character. Before quotienting by $x$, localization gives the space

$$
\mathcal{F}(x)=\lbrace y\mid L_v y\in\mathbb{Q}_p L_v x\text{ for every }v\mid p\rbrace.
$$

Its dimension is $1+\delta(x)$. Wedge nullity is the dimension obtained by imposing the exterior equations $L_v x\wedge L_v y=0$ alone. If $L_v x=0$, the span condition requires $L_v y=0$. The exterior equation then vanishes identically. The discrepancy explains the punctures in E and can grow without bound in B.

| Prime | Plus minor | Minus determinant | Discriminant | Exceptional directions |
| --- | --- | --- | --- | --- |
| 509 | 153 | 506 | 212 | None |
| 1619 | 1289 | 901 | 514 | Two lines with four deletions each |

The table gives residues after multiplying logarithms by $(p-1)/p$. A nonsquare rules out either line at 509. The two simple roots at 1619 lift to the local field. The [integer checks](audit/octic.py) also count the planes over each residue field using exterior coordinates. These are the first two completely split primes of this field.

At 1619 the two planes before projectivization are complementary. On each one, the first two coordinates determine the last two by a linear map. The two matrices of these maps and the eight local slopes determine the full regulator. Under Log their sixteen entries together are algebraically independent over the larger logarithm field. This last conclusion is conditional. The description of the two lines is unconditional.

## Can a closure fail to be constructible?

Yes, even for an abelian CM field. Take $K=\mathbb Q(\zeta_{29})$ and $p=233$. On the [line defined by six silent pairs](paper/descent.tex), **every direction has defect zero** and wedge nullity six. Over an algebraic closure exactly five thin three-spaces pass through each point. To be a limit of directions of defect two, at least one of these spaces has to be defined over $\mathbb Q_{233}$.

| Number of rational thin three-spaces through the point | Residue discs on the line |
| --- | --- |
| 0 | 77 |
| 1 | 96 |
| 2 | 41 |
| 3 | 16 |
| 5 | 4 |

Precisely **157 of the 234 discs** are in this closure. Both the set and its complement are infinite. A finite Boolean combination of polynomial zero sets on the line cannot do this. The [calculation](audit/descent.py) starts from a Jacobi sum. In the degree-26 subfield of $\mathbb Q(\zeta_{79})$ at $1423$, exactly **598 of 1716** directions with six silent pairs fail the same descent test. Neither example assumes logarithmic independence.

The [degree-five cover](paper/cover.tex) over the line at $233$ has genus $80$, geometric group $S_5$ and $168$ simple branch points. Extend the **coefficient field** by any finite extension of residue degree $f$. The relative boundary on the parameter line consists of thirteen points if $13\mid f$ and $39\nmid f$, and is empty otherwise. As $f$ increases the invariant probability of membership tends to $19/30$. The [branch calculation](audit/cover.py) checks both projections, including their exceptional parameters.

### How many points can fail descent?

In the signed model with independent entries all geometric level tests descend in sizes up to 12. In size 13 the difference is always finite. Nonconstructibility can occur in every size from 14 on. We also obtain the [sharp arithmetic thresholds](paper/normal.tex) of degrees 26 and 28 within the independent sign change class. Only the lower bounds here use Log.

In size 13 the [finite multiple fibres](paper/multiple.tex) over an algebraic closure consist of **264,121 directions and 533,390 flags**. A flag records a direction and one thin three-space through it. The three possible silent set sizes are 4, 5 and 6, giving 70, 165 and 1 directions per set. The first number is a coefficient of a bidegree intersection product. The second uses a plane blown up at eight points. The last gives a quintic.

In a [degree-26 CM field from real Gaussian periods](paper/normal.tex) at $p=2526299$, the **entire** difference is [computable unconditionally](paper/clusters.tex). Only level two contributes. The table counts directions with finitely many but at least two geometric witnesses.

| Silent pairs | Rational directions | At least one rational witness | Failure of descent |
| --- | ---: | ---: | ---: |
| 4 | 720 | 353 | 367 |
| 5 | 1268 | 617 | 651 |
| 6 | 1716 | 1048 | 668 |
| Total | 3704 | 2018 | **1686** |

Each missing direction has defect zero. Under finite extension of the coefficient field the number of failures depends only on the residue degree $f$. It vanishes exactly for $1280\mid f$, has maximum 67,497 and has least period $2\operatorname{lcm}(1,2,\ldots,165)$. The [local checks](audit/fibres.py) use the [individual points and signed residue degrees](audit/fibres53.json). A separate [matrix calculation](audit/matrix13.py) recovers the closed points, including their fields and the two sheets over each.

The [degree-28 example](paper/normal.tex) at $p=1282033$ has a line where one point lies on the relative boundary already over $\mathbb Q_p$. There are **811,615 complete residue discs** in the second closure. Just one more contributes, through a local square test. The boundary point reduces to $168688$. The two projections of the genus-80 curve give independent [cycle-type](audit/quintics.py) and [Frobenius trace](audit/frobenius.py) checks. For a residue extension of degree $f$ the boundary has no points when $3\mid f$ and otherwise has one or 68 according as $67$ does not or does divide $f$.

## A degree-eighteen field

The [seven-prime calculation](paper/higher.tex) needs no logarithm hypothesis for the following counts. Put $\theta=2\cos(2\pi/19)$ and $A(T)=-T^5-T^4+4T^3+4T^2-2T$. Take the CM field $\mathbb{Q}(\theta,\sqrt{-A(\theta)})$. The table lists its first seven completely split primes.

| Prime | Projective planes carrying defect two | Maximum defect | Frobenius cycle lengths |
| --- | --- | --- | --- |
| 237689 | 2 | 2 | 1, 1, 3, 7, 10, 10, 10 |
| 260983 | 0 | 1 | 5, 11, 26 |
| 319541 | 1 | 2 | 1, 3, 15, 23 |
| 354047 | 1 | 2 | 1, 2, 3, 5, 13, 18 |
| 443347 | 1 | 2 | 1, 4, 6, 11, 20 |
| 468463 | 1 | 2 | 1, 8, 9, 10, 14 |
| 479599 | 3 | 2 | 1, 1, 1, 2, 2, 2, 7, 9, 17 |

The planes are pairwise disjoint. On each, remove nine lines to get the defect-two locus. A point on precisely one line has defect one. The 36 pairwise intersections have defect zero. Wedge nullity stays three. The [integer certificates](audit/degree18.py) account for all 42 geometric solutions at each prime. Over a finite extension of the coefficient field with residue degree $b$, add the cycle lengths dividing $b$ to count the planes of the linear model.

There is an **unconditional count at every level** for the same field and primes. For $l$ planes in the table, the number of cyclic extensions of degree $p^r$, unramified away from $p$, whose split class group coinvariants are exactly $(\mathbb{Z}/p^r\mathbb{Z})^2$ is

$$
l(p^2-8p+28)p^{2(r-1)}.
$$

At $479599$ this gives 690,034,092,111 extensions at level one. At $260983$ the coinvariants are cyclic at every level. No group at any of these seven primes needs more than two generators.

The [exact joint law](paper/deep.tex) gives both elementary divisor exponents when both factors are nontrivial. For infinite towers, conditional on two nontrivial factors, the smaller exponent is independent of their difference. Its tail from $m=1$ is $p^{-6(m-1)}$ among anticyclotomic directions and $p^{-7(m-1)}$ among all directions. The [independent check](audit/deep.py) compares the result with the 18 original local subgroups through precision $p^6$, with prescribed zero coordinates and unequal exponents.

At 479599 the three underlying vector spaces are complementary. Under Log their 27 slopes and 54 remaining normalized frame entries are jointly algebraically independent over the enlarged logarithm field. Over that field with the regulator adjoined, each slope has degree 42. Choosing one slope from each of the three solutions gives joint degree $42\cdot41\cdot40=68880$.

The [largest factor](paper/largest.tex) has a separate unconditional law at **all seven primes**, including $260983$. Write $p^{a_1}$ for its order, using $a_1=0$ for the trivial group. Let $\eta=0$ for anticyclotomic directions and $\eta=1$ for all directions. Uniformly for $r\ge n\ge1$ we get

$$
p^{(2+\eta)n}\Pr(a_1\ge n)=C_\eta(r-n)+O(p^{-\epsilon n}).
$$

The constants are positive, bounded and nondecreasing in the number of extra digits. Their limit gives the law on towers. The proof counts marked planes by a four by four Gram determinant. It controls singular fibres by [iterating a binary invariant](audit/invariants.py) in degrees 4, 8, 16, 32 and 64. The [local tests](audit/marked.py) check the Jacobian, the weights of zero coordinates and the multiplicity of a mark.

At the other six primes the probability of $a_1\ge n$ and $a_2\ge m$ together is comparable to $p^{-(2+\eta)n-4m}$ for $1\le m\le n\le r$. For example, at $260983$ the fourth moment of the group order grows like $p^{(2-\eta)r}$. At the other primes it grows like $(r+1)p^{(2-\eta)r}$.

The [four-position calculation](paper/supply.tex) is unconditional. In increasing order of these primes, the numbers of successful four-element supports among 126 are $61,56,67,67,62,68,65$. Each contributes two disjoint projective lines, with nine points deleted on each. There are no positive directions of smaller support. The [audit](audit/supply.py) checks both roots of every quadratic simultaneously, including all the deleted points.

### What if radicals, logarithms and exponentials are free?

At $479599$ suppose one may start with all algebraic constants and their normalized logarithms. Allow field operations, arbitrary radicals, logarithms of nonzero inputs and convergent exponentials. Each further polynomial step chooses **one root** over the current field. Under the numerical inequality in [Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L239-L250) over $\mathbb{C}_p$, obtaining a point of defect two requires a polynomial step of degree at least 42. To get one point on each of the three planes, the list of degree bounds has to contain an ordered subsequence at least as large, position by position, as one row of this table.

| Polynomial steps used | Minimal ordered bounds | Least possible maximum |
| --- | --- | --- |
| One | 11,480 | 11,480 |
| Two | 42 then 820, or 861 then 40 | 820 |
| Three | 42 then 41 then 40 | 42 |

All four lists suffice, even for a construction inside $\mathbb Q_p$ from the field generated by logarithms of its algebraic elements. Each block of $b$ new labels among $u$ remaining solutions costs $\binom{u}{b}$ for a single step. Take the sum of the chosen slopes. Its degree is at most this bound. Distinct blocks have distinct sums, so the sum determines the block. It contains at most three roots, which can then be separated by radicals. At $237689$ the two planes give a single step of degree 861 or two steps of degrees 42 and 41. The [finite tower argument](paper/supply.tex) concerns exact expressions. It uses no differential hypothesis.

### Can nearby points share a polynomial step?

For an independent matrix, arbitrarily many [prescribed points on a single line](paper/marked.tex) can have independent symmetric groups over the field generated by the matrix entries. This holds for every finite set of distinct rational parameters on the degree-28 line in the independent sign example under Log. The conormal to a branch divisor recovers the silent set and the marked direction, distinguishing different pulling-back maps to one common matrix.

Now use the same numerical hypothesis over $\mathbb C_p$ and the free operations of the preceding paragraph. For $k$ distinct quintic marks, to name one chosen plane at each, or even all five at each, the [exact criterion](paper/quintics.tex) on the list of positive degree bounds is

$$
\sum_{a=1}^h \lfloor\log_5 D_a\rfloor \ge k .
$$

The logarithm in the display is real. Take the integer representatives of the residue parameters and infinity in the example at $1282033$. Computing all 1,281,680 planes lifting simple rational sheets takes at least 811,615 polynomial steps if each has degree at most five. This bound is attained. A single step instead costs degree $5^{811615}$. Even on one analytic sheet, the values at the $k$ parameters $jp^e$ for $0\le j\lt k$ cost $k$ quintic steps, however large the positive integer $e$.

For mixed independent factors, requesting one solution per factor costs the product of their degrees in any one batch, omitting degrees below five. The [Lean criterion](lean/Gross/FactorCriterion.lean) takes the initial actions and individual degree bounds as hypotheses. The [quintic version](lean/Gross/FactorAll.lean) includes the construction by radicals of all the remaining roots.

## What the three degrees measure

On the support the slopes are the ratios $(Rx)_i/x_i$. The projective direction is recorded by setting one nonzero coordinate equal to one. The last degree in D counts the two lists together. At 1619 the three possible triples on the punctured lines, under Log, are $(4,2,6)$, $(4,3,6)$ and $(4,3,7)$. Every nonempty open part of either line contains all three. Only countably many points on the lines have last degree six.

More generally, under D the locus with fixed support, silent set, defect and wedge nullity has dimension $s-Q+k-1$ whenever it is nonempty. Each allowed triple has Hausdorff dimension $c-(s+Q-k)$ in each relative open part. The closure of a nonempty level of defect at least $r\ge 1$ has codimension $r(r+1)+1$ in the full space. Full-support directions of defect exactly $r$ are dense there. The [local spectrum](paper/spectrum.tex) and the [dimension argument](paper/incidence.tex) distinguish the dimension of the locus from the degrees of individual points.

Under the same assumptions every one of the triples in D occurs densely even if the direction must be algebraic over the field obtained by adjoining the regulator entries. Thus, when the base also includes all logarithms of algebraic inputs that are units at every prime above $p$, the change at input degree $2d$ has a consequence for points. Below $2d$ the algebraic closure of the logarithm field inside $\mathbb{Q}_p$ has no directions of positive defect. At $2d$ this closure realizes the full spectrum of degrees measured over the preceding field.

## Can exponential evaluations replace some parameters?

For a tuple $u$ let $e_F(u)$ be the least number of parameters in a simultaneous presentation. In such a presentation one can specify inputs $z$ for the convergent local exponential $E$. Both $u$ and $z$ must be algebraic over the field generated by the base $F$, the parameters and $E(z)$. Thus even simultaneous equations are allowed. Equivalently,

$$
e_F(u)=\min_{y}\operatorname{trdeg}_{F(y)} F(y,u,\log_p y).
$$

Here $y$ ranges over all finite lists of nonzero elements of the local field. The empty list gives ordinary transcendence degree as an upper bound. The [additional result](paper/exponential.tex) assumes **Exp**, the restriction of [OpenAI's local Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L239-L250) to inputs in $\mathbb{Q}_p$ with $v_p(z)\gt 1/(p-1)$. We use the numerical inequality for lower bounds and the rank of the differential forms for Hausdorff dimension. D itself needs only Log.

Under the sign assumption in D, write $(A,B,C)$ for the ordinary triple and $(a,b,c)$ for the three minima allowing exponentials. Both triples obey D. In each nonempty relatively open part of the specified stratum the only further constraints are

$$
0\le A-a\le C-c,\qquad 0\le B-b\le C-c.
$$

Every such pair occurs on a set of Hausdorff dimension $c-(s+Q-k)$ there. This holds even if we require that for each of the three lists and all $j\ge0$, the first $j$ allowable exponential evaluations save as many parameters as possible, up to the total saving for that list.

For instance write $P=(4,2,6)$, $U=(4,3,6)$ and $V=(4,3,7)$ at $1619$. In the order (allowing exponentials, ordinary) the pairs are exactly $(P,P)$, $(P,V)$, $(U,U)$, $(U,V)$ and $(V,V)$. Even with arbitrarily many evaluations, a direction of positive defect there needs at least two parameters. The [finite checks](audit/exponential.py) test the two counting rules and truncated local series.

The [entry-by-entry result](paper/exponential.tex) measures the dependence on the regulator itself. Put $L=s+Q-k$ and let $U$ be the slopes together with the projective coordinates. For each allowed pair of triples the transcendence degree of $U$ over $F(R)$ runs from $C-c$ to $C-L$, including both endpoints. In particular, a positive saving $C-c$ forces $U$ to be transcendental over the full matrix field. The [tests](audit/inputs.py) reconstruct both rectangles using selected matrix entries and check all sublists in small models.

## Rational constructions and fields of definition

- In the independent matrix model over a field of characteristic zero, every support of size $s\ge (k+z-1)(2^k-1)+k$ with $z$ specified silent pairs carries a family of exact defect $k-1$ and wedge nullity $\max(k,z)$. The [construction](paper/rational.tex) is by linear solves over the input field. It also gives bounds when both nullities are prescribed.
- For square matrices with a missing diagonal this gives a rational section of exact corank $k$ at orders $1+(k-1)2^k$ and above. For $k=3,4,5$ these sufficient orders are 17, 49 and 129. Compare [Dressler and Krone, Proposition 4.1](https://arxiv.org/abs/2010.09777v2).
- For $k\ge2$, fixing all but $k(k+z)$ slopes in the base field gives a different problem. A single remaining slope generates the field of the whole solution over the field of matrix entries. Its degree is the number of standard tableaux of a rectangle with $k$ rows and $k+z$ columns. For simultaneously chosen solutions of distinct prescriptions those degrees multiply, even for overlapping supports. See the [field calculation](paper/fields.tex) and an [integer example with 165 independent quadratic classes](audit/fields.py).
- The arithmetic application of these independent matrix results uses Log. Over the field generated by the regulator and ordinary unit logarithms a direction of positive defect needs at least $k(k+z)+1$ slopes outside the ordinary logarithm field. Existence over the larger local field is a separate question.

For the [index calculation](paper/index.tex), allow any number of variable slopes. The index is the greatest common divisor of the degrees of closed points, even on an arbitrary nonempty open part of the solution variety. For a single rank condition in the independent matrix model it is the gcd of the numbers of standard tableaux of partitions with $k$ rows of length at least $k+z$ and total size at most the number of variable slopes. There is also a joint formula for two ranks. For the first condition, a point over an odd degree extension exists precisely when the number of variable slopes is at least

$$
z+1+B_z(2^{k-1}-1),\qquad B_z=\min\lbrace 2^j\mid j\ge0,\ 2^j\ge z+3\rbrace .
$$

When $z=0$, the [prime thresholds](paper/prime.tex) give the **index one** condition $n\ge 2^{k+1}-3$ for $n$ variable slopes. This gives a zero-cycle of degree one. A rational point requires a separate argument. For instance when $k=8$ all odd prime factors disappear at $n=238$, the index is two for $253\le n\le508$ and one from 509 onwards. The calculation includes higher valuations and sharp uniform thresholds for pairs of linear forms over characteristic-zero fields with a $\mathrm{pro}\text{-}q$ absolute Galois group.

## Real completions

The index gives a sufficient order of $2^{k+1}-3$ for general real matrices with the diagonal missing to admit a completion of corank at least $k$. In order nine, F answers [Dressler and Krone, Question 3.15](https://arxiv.org/pdf/2010.09777v2#page=9). The [example and proof](paper/nine.tex) use a positive quadratic form on the 84 three-row minors. The real obstruction can be checked with [positive.py](audit/positive.py) using only integer arithmetic for the form. A separate [certificate](audit/nine.py) verifies 21 disjoint conjugate pairs of complex solutions.

The typical coranks in order nine are exactly two and three. Every even number from 0 to 42 occurs on an open set as the number of real completions of rank six. The proof of the intermediate counts uses real branching and [Sottile's theorem](https://arxiv.org/abs/math/9904153) on an all-real intersection.

## Scope of the results

- A, B and E through J are unconditional. C is a criterion with two explicit rank assumptions. E and G verify the required ranks and square classes directly. In particular the uniform threshold $d=5$ for existence in B is optimal.
- D is conditional. LG denotes the [OpenAI manuscript on Leopoldt and Gross–Kuz'min, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L199-L211). We assume its restriction to algebraic inputs in $\mathbb{Q}_p^\times$ with rational coefficients. The normalized logarithm vanishes on $p$. The group hypothesis allows any subset of conjugate pairs to be flipped independently. The results also hold over the larger coefficient field described in the paper.
- In C and D the local minus pair is $(x_i,(Rx)_i)$. On the support the slope is $(Rx)_i/x_i$. A pair is silent when both entries vanish. The projective field is generated by ratios to one nonzero coordinate.
- In the linear model over an algebraically closed extension, assume the matrix entries are algebraically independent over the base field. Prescribe the support, silent set, $k\ge1$ and $t=w-z\ge0$. A minus direction exists exactly when $|k-t|\le z$ and $Q\le s$. For any integers $a,b\ge0$ with $a+b=s-Q$, there is one direction at which the slopes, projective coordinates and their union have transcendence degrees $Q+b$, $Q-k+a$ and $s+Q-k$, respectively. Allowing $w$ to vary leaves just $k(k+z)\le s$. These existence statements do not imply rational points over the original local field.
- The [Lean development](lean) proves the linear and topological results at the interfaces in the [verification guide](AUDIT.md). It constructs the normalized logarithm for every prime and proves the local character basis. In E and G it constructs the fields, enumerates the local embeddings, checks integrality and valuations, and computes the localization kernel on the space of all tuples of continuous local characters annihilating every diagonal $p$-unit. Identifying this calculation with the global Galois invariant uses class field theory and the localization theorem on paper. For G it compares permutation characters and constructs a module isomorphism. For H it proves finite duality, computes the commutator group in a cyclic extension with abelian kernel, and gives vanishing, orbit generation and the maximum count under the arithmetic presentation. For I it proves the descent of alternating forms and computes the two minima and both counts over arbitrary kernels at each level. For J it proves the good plane counts, the group law with central correction in scalar coordinates, the universal calculation of the third term in split coordinates, and the minimum, group type and count for the intrinsic class-three quotients. It transfers these conclusions to the full groups under an explicit comparison hypothesis. The class number bound, reciprocity, Tate's identification, the passage from commutators to class fields and the distributions are proved or invoked in the paper.

## Reproduce

Run the independent checks from the repository root with Python 3.11 or newer.

```sh
python -B audit/run.py
```

The two optional exhaustive checks in [matrix13.py](audit/matrix13.py) and [frobenius.py](audit/frobenius.py) use additional packages listed in the verification guide.

The formal and typesetting checks use Lean 4.24.0 with Mathlib v4.24.0 and a Unicode TeX engine. See [AUDIT.md](AUDIT.md) for setup, clean replay, theorem inventory and integrity verification.
