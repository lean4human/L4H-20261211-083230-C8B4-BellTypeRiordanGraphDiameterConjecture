# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The diameter conjecture for io-decomposable Bell-type Riordan graphs

## Original statement

    For every integer $n\ge 4$ and every io-decomposable Bell-type Riordan graph $G_n(g,zg)$ of order $n$, prove or refute
    $$
    2=\operatorname{diam}(PG_n)\le \operatorname{diam}(G_n(g,zg))\le \operatorname{diam}(CG_n).
    $$
    
    Moreover, prove or refute the following uniqueness assertion. Fix a single generating series $g$ for which the family $G_n(g,zg)$ is io-decomposable at every positive order. If $\operatorname{diam}(G_n(g,zg))=2$ for every $n\ge 4$, then $G_n(g,zg)=PG_n$ as labelled graphs at every positive order.

## Source or original work

    Gi-Sang Cheon, Ji-Hwan Jung, Sergey Kitaev and Seyed Ahmad Mojallal, Riordan graphs II: Spectral properties, first arXiv version, section Five, Conjecture Five dot One, page twenty-one. The authors attribute the conjecture to their companion paper Riordan graphs I: Structural properties, listed as reference three.

## Definitions and assumptions

    Let $g\in\mathbb Z[[z]]$ and put $f(z)=zg(z)$. The graph $G_n(g,f)$ is simple and undirected with vertex labels $1,\ldots,n$. For $1\le j<i\le n$, the labels $i$ and $j$ are adjacent exactly when
    $$
    [z^{i-2}]\,g(z)f(z)^{j-1}\equiv 1\pmod{2}.
    $$
    
    In the Bell case, io-decomposability means that the graph is proper, the even-labelled vertices induce a null graph, and the odd-labelled vertices induce $G_{\lceil n/2\rceil}(g,zg)$ via the natural relabelling $r\mapsto 2r-1$. Properness here means $g(0)\equiv 1\pmod{2}$, which makes consecutive labels adjacent. The diameter is the maximum shortest-path distance, equivalently the least integer $d\ge 0$ such that every pair of vertices is joined by a walk of length at most $d$.
    
    The Pascal graph is $PG_n=G_n(P,zP)$ with $P(z)=\sum_{k\ge 0}z^k=1/(1-z)$. The Catalan graph is $CG_n=G_n(C,zC)$ with
    $$
    C(z)=\sum_{k\ge 0}\frac{1}{k+1}\binom{2k}{k}z^k.
    $$
