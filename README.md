# Generic independence of squared edge extensions on every connected simple graph

**Michael Reale · Graviterra · 22 December 2026**

[Independent statement](Challenge.lean) · [Proof](TetraStereo/Rank.lean) · [Metadata](formalization.yaml) · [Local comparison](verification/report.json)

## Which edge produced the signal?

A normal mode stretches each spring by a signed amount. Squaring that amount erases the sign. One vector of squared extensions per spring gives only $n-1$ readings in an $n$-vertex connected graph. There can be as many as $n(n-1)/2$ springs. Taking products of pairs of readings gives exactly that many distinct entries. Do they distinguish all springs when the same springs generate the modes?

The theorem **Graviterra.Refocusing.graph_power_rank** answers yes for generic stiffnesses on every connected simple graph, for any fixed positive masses. This is the algebraic assertion of Theorem E5a in Michael Reale, *Mechanical refocusing and the forces a ring can hide*, Graviterra preprint, 22 December 2026, pp. 48–50. The proof and companion manuscript were developed together.

## What the statement says

Orient each edge $e=ij$ arbitrarily, put $c_i=1/\sqrt{m_i}$, and use coordinate vectors $e_i$. Define

$$
v_e=c_i e_i-c_j e_j,\qquad K(w)=\sum_e w_e v_e v_e^\top,\qquad
r_e=(v_e^\top K(w)^p v_e)_{p=0}^n .
$$

There is a real polynomial $P$ in the edge weights, nonzero at some strictly positive choice. For every $w$ with $P(w)\ne0$ the following hold.

1. The symmetric matrices $r_e r_e^\top$ are linearly independent. This conclusion has no eigenvalue or rank hypothesis.
2. For any finite family of eigenvectors $f_i$ of $K(w)$ such that $v_e=\sum_i(v_e^\top f_i)f_i$ for every edge, let $z_{ie}=(v_e^\top f_i)^2$. The matrices $z_e z_e^\top$ are linearly independent.

The second condition requires reconstruction with the specified coefficients. An orthonormal basis of internal modes works because all edges are perpendicular to the translation vector $(\sqrt{m_i})_i$. An orthonormal eigenbasis of the whole space works too. The same polynomial works for all these choices. No distinctness assumption on eigenvalues enters the implication.

The Lean statement quantifies over all positive $c_i$. It expresses connectivity by the constancy of every real function that agrees across each edge. Taking a component indicator shows why this rules out a disconnected graph. Each independence assertion tests all scalar coefficient families against all matrix entries. The upper triangle suffices by symmetry.

## How the proof works

1. [Incidence](TetraStereo/Incidence.lean) constructs the stiffness matrix and proves density for nonzero polynomial tests.
2. [Projector](TetraStereo/Projector.lean) builds rank tests by Gram determinants and extracts the kernel part of a symmetric matrix using a polynomial.
3. [Attachment](TetraStereo/Attachment.lean) adds a vertex at zero incident weight while keeping the new edge columns. The old kernel separates the new columns from the old ones. A second test on sites resolves the new coefficients.
4. [Clique](TetraStereo/Clique.lean) handles the equal-mass complete graph with an explicit family of modes. The induction combines this case with vertex deletion and the site tests. Polynomial nonvanishing returns the construction to positive weights.
5. [Rank](TetraStereo/Rank.lean) specializes to the entire graph. Expanding each power reading in squared extensions carries any modal relation to a relation in the first conclusion.

The comparison covers this rank theorem. The sharp derivative thresholds, prescribed linear returns, transport estimates and smooth volume law have separate proofs in the larger Lean 4.28 development. None is a conclusion of the declaration compared here. No priority or independent human review is claimed.

## Verification and credit

The [Challenge](Challenge.lean) imports only Mathlib. Its single deliberate hole marks the proposition to compare. The [Solution](Solution.lean) reexports the proved declaration from five local modules and has no dependency on the Challenge. See [the check record](verification/README.md) for the local environment and results.

Michael Reale directed the project at Graviterra. ChatGPT Astra and collaborating agents developed the mathematics, drafted the article and wrote Lean proofs. OpenAI Codex agents prepared the standalone port, inspected its statement and ran the checks. The metadata records the respective roles.
