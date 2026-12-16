import Challenge.SetLanguage

/-!
# The sentences `OCA` and `2^ℵ₀ > ℵ₂` in the pure `∈`-language

The definitions have the same text, in the same order, as in `OCA/Final/Sentences.lean`.

All formulas are in the OAI syntax `OAI.PartitionConsistency.Formula` (pure first-order `∈`, `=`;
a quantifier binds the last variable).  Functions are sets of Kuratowski pairs, as in
`OAI.PartitionConsistency.SetLanguage`.

## The encoding of `ℝ`

`ω` is the least inductive set.  The real line is presented as the Dedekind completion of a
countable dense linear order without endpoints: for any relation `R` which is a dense linear order
without endpoints on `ω` (by Cantor's theorem `(ω, R) ≅ (ℚ, <)`), the reals are the Dedekind cuts
`L ⊆ ω` of `(ω, R)` (nonempty, not all of `ω`, downward closed, without largest element), with the
order topology, whose basic open sets are the intervals `(a, b) = {L | a ∈ L ∧ ∃ c ∈ ω, c ∉ L ∧ c R b}`
for `a, b ∈ ω`.  The sentence `OCA` quantifies over every such `R`.

## The statement

`OCA`: for every `X ⊆ ℝ` and every `U ⊆ [X]²` (a set of unordered pairs `{x, y}`, `x ≠ y ∈ X`)
which is open (every `{x, y} ∈ U` has basic neighbourhoods `I ∋ x`, `J ∋ y` with `{x', y'} ∈ U` for
all `x' ∈ X ∩ I`, `y' ∈ X ∩ J`, `x' ≠ y'`), either there is an uncountable `C ⊆ X` with `[C]² ⊆ U`
(uncountable: no injection into `ω`), or there is a function `F` with domain `ω` such that every
`F(n)` is `U`-independent and `X ⊆ ⋃ₙ F(n)`.

`contGtAleph2`: there are `x, y` with `ω ≺ x ≺ y ≺ 𝒫(ω)`, where `a ≺ b` means that `a` injects
into `b` and `b` does not inject into `a`.  (In ZFC this is `2^ℵ₀ > ℵ₂`.)
-/

namespace OCA

namespace Sent

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Formula

/-! ## Bounded quantifiers -/

/-- `∀ x ∈ a, φ` (the bound variable is the new last variable). -/
def bAll {n} (a : Fin n) (φ : Formula (n + 1)) : Formula n :=
  Formula.all ((Formula.mem (Fin.last n) a.castSucc).imp φ)

/-- `∃ x ∈ a, φ` (the bound variable is the new last variable). -/
def bEx {n} (a : Fin n) (φ : Formula (n + 1)) : Formula n :=
  Formula.ex ((Formula.mem (Fin.last n) a.castSucc).conj φ)

/-! ## `ω`, power set, cardinal comparison -/

/-- `z` is inductive: it has an empty member and is closed under successor. -/
def inductive' {n} (z : Fin n) : Formula n :=
  rename ![z] ((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
    (Formula.all ((Formula.mem 1 0).imp (Formula.ex ((Formula.mem 2 0).conj (successor 2 1)))))
    : Formula 1)

/-- `w = ω`: the least inductive set. -/
def isOmega {n} (w : Fin n) : Formula n :=
  rename ![w] ((inductive' 0).conj (Formula.all ((inductive' 1).imp (subset 0 1))) : Formula 1)

/-- `P = 𝒫(w)`. -/
def powerOf {n} (P w : Fin n) : Formula n :=
  rename ![P, w] (Formula.all ((Formula.mem 2 0).iff (subset 2 1)) : Formula 2)

/-- `a` injects into `b`. -/
def injects {n} (a b : Fin n) : Formula n :=
  rename ![a, b] (Formula.ex (injection 2 0 1) : Formula 2)

/-- `|a| < |b|`. -/
def cardLt {n} (a b : Fin n) : Formula n := (injects a b).conj (injects b a).neg

/-- `2^ℵ₀ > ℵ₂`: there are `x, y` with `ω ≺ x ≺ y ≺ 𝒫(ω)`.
Variables: `0 = ω`, `1 = 𝒫(ω)`, `2 = x`, `3 = y`. -/
def contGtAleph2 : Sentence :=
  Formula.ex (Formula.ex (Formula.ex (Formula.ex
    ((isOmega 0).conj ((powerOf 1 0).conj ((cardLt 0 2).conj ((cardLt 2 3).conj (cardLt 3 1))))))))

/-! ## Dense linear orders and cuts

In the auxiliary formulas of arity 2 below, `0 = R`, `1 = w`. -/

/-- Irreflexivity. -/
def dloIrr : Formula 2 := bAll 1 (edge 0 2 2).neg

/-- Transitivity. -/
def dloTrans : Formula 2 :=
  bAll 1 (bAll 1 (bAll 1 (((edge 0 2 3).conj (edge 0 3 4)).imp (edge 0 2 4))))

/-- Totality. -/
def dloTotal : Formula 2 :=
  bAll 1 (bAll 1 ((Formula.equal 2 3).disj ((edge 0 2 3).disj (edge 0 3 2))))

/-- Density. -/
def dloDense : Formula 2 :=
  bAll 1 (bAll 1 ((edge 0 2 3).imp (bEx 1 ((edge 0 2 4).conj (edge 0 4 3)))))

/-- No largest element. -/
def dloNoMax : Formula 2 := bAll 1 (bEx 1 (edge 0 2 3))

/-- No smallest element. -/
def dloNoMin : Formula 2 := bAll 1 (bEx 1 (edge 0 3 2))

/-- `R` is a dense linear order without endpoints on `w` (`a R b` is `⟨a, b⟩ ∈ R`). -/
def DLO {n} (R w : Fin n) : Formula n :=
  rename ![R, w]
    (dloIrr.conj (dloTrans.conj (dloTotal.conj (dloDense.conj (dloNoMax.conj dloNoMin)))))

/-- `L ⊆ w` is a Dedekind cut of `(w, R)`: nonempty, not all of `w`, downward closed, without
largest element.  (Arity 3: `0 = L`, `1 = w`, `2 = R`.) -/
def cutBody : Formula 3 :=
  (subset 0 1).conj ((nonempty 0).conj ((bEx 1 (Formula.mem 3 0).neg).conj
    ((bAll 0 (bAll 1 ((edge 2 4 3).imp (Formula.mem 4 0)))).conj (bAll 0 (bEx 0 (edge 2 3 4))))))

def cut {n} (L w R : Fin n) : Formula n := rename ![L, w, R] cutBody

/-- The real `x` lies in the open interval `(a, b)`: `a ∈ x`, and some `c ∈ w ∖ x` has `c R b`.
(Arity 5: `0 = x`, `1 = a`, `2 = b`, `3 = w`, `4 = R`.) -/
def inIvBody : Formula 5 := (Formula.mem 1 0).conj (bEx 3 ((Formula.mem 5 0).neg.conj (edge 4 5 2)))

def inIv {n} (x a b w R : Fin n) : Formula n := rename ![x, a, b, w, R] inIvBody

/-- Every member of `X` is a real. -/
def realsSub {n} (X w R : Fin n) : Formula n :=
  rename ![X, w, R] (bAll 0 (cut 3 1 2) : Formula 3)

/-! ## Graphs -/

/-- `{x, y} ∈ U`. -/
def edgeU {n} (U x y : Fin n) : Formula n :=
  rename ![U, x, y] (Formula.ex ((unorderedPair 3 1 2).conj (Formula.mem 3 0)) : Formula 3)

/-- `U ⊆ [X]²`. -/
def pairsSub {n} (U X : Fin n) : Formula n :=
  rename ![U, X]
    (bAll 0 (bEx 1 (bEx 1 ((Formula.equal 3 4).neg.conj (unorderedPair 2 3 4)))) : Formula 2)

/-- The neighbourhood condition for the edge `{x, y}`: `x ∈ (a, b)`, `y ∈ (c, d)` and
`{x', y'} ∈ U` for all `x' ≠ y'` in `X` with `x' ∈ (a, b)`, `y' ∈ (c, d)`.
(Arity 10: `0 = U`, `1 = X`, `2 = w`, `3 = R`, `4 = x`, `5 = y`, `6 = a`, `7 = b`, `8 = c`,
`9 = d`.) -/
def nbhd : Formula 10 :=
  (inIv 4 6 7 2 3).conj ((inIv 5 8 9 2 3).conj (bAll 1 (bAll 1
    (((inIv 10 6 7 2 3).conj ((inIv 11 8 9 2 3).conj (Formula.equal 10 11).neg)).imp
      (edgeU 0 10 11)))))

/-- `U` is open in `[X]²` (arity 4: `0 = U`, `1 = X`, `2 = w`, `3 = R`). -/
def openBody : Formula 4 :=
  bAll 1 (bAll 1 ((edgeU 0 4 5).imp (bEx 2 (bEx 2 (bEx 2 (bEx 2 nbhd))))))

def openIn {n} (U X w R : Fin n) : Formula n := rename ![U, X, w, R] openBody

/-- `C ⊆ X` is a `U`-clique. -/
def clique {n} (C X U : Fin n) : Formula n :=
  rename ![C, X, U]
    ((subset 0 1).conj (bAll 0 (bAll 0 ((Formula.equal 3 4).neg.imp (edgeU 2 3 4)))) : Formula 3)

/-- `A` is `U`-independent. -/
def indep {n} (A U : Fin n) : Formula n :=
  rename ![A, U] (bAll 0 (bAll 0 (edgeU 1 2 3).neg) : Formula 2)

/-- `X` is covered by countably many `U`-independent sets: a function `F` with domain `w` whose
values are `U`-independent and cover `X`.  (Arity 3: `0 = X`, `1 = U`, `2 = w`; `3 = F`.) -/
def coverBody : Formula 4 :=
  (functionOn 3 2).conj ((bAll 2 (Formula.all ((edge 3 4 5).imp (indep 5 1)))).conj
    (bAll 0 (bEx 2 (Formula.ex ((edge 3 5 6).conj (Formula.mem 4 6))))))

def ctblCover {n} (X U w : Fin n) : Formula n := rename ![X, U, w] (Formula.ex coverBody : Formula 3)

/-- The two alternatives of `OCA` for `X`, `U` (arity 4: `0 = ω`, `1 = R`, `2 = X`, `3 = U`). -/
def ocaConcl : Formula 4 :=
  (Formula.ex ((clique 4 2 3).conj (injects 4 0).neg)).disj (ctblCover 2 3 0)

/-- The open coloring axiom for the reals (variables `0 = ω`, `1 = R`, `2 = X`, `3 = U`). -/
def OCA : Sentence :=
  Formula.all ((isOmega 0).imp (Formula.all ((DLO 1 0).imp (Formula.all ((realsSub 2 0 1).imp
    (Formula.all (((pairsSub 3 2).conj (openIn 3 2 0 1)).imp ocaConcl)))))))

end Sent

end OCA
