import OCA.Space.Basic

/-!
# Codes (PROOF.md §2.1): syntax and evaluation in a set of words

Codes are parameterised by a type `W` of finite words.  A point code lists countably many
(bit position, value, word) entries; it is read in a set `g` of words (the words that are legal
and lie in the generic filter): bit `n` is `0` if an entry `(n, 0, w)` with `w ∈ g` is listed,
otherwise `1` if an entry `(n, 1, w)` with `w ∈ g` is listed, otherwise `2` (undefined).

A color code is either a closed-set tree code, read as the empty set when the closed set it
reads is not independent, or one of the formal operations (1) and section at point codes, the
section being read as empty when it is not independent.
-/

namespace OCA

variable {W : Type}

/-- A point code. -/
structure PtCode (W : Type) where
  entries : Set (ℕ × Bool × W)

/-- A color code. -/
inductive ColorCode (W : Type) : Type
  /-- a tree code on the coordinates `d`: countably many (level stem, word) entries -/
  | tree (d : Finset ℕ) (T : Set (Stem × W))
  /-- the formal operation (1): `D_{e,σ,τ}(F)` -/
  | dop (F : ColorCode W) (e : Finset ℕ) (σ τ : Stem)
  /-- the formal section `F[y]` at point codes `y i`, `i ∈ e` -/
  | sec (F : ColorCode W) (e : Finset ℕ) (y : ℕ → PtCode W)

namespace PtCode

/-- Countability of a point code. -/
def Ctbl (y : PtCode W) : Prop := y.entries.Countable

/-- The words used by a point code. -/
def words (y : PtCode W) : Set W := {w | ∃ n b, (n, b, w) ∈ y.entries}

open Classical in
/-- Reading a point code in a set of words. -/
noncomputable def eval (g : Set W) (y : PtCode W) : Z := fun n =>
  if ∃ w ∈ g, (n, false, w) ∈ y.entries then 0
  else if ∃ w ∈ g, (n, true, w) ∈ y.entries then 1 else 2

/-- The point code with fixed value `z` (entries use a given word `w₀`, normally the empty
word, which lies in every filter). -/
def const (w₀ : W) (z : Z) : PtCode W :=
  ⟨{e | e.2.2 = w₀ ∧ ((z e.1 = 0 ∧ e.2.1 = false) ∨ (z e.1 = 1 ∧ e.2.1 = true))}⟩

/-- Transport along a map of words. -/
def map {W' : Type} (f : W → W') (y : PtCode W) : PtCode W' :=
  ⟨(fun e : ℕ × Bool × W => (e.1, e.2.1, f e.2.2)) '' y.entries⟩

end PtCode

/-- Tuples of point codes, one for each coordinate. -/
noncomputable def evalTuple (g : Set W) (x : ℕ → PtCode W) : Zω := fun i => (x i).eval g

namespace ColorCode

/-- The coordinates of a color code. -/
def dim : ColorCode W → Finset ℕ
  | tree d _ => d
  | dop _ e _ _ => e
  | sec F e _ => F.dim \ e

open Classical in
/-- Empty unless independent. -/
noncomputable def clean (d : Finset ℕ) (S : Set Zω) : Set Zω := if IndepOn d S then S else ∅

/-- Reading a color code in a set of words. -/
noncomputable def eval (g : Set W) : ColorCode W → Set Zω
  | tree d T => clean d (treeSet d {σ | ∃ w ∈ g, (σ, w) ∈ T})
  | dop F e σ τ => clean e (Dop F.dim e σ τ (eval g F))
  | sec F e y => clean (F.dim \ e) (Sec e (evalTuple g y) (eval g F))

/-- Countability of a color code. -/
def Ctbl : ColorCode W → Prop
  | tree _ T => T.Countable
  | dop F _ _ _ => Ctbl F
  | sec F _ y => Ctbl F ∧ ∀ i, (y i).Ctbl

/-- The words used by a color code. -/
def words : ColorCode W → Set W
  | tree _ T => {w | ∃ σ, (σ, w) ∈ T}
  | dop F _ _ _ => words F
  | sec F _ y => words F ∪ ⋃ i, (y i).words

/-- Transport along a map of words. -/
def map {W' : Type} (f : W → W') : ColorCode W → ColorCode W'
  | tree d T => tree d ((fun e : Stem × W => (e.1, f e.2)) '' T)
  | dop F e σ τ => dop (map f F) e σ τ
  | sec F e y => sec (map f F) e (fun i => (y i).map f)

end ColorCode

end OCA
