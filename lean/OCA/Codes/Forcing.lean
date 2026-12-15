import OCA.Forcing.Generic
import OCA.Codes.Syntax

/-!
# Boolean values of statements about codes

Given a preorder `P` and an "atom" map `atom : W → Set P` (`[w ∈ Ġ]` is `meets (atom w)`), we
write the statements about codes used in PROOF.md as `BForm P` (countable Boolean combinations
of atoms).  Their values in `RO P` are the forcing relation; their truth at an arbitrary set of
conditions `G` is the corresponding statement about the codes read in the words
`g = {w | G meets atom w}` (lemmas in `OCA.Codes.Eval`).
-/

namespace OCA

noncomputable section

namespace BF

variable {P : Type} [Preorder P]

def top : BForm P := .not (.meets ∅)
def bot : BForm P := .meets ∅
def and (φ ψ : BForm P) : BForm P := .iInf (fun n => if n = 0 then φ else ψ)
def or (φ ψ : BForm P) : BForm P := .iSup (fun n => if n = 0 then φ else ψ)
def imp (φ ψ : BForm P) : BForm P := or (.not φ) ψ
def iff (φ ψ : BForm P) : BForm P := and (imp φ ψ) (imp ψ φ)

open Classical in
def ofProp (h : Prop) : BForm P := if h then top else bot

/-- Countable conjunction over a countable index type. -/
noncomputable def bigAnd {ι : Type} [Countable ι] (f : ι → BForm P) : BForm P :=
  letI := Encodable.ofCountable ι
  .iInf (fun n => match Encodable.decode (α := ι) n with
    | some i => f i
    | none => top)

/-- Countable disjunction over a countable index type. -/
noncomputable def bigOr {ι : Type} [Countable ι] (f : ι → BForm P) : BForm P :=
  letI := Encodable.ofCountable ι
  .iSup (fun n => match Encodable.decode (α := ι) n with
    | some i => f i
    | none => bot)

end BF

open BF

/-! ## Stems -/

/-- Level-`m` stems on the coordinates `d`. -/
abbrev LevelStem (d : Finset ℕ) (m : ℕ) : Type := ↥d → Fin m → Fin 3

/-- Finite stems on the coordinates `d` (basic boxes). -/
abbrev FStem (d : Finset ℕ) : Type := ↥d → List (Fin 3)

/-- As a stem. -/
def LevelStem.toStem {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) : Stem :=
  fun i => if h : i ∈ d then List.ofFn (ρ ⟨i, h⟩) else []

def FStem.toStem {d : Finset ℕ} (σ : FStem d) : Stem :=
  fun i => if h : i ∈ d then σ ⟨i, h⟩ else []

/-- Level-`k` truncation of a level-`m` stem. -/
def LevelStem.trunc {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) (k : ℕ) : Stem :=
  fun i => if h : i ∈ d then (List.ofFn (ρ ⟨i, h⟩)).take k else []

/-- `ρ` is consistent with `σ` on `d`: they agree where both are defined. -/
def Consistent (d : Finset ℕ) (ρ σ : Stem) : Prop :=
  ∀ i ∈ d, (ρ i) <+: (σ i) ∨ (σ i) <+: (ρ i)

/-- `ρ` on `e`, `σ` elsewhere. -/
def combine (e : Finset ℕ) (ρ σ : Stem) : Stem := fun i => if i ∈ e then ρ i else σ i

/-! ## Names of points

A name of a point of `Z` is given by its bit atoms: `x n b` is the set of conditions that put an
entry "bit `n` has value `b`" into the generic.  Bit `n` reads `0` if the generic meets `x n false`,
otherwise `1` if it meets `x n true`, otherwise `2`. -/

/-- Bit atoms of a name of a point. -/
abbrev Bits (P : Type) : Type := ℕ → Bool → Set P

section Points

variable {P : Type} [Preorder P]

/-- `[x(n) = v]`. -/
def bitF (x : Bits P) (n : ℕ) (v : Fin 3) : BForm P :=
  if v = 0 then .meets (x n false)
  else if v = 1 then and (.not (.meets (x n false))) (.meets (x n true))
  else and (.not (.meets (x n false))) (.not (.meets (x n true)))

/-- `[x = z]` for a ground point `z`. -/
def eqConstF (x : Bits P) (z : Z) : BForm P := .iInf (fun n => bitF x n (z n))

/-- `[x = x']`. -/
noncomputable def eqF (x x' : Bits P) : BForm P :=
  .iInf (fun n => bigOr (fun v : Fin 3 => and (bitF x n v) (bitF x' n v)))

/-- `[x G x']`. -/
def adjF (x x' : Bits P) : BForm P :=
  .iSup (fun n => or (and (bitF x n 0) (bitF x' n 1)) (and (bitF x n 1) (bitF x' n 0)))

/-- `[x|m = ρ]` for a tuple of names on the coordinates `d`. -/
noncomputable def tupleStemF (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    BForm P :=
  bigAnd (fun ik : ↥d × Fin m => bitF (x ik.1) ik.2 (ρ ik.1 ik.2))

end Points

section Codes

variable {P : Type} [Preorder P] {W : Type} (atom : W → Set P)

/-- Some word of `S` lies in the generic. -/
def anyIn (S : Set W) : BForm P := .meets (⋃ w ∈ S, atom w)

/-- The bit atoms of a point code. -/
def PtCode.bits (y : PtCode W) : Bits P := fun n b => ⋃ w ∈ {w | (n, b, w) ∈ y.entries}, atom w

open Classical in
/-- Independence of the closed set whose box-meeting statements are `M`. -/
noncomputable def indepOf (d : Finset ℕ) (M : Stem → BForm P) : BForm P :=
  bigAnd (fun στ : FStem d × FStem d =>
    if Crossing d στ.1.toStem στ.2.toStem then .not (and (M στ.1.toStem) (M στ.2.toStem)) else top)

open Classical in
/-- The raw tree statement: the closed set of a tree code meets the box `σ` (König). -/
noncomputable def rawTreeMeetsF (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) : BForm P :=
  bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem d m =>
    and (ofProp (Consistent d ρ.toStem σ))
      (bigAnd (fun k : Fin (m + 1) => anyIn atom {w | (ρ.trunc k, w) ∈ T}))))

open Classical in
/-- `[F ∩ box σ ≠ ∅]` for a color code `F` (as read: empty unless independent). -/
noncomputable def meetsF : ColorCode W → Stem → BForm P
  | .tree d T, σ => and (rawTreeMeetsF atom d T σ) (indepOf d (rawTreeMeetsF atom d T))
  | .dop F e σ' τ', σ =>
      and
        (bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem e m =>
          and (ofProp (Consistent e ρ.toStem σ))
            (and (meetsF F (combine e ρ.toStem σ')) (meetsF F (combine e ρ.toStem τ'))))))
        (indepOf e (fun σ₁ =>
          bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem e m =>
            and (ofProp (Consistent e ρ.toStem σ₁))
              (and (meetsF F (combine e ρ.toStem σ')) (meetsF F (combine e ρ.toStem τ')))))))
  | .sec F e y, σ =>
      and
        (bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem e m =>
          and (tupleStemF (fun i => (y i).bits atom) e m ρ) (meetsF F (combine e ρ.toStem σ)))))
        (indepOf (F.dim \ e) (fun σ₁ =>
          bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem e m =>
            and (tupleStemF (fun i => (y i).bits atom) e m ρ) (meetsF F (combine e ρ.toStem σ₁))))))

/-- `[x ∈ F]` for a tuple of point codes. -/
noncomputable def memF (F : ColorCode W) (x : ℕ → Bits P) : BForm P :=
  bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem F.dim m =>
    and (tupleStemF x F.dim m ρ) (meetsF atom F ρ.toStem)))

/-- `[z ∈ F]` for a ground point. -/
noncomputable def memConstF (F : ColorCode W) (z : Zω) : BForm P :=
  bigAnd (fun m : ℕ => meetsF atom F (restr F.dim m z))

/-- `[F = F']` (as closed sets on the coordinates of `F`). -/
noncomputable def eqColorF (F F' : ColorCode W) : BForm P :=
  bigAnd (fun σ : FStem F.dim => iff (meetsF atom F σ.toStem) (meetsF atom F' σ.toStem))

/-- `P_a(F) = {z | a ⊩ z ∈ F}`, formula (2). -/
def forcedSet (F : ColorCode W) (a : P) : Set Zω := {z | a ⊩ (memConstF atom F z).val}

end Codes

end

end OCA
