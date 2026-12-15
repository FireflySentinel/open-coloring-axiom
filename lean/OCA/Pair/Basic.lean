import OCA.Construction.Basic
import OCA.Forcing.Names
import OCA.Codes.Eval
import OCA.Codes.Proj
import OCA.Forcing.TwoStep

/-!
# §5: omitting an interval of indices — the abstract part

We work over an arbitrary base preorder `Q`; "in the `B`-extension" statements are elements of
`RO Q` (in the construction `Q` is the two-step preorder `C_γ * S[J]` of concrete pairs,
`OCA/Pair/Concrete.lean`).

* `KC`: the conditions of a finite support product `K = ∏^{fs}_{t ∈ L} K_t` of orders of finite
  cliques as in (4): a finite set of indices at each factor `t`, ordered by reverse inclusion.
  A condition is identified with its finite set of pairs `(t, ξ)` (`KC.pairs`).
* `KData Q`: the data of `K` over `Q` — the labels `L` of the factors, the names
  `inE t ξ = ⟦ξ ∈ E_t⟧` and the point names `pt t ξ` of the values `w_{t,ξ}`.
  `K.inK a = ⟦a ∈ K⟧`.
* `BK K`: the two-step preorder `B * K` of concrete pairs `(q, a)`, `q ⊩ a ∈ K`
  (`OCA/Forcing/TwoStep.lean`); `kForces K a φ = ⟦a ⊩_K φ⟧`.
* Names of closed sets are given by their box-meeting values `Stem → RO _`; `memB d N x` is
  `⟦x ∈ N⟧` for a tuple `x` of point names; `inPa K d M a x = ⟦x ∈ P_a^K(F)⟧` (formula (7),
  `\eqref{eq:trace}`); `forces_memB_lift_iff`: `(q, a) ⊩ x ∈ F ↔ q ⊩ x ∈ P_a^K(F)`.
* The families `Γ(p, F)` of Lemma 5.1 (`Gamma`, one member for each specification `j`; formula
  (9), `\eqref{eq:paired}`) and their independence (`gamma_indep`).
* **Lemma 5.1** (`lemma_pair`, `lemma_pair_exists`): if `x` misses `Γ(p, F)` for every finite `p`
  with indices below `η`, then some `τ > η` satisfies (8) (`\eqref{eq:gap}`); the families do not
  depend on `η`.  `lemma_pair_ground`: the remark after Lemma 5.1 — when the base is a two-step
  `C * B` with `C` countably closed and `B` ccc, `τ` may be chosen in `V` after strengthening the
  `C`-part.
* **(10)** (`\eqref{eq:compare}`): `compare`, `compare_under` — restricting the sets `E_t` and
  keeping the values at the retained indices, with a common deciding family for every box, the sets
  `P_a` agree.
* `forces_not_memB_of_forall`: if no `a ∈ K` puts `x` into `P_a^K(F)` then `1_{B * K} ⊩ x ∉ F`.
* `iccc_of_ccc₂`: `K` is ccc in the `B`-extension when `B * K` is ccc; `exists_tree_code(s)`: names
  of colors have countable tree codes (used for the `B`-codes of the families `Γ(p, F)`).
-/

namespace OCA

noncomputable section

namespace Pair

open Classical

/-! ## Conditions of the clique product -/

/-- A condition of the clique product: a finite set of indices at each factor `t`. -/
@[ext]
structure KC where
  fin : Node → Finset Om1

namespace KC

/-- `a ≤ b`: `a` is stronger (every index set of `b` is contained in that of `a`). -/
instance : PartialOrder KC where
  le a b := ∀ t, b.fin t ⊆ a.fin t
  le_refl a := fun _ => subset_refl _
  le_trans a b c hab hbc := fun t => (hbc t).trans (hab t)
  le_antisymm a b hab hba := KC.ext (funext fun t => Finset.Subset.antisymm (hba t) (hab t))

theorem le_def {a b : KC} : a ≤ b ↔ ∀ t, b.fin t ⊆ a.fin t := Iff.rfl

/-- The largest condition. -/
def empty : KC := ⟨fun _ => ∅⟩

instance : Inhabited KC := ⟨empty⟩

/-- Union (the greatest lower bound in the ground order). -/
def union (a b : KC) : KC := ⟨fun t => a.fin t ∪ b.fin t⟩

instance : Union KC := ⟨union⟩

@[simp] theorem union_fin (a b : KC) (t : Node) : (a ∪ b).fin t = a.fin t ∪ b.fin t := rfl

/-- Restriction to a set of factors. -/
def restrict (a : KC) (S : Set Node) : KC := ⟨fun t => if t ∈ S then a.fin t else ∅⟩

/-- Finite support. -/
def Fin (a : KC) : Prop := {t : Node | a.fin t ≠ ∅}.Finite

/-- The factors used. -/
def supp (a : KC) : Set Node := {t | a.fin t ≠ ∅}

/-- The pairs `(t, ξ)` of a condition. -/
def pairs (a : KC) : Set (Node × Om1) := {τ | τ.2 ∈ a.fin τ.1}

theorem union_le_left (a b : KC) : a ∪ b ≤ a := fun _ => Finset.subset_union_left
theorem union_le_right (a b : KC) : a ∪ b ≤ b := fun _ => Finset.subset_union_right

theorem le_union {a b c : KC} (ha : c ≤ a) (hb : c ≤ b) : c ≤ a ∪ b :=
  fun t => Finset.union_subset (ha t) (hb t)

theorem le_restrict (a : KC) (S : Set Node) : a ≤ a.restrict S := fun t => by
  by_cases ht : t ∈ S <;> simp [restrict, ht]

theorem mem_pairs {a : KC} {τ : Node × Om1} : τ ∈ a.pairs ↔ τ.2 ∈ a.fin τ.1 := Iff.rfl

theorem pairs_union (a b : KC) : (a ∪ b).pairs = a.pairs ∪ b.pairs := by
  ext τ
  simp [pairs]

theorem pairs_mono {a b : KC} (h : a ≤ b) : b.pairs ⊆ a.pairs := fun τ hτ => h τ.1 hτ

theorem le_of_pairs_subset {a b : KC} (h : b.pairs ⊆ a.pairs) : a ≤ b := fun t ξ hξ =>
  h (show (t, ξ) ∈ b.pairs from hξ)

theorem pairs_injective : Function.Injective KC.pairs := fun a b h =>
  KC.ext (funext fun t => Finset.ext fun ξ => by
    have := congrArg (fun S : Set (Node × Om1) => (t, ξ) ∈ S) h
    simpa [KC.pairs] using this)

theorem Fin.pairs_finite {a : KC} (ha : a.Fin) : a.pairs.Finite := by
  have : a.pairs ⊆ ⋃ t ∈ {t : Node | a.fin t ≠ ∅}, (fun ξ => (t, ξ)) '' (a.fin t : Set Om1) := by
    intro τ hτ
    exact Set.mem_iUnion₂.2 ⟨τ.1, Finset.ne_empty_of_mem hτ, ⟨τ.2, hτ, rfl⟩⟩
  exact (ha.biUnion fun t _ => (Finset.finite_toSet _).image _).subset this

theorem Fin.union {a b : KC} (ha : a.Fin) (hb : b.Fin) : (a ∪ b).Fin :=
  (Set.Finite.union ha hb).subset fun t h => by
    by_contra hn
    rw [Set.mem_union, not_or] at hn
    have h1 : a.fin t = ∅ := not_not.1 hn.1
    have h2 : b.fin t = ∅ := not_not.1 hn.2
    exact h (by simp [h1, h2])

theorem supp_eq_image_pairs (a : KC) : a.supp = Prod.fst '' a.pairs := by
  ext t
  constructor
  · intro h
    obtain ⟨ξ, hξ⟩ := Finset.nonempty_iff_ne_empty.2 h
    exact ⟨(t, ξ), hξ, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact Finset.ne_empty_of_mem hτ

end KC

/-! ## The clique product over a base -/

variable {Q : Type} [Preorder Q]

/-- The data of the clique product `K = ∏^{fs}_{t ∈ L} K_t` over `Q` (formula (4)). -/
structure KData (Q : Type) [Preorder Q] where
  /-- the labels of the factors -/
  L : Set Node
  /-- `⟦ξ ∈ E_t⟧`: the place `ξ` of the factor `t` is nonblank -/
  inE : Node → Om1 → RO Q
  /-- the value `w_{t,ξ}` at the place `ξ` of the factor `t` -/
  pt : Node → Om1 → Bits Q

namespace KData

variable (K : KData Q)

/-- Ground requirements on a condition: finite support inside `L`. -/
def Ok (a : KC) : Prop := a.Fin ∧ a.supp ⊆ K.L

/-- The clique requirements: every index of `a` is in `E_t` and the values at distinct indices of
a factor are `G`-adjacent. -/
def cliq (a : KC) : RO Q :=
  ⨅ (t : Node) (ξ : Om1) (_ : ξ ∈ a.fin t),
    K.inE t ξ ⊓ ⨅ (ξ' : Om1) (_ : ξ' ∈ a.fin t) (_ : ξ ≠ ξ'), (adjF (K.pt t ξ) (K.pt t ξ')).val

/-- `⟦a ∈ K⟧`. -/
def inK (a : KC) : RO Q := ⨆ (_ : K.Ok a), K.cliq a

end KData

namespace KData

variable {K : KData Q}

theorem inK_of_ok {a : KC} (h : K.Ok a) : K.inK a = K.cliq a := by
  rw [inK, iSup_pos h]

theorem inK_of_not_ok {a : KC} (h : ¬ K.Ok a) : K.inK a = ⊥ := by
  rw [inK, iSup_neg h]

theorem ok_of_forces {q : Q} {a : KC} (h : q ⊩ K.inK a) : K.Ok a := by
  by_contra hn
  rw [inK_of_not_ok hn] at h
  exact not_forces_bot q h

theorem forces_cliq {q : Q} {a : KC} :
    q ⊩ K.cliq a ↔ ∀ t ξ, ξ ∈ a.fin t → q ⊩ K.inE t ξ ∧
      ∀ ξ', ξ' ∈ a.fin t → ξ ≠ ξ' → q ⊩ (adjF (K.pt t ξ) (K.pt t ξ')).val := by
  simp only [cliq, forces_iInf, forces_inf]

theorem forces_inK {q : Q} {a : KC} :
    q ⊩ K.inK a ↔ K.Ok a ∧ ∀ t ξ, ξ ∈ a.fin t → q ⊩ K.inE t ξ ∧
      ∀ ξ', ξ' ∈ a.fin t → ξ ≠ ξ' → q ⊩ (adjF (K.pt t ξ) (K.pt t ξ')).val := by
  constructor
  · intro h
    have hok := ok_of_forces h
    rw [inK_of_ok hok] at h
    exact ⟨hok, forces_cliq.1 h⟩
  · rintro ⟨hok, h⟩
    rw [inK_of_ok hok]
    exact forces_cliq.2 h

theorem Ok.anti {a b : KC} (hab : a ≤ b) (ha : K.Ok a) : K.Ok b := by
  refine ⟨ha.1.subset fun t hb h0 => hb ?_, fun t ht => ha.2 fun h0 => ht ?_⟩
  · exact Finset.subset_empty.1 (h0 ▸ hab t)
  · exact Finset.subset_empty.1 (h0 ▸ hab t)

theorem inK_anti {a b : KC} (hab : a ≤ b) : K.inK a ≤ K.inK b := by
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hok, h⟩ := forces_inK.1 hq
  refine forces_inK.2 ⟨hok.anti hab, fun t ξ hξ => ?_⟩
  obtain ⟨h1, h2⟩ := h t ξ (hab t hξ)
  exact ⟨h1, fun ξ' hξ' hne => h2 ξ' (hab t hξ') hne⟩

theorem ok_empty : K.Ok KC.empty :=
  ⟨by simp [KC.empty, KC.Fin], fun t ht => (ht rfl).elim⟩

theorem inK_empty : K.inK KC.empty = ⊤ :=
  eq_top_iff_forall_forces.2 fun _ =>
    forces_inK.2 ⟨ok_empty, fun _ _ h => (Finset.notMem_empty _ h).elim⟩

theorem Ok.union {a b : KC} (ha : K.Ok a) (hb : K.Ok b) : K.Ok (a ∪ b) := by
  refine ⟨ha.1.union hb.1, fun t ht => ?_⟩
  by_cases h : a.fin t = ∅
  · have : b.fin t ≠ ∅ := fun h' => ht (by simp [h, h'])
    exact hb.2 this
  · exact ha.2 h

theorem Ok.pairs_finite {a : KC} (ha : K.Ok a) : a.pairs.Finite := KC.Fin.pairs_finite ha.1

theorem Ok.mem_L {a : KC} (ha : K.Ok a) {τ : Node × Om1} (hτ : τ ∈ a.pairs) : τ.1 ∈ K.L :=
  ha.2 (Finset.ne_empty_of_mem hτ)

end KData

/-! ## The two-step preorder `B * K` -/

/-- The empty condition is the largest one. -/
instance : OrderTop KC where
  top := KC.empty
  le_top _a := KC.le_def.2 fun _ => Finset.empty_subset _

theorem KC.top_eq : (⊤ : KC) = KC.empty := rfl

/-- `K` as the second step of a two-step iteration over `Q` (`OCA/Forcing/TwoStep.lean`). -/
def KData.toData (K : KData Q) : TwoStep.Data Q KC where
  legal := K.inK
  legal_mono _ _ h := KData.inK_anti h
  legal_top := KData.inK_empty

/-- `B * K`: concrete pairs `(q, a)` with `q ⊩ a ∈ K`, ordered coordinatewise. -/
abbrev BK (K : KData Q) : Type := K.toData.Cond

namespace BK

variable {K : KData Q}

theorem le_def {x y : BK K} : x ≤ y ↔ x.c ≤ y.c ∧ x.w ≤ y.w := Iff.rfl

/-- The base embedding `q ↦ (q, 1_K)`. -/
abbrev emb (K : KData Q) : Q → BK K := K.toData.emb

theorem emb_complete (K : KData Q) : CompleteEmb (emb K) := K.toData.emb_complete

end BK

/-- Compatibility in `K` is membership of the union. -/
theorem KData.compat_eq (K : KData Q) (a b : KC) : K.toData.compat a b = K.inK (a ∪ b) := by
  apply le_antisymm
  · exact iSup_le fun u => iSup_le fun hua => iSup_le fun hub => KData.inK_anti (KC.le_union hua hub)
  · exact le_iSup_of_le (a ∪ b) (le_iSup_of_le (KC.union_le_left a b)
      (le_iSup_of_le (KC.union_le_right a b) le_rfl))

/-! ## Forcing over `K` inside the base extension -/

variable (K : KData Q)

/-- `⟦a ⊩_K φ⟧ ∈ RO Q`. -/
def kForces (a : KC) (φ : RO (BK K)) : RO Q where
  carrier := {q | ∀ q' ≤ q, ∀ h : q' ⊩ K.inK a, (⟨q', a, h⟩ : BK K) ⊩ φ}
  isRegular :=
    { down := fun _ _ hq hq₁ q' hq' h => hq q' (hq'.trans hq₁) h
      dense := fun q hq q' hq' h => by
        refine forces_of_dense fun y hy => ?_
        obtain ⟨q₂, hq₂, hq₂s⟩ := hq y.c (hy.1.trans hq')
        have h₂ : q₂ ⊩ K.inK a := h.mono (hq₂.trans hy.1)
        refine ⟨⟨q₂, y.w, y.ok.mono hq₂⟩, ⟨hq₂, le_rfl⟩, ?_⟩
        exact (hq₂s q₂ le_rfl h₂).mono ⟨le_rfl, hy.2⟩ }

variable {K}

theorem forces_kForces {q : Q} {a : KC} {φ : RO (BK K)} :
    q ⊩ kForces K a φ ↔ ∀ q' ≤ q, ∀ h : q' ⊩ K.inK a, (⟨q', a, h⟩ : BK K) ⊩ φ := Iff.rfl

/-- `(q, a) ⊩ φ ↔ q ⊩ ⟦a ⊩_K φ⟧`. -/
theorem forces_iff_kForces (x : BK K) (φ : RO (BK K)) : x ⊩ φ ↔ x.c ⊩ kForces K x.w φ :=
  ⟨fun hx _q' hq' _h => hx.mono ⟨hq', le_rfl⟩, fun hx => hx x.c le_rfl x.ok⟩

theorem kForces_mono {a : KC} {φ ψ : RO (BK K)} (h : φ ≤ ψ) : kForces K a φ ≤ kForces K a ψ :=
  fun _ hq q' hq' h' => (hq q' hq' h').of_le h

theorem kForces_anti {a a' : KC} (ha : a' ≤ a) (φ : RO (BK K)) :
    kForces K a φ ≤ kForces K a' φ := fun _ hq q' hq' h' =>
  (hq q' hq' ((forces_iff_ι_le.1 h').trans (KData.inK_anti ha) (forces_ι q'))).mono
    ⟨le_rfl, ha⟩

theorem kForces_iInf {ι : Sort*} (a : KC) (φ : ι → RO (BK K)) :
    kForces K a (⨅ i, φ i) = ⨅ i, kForces K a (φ i) := by
  refine RO.ext_forces fun q => ?_
  rw [forces_iInf]
  simp only [forces_kForces, forces_iInf]
  exact ⟨fun h i q' hq' h' => h q' hq' h' i, fun h q' hq' h' i => h i q' hq' h'⟩

theorem kForces_inf (a : KC) (φ ψ : RO (BK K)) :
    kForces K a (φ ⊓ ψ) = kForces K a φ ⊓ kForces K a ψ := by
  refine RO.ext_forces fun q => ?_
  simp only [forces_inf, forces_kForces]
  exact ⟨fun h => ⟨fun q' hq' h' => (h q' hq' h').1, fun q' hq' h' => (h q' hq' h').2⟩,
    fun h q' hq' h' => ⟨h.1 q' hq' h', h.2 q' hq' h'⟩⟩

theorem compl_inK_le_kForces (a : KC) (φ : RO (BK K)) : (K.inK a)ᶜ ≤ kForces K a φ :=
  fun _ hq q' hq' h' => (forces_compl.1 hq q' hq' h').elim

theorem inK_inf_kForces_bot (a : KC) : K.inK a ⊓ kForces K a ⊥ = ⊥ :=
  eq_bot_iff_forall_not_forces.2 fun q hq =>
    not_forces_bot _ ((forces_inf.1 hq).2 q le_rfl (forces_inf.1 hq).1)

/-- `a` cannot force both `φ` and `φᶜ`. -/
theorem inK_inf_kForces_compl (a : KC) (φ : RO (BK K)) :
    K.inK a ⊓ kForces K a φ ⊓ kForces K a φᶜ = ⊥ := by
  rw [inf_assoc, ← kForces_inf, inf_compl_eq_bot, inK_inf_kForces_bot]


section Boxes

variable {P : Type} [Preorder P]

/-- An element of `RO P` as an atom of a Boolean formula. -/
theorem val_meets_carrier (φ : RO P) : (BForm.meets φ.carrier).val = φ := by
  apply le_antisymm
  · rw [BForm.val_meets]
    exact iSup₂_le fun a ha => forces_iff_ι_le.1 ha
  · rw [le_iff_forall_forces]
    intro p hp
    rw [BForm.val_meets]
    exact forces_iSup_ι.2 fun q hq => ⟨q, le_rfl, q, hp.mono hq, le_rfl⟩

/-- `⟦x ∈ N⟧` for the closed set `N` given by its box values and a tuple of point names `x`. -/
def memB (d : Finset ℕ) (N : Stem → RO P) (x : ℕ → Bits P) : RO P :=
  ⨅ m : ℕ, ⨆ ρ : LevelStem d m, (tupleStemF x d m ρ).val ⊓ N ρ.toStem

/-- The formula version of `memB` with formula-valued box statements. -/
def memBF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) : BForm P :=
  .iInf fun m => BF.bigOr fun ρ : LevelStem d m => BF.and (tupleStemF x d m ρ) (A ρ.toStem)

theorem val_memBF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) :
    (memBF d A x).val = memB d (fun σ => (A σ).val) x := by
  simp only [memBF, BForm.val_iInf, BF.val_bigOr, BF.val_and, memB]

theorem memB_eq_val (d : Finset ℕ) (N : Stem → RO P) (x : ℕ → Bits P) :
    memB d N x = (memBF d (fun σ => BForm.meets (N σ).carrier) x).val := by
  rw [val_memBF]
  simp only [val_meets_carrier]

omit [Preorder P] in
theorem holds_memBF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) {G : Set P} :
    (memBF d A x).Holds G ↔ ∀ m, (A (restr d m (readTuple x G))).Holds G := by
  simp only [memBF, BForm.holds_iInf, BF.holds_bigOr, BF.holds_and, holds_tupleStemF]
  refine forall_congr' fun m => ⟨?_, fun h => ?_⟩
  · rintro ⟨ρ, hρ, h⟩
    rwa [hρ]
  · refine ⟨fun i k => readTuple x G i k, (toStem_restr _ m _).symm, ?_⟩
    rw [toStem_restr]
    exact h

theorem memB_mono {d : Finset ℕ} {N₁ N₂ : Stem → RO P} (h : ∀ σ, N₁ σ ≤ N₂ σ)
    (x : ℕ → Bits P) : memB d N₁ x ≤ memB d N₂ x :=
  iInf_mono fun _ => iSup_mono fun _ => inf_le_inf_left _ (h _)

theorem inf_memB_le (d : Finset ℕ) (c : RO P) (N : Stem → RO P) (x : ℕ → Bits P) :
    c ⊓ memB d N x ≤ memB d (fun σ => c ⊓ N σ) x := by
  refine le_iInf fun m => ?_
  calc c ⊓ memB d N x ≤ c ⊓ ⨆ ρ : LevelStem d m, (tupleStemF x d m ρ).val ⊓ N ρ.toStem :=
        inf_le_inf_left _ (iInf_le _ m)
    _ = ⨆ ρ : LevelStem d m, c ⊓ ((tupleStemF x d m ρ).val ⊓ N ρ.toStem) := inf_iSup_eq _ _
    _ ≤ _ := iSup_mono fun ρ => by
        rw [← inf_assoc, inf_comm c, inf_assoc]

theorem memB_congr_inf {d : Finset ℕ} {c : RO P} {N₁ N₂ : Stem → RO P}
    (h : ∀ σ, c ⊓ N₁ σ = c ⊓ N₂ σ) (x : ℕ → Bits P) : c ⊓ memB d N₁ x = c ⊓ memB d N₂ x := by
  have key : ∀ {N₁ N₂ : Stem → RO P}, (∀ σ, c ⊓ N₁ σ = c ⊓ N₂ σ) →
      c ⊓ memB d N₁ x ≤ memB d N₂ x := by
    intro N₁ N₂ h
    refine (inf_memB_le d c N₁ x).trans (memB_mono (fun σ => ?_) x)
    rw [h σ]
    exact inf_le_right
  exact le_antisymm (le_inf inf_le_left (key h)) (le_inf inf_le_left (key fun σ => (h σ).symm))

/-- A point in `N` with `x|m = ρ`: then `N` meets the box `ρ`. -/
theorem memB_inf_tupleStem_le (d : Finset ℕ) (N : Stem → RO P) (x : ℕ → Bits P) {m : ℕ}
    (ρ : LevelStem d m) : memB d N x ⊓ (tupleStemF x d m ρ).val ≤ N ρ.toStem := by
  rw [memB_eq_val, ← val_meets_carrier (N ρ.toStem), ← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_memBF, holds_tupleStemF] at hG
  have := hG.1 m
  rwa [hG.2] at this

/-- `⟦(N₁ ∩ N₂) ∩ box σ ≠ ∅⟧` (König): for every level some consistent level stem has all its
truncations in both trees. -/
def interMeets (d : Finset ℕ) (N₁ N₂ : Stem → RO P) (σ : Stem) : RO P :=
  ⨅ m : ℕ, ⨆ (ρ : LevelStem d m) (_ : Consistent d ρ.toStem σ),
    ⨅ k : Fin (m + 1), N₁ (ρ.trunc k) ⊓ N₂ (ρ.trunc k)

/-- The formula version of `interMeets`. -/
def interMeetsF (d : Finset ℕ) (A₁ A₂ : Stem → BForm P) (σ : Stem) : BForm P :=
  .iInf fun m => BF.bigOr fun ρ : LevelStem d m =>
    BF.and (BF.ofProp (Consistent d ρ.toStem σ))
      (BF.bigAnd fun k : Fin (m + 1) => BF.and (A₁ (ρ.trunc k)) (A₂ (ρ.trunc k)))

theorem val_interMeetsF (d : Finset ℕ) (A₁ A₂ : Stem → BForm P) (σ : Stem) :
    (interMeetsF d A₁ A₂ σ).val = interMeets d (fun τ => (A₁ τ).val) (fun τ => (A₂ τ).val) σ := by
  simp only [interMeetsF, interMeets, BForm.val_iInf, BF.val_bigOr, BF.val_and, BF.val_bigAnd,
    BF.val_ofProp]
  refine iInf_congr fun m => iSup_congr fun ρ => ?_
  by_cases h : Consistent d ρ.toStem σ
  · simp [h]
  · simp [h]

theorem trunc_self {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) : ρ.trunc m = ρ.toStem := by
  obtain ⟨z, hz⟩ := ρ.exists_restr_eq
  rw [LevelStem.trunc_eq_restr hz le_rfl, hz]

/-- Two closed sets containing the point `x`: their intersection meets every box of `x`. -/
theorem memB_inf_le_interMeets (d : Finset ℕ) (N₁ N₂ : Stem → RO P) (x : ℕ → Bits P) :
    memB d N₁ x ⊓ memB d N₂ x ≤ memB d (interMeets d N₁ N₂) x := by
  set A₁ : Stem → BForm P := fun σ => BForm.meets (N₁ σ).carrier
  set A₂ : Stem → BForm P := fun σ => BForm.meets (N₂ σ).carrier
  have e : interMeets d N₁ N₂ = fun σ => (interMeetsF d A₁ A₂ σ).val := by
    funext σ
    rw [val_interMeetsF]
    simp only [A₁, A₂, val_meets_carrier]
  rw [memB_eq_val d N₁, memB_eq_val d N₂, e, ← val_memBF, ← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_memBF, holds_memBF] at hG
  rw [holds_memBF]
  intro m
  simp only [interMeetsF, BForm.holds_iInf, BF.holds_bigOr, BF.holds_and, BF.holds_ofProp,
    BF.holds_bigAnd]
  intro m'
  refine ⟨fun i k => readTuple x G i k, ?_, fun k => ?_⟩
  · rw [toStem_restr, consistent_restr_iff]
    intro i hi k v hk hv
    rw [restr_of_mem hi] at hv
    rw [List.getElem?_ofFn] at hv
    simp only [Option.dite_none_right_eq_some, Option.some.injEq] at hv
    obtain ⟨_, hv⟩ := hv
    exact hv
  · rw [LevelStem.trunc_eq_restr (toStem_restr d m' _).symm (Nat.lt_succ_iff.1 k.2)]
    exact ⟨hG.1 k, hG.2 k⟩

/-- The intersection meeting a box: at a level beyond the box both trees contain a stem
consistent with it. -/
theorem interMeets_le_level (d : Finset ℕ) (N₁ N₂ : Stem → RO P) (σ : Stem) (m : ℕ) :
    interMeets d N₁ N₂ σ ≤
      ⨆ (ρ : LevelStem d m) (_ : Consistent d ρ.toStem σ), N₁ ρ.toStem ⊓ N₂ ρ.toStem := by
  refine (iInf_le _ m).trans (iSup₂_mono fun ρ _ => ?_)
  refine (iInf_le _ ⟨m, Nat.lt_succ_self m⟩).trans ?_
  simp only [trunc_self]
  exact le_rfl

end Boxes

/-! ## Points in boxes of `Z` -/

section Pts

variable {P : Type} [Preorder P]

/-- `⟦y ∈ box s⟧` for a point name `y` and a finite stem `s` of `Z`. -/
def inBox (y : Bits P) (s : List (Fin 3)) : RO P :=
  ⨅ k : Fin s.length, (bitF y k (s.get k)).val

/-- Two finite stems of `Z` whose boxes cross. -/
def listCross (s s' : List (Fin 3)) : Prop :=
  ∃ k, ∃ h : k < s.length, ∃ h' : k < s'.length,
    (s.get ⟨k, h⟩ = 0 ∧ s'.get ⟨k, h'⟩ = 1) ∨ (s.get ⟨k, h⟩ = 1 ∧ s'.get ⟨k, h'⟩ = 0)

theorem inBox_inf_inBox_le_adj {y y' : Bits P} {s s' : List (Fin 3)} (h : listCross s s') :
    inBox y s ⊓ inBox y' s' ≤ (adjF y y').val := by
  obtain ⟨k, hk, hk', hc⟩ := h
  refine (inf_le_inf (iInf_le _ ⟨k, hk⟩) (iInf_le _ ⟨k, hk'⟩)).trans ?_
  rw [← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, holds_bitF, holds_bitF] at hG
  rw [holds_adjF]
  refine ⟨k, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl ⟨hG.1.trans hc.1, hG.2.trans hc.2⟩
  · exact Or.inr ⟨hG.1.trans hc.1, hG.2.trans hc.2⟩

end Pts

/-! ## `P_a^K(F)` (formula (7)) and the families `Γ(p, F)` (formula (9)) -/

section Gamma

variable (K : KData Q)

/-- `⟦x ∈ P_a^K(F)⟧`, formula (7), for `F` given by its box values `M` in `B * K`. -/
def inPa (d : Finset ℕ) (M : Stem → RO (BK K)) (a : KC) (x : ℕ → Bits Q) : RO Q :=
  memB d (fun σ => kForces K a (M σ)) x

/-- An entry of a specification: its factor `t ∈ L` and a basic neighborhood (a finite stem of `Z`)
of its value; the ordinal index is omitted. -/
abbrev Pos (L : Set Node) : Type := ↥L × List (Fin 3)

/-- A finite list of entries, indexed by `Fin k`. -/
abbrev PList (L : Set Node) : Type := Σ k : ℕ, Fin k → Pos L

/-- The indices `ξs` list the pairs of `a ∖ p` at the factors of `ℓ`, without repetition. -/
def Lists (L : Set Node) (a p : KC) (ℓ : PList L) (ξs : Fin ℓ.1 → Om1) : Prop :=
  Function.Injective (fun i => (((ℓ.2 i).1 : Node), ξs i)) ∧
  Set.range (fun i => (((ℓ.2 i).1 : Node), ξs i)) = a.pairs \ p.pairs

/-- `a` realizes the list `ℓ` over `p`: the pairs of `a ∖ p` are listed by `ℓ` and their values lie
in the neighborhoods of `ℓ`. -/
def conform (a p : KC) (ℓ : PList K.L) : RO Q :=
  ⨆ (ξs : Fin ℓ.1 → Om1) (_ : Lists K.L a p ℓ ξs),
    ⨅ i : Fin ℓ.1, inBox (K.pt ((ℓ.2 i).1 : Node) (ξs i)) (ℓ.2 i).2

/-- Entries on opposite sides in the same factor have neighborhoods whose product lies in `G`. -/
def CrossOK {L : Set Node} (ℓ ℓ' : PList L) : Prop :=
  ∀ (i : Fin ℓ.1) (i' : Fin ℓ'.1), (ℓ.2 i).1 = (ℓ'.2 i').1 → listCross (ℓ.2 i).2 (ℓ'.2 i').2

/-- The specifications: the lists for `a ∖ p` and `b ∖ p`. -/
abbrev Spec (L : Set Node) : Type := PList L × PList L

/-- `⟦(a, b)` is a pair of conditions of `K` containing `p` and realizing the specification `j`⟧. -/
def conf (p : KC) (j : Spec K.L) (a b : KC) : RO Q :=
  ⨆ (_ : p.pairs ⊆ a.pairs ∧ p.pairs ⊆ b.pairs ∧ CrossOK j.1 j.2),
    K.inK a ⊓ K.inK b ⊓ conform K a p j.1 ⊓ conform K b p j.2

/-- The member of `Γ(p, F)` for the specification `j` (formula (9)): the closure of the union of
the sets `P_a^K(F) ∩ P_b^K(F)` over the pairs `(a, b)` realizing `j`, given by its box values. -/
def Gamma (d : Finset ℕ) (M : Stem → RO (BK K)) (p : KC) (j : Spec K.L) : Stem → RO Q :=
  fun σ => ⨆ (a : KC) (b : KC), conf K p j a b ⊓
    interMeets d (fun τ => kForces K a (M τ)) (fun τ => kForces K b (M τ)) σ

variable {K}

theorem listCross_symm {s s' : List (Fin 3)} (h : listCross s s') : listCross s' s := by
  obtain ⟨k, hk, hk', hc⟩ := h
  exact ⟨k, hk', hk, hc.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩

/-- A pair of `a ∖ p` is listed. -/
theorem Lists.exists_of_mem {L : Set Node} {a p : KC} {ℓ : PList L}
    {ξs : Fin ℓ.1 → Om1} (h : Lists L a p ℓ ξs) {t : Node} {ξ : Om1}
    (hξ : ξ ∈ a.fin t) (hp : (t, ξ) ∉ p.pairs) :
    ∃ i, ((ℓ.2 i).1 : Node) = t ∧ ξs i = ξ := by
  have hmem : (t, ξ) ∈ a.pairs \ p.pairs := ⟨hξ, hp⟩
  rw [← h.2] at hmem
  obtain ⟨i, hi⟩ := hmem
  simp only [Prod.mk.injEq] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem conf_of {p : KC} {j : Spec K.L} {a b : KC}
    (h : p.pairs ⊆ a.pairs ∧ p.pairs ⊆ b.pairs ∧ CrossOK j.1 j.2) :
    conf K p j a b = K.inK a ⊓ K.inK b ⊓ conform K a p j.1 ⊓ conform K b p j.2 := by
  rw [conf, iSup_pos h]

theorem conf_of_not {p : KC} {j : Spec K.L} {a b : KC}
    (h : ¬ (p.pairs ⊆ a.pairs ∧ p.pairs ⊆ b.pairs ∧ CrossOK j.1 j.2)) :
    conf K p j a b = ⊥ := by
  rw [conf, iSup_neg h]

theorem forces_conform_elim {a p : KC} {ℓ : PList K.L} {q : Q}
    (h : q ⊩ conform K a p ℓ) :
    ∃ q' ≤ q, ∃ ξs, Lists K.L a p ℓ ξs ∧
      ∀ i, q' ⊩ inBox (K.pt ((ℓ.2 i).1 : Node) (ξs i)) (ℓ.2 i).2 := by
  obtain ⟨q1, hq1, ξs, h1⟩ := forces_iSup.1 h q le_rfl
  obtain ⟨q2, hq2, hL, h2⟩ := forces_iSup.1 h1 q1 le_rfl
  exact ⟨q2, hq2.trans hq1, ξs, hL, forces_iInf.1 h2⟩

/-- The value of a listed pair lies in the neighborhood of its entry. -/
theorem forces_inBox_of_listed {a p : KC} {ℓ : PList K.L}
    {ξs : Fin ℓ.1 → Om1} (hL : Lists K.L a p ℓ ξs) {q : Q}
    (hq : ∀ i, q ⊩ inBox (K.pt ((ℓ.2 i).1 : Node) (ξs i)) (ℓ.2 i).2)
    {t : Node} {ξ : Om1} (hξ : ξ ∈ a.fin t) (hp : (t, ξ) ∉ p.pairs) :
    ∃ i, ((ℓ.2 i).1 : Node) = t ∧ q ⊩ inBox (K.pt t ξ) (ℓ.2 i).2 := by
  obtain ⟨i, h1, h3⟩ := hL.exists_of_mem hξ hp
  refine ⟨i, h1, ?_⟩
  have := hq i
  rwa [h1, h3] at this

/-- For two pairs realizing the same specification, the union of the left condition of the first
and the right condition of the second is in `K`: the edges involving `p` are tested inside each
condition, and the remaining cross edges hold by the neighborhoods. -/
theorem core_compat {p a b : KC} {ℓ ℓ' : PList K.L} (hcr : CrossOK ℓ ℓ') (hpa : p.pairs ⊆ a.pairs)
    (hpb : p.pairs ⊆ b.pairs) {q : Q} (ha : q ⊩ K.inK a) (hb : q ⊩ K.inK b)
    (hfa : q ⊩ conform K a p ℓ) (hfb : q ⊩ conform K b p ℓ') : q ⊩ K.inK (a ∪ b) := by
  obtain ⟨hoka, ha'⟩ := KData.forces_inK.1 ha
  obtain ⟨hokb, hb'⟩ := KData.forces_inK.1 hb
  refine KData.forces_inK.2 ⟨hoka.union hokb, fun t ξ hξ => ?_⟩
  rw [KC.union_fin, Finset.mem_union] at hξ
  refine ⟨hξ.elim (fun h => (ha' t ξ h).1) (fun h => (hb' t ξ h).1), fun ξ' hξ' hne => ?_⟩
  rw [KC.union_fin, Finset.mem_union] at hξ'
  -- both in `a`, or both in `b`
  by_cases haa : ξ ∈ a.fin t ∧ ξ' ∈ a.fin t
  · exact (ha' t ξ haa.1).2 ξ' haa.2 hne
  by_cases hbb : ξ ∈ b.fin t ∧ ξ' ∈ b.fin t
  · exact (hb' t ξ hbb.1).2 ξ' hbb.2 hne
  -- one only in `a`, the other only in `b`: both are listed, at the same factor
  have npb : ∀ {ζ : Om1}, ζ ∉ b.fin t → (t, ζ) ∉ p.pairs := fun hζ hp => hζ (hpb hp)
  have npa : ∀ {ζ : Om1}, ζ ∉ a.fin t → (t, ζ) ∉ p.pairs := fun hζ hp => hζ (hpa hp)
  refine forces_of_dense fun q1 hq1 => ?_
  obtain ⟨q2, hq2, ξs, hL, hbox⟩ := forces_conform_elim (hfa.mono hq1)
  obtain ⟨q3, hq3, ξs', hL', hbox'⟩ := forces_conform_elim (hfb.mono (hq2.trans hq1))
  have hbox3 : ∀ i, q3 ⊩ inBox (K.pt ((ℓ.2 i).1 : Node) (ξs i)) (ℓ.2 i).2 :=
    fun i => (hbox i).mono hq3
  refine ⟨q3, hq3.trans hq2, ?_⟩
  by_cases hξa : ξ ∈ a.fin t
  · have hξ'a : ξ' ∉ a.fin t := fun h => haa ⟨hξa, h⟩
    have hξ'b : ξ' ∈ b.fin t := hξ'.resolve_left hξ'a
    have hξb : ξ ∉ b.fin t := fun h => hbb ⟨h, hξ'b⟩
    obtain ⟨i, h1, hin⟩ := forces_inBox_of_listed hL hbox3 hξa (npb hξb)
    obtain ⟨i', h1', hin'⟩ := forces_inBox_of_listed hL' hbox' hξ'b (npa hξ'a)
    have hc := hcr i i' (Subtype.ext (h1.trans h1'.symm))
    exact inBox_inf_inBox_le_adj hc (forces_inf.2 ⟨hin, hin'⟩)
  · have hξb : ξ ∈ b.fin t := hξ.resolve_left hξa
    have hξ'b : ξ' ∉ b.fin t := fun h => hbb ⟨hξb, h⟩
    have hξ'a : ξ' ∈ a.fin t := hξ'.resolve_right hξ'b
    obtain ⟨i, h1, hin⟩ := forces_inBox_of_listed hL hbox3 hξ'a (npb hξ'b)
    obtain ⟨i', h1', hin'⟩ := forces_inBox_of_listed hL' hbox' hξb (npa hξa)
    have hc := hcr i i' (Subtype.ext (h1.trans h1'.symm))
    exact inBox_inf_inBox_le_adj (listCross_symm hc) (forces_inf.2 ⟨hin', hin⟩)

/-- Two pairs for the same `p` and specification: the left condition of the first pair is
compatible with the right condition of the second. -/
theorem conf_compat {p : KC} {j : Spec K.L} {a b a' b' : KC} :
    conf K p j a b ⊓ conf K p j a' b' ≤ K.inK (a ∪ b') := by
  by_cases hg : p.pairs ⊆ a.pairs ∧ p.pairs ⊆ b.pairs ∧ CrossOK j.1 j.2
  · by_cases hg' : p.pairs ⊆ a'.pairs ∧ p.pairs ⊆ b'.pairs ∧ CrossOK j.1 j.2
    · rw [conf_of hg, conf_of hg', le_iff_forall_forces]
      intro q hq
      simp only [forces_inf] at hq
      exact core_compat hg.2.2 hg.1 hg'.2.1 hq.1.1.1.1 hq.2.1.1.2 hq.1.1.2 hq.2.2
    · rw [conf_of_not hg', inf_bot_eq]
      exact bot_le
  · rw [conf_of_not hg, bot_inf_eq]
    exact bot_le

theorem crossing_of_prefix {d : Finset ℕ} {σ τ ρ ρ' : Stem} (h : Crossing d σ τ)
    (hρ : ∀ i ∈ d, σ i <+: ρ i) (hρ' : ∀ i ∈ d, τ i <+: ρ' i) : Crossing d ρ ρ' := by
  intro i hi
  obtain ⟨k, h₁, h₂, hc⟩ := h i hi
  have k₁ : k < (ρ i).length := lt_of_lt_of_le h₁ (hρ i hi).length_le
  have k₂ : k < (ρ' i).length := lt_of_lt_of_le h₂ (hρ' i hi).length_le
  refine ⟨k, k₁, k₂, ?_⟩
  have e₁ : (ρ i).get ⟨k, k₁⟩ = (σ i).get ⟨k, h₁⟩ := by
    simp only [List.get_eq_getElem]
    exact ((hρ i hi).getElem h₁).symm
  have e₂ : (ρ' i).get ⟨k, k₂⟩ = (τ i).get ⟨k, h₂⟩ := by
    simp only [List.get_eq_getElem]
    exact ((hρ' i hi).getElem h₂).symm
  rw [e₁, e₂]
  exact hc

/-- A level stem consistent with `σ` at a level beyond `σ` extends `σ`. -/
theorem prefix_of_consistent {d : Finset ℕ} {m : ℕ} {ρ : LevelStem d m} {σ : Stem}
    (hc : Consistent d ρ.toStem σ) (hm : ∀ i ∈ d, (σ i).length ≤ m) :
    ∀ i ∈ d, σ i <+: ρ.toStem i := by
  intro i hi
  rcases hc i hi with h | h
  · have hl : (ρ.toStem i).length = m := by
      rw [LevelStem.toStem_of_mem ρ hi, List.length_ofFn]
    have heq : ρ.toStem i = σ i :=
      h.eq_of_length (le_antisymm h.length_le (by rw [hl]; exact hm i hi))
    rw [heq]
  · exact h

/-- **The members of `Γ(p, F)` are colors**: such a set never meets two everywhere-crossing boxes
(two points of the union in (9) lie in `P_a^K(F)` and `P_{b'}^K(F)` for compatible `a`, `b'`). -/
theorem gamma_indep {d : Finset ℕ} {M : Stem → RO (BK K)}
    (hM : ∀ σ τ, Crossing d σ τ → M σ ⊓ M τ = ⊥)
    (p : KC) (j : Spec K.L) {σ τ : Stem} (hστ : Crossing d σ τ) :
    Gamma K d M p j σ ⊓ Gamma K d M p j τ = ⊥ := by
  set m := d.sup fun i => max (σ i).length (τ i).length
  have hmσ : ∀ i ∈ d, (σ i).length ≤ m := fun i hi =>
    (le_max_left _ _).trans (Finset.le_sup (f := fun i => max (σ i).length (τ i).length) hi)
  have hmτ : ∀ i ∈ d, (τ i).length ≤ m := fun i hi =>
    (le_max_right _ _).trans (Finset.le_sup (f := fun i => max (σ i).length (τ i).length) hi)
  refine eq_bot_iff_forall_not_forces.2 fun q hq => ?_
  obtain ⟨hσ, hτ⟩ := forces_inf.1 hq
  obtain ⟨q1, hq1, a, h1⟩ := forces_iSup.1 hσ q le_rfl
  obtain ⟨q2, hq2, b, h2⟩ := forces_iSup.1 h1 q1 le_rfl
  obtain ⟨q3, hq3, a', h3⟩ := forces_iSup.1 hτ q2 (hq2.trans hq1)
  obtain ⟨q4, hq4, b', h4⟩ := forces_iSup.1 h3 q3 le_rfl
  have h2' := h2.mono (hq4.trans hq3)
  obtain ⟨hc1, hi1⟩ := forces_inf.1 h2'
  obtain ⟨hc2, hi2⟩ := forces_inf.1 h4
  have hcomp : q4 ⊩ K.inK (a ∪ b') := conf_compat (forces_inf.2 ⟨hc1, hc2⟩)
  obtain ⟨q5, hq5, ρ, h5⟩ := forces_iSup.1 (interMeets_le_level d _ _ σ m hi1) q4 le_rfl
  obtain ⟨q6, hq6, hρ, h6⟩ := forces_iSup.1 h5 q5 le_rfl
  obtain ⟨q7, hq7, ρ', h7⟩ :=
    forces_iSup.1 (interMeets_le_level d _ _ τ m hi2) q6 (hq6.trans hq5)
  obtain ⟨q8, hq8, hρ', h8⟩ := forces_iSup.1 h7 q7 le_rfl
  have hx := (forces_inf.1 (h6.mono (hq8.trans hq7))).1
  have hy := (forces_inf.1 h8).2
  have hcr : Crossing d ρ.toStem ρ'.toStem :=
    crossing_of_prefix hστ (prefix_of_consistent hρ hmσ) (prefix_of_consistent hρ' hmτ)
  have hxa := kForces_anti (KC.union_le_left a b') _ hx
  have hyb := kForces_anti (KC.union_le_right a b') _ hy
  have hboth : q8 ⊩ kForces K (a ∪ b') ⊥ := by
    rw [← hM _ _ hcr, kForces_inf]
    exact forces_inf.2 ⟨hxa, hyb⟩
  have hk := hcomp.mono (hq8.trans (hq7.trans (hq6.trans hq5)))
  have := forces_inf.2 ⟨hk, hboth⟩
  rw [inK_inf_kForces_bot] at this
  exact not_forces_bot _ this

/-- A point of `P_a^K(F) ∩ P_b^K(F)` for a pair `(a, b)` realizing `j` lies in the member of
`Γ(p, F)` for `j`. -/
theorem conf_inf_inPa_le_gamma {d : Finset ℕ} {M : Stem → RO (BK K)} (p : KC) (j : Spec K.L)
    (a b : KC) (x : ℕ → Bits Q) :
    conf K p j a b ⊓ (inPa K d M a x ⊓ inPa K d M b x) ≤ memB d (Gamma K d M p j) x := by
  refine (inf_le_inf_left _ (memB_inf_le_interMeets d _ _ x)).trans
    ((inf_memB_le d _ _ x).trans (memB_mono (fun σ => ?_) x))
  exact le_iSup₂_of_le a b le_rfl

/-- If `a`, `b` are compatible, `P_a^K(F) ∪ P_b^K(F)` is independent: a common extension puts all
their points into `F` (the remark after (7)). -/
theorem inPa_indep {d : Finset ℕ} {M : Stem → RO (BK K)}
    (hM : ∀ σ τ, Crossing d σ τ → M σ ⊓ M τ = ⊥) (a b : KC) {σ τ : Stem}
    (hστ : Crossing d σ τ) :
    K.inK (a ∪ b) ⊓ kForces K a (M σ) ⊓ kForces K b (M τ) = ⊥ := by
  refine eq_bot_iff_forall_not_forces.2 fun q hq => ?_
  obtain ⟨⟨hk, ha⟩, hb⟩ := forces_inf.1 hq |>.imp_left forces_inf.1
  have hboth : q ⊩ kForces K (a ∪ b) ⊥ := by
    rw [← hM _ _ hστ, kForces_inf]
    exact forces_inf.2 ⟨kForces_anti (KC.union_le_left a b) _ ha,
      kForces_anti (KC.union_le_right a b) _ hb⟩
  have := forces_inf.2 ⟨hk, hboth⟩
  rw [inK_inf_kForces_bot] at this
  exact not_forces_bot _ this

end Gamma

/-! ## Lemma 5.1 -/

section LemmaPair

instance : Nonempty Om1 := ⟨Om1.zero⟩

/-- The part of a condition below `η`. -/
def lo (η : Om1) (a : KC) : KC := ⟨fun t => (a.fin t).filter (· < η)⟩

/-- The finite parts `p` on `L` with all indices below `η`. -/
def LowRoot (L : Set Node) (η : Om1) (p : KC) : Prop :=
  p.Fin ∧ p.supp ⊆ L ∧ ∀ τ ∈ p.pairs, τ.2 < η

theorem pairs_lo (η : Om1) (a : KC) : (lo η a).pairs = {τ | τ ∈ a.pairs ∧ τ.2 < η} := by
  ext τ
  simp [lo, KC.pairs, Finset.mem_filter]

theorem le_lo (η : Om1) (a : KC) : a ≤ lo η a :=
  KC.le_of_pairs_subset fun τ hτ => by rw [pairs_lo] at hτ; exact hτ.1

theorem lowRoot_lo {L : Set Node} (η : Om1) {a : KC} (ha : a.Fin) (haL : a.supp ⊆ L) :
    LowRoot L η (lo η a) := by
  refine ⟨ha.subset fun t ht h0 => ht ?_, fun t ht => haL fun h0 => ht ?_, fun τ hτ => ?_⟩
  · show (a.fin t).filter (· < η) = ∅
    simp [h0]
  · show (a.fin t).filter (· < η) = ∅
    simp [h0]
  · rw [pairs_lo] at hτ
    exact hτ.2

theorem diff_lo (η : Om1) (a : KC) : a.pairs \ (lo η a).pairs = {τ | τ ∈ a.pairs ∧ η ≤ τ.2} := by
  ext τ
  rw [pairs_lo]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- The finite parts on a countable `L` with indices below `η` form a countable set. -/
theorem countable_lowRoots {L : Set Node} (hLc : L.Countable) (η : Om1) :
    {p : KC | LowRoot L η p}.Countable := by
  set U : Set (Node × Om1) := L ×ˢ Set.Iio η
  have hU : U.Countable := hLc.prod (Om1.countable_Iio η)
  refine Set.MapsTo.countable_of_injOn (f := KC.pairs) (t := {t | t.Finite ∧ t ⊆ U}) ?_
    KC.pairs_injective.injOn (Set.countable_ofPred_finite_subset hU)
  intro p hp
  exact ⟨KC.Fin.pairs_finite hp.1, fun τ hτ => ⟨hp.2.1 (Finset.ne_empty_of_mem hτ), hp.2.2 τ hτ⟩⟩

theorem KC.union_comm (a b : KC) : a ∪ b = b ∪ a :=
  KC.ext (funext fun _t => Finset.union_comm _ _)

theorem KC.union_self (a : KC) : a ∪ a = a :=
  KC.ext (funext fun _t => Finset.union_self _)

variable {K : KData Q}

/-- The list of entries for an enumeration `t` of the pairs of `a ∖ p`. -/
def listOf {L : Set Node} (t : List (Node × Om1)) (ht : ∀ τ ∈ t, τ.1 ∈ L)
    (s : Fin t.length → List (Fin 3)) : PList L :=
  ⟨t.length, fun i => (⟨(t.get i).1, ht _ (List.get_mem t i)⟩, s i)⟩

theorem le_conform_listOf {a p : KC} {t : List (Node × Om1)} (htn : t.Nodup)
    (ht : ∀ τ ∈ t, τ.1 ∈ K.L) (hset : {τ | τ ∈ t} = a.pairs \ p.pairs)
    (s : Fin t.length → List (Fin 3)) :
    ⨅ i, inBox (K.pt (t.get i).1 (t.get i).2) (s i) ≤ conform K a p (listOf t ht s) := by
  refine le_iSup_of_le (fun i => (t.get i).2) (le_iSup_of_le ⟨?_, ?_⟩ le_rfl)
  · exact List.nodup_iff_injective_get.1 htn
  · rw [← hset]
    ext τ
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    rw [List.mem_iff_get]
    rfl

/-- Choosing crossing neighborhoods for finitely many adjacent pairs of values (openness and a
countable base). -/
theorem exists_boxes {I I' : Type} [Fintype I] [Fintype I'] (v : I → Bits Q) (v' : I' → Bits Q)
    (cr : I → I' → Prop) {q : Q} (h : ∀ i i', cr i i' → q ⊩ (adjF (v i) (v' i')).val) :
    ∃ q' ≤ q, ∃ (s : I → List (Fin 3)) (s' : I' → List (Fin 3)),
      (∀ i i', cr i i' → listCross (s i) (s' i')) ∧ (∀ i, q' ⊩ inBox (v i) (s i)) ∧
        ∀ i', q' ⊩ inBox (v' i') (s' i') := by
  classical
  let inBoxF : Bits Q → List (Fin 3) → BForm Q := fun y s =>
    BF.bigAnd fun k : Fin s.length => bitF y k (s.get k)
  have hval : ∀ y s, (inBoxF y s).val = inBox y s := fun y s => by
    simp only [inBoxF, BF.val_bigAnd, inBox]
  let Φ : BForm Q := BF.bigAnd fun ii : {p : I × I' // cr p.1 p.2} => adjF (v ii.1.1) (v' ii.1.2)
  let Ψ : BForm Q := BF.bigOr fun ss : (I → List (Fin 3)) × (I' → List (Fin 3)) =>
    BF.and (BF.ofProp (∀ i i', cr i i' → listCross (ss.1 i) (ss.2 i')))
      (BF.and (BF.bigAnd fun i => inBoxF (v i) (ss.1 i))
        (BF.bigAnd fun i' => inBoxF (v' i') (ss.2 i')))
  have hΦΨ : Φ.val ≤ Ψ.val := by
    refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
    simp only [Φ, BF.holds_bigAnd, holds_adjF] at hG
    have hk : ∀ ii : {p : I × I' // cr p.1 p.2}, ∃ k,
        (readBits (v ii.1.1) G k = 0 ∧ readBits (v' ii.1.2) G k = 1) ∨
          (readBits (v ii.1.1) G k = 1 ∧ readBits (v' ii.1.2) G k = 0) := fun ii => hG ii
    choose k hk using hk
    set N := Finset.univ.sup k + 1
    have hkN : ∀ ii, k ii < N := fun ii => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ ii))
    simp only [Ψ, BF.holds_bigOr, BF.holds_and, BF.holds_ofProp, BF.holds_bigAnd, inBoxF,
      holds_bitF]
    refine ⟨(fun i => List.ofFn fun j : Fin N => readBits (v i) G j,
      fun i' => List.ofFn fun j : Fin N => readBits (v' i') G j), ?_, ?_, ?_⟩
    · intro i i' hii
      refine ⟨k ⟨(i, i'), hii⟩, by rw [List.length_ofFn]; exact hkN ⟨(i, i'), hii⟩,
        by rw [List.length_ofFn]; exact hkN ⟨(i, i'), hii⟩, ?_⟩
      simp only [List.get_ofFn]
      exact hk ⟨(i, i'), hii⟩
    · intro i j
      rw [List.get_ofFn]
      rfl
    · intro i' j
      rw [List.get_ofFn]
      rfl
  have hq : q ⊩ Φ.val := by
    simp only [Φ, BF.val_bigAnd, forces_iInf]
    exact fun ii => h _ _ ii.2
  have h2 : q ⊩ Ψ.val := hΦΨ hq
  simp only [Ψ, BF.val_bigOr] at h2
  obtain ⟨q1, hq1, ss, h1⟩ := forces_iSup.1 h2 q le_rfl
  simp only [BF.val_and, BF.val_bigAnd, hval, forces_inf, forces_iInf] at h1
  obtain ⟨hc, hb, hb'⟩ := h1
  refine ⟨q1, hq1, ss.1, ss.2, ?_, hb, hb'⟩
  rw [BF.val_ofProp] at hc
  split_ifs at hc with hP
  · exact hP
  · exact (not_forces_bot _ hc).elim

/-- `⟦x` misses every member of `Γ(p, F)` for every finite `p` on `L` with indices below `η`⟧
(the hypothesis of Lemma 5.1). -/
def avoidGamma (K : KData Q) (d : Finset ℕ) (M : Stem → RO (BK K)) (η : Om1) (x : ℕ → Bits Q) :
    RO Q :=
  ⨅ (p : KC) (_ : LowRoot K.L η p) (j : Spec K.L), (memB d (Gamma K d M p j) x)ᶜ

/-- `a` uses an index in `[η, τ)`. -/
def UsesIn (η τ : Om1) (a : KC) : Prop := ∃ τ' ∈ a.pairs, η ≤ τ'.2 ∧ τ'.2 < τ

/-- The conditions `a ∈ K` with `x ∈ P_a^K(F)`. -/
def W5 (K : KData Q) (d : Finset ℕ) (M : Stem → RO (BK K)) (x : ℕ → Bits Q) : SName KC Q :=
  fun a => K.inK a ⊓ inPa K d M a x

/-- Two such conditions are related when they are compatible and have the same part below `η`. -/
def R5 (K : KData Q) (η : Om1) : KC → KC → RO Q :=
  fun a b => K.inK (a ∪ b) ⊓ RO.ofProp (lo η a = lo η b)

/-- The union over the parts `p` below `η` of maximal families `𝒜_p` of pairwise incompatible
conditions `a ∈ K` with `x ∈ P_a^K(F)` whose part below `η` is `p`. -/
def G5 (K : KData Q) (d : Finset ℕ) (M : Stem → RO (BK K)) (η : Om1) (x : ℕ → Bits Q) :
    SName KC Q :=
  greedyW (W5 K d M x) (R5 K η)

/-- The indices occurring in the families `𝒜_p`. -/
def E5 (K : KData Q) (d : Finset ℕ) (M : Stem → RO (BK K)) (η : Om1) (x : ℕ → Bits Q) :
    SName Om1 Q :=
  fun ξ => ⨆ a, G5 K d M η x a ⊓ RO.ofProp (∃ t, ξ ∈ a.fin t)

theorem R5_symm (η : Om1) (a b : KC) : R5 K η a b = R5 K η b a := by
  simp only [R5, KC.union_comm a b, eq_comm]

variable {d : Finset ℕ} {M : Stem → RO (BK K)} {x : ℕ → Bits Q}

theorem G5_le_inK (η : Om1) (a : KC) : G5 K d M η x a ≤ K.inK a :=
  (greedyW_le _ _ a).trans inf_le_left

/-- The families `𝒜_p` are countable: there are countably many parts `p`, and each family is an
antichain of the ccc order `K`. -/
theorem countable_G5 (hLc : K.L.Countable) (hccc : K.toData.ICCC) (η : Om1) :
    SName.countable (G5 K d M η x) = ⊤ := by
  classical
  refine eq_top_iff_forall_forces.2 fun q => forces_of_not_exists_compl ?_
  rintro ⟨q1, -, hu⟩
  let W := W5 K d M x
  let R : KC → KC → RO Q := R5 K η
  let 𝒢 := G5 K d M η x
  let LR := {p : KC | LowRoot K.L η p}
  have : Countable ↥LR := (countable_lowRoots hLc η).to_subtype
  let g : KC → Option ↥LR := fun a => if h : lo η a ∈ LR then some ⟨_, h⟩ else none
  obtain ⟨q3, -, c, h3⟩ := forces_iSup.1 (SName.uncountable_fiber g 𝒢 hu) q1 le_rfl
  let A : SName KC Q := fun a => 𝒢 a ⊓ SName.check {a | g a = c} a
  have hsub : SName.subset A K.toData.legal = ⊤ := by
    refine eq_top_iff.2 (le_iInf fun a => le_himp_iff.2 ?_)
    rw [top_inf_eq]
    exact inf_le_left.trans (G5_le_inK η a)
  have h4 := TwoStep.Data.exists_compat_of_uncountable K.toData hccc A
    (forces_inf.2 ⟨by rw [hsub]; exact forces_top _, h3⟩)
  obtain ⟨q4, -, a, h4a⟩ := forces_iSup.1 h4 q3 le_rfl
  obtain ⟨q5, -, b, h5⟩ := forces_iSup.1 h4a q4 le_rfl
  obtain ⟨q6, -, hab, h6⟩ := forces_iSup.1 h5 q5 le_rfl
  obtain ⟨⟨hAa, hAb⟩, hcomp⟩ := forces_inf.1 h6 |>.imp_left forces_inf.1
  rw [KData.compat_eq] at hcomp
  obtain ⟨h𝒢a, hga⟩ := forces_inf.1 hAa
  obtain ⟨h𝒢b, hgb⟩ := forces_inf.1 hAb
  have hoka := KData.ok_of_forces ((G5_le_inK η a) h𝒢a)
  have hokb := KData.ok_of_forces ((G5_le_inK η b) h𝒢b)
  have hloa : lo η a ∈ LR := lowRoot_lo η hoka.1 hoka.2
  have hlob : lo η b ∈ LR := lowRoot_lo η hokb.1 hokb.2
  have hlo : lo η a = lo η b := by
    have e : g a = g b := (SName.forces_check.1 hga).trans (SName.forces_check.1 hgb).symm
    simp only [g, dite_eq_left hloa, dite_eq_left hlob, Option.some.injEq, Subtype.mk.injEq] at e
    exact e
  have h0 : 𝒢 a ⊓ 𝒢 b ⊓ R a b = ⊥ := greedyW_pairwise W R (R5_symm η) a b hab
  have h1 : q6 ⊩ 𝒢 a ⊓ 𝒢 b ⊓ R a b :=
    forces_inf.2 ⟨forces_inf.2 ⟨h𝒢a, h𝒢b⟩, forces_inf.2 ⟨hcomp, forces_ofProp.2 hlo⟩⟩
  rw [h0] at h1
  exact not_forces_bot _ h1

/-- The set of indices of the families `𝒜_p` is countable. -/
theorem countable_E5 (hLc : K.L.Countable) (hccc : K.toData.ICCC) (η : Om1) :
    SName.countable (E5 K d M η x) = ⊤ := by
  classical
  let 𝒢 := G5 K d M η x
  let hl : KC → List Om1 := fun a =>
    if h : (Prod.snd '' a.pairs).Finite then h.toFinset.toList else []
  let f : ℕ → KC → Om1 := fun i a => (hl a).getD i Om1.zero
  have htop : (⨅ ξ, E5 K d M η x ξ ⇨ ⨆ i, SName.image (f i) 𝒢 ξ) = ⊤ := by
    refine eq_top_iff.2 (le_iInf fun ξ => le_himp_iff.2 ?_)
    rw [top_inf_eq]
    refine iSup_le fun a => ?_
    by_cases hξ : ∃ t, ξ ∈ a.fin t
    · by_cases hok : K.Ok a
      · have hfin : (Prod.snd '' a.pairs).Finite := hok.pairs_finite.image _
        obtain ⟨t, ht⟩ := hξ
        have hmem : ξ ∈ hl a := by
          simp only [hl, dite_eq_left hfin, Finset.mem_toList, Set.Finite.mem_toFinset]
          exact ⟨(t, ξ), ht, rfl⟩
        obtain ⟨i, hi, hiξ⟩ := List.mem_iff_getElem.1 hmem
        refine inf_le_left.trans (le_iSup_of_le i (le_iSup_of_le a (le_iSup_of_le ?_ le_rfl)))
        show (hl a).getD i Om1.zero = ξ
        rw [List.getD_eq_getElem _ _ hi, hiξ]
      · refine inf_le_left.trans ((G5_le_inK η a).trans ?_)
        rw [KData.inK_of_not_ok hok]
        exact bot_le
    · rw [RO.ofProp_neg hξ, inf_bot_eq]
      exact bot_le
  have h1 := SName.countable_iUnion (A := E5 K d M η x) (fun i => SName.image (f i) 𝒢)
  rw [htop, inf_top_eq] at h1
  exact eq_top_iff.2 ((le_iInf fun i =>
    (countable_G5 hLc hccc η).ge.trans (SName.countable_image (f i) 𝒢)).trans h1)

/-- The core of Lemma 5.1: let `b` be compatible with `a`, with the same part `p` below `η`, both
with `x ∈ P^K(F)`; if the indices of `b ∖ p` are below `τ` and `a` uses no index in `[η, τ)`, then
the cross pairs outside `p` are edges, so `(a, b)` realizes a specification and `x ∈ Γ(p, F)`. -/
theorem pair_contra {q : Q} {η τ : Om1} {a b : KC} (hav : q ⊩ avoidGamma K d M η x)
    (hWa : q ⊩ W5 K d M x a) (hWb : q ⊩ W5 K d M x b) (hab : q ⊩ K.inK (a ∪ b))
    (hlo : lo η a = lo η b) (hb : ∀ τ' ∈ b.pairs, η ≤ τ'.2 → τ'.2 < τ) (ha : ¬ UsesIn η τ a) :
    False := by
  classical
  obtain ⟨hKa, hPa⟩ := forces_inf.1 hWa
  obtain ⟨hKb, hPb⟩ := forces_inf.1 hWb
  have hoka := KData.ok_of_forces hKa
  have hokb := KData.ok_of_forces hKb
  set p := lo η a
  have hfa : {τ' | τ' ∈ a.pairs ∧ η ≤ τ'.2}.Finite := hoka.pairs_finite.subset fun _ h => h.1
  have hfb : {τ' | τ' ∈ b.pairs ∧ η ≤ τ'.2}.Finite := hokb.pairs_finite.subset fun _ h => h.1
  let ta := hfa.toFinset.toList
  let tb := hfb.toFinset.toList
  have hta : ∀ τ', τ' ∈ ta ↔ τ' ∈ a.pairs ∧ η ≤ τ'.2 := fun τ' => by
    simp only [ta, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have htb : ∀ τ', τ' ∈ tb ↔ τ' ∈ b.pairs ∧ η ≤ τ'.2 := fun τ' => by
    simp only [tb, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  let cr : Fin ta.length → Fin tb.length → Prop := fun i i' => (ta.get i).1 = (tb.get i').1
  have hadj : ∀ i i', cr i i' → q ⊩ (adjF (K.pt (ta.get i).1 (ta.get i).2)
      (K.pt (tb.get i').1 (tb.get i').2)).val := by
    intro i i' hcr
    have hi := (hta (ta.get i)).1 (List.get_mem ta i)
    have hi' := (htb (tb.get i')).1 (List.get_mem tb i')
    have hτi : τ ≤ (ta.get i).2 := by
      by_contra hlt
      exact ha ⟨ta.get i, hi.1, hi.2, lt_of_not_ge hlt⟩
    have hτi' : (tb.get i').2 < τ := hb _ hi'.1 hi'.2
    obtain ⟨-, hcl⟩ := KData.forces_inK.1 hab
    have hξ : (ta.get i).2 ∈ (a ∪ b).fin (ta.get i).1 := by
      rw [KC.union_fin]
      exact Finset.mem_union_left _ hi.1
    have hξ' : (tb.get i').2 ∈ (a ∪ b).fin (ta.get i).1 := by
      rw [KC.union_fin, hcr]
      exact Finset.mem_union_right _ hi'.1
    have hne : (ta.get i).2 ≠ (tb.get i').2 := fun he => absurd (he ▸ hτi) (not_le.2 hτi')
    have := (hcl _ _ hξ).2 _ hξ' hne
    rw [hcr] at this ⊢
    exact this
  obtain ⟨q7, hq7, sa, sb, hcross, hba, hbb⟩ := exists_boxes _ _ cr hadj
  have hfa' : ∀ τ' ∈ ta, τ'.1 ∈ K.L := fun τ' h => hoka.mem_L ((hta τ').1 h).1
  have hfb' : ∀ τ' ∈ tb, τ'.1 ∈ K.L := fun τ' h => hokb.mem_L ((htb τ').1 h).1
  have hseta : {τ' | τ' ∈ ta} = a.pairs \ p.pairs := by
    rw [diff_lo]
    ext τ'
    exact hta τ'
  have hsetb : {τ' | τ' ∈ tb} = b.pairs \ p.pairs := by
    rw [hlo, diff_lo]
    ext τ'
    exact htb τ'
  have hconfa : q7 ⊩ conform K a p (listOf ta hfa' sa) :=
    le_conform_listOf (Finset.nodup_toList _) hfa' hseta sa (forces_iInf.2 hba)
  have hconfb : q7 ⊩ conform K b p (listOf tb hfb' sb) :=
    le_conform_listOf (Finset.nodup_toList _) hfb' hsetb sb (forces_iInf.2 hbb)
  let j : Spec K.L := (listOf ta hfa' sa, listOf tb hfb' sb)
  have hcrossok : CrossOK j.1 j.2 := fun i i' h => hcross i i' (congrArg Subtype.val h)
  have hg : p.pairs ⊆ a.pairs ∧ p.pairs ⊆ b.pairs ∧ CrossOK j.1 j.2 :=
    ⟨KC.pairs_mono (le_lo η a), by rw [show p = lo η b from hlo]; exact KC.pairs_mono (le_lo η b),
      hcrossok⟩
  have hconf : q7 ⊩ conf K p j a b := by
    rw [conf_of hg]
    exact forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨hKa.mono hq7, hKb.mono hq7⟩, hconfa⟩, hconfb⟩
  have hin : q7 ⊩ memB d (Gamma K d M p j) x :=
    conf_inf_inPa_le_gamma p j a b x
      (forces_inf.2 ⟨hconf, forces_inf.2 ⟨hPa.mono hq7, hPb.mono hq7⟩⟩)
  have hout := hav.mono hq7
  simp only [avoidGamma, forces_iInf] at hout
  exact hin.not_compl (hout p (lowRoot_lo η hoka.1 hoka.2) j)

/-- **Lemma 5.1** (in the `B`-extension, with the countable set `E5` of indices of the families
`𝒜_p`).  `K.L` is countable and `K` is ccc in the `B`-extension.  Let `F` be a name of a `d`-ary
color in `B * K` (box values `M`; the members of `Γ(p, F)` are colors by `gamma_indep`; they do not
depend on `η`).  If `x` misses every member of `Γ(p, F)` for every `p` with indices below `η`, then
`E5` is countable and for every `τ` above all of its elements, every `a ∈ K` with
`x ∈ P_a^K(F)` uses an index in `[η, τ)` (formula (8)). -/
theorem lemma_pair (hLc : K.L.Countable) (hccc : K.toData.ICCC) (η : Om1) (x : ℕ → Bits Q) :
    avoidGamma K d M η x ≤ SName.countable (E5 K d M η x) ⊓
      ⨅ τ : Om1, (SName.subset (E5 K d M η x) (SName.check (Set.Iio τ)) ⇨
        ⨅ a : KC, (K.inK a ⊓ inPa K d M a x ⇨ RO.ofProp (UsesIn η τ a))) := by
  rw [countable_E5 hLc hccc η, top_inf_eq, le_iff_forall_forces]
  intro q hq
  refine forces_iInf.2 fun τ => forces_himp.2 fun q1 hq1 hE => forces_iInf.2 fun a =>
    forces_himp.2 fun q2 hq2 hWa => ?_
  by_cases hP : UsesIn η τ a
  · exact forces_ofProp.2 hP
  exfalso
  have hb_of : ∀ b, ∀ r ≤ q2, r ⊩ G5 K d M η x b → r ⊩ K.inK (a ∪ b) → lo η a = lo η b →
      False := by
    intro b r hr hG hab hlo
    have hWb : r ⊩ W5 K d M x b := greedyW_le _ _ b hG
    have hbτ : ∀ τ' ∈ b.pairs, η ≤ τ'.2 → τ'.2 < τ := by
      intro τ' hτ' _
      have hEξ : r ⊩ E5 K d M η x τ'.2 :=
        forces_iSup_of b (forces_inf.2 ⟨hG, forces_ofProp.2 ⟨τ'.1, hτ'⟩⟩)
      exact SName.forces_check.1 (SName.forces_subset.1 hE τ'.2 r (hr.trans hq2) hEξ)
    exact pair_contra (hq.mono (hr.trans (hq2.trans hq1))) (hWa.mono hr) hWb hab hlo hbτ hP
  obtain ⟨q3, hq3, hor⟩ :=
    forces_sup.1 (greedyW_maximal (W5 K d M x) (R5 K η) a hWa) q2 le_rfl
  rcases hor with hGa | hex
  · refine hb_of a q3 hq3 hGa ?_ rfl
    rw [KC.union_self]
    exact (forces_inf.1 (hWa.mono hq3)).1
  · obtain ⟨q4, hq4, b, h4⟩ := forces_iSup.1 hex q3 le_rfl
    obtain ⟨hGb, hR⟩ := forces_inf.1 h4
    obtain ⟨hab, hlo⟩ := forces_inf.1 hR
    exact hb_of b q4 (hq4.trans hq3) hGb hab (forces_ofProp.1 hlo)

/-- **Lemma 5.1** (paper form, in the `B`-extension): when the base represents a two-step `C * B`
with `C` countably closed and `B` ccc (so that `ω₁` is preserved), some `τ > η` satisfies (8). -/
theorem lemma_pair_exists {C W : Type} [Preorder C] [Preorder W] [OrderTop W]
    {Lg : TwoStep.LegalData C W} (R : TwoStep.PairRep Lg Q) (hcc : CountablyClosed C)
    (hcccB : Lg.ICCC) (hLc : K.L.Countable) (hccc : K.toData.ICCC) (η : Om1) (x : ℕ → Bits Q) :
    avoidGamma K d M η x ≤ ⨆ τ : Om1, RO.ofProp (η < τ) ⊓
      ⨅ a : KC, (K.inK a ⊓ inPa K d M a x ⇨ RO.ofProp (UsesIn η τ a)) := by
  have h1 := lemma_pair (d := d) (M := M) hLc hccc η x
  have hb := R.countable_bounded (fun S hS => Om1.exists_gt hS) hcc hcccB (E5 K d M η x)
  rw [countable_E5 hLc hccc η] at hb
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨-, hall⟩ := forces_inf.1 (h1 hq)
  refine forces_of_dense fun q' hq' => ?_
  obtain ⟨q'', hq'', β, hβ⟩ := forces_iSup.1 (hb (forces_top q')) q' le_rfl
  obtain ⟨τ, hτ⟩ := Om1.exists_gt (S := {η, β}) (Set.toFinite _).countable
  refine ⟨q'', hq'', forces_iSup_of τ (forces_inf.2 ⟨forces_ofProp.2 (hτ η (by simp)), ?_⟩)⟩
  have hsub : q'' ⊩ SName.subset (E5 K d M η x) (SName.check (Set.Iio τ)) := by
    refine SName.forces_subset.2 fun ξ r hr hEξ => SName.forces_check.2 ?_
    by_contra hξ
    have hβξ : β < ξ := lt_of_lt_of_le (hτ β (by simp)) (not_lt.1 hξ)
    exact hEξ.not_compl ((forces_iInf.1 (forces_iInf.1 hβ ξ) hβξ).mono hr)
  exact forces_himp.1 (forces_iInf.1 hall τ) q'' (hq''.trans hq') hsub

end LemmaPair

/-! ## Choosing `τ` before forcing with `B` (the remark after Lemma 5.1) -/

section Descent

variable {C W : Type} [Preorder C] [Preorder W] [OrderTop W]

/-- In a two-step `C * Ṡ` (represented by concrete pairs `P`, `R : PairRep L P`) with `C`
countably closed and `Ṡ` ccc in the `C` extension: if `y` forces a set `E` of ground objects to be
countable, then after strengthening the `C`-part of `y` (keeping its word) a ground countable set
`E₀` covers `E` (bound the possible values of an enumeration on countable maximal antichains). -/
theorem exists_countable_cover {L : TwoStep.LegalData C W} {P : Type} [Preorder P]
    (R : TwoStep.PairRep L P) (hcc : CountablyClosed C) (hccc : L.ICCC) {X : Type} [Nonempty X]
    (E : SName X P) (y : P) (hy : y ⊩ SName.countable E) :
    ∃ c' ≤ R.c y, ∃ E₀ : Set X, E₀.Countable ∧
      R.ForcesAt c' (R.w y) (SName.subset E (SName.check E₀)) := by
  obtain ⟨f, hf⟩ := SName.exists_countable_eq E
  rw [hf] at hy
  obtain ⟨p', hp', Q, hQ⟩ := R.exists_good_seq hcc hccc (R.c y) (R.w y)
    (fun n => {z | ∃ v, z ⊩ (f n).val v}) (fun n z _ _ => (f n).exists_forces z)
  have hv : ∀ n w, w ∈ Q n → ∃ v : X, ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ⊩ (f n).val v := by
    intro n w hw
    obtain ⟨d, ⟨v, hv⟩, hd⟩ := TwoStep.PairRep.Good.below R (hQ n) hw
    exact ⟨v, fun z hz hzw => hv.mono (hd z hz hzw)⟩
  choose! val hval using hv
  refine ⟨p', hp', ⋃ n, val n '' Q n, Set.countable_iUnion fun n => (hQ n).1.image _,
    fun z hz hzw => SName.forces_subset.2 fun τ r hr hE => SName.forces_check.2 ?_⟩
  have hry : r ≤ y := R.le_of ((R.c_le hr).trans (hz.trans hp')) ((R.w_le hr).trans hzw)
  obtain ⟨r1, hr1, n, hn⟩ := forces_iSup.1 (SName.forces_countBody.1 hy τ r hry hE) r le_rfl
  obtain ⟨w, hw, z', hz', hzc, hzw'⟩ := (hQ n).2.2 r1 ((R.c_le (hr1.trans hr)).trans hz)
    ((R.w_le (hr1.trans hr)).trans hzw)
  exact Set.mem_iUnion.2 ⟨n, w, hw, (f n).eq_of_forces (hval n w hw z' hzc hzw') (hn.mono hz')⟩

/-- **The remark after Lemma 5.1**: the base `P` represents a two-step `C * B` (`R : PairRep L P`)
with `C` countably closed and `B` ccc in the `C` extension.  If `y` forces the hypothesis of
Lemma 5.1 for `η`, then after strengthening the `C`-part of `y` a ground `τ > η` works in (8):
`(c', w)` forces that no `a ∈ K` using no index in `[η, τ)` has `x ∈ P_a^K(F)`. -/
theorem lemma_pair_ground {L : TwoStep.LegalData C W} {P : Type} [Preorder P]
    (R : TwoStep.PairRep L P) (hcc : CountablyClosed C) (hcccB : L.ICCC)
    {K : KData P} {d : Finset ℕ} {M : Stem → RO (BK K)} (hLc : K.L.Countable)
    (hccc : K.toData.ICCC) (η : Om1) (x : ℕ → Bits P) (y : P)
    (hy : y ⊩ avoidGamma K d M η x) :
    ∃ c' ≤ R.c y, ∃ τ : Om1, η < τ ∧ ∀ a : KC, ¬ UsesIn η τ a →
      R.ForcesAt c' (R.w y) (K.inK a ⊓ inPa K d M a x)ᶜ := by
  have h1 := lemma_pair (d := d) (M := M) hLc hccc η x hy
  obtain ⟨hcE, hall⟩ := forces_inf.1 h1
  obtain ⟨c', hc, E₀, hE₀, hsub⟩ := exists_countable_cover R hcc hcccB _ y hcE
  obtain ⟨τ, hτ⟩ := Om1.exists_gt (hE₀.insert η)
  refine ⟨c', hc, τ, hτ η (Set.mem_insert _ _), fun a ha z hz hzw => ?_⟩
  have hzy : z ≤ y := R.le_of (hz.trans hc) hzw
  have hsub' : z ⊩ SName.subset (E5 K d M η x) (SName.check (Set.Iio τ)) :=
    SName.forces_subset.2 fun ξ r hr hEξ => SName.forces_check.2 (hτ ξ (Set.mem_insert_of_mem _
      (SName.forces_check.1 (SName.forces_subset.1 (hsub z hz hzw) ξ r hr hEξ))))
  have h2 := forces_himp.1 ((forces_iInf.1 hall τ).mono hzy) z le_rfl hsub'
  have h3 := forces_iInf.1 h2 a
  rw [RO.ofProp_neg ha] at h3
  exact forces_compl.2 fun z' hz' hW => not_forces_bot _ (forces_himp.1 h3 z' hz' hW)

end Descent

/-! ## `P_a^K(F)` and forcing in `B * K` -/

section Lift

variable {K : KData Q}

/-- A point name of the base read in `B * K`. -/
def liftBits (x : Bits Q) : Bits (BK K) := fun n b => {z | z.c ∈ x n b}

theorem val_meets_lift (A : Set Q) :
    (BForm.meets {z : BK K | z.c ∈ A}).val = (BK.emb_complete K).lift (BForm.meets A).val := by
  rw [BForm.val_meets, BForm.val_meets, CompleteEmb.lift_iSup]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    refine le_iSup_of_le z.c ?_
    rw [CompleteEmb.lift_iSup]
    refine le_iSup_of_le hz ?_
    rw [CompleteEmb.lift_ι]
    exact ι_mono ⟨le_rfl, le_top⟩
  · refine iSup_le fun q => ?_
    rw [CompleteEmb.lift_iSup]
    refine iSup_le fun hq => ?_
    rw [CompleteEmb.lift_ι]
    exact le_iSup₂_of_le (BK.emb K q) hq le_rfl

/-- Lifting a formula with atoms of the base along `q ↦ (q, 1_K)`. -/
def liftF : BForm Q → BForm (BK K)
  | .meets A => .meets {z | z.c ∈ A}
  | .not φ => .not (liftF φ)
  | .iInf φ => .iInf fun n => liftF (φ n)
  | .iSup φ => .iSup fun n => liftF (φ n)

theorem val_liftF (φ : BForm Q) : (liftF (K := K) φ).val = (BK.emb_complete K).lift φ.val := by
  induction φ with
  | meets A => exact val_meets_lift A
  | not φ ih => rw [liftF, BForm.val_not, BForm.val_not, ih, CompleteEmb.lift_compl]
  | iInf φ ih =>
    rw [liftF, BForm.val_iInf, BForm.val_iInf, CompleteEmb.lift_iInf]
    exact iInf_congr ih
  | iSup φ ih =>
    rw [liftF, BForm.val_iSup, BForm.val_iSup, CompleteEmb.lift_iSup]
    exact iSup_congr ih


theorem val_bitF_lift (y : Bits Q) (n : ℕ) (v : Fin 3) :
    (bitF (liftBits (K := K) y) n v).val = (BK.emb_complete K).lift (bitF y n v).val := by
  have hm : ∀ b, (BForm.meets (liftBits (K := K) y n b)).val =
      (BK.emb_complete K).lift (BForm.meets (y n b)).val := fun b => val_meets_lift (y n b)
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by fin_cases v <;> simp) with rfl | rfl | rfl
  · simp only [TwoStep.bitF_zero]
    exact hm false
  · simp only [TwoStep.bitF_one, BF.val_and, BForm.val_not, hm, CompleteEmb.lift_inf,
      CompleteEmb.lift_compl]
  · simp only [TwoStep.bitF_two, BF.val_and, BForm.val_not, hm, CompleteEmb.lift_inf,
      CompleteEmb.lift_compl]

theorem val_tupleStemF_lift (x : ℕ → Bits Q) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    (tupleStemF (fun i => liftBits (K := K) (x i)) d m ρ).val =
      (BK.emb_complete K).lift (tupleStemF x d m ρ).val := by
  simp only [tupleStemF, BF.val_bigAnd, val_bitF_lift, CompleteEmb.lift_iInf]

theorem LevelStem.toStem_injective {d : Finset ℕ} {m : ℕ} {ρ ρ' : LevelStem d m}
    (h : ρ.toStem = ρ'.toStem) : ρ = ρ' := by
  funext i k
  have := congrFun h i
  rw [LevelStem.toStem_of_mem ρ i.2, LevelStem.toStem_of_mem ρ' i.2] at this
  exact congrFun (List.ofFn_inj.1 this) k

/-- Distinct level stems of the same level are never both restrictions of a point name. -/
theorem tupleStemF_disj {P : Type} [Preorder P] (x : ℕ → Bits P) {d : Finset ℕ} {m : ℕ}
    {ρ ρ' : LevelStem d m} (h : ρ ≠ ρ') :
    (tupleStemF x d m ρ).val ⊓ (tupleStemF x d m ρ').val = ⊥ := by
  have hle : (BForm.and (tupleStemF x d m ρ) (tupleStemF x d m ρ')).val ≤
      (BForm.bot : BForm P).val := by
    refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
    rw [BForm.holds_and, holds_tupleStemF, holds_tupleStemF] at hG
    exact (h (LevelStem.toStem_injective (hG.1.symm.trans hG.2))).elim
  rw [BForm.val_and, BForm.val_bot] at hle
  exact le_bot_iff.1 hle

/-- Some level stem is the restriction of a point name. -/
theorem tupleStemF_cover {P : Type} [Preorder P] (x : ℕ → Bits P) (d : Finset ℕ) (m : ℕ) :
    ⨆ ρ : LevelStem d m, (tupleStemF x d m ρ).val = ⊤ := by
  rw [← BF.val_bigOr]
  refine BForm.val_eq_top_of_holds fun G _ _ => ?_
  rw [BF.holds_bigOr]
  exact ⟨fun i k => readTuple x G i k, by rw [holds_tupleStemF, toStem_restr]⟩

/-- Formula (7) in `B * K`: `(q, a) ⊩ x ∈ F` iff `q ⊩ x ∈ P_a^K(F)` (for `x` a tuple of point names
of the base). -/
theorem forces_memB_lift_iff {d : Finset ℕ} {M : Stem → RO (BK K)} {x : ℕ → Bits Q} (z : BK K) :
    z ⊩ memB d M (fun i => liftBits (x i)) ↔ z.c ⊩ inPa K d M z.w x := by
  simp only [memB, inPa, forces_iInf]
  refine forall_congr' fun m => ⟨fun hz => ?_, fun hz => ?_⟩
  · refine forces_of_dense fun q hq => ?_
    have hcov : q ⊩ ⨆ ρ : LevelStem d m, (tupleStemF x d m ρ).val := by
      rw [tupleStemF_cover]; exact forces_top q
    obtain ⟨q', hq', ρ, hρ⟩ := forces_iSup.1 hcov q le_rfl
    refine ⟨q', hq', forces_iSup_of ρ (forces_inf.2 ⟨hρ, fun q'' hq'' h'' => ?_⟩)⟩
    have hle : (⟨q'', z.w, h''⟩ : BK K) ≤ z := ⟨hq''.trans (hq'.trans hq), le_rfl⟩
    have hlift : (⟨q'', z.w, h''⟩ : BK K) ⊩
        (tupleStemF (fun i => liftBits (K := K) (x i)) d m ρ).val := by
      rw [val_tupleStemF_lift]
      exact ((BK.emb_complete K).forces_lift_iff.2 (hρ.mono hq'')).mono ⟨le_rfl, le_top⟩
    refine forces_of_dense fun y hy => ?_
    obtain ⟨y1, hy1, ρ', h1⟩ := forces_iSup.1 (hz.mono (hy.trans hle)) y le_rfl
    obtain ⟨h1a, h1b⟩ := forces_inf.1 h1
    by_cases hρρ : ρ' = ρ
    · subst hρρ
      exact ⟨y1, hy1, h1b⟩
    · exfalso
      have := forces_inf.2 ⟨hlift.mono (hy1.trans hy), h1a⟩
      rw [val_tupleStemF_lift, val_tupleStemF_lift, ← CompleteEmb.lift_inf,
        tupleStemF_disj x (Ne.symm hρρ), CompleteEmb.lift_bot] at this
      exact not_forces_bot _ this
  · refine forces_of_dense fun y hy => ?_
    obtain ⟨q', hq', ρ, h1⟩ := forces_iSup.1 hz y.c hy.1
    obtain ⟨h1a, h1b⟩ := forces_inf.1 h1
    let y' : BK K := ⟨q', y.w, y.ok.mono hq'⟩
    have hy' : y' ≤ y := ⟨hq', le_rfl⟩
    refine ⟨y', hy', forces_iSup_of ρ (forces_inf.2 ⟨?_, ?_⟩)⟩
    · rw [val_tupleStemF_lift]
      exact ((BK.emb_complete K).forces_lift_iff.2 h1a).mono ⟨le_rfl, le_top⟩
    · have hzw : q' ⊩ K.inK z.w := z.ok.mono (hq'.trans hy.1)
      exact (h1b q' le_rfl hzw).mono ⟨le_rfl, hy.2⟩

end Lift

/-! ## Formula (10): comparing two clique products -/

section Compare

/-- Adjacency is preserved by equality of the values. -/
theorem eqF_eqF_adjF_le {P : Type} [Preorder P] (y₁ y₁' y₂ y₂' : Bits P) :
    (eqF y₁ y₁').val ⊓ (eqF y₂ y₂').val ⊓ (adjF y₁ y₂).val ≤ (adjF y₁' y₂').val := by
  rw [← BForm.val_and, ← BForm.val_and]
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [BForm.holds_and, BForm.holds_and, holds_eqF, holds_eqF, holds_adjF] at hG
  rw [holds_adjF, ← hG.1.1, ← hG.1.2]
  exact hG.2

theorem eqF_symm_le {P : Type} [Preorder P] (y y' : Bits P) :
    (eqF y y').val ≤ (eqF y' y).val := by
  refine BForm.val_le_of_holds fun G _ _ _ hG => ?_
  rw [holds_eqF] at hG ⊢
  exact hG.symm

/-- Below `c`, `K'` is obtained from `K` by restricting the sets `E_t` and keeping the values at all
retained indices (the setting of (10)). -/
structure SubUnder (c : RO Q) (K' K : KData Q) : Prop where
  L_eq : K'.L = K.L
  inE_le : ∀ t ∈ K'.L, ∀ ξ, c ⊓ K'.inE t ξ ≤ K.inE t ξ
  pt_eq : ∀ t ∈ K'.L, ∀ ξ, c ⊓ K'.inE t ξ ≤ (eqF (K'.pt t ξ) (K.pt t ξ)).val

/-- `𝒜` (a name of a set of conditions with truth values) is a predense family of `K` deciding
`φ`: its members lie in `K`, every condition of `K` is compatible with a member, the members with
value `true` force `φ` and those with value `false` force `φᶜ` (a maximal antichain with truth
values; pairwise incompatibility is not needed). -/
structure Decides (K : KData Q) (𝒜 : KC × Bool → RO Q) (φ : RO (BK K)) : Prop where
  mem : ∀ a t, 𝒜 (a, t) ≤ K.inK a
  max : ∀ c, K.inK c ≤ ⨆ (a : KC) (t : Bool), 𝒜 (a, t) ⊓ K.inK (c ∪ a)
  pos : ∀ a, 𝒜 (a, true) ≤ kForces K a φ
  neg : ∀ a, 𝒜 (a, false) ≤ kForces K a φᶜ

/-- `Decides` below a value `c` of the base. -/
structure DecidesUnder (K : KData Q) (c : RO Q) (𝒜 : KC × Bool → RO Q) (φ : RO (BK K)) :
    Prop where
  mem : ∀ a t, c ⊓ 𝒜 (a, t) ≤ K.inK a
  max : ∀ x, c ⊓ K.inK x ≤ ⨆ (a : KC) (t : Bool), 𝒜 (a, t) ⊓ K.inK (x ∪ a)
  pos : ∀ a, c ⊓ 𝒜 (a, true) ≤ kForces K a φ
  neg : ∀ a, c ⊓ 𝒜 (a, false) ≤ kForces K a φᶜ

variable {K' K : KData Q} {c : RO Q}

theorem SubUnder.ok_iff (h : SubUnder c K' K) {a : KC} : K'.Ok a ↔ K.Ok a := by
  rw [KData.Ok, KData.Ok, h.L_eq]

/-- Below `c`, a condition of `K'` is a condition of `K`. -/
theorem SubUnder.inK_le (h : SubUnder c K' K) (a : KC) : c ⊓ K'.inK a ≤ K.inK a := by
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hc, hq⟩ := forces_inf.1 hq
  obtain ⟨hok, ha⟩ := KData.forces_inK.1 hq
  refine KData.forces_inK.2 ⟨h.ok_iff.1 hok, fun t ξ hξ => ?_⟩
  have htL : t ∈ K'.L := hok.2 (Finset.ne_empty_of_mem hξ)
  obtain ⟨h1, h2⟩ := ha t ξ hξ
  refine ⟨h.inE_le t htL ξ (forces_inf.2 ⟨hc, h1⟩), fun ξ' hξ' hne => ?_⟩
  have e1 := h.pt_eq t htL ξ (forces_inf.2 ⟨hc, h1⟩)
  have e2 := h.pt_eq t htL ξ' (forces_inf.2 ⟨hc, (ha t ξ' hξ').1⟩)
  exact eqF_eqF_adjF_le _ _ _ _ (forces_inf.2 ⟨forces_inf.2 ⟨e1, e2⟩, h2 ξ' hξ' hne⟩)

/-- Below `c`, two conditions of `K'` compatible in `K` are compatible in `K'` (compatibility in
`K'` is the restriction of compatibility in `K`, by the union test). -/
theorem SubUnder.inK_union (h : SubUnder c K' K) (a b : KC) :
    c ⊓ K'.inK a ⊓ K'.inK b ⊓ K.inK (a ∪ b) ≤ K'.inK (a ∪ b) := by
  rw [le_iff_forall_forces]
  intro q hq
  simp only [forces_inf] at hq
  obtain ⟨⟨⟨hc, ha⟩, hb⟩, hab⟩ := hq
  obtain ⟨hoka, ha'⟩ := KData.forces_inK.1 ha
  obtain ⟨hokb, hb'⟩ := KData.forces_inK.1 hb
  obtain ⟨-, hab'⟩ := KData.forces_inK.1 hab
  have hE : ∀ t ξ, ξ ∈ (a ∪ b).fin t → q ⊩ K'.inE t ξ := fun t ξ hξ => by
    rw [KC.union_fin, Finset.mem_union] at hξ
    exact hξ.elim (fun h => (ha' t ξ h).1) (fun h => (hb' t ξ h).1)
  refine KData.forces_inK.2 ⟨hoka.union hokb, fun t ξ hξ => ⟨hE t ξ hξ, fun ξ' hξ' hne => ?_⟩⟩
  have htL : t ∈ K'.L := (hoka.union hokb).2 (Finset.ne_empty_of_mem hξ)
  have e1 := eqF_symm_le _ _ (h.pt_eq t htL ξ (forces_inf.2 ⟨hc, hE t ξ hξ⟩))
  have e2 := eqF_symm_le _ _ (h.pt_eq t htL ξ' (forces_inf.2 ⟨hc, hE t ξ' hξ'⟩))
  exact eqF_eqF_adjF_le _ _ _ _ (forces_inf.2 ⟨forces_inf.2 ⟨e1, e2⟩, (hab' t ξ hξ).2 ξ' hξ' hne⟩)

theorem Decides.under {K : KData Q} {𝒜 : KC × Bool → RO Q} {φ : RO (BK K)} (h : Decides K 𝒜 φ)
    (c : RO Q) : DecidesUnder K c 𝒜 φ :=
  ⟨fun a t => inf_le_right.trans (h.mem a t), fun x => inf_le_right.trans (h.max x),
    fun a => inf_le_right.trans (h.pos a), fun a => inf_le_right.trans (h.neg a)⟩

/-- In the base extension below `c`: `x ⊩_K φ` iff `x` is incompatible with every member of the
deciding family with value `false` (`a` forces a positive answer exactly when it is incompatible
with every member giving a negative answer). -/
theorem DecidesUnder.forces_kForces_iff {𝒜 : KC × Bool → RO Q} {φ : RO (BK K)}
    (h : DecidesUnder K c 𝒜 φ) {x : KC} {q : Q} (hqc : q ⊩ c) (hx : q ⊩ K.inK x) :
    q ⊩ kForces K x φ ↔
      ∀ a, ∀ q' ≤ q, q' ⊩ 𝒜 (a, false) → ∀ q'' ≤ q', ¬ q'' ⊩ K.inK (x ∪ a) := by
  constructor
  · intro hq a q' hq' hA q'' hq'' hca
    have h1 : (⟨q'', x, hx.mono (hq''.trans hq')⟩ : BK K) ⊩ φ := hq q'' (hq''.trans hq') _
    have h2 : q'' ⊩ kForces K a φᶜ :=
      h.neg a (forces_inf.2 ⟨hqc.mono (hq''.trans hq'), hA.mono hq''⟩)
    have hai : q'' ⊩ K.inK a := (KData.inK_anti (KC.union_le_right x a)) hca
    have h3 : (⟨q'', a, hai⟩ : BK K) ⊩ φᶜ := h2 q'' le_rfl hai
    have z1 : (⟨q'', x ∪ a, hca⟩ : BK K) ⊩ φ := h1.mono ⟨le_rfl, KC.union_le_left x a⟩
    have z2 : (⟨q'', x ∪ a, hca⟩ : BK K) ⊩ φᶜ := h3.mono ⟨le_rfl, KC.union_le_right x a⟩
    exact forces_compl.1 z2 _ le_rfl z1
  · intro H q₁ hq₁ h₁
    refine forces_of_dense fun y hy => ?_
    have hyc : y.c ⊩ c := hqc.mono (hy.1.trans hq₁)
    obtain ⟨q₃, hq₃, a, h₃⟩ := forces_iSup.1 (h.max y.w (forces_inf.2 ⟨hyc, y.ok⟩)) y.c le_rfl
    obtain ⟨q₄, hq₄, t, h₄⟩ := forces_iSup.1 h₃ q₃ le_rfl
    obtain ⟨hA, hca⟩ := forces_inf.1 h₄
    have hle : q₄ ≤ q := hq₄.trans (hq₃.trans (hy.1.trans hq₁))
    cases t with
    | false =>
      have hca' : q₄ ⊩ K.inK (x ∪ a) :=
        (KData.inK_anti (KC.le_union ((KC.union_le_left _ _).trans hy.2)
          (KC.union_le_right _ _))) hca
      exact (H a q₄ hle hA q₄ le_rfl hca').elim
    | true =>
      have hai : q₄ ⊩ K.inK a := (KData.inK_anti (KC.union_le_right y.w a)) hca
      have hpos : (⟨q₄, a, hai⟩ : BK K) ⊩ φ :=
        h.pos a (forces_inf.2 ⟨hqc.mono hle, hA⟩) q₄ le_rfl hai
      exact ⟨⟨q₄, y.w ∪ a, hca⟩, ⟨hq₄.trans hq₃, KC.union_le_left _ _⟩,
        hpos.mono ⟨le_rfl, KC.union_le_right _ _⟩⟩

/-- **Formula (10)** below a condition `c`.  Below `c`, `K'` restricts the sets `E_t` of `K` and
keeps the values at the retained indices (`SubUnder c K' K`), and for every box `σ` the same name
`𝒜 σ` is a deciding family for `⟦F' meets σ⟧` in `K'` and for `⟦F meets σ⟧` in `K`.  Then
`P_a^{K'}(F') = P_a^K(F)` for `a ∈ K'`.  No completeness of `K' ⊆ K` is needed. -/
theorem compare_under (hs : SubUnder c K' K) {d : Finset ℕ} {M' : Stem → RO (BK K')}
    {M : Stem → RO (BK K)} (𝒜 : Stem → KC × Bool → RO Q)
    (h' : ∀ σ, DecidesUnder K' c (𝒜 σ) (M' σ)) (h : ∀ σ, DecidesUnder K c (𝒜 σ) (M σ))
    (a : KC) (x : ℕ → Bits Q) :
    c ⊓ K'.inK a ⊓ inPa K' d M' a x = c ⊓ K'.inK a ⊓ inPa K d M a x := by
  refine memB_congr_inf (fun σ => RO.ext_forces fun q => ?_) x
  simp only [forces_inf]
  refine and_congr_right fun hq => ?_
  have hqK : q ⊩ K.inK a := hs.inK_le a (forces_inf.2 hq)
  rw [(h' σ).forces_kForces_iff hq.1 hq.2, (h σ).forces_kForces_iff hq.1 hqK]
  refine forall_congr' fun b => forall_congr' fun q' => forall_congr' fun hq' =>
    forall_congr' fun hA => forall_congr' fun q'' => forall_congr' fun hq'' => ?_
  refine not_congr ⟨fun h1 => hs.inK_le _ (forces_inf.2 ⟨hq.1.mono (hq''.trans hq'), h1⟩),
    fun h1 => ?_⟩
  have hb : q'' ⊩ K'.inK b :=
    ((h' σ).mem b false) (forces_inf.2 ⟨hq.1.mono (hq''.trans hq'), hA.mono hq''⟩)
  exact hs.inK_union a b (forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2
    ⟨hq.1.mono (hq''.trans hq'), hq.2.mono (hq''.trans hq')⟩, hb⟩, h1⟩)

/-- **Formula (10)**. -/
theorem compare (hs : SubUnder ⊤ K' K) {d : Finset ℕ} {M' : Stem → RO (BK K')}
    {M : Stem → RO (BK K)} (𝒜 : Stem → KC × Bool → RO Q) (h' : ∀ σ, Decides K' (𝒜 σ) (M' σ))
    (h : ∀ σ, Decides K (𝒜 σ) (M σ)) (a : KC) (x : ℕ → Bits Q) :
    K'.inK a ⊓ inPa K' d M' a x = K'.inK a ⊓ inPa K d M a x := by
  have := compare_under (d := d) hs 𝒜 (fun σ => (h' σ).under ⊤) (fun σ => (h σ).under ⊤) a x
  simpa only [top_inf_eq] using this

/-- **(10), last remark**: if `K'` omits the interval of (8), i.e. no condition of `K'` uses an
index in `[η, τ)` (below `c`), and every `a ∈ K` with `x ∈ P_a^K(F)` uses such an index, then
`1_{K'} ⊩ x ∉ F'`: no `a ∈ K'` has `x ∈ P_a^{K'}(F')`. -/
theorem not_inPa_of_omit (hs : SubUnder c K' K) {d : Finset ℕ} {M' : Stem → RO (BK K')}
    {M : Stem → RO (BK K)} (𝒜 : Stem → KC × Bool → RO Q)
    (h' : ∀ σ, DecidesUnder K' c (𝒜 σ) (M' σ)) (h : ∀ σ, DecidesUnder K c (𝒜 σ) (M σ))
    {η τ : Om1} (x : ℕ → Bits Q)
    (hgap : c ≤ ⨅ a : KC, (K.inK a ⊓ inPa K d M a x ⇨ RO.ofProp (UsesIn η τ a)))
    (homit : ∀ a, c ⊓ K'.inK a ≤ RO.ofProp (¬ UsesIn η τ a)) (a : KC) :
    c ⊓ (K'.inK a ⊓ inPa K' d M' a x) = ⊥ := by
  refine eq_bot_iff_forall_not_forces.2 fun q hq => ?_
  obtain ⟨hc, hKP⟩ := forces_inf.1 hq
  obtain ⟨hK', hP'⟩ := forces_inf.1 hKP
  have e := compare_under (d := d) hs 𝒜 h' h a x
  have h1 : q ⊩ c ⊓ K'.inK a ⊓ inPa K' d M' a x := forces_inf.2 ⟨forces_inf.2 ⟨hc, hK'⟩, hP'⟩
  rw [e] at h1
  have hP : q ⊩ inPa K d M a x := (forces_inf.1 h1).2
  have hK : q ⊩ K.inK a := hs.inK_le a (forces_inf.2 ⟨hc, hK'⟩)
  have hu := forces_himp.1 (forces_iInf.1 (hgap hc) a) q le_rfl (forces_inf.2 ⟨hK, hP⟩)
  exact forces_ofProp.1 (homit a (forces_inf.2 ⟨hc, hK'⟩)) (forces_ofProp.1 hu)

end Compare

/-! ## From all conditions of `K` to `1_{B * K}` -/

section AllK

variable {C W : Type} [Preorder C] [Preorder W] [OrderTop W] {L : TwoStep.LegalData C W}
  {P : Type} [Preorder P]

/-- If below `(c, s)` no `a ∈ K` has `x ∈ P_a^K(F)`, then `(c, s)` (read in `B * K`) forces
`x ∉ F` (formula (7)). -/
theorem forces_not_memB_of_forall (R : TwoStep.PairRep L P) {K : KData P} {d : Finset ℕ}
    {M : Stem → RO (BK K)} {x : ℕ → Bits P} {c : C} {s : W}
    (h : ∀ a, R.ForcesAt c s (K.inK a ⊓ inPa K d M a x)ᶜ) (y : BK K) (hyc : R.c y.c ≤ c)
    (hyw : R.w y.c ≤ s) : y ⊩ (memB d M (fun i => liftBits (x i)))ᶜ := by
  refine forces_compl.2 fun y' hy' hm => ?_
  have h1 := (forces_memB_lift_iff y').1 hm
  have h2 := h y'.w y'.c ((R.c_le hy'.1).trans hyc) ((R.w_le hy'.1).trans hyw)
  exact (forces_inf.2 ⟨y'.ok, h1⟩).not_compl h2

/-- The same for an arbitrary base value: if `c ⊓ (a ∈ K ∧ x ∈ P_a^K(F)) = ⊥` for every `a`, then
every pair of `B * K` whose base part forces `c` forces `x ∉ F`. -/
theorem forces_not_memB_of_forall' {K : KData P} {d : Finset ℕ} {M : Stem → RO (BK K)}
    {x : ℕ → Bits P} {c : RO P} (h : ∀ a, c ⊓ (K.inK a ⊓ inPa K d M a x) = ⊥) (y : BK K)
    (hyc : y.c ⊩ c) : y ⊩ (memB d M (fun i => liftBits (x i)))ᶜ := by
  refine forces_compl.2 fun y' hy' hm => ?_
  have h1 := (forces_memB_lift_iff y').1 hm
  have : y'.c ⊩ c ⊓ (K.inK y'.w ⊓ inPa K d M y'.w x) :=
    forces_inf.2 ⟨hyc.mono hy'.1, forces_inf.2 ⟨y'.ok, h1⟩⟩
  rw [h y'.w] at this
  exact not_forces_bot _ this

end AllK

/-! ## `K` is ccc in the base extension, because `B * K` is ccc (§6.1) -/

section CCCTransfer

variable {P : Type} [Preorder P]

/-- The pullback of a name of a countable set along a projection is (forced) countable. -/
theorem countable_pull {Q' : Type} [Preorder Q'] {π : P → Q'} (h : L2.IsProj π) {X : Type}
    (B : SName X Q') : L2.pull h (SName.countable B) ≤ SName.countable fun x => L2.pull h (B x) := by
  rw [SName.countable, L2.pull_iSup]
  refine iSup_le fun f => ?_
  let g : ℕ → EName X P := fun n =>
    { val := fun x => L2.pull h ((f n).val x)
      disj := fun x y hxy => by rw [← L2.pull_inf, (f n).disj x y hxy, L2.pull_bot]
      cover := by rw [← L2.pull_iSup, (f n).cover, L2.pull_top] }
  refine le_trans (le_of_eq ?_) (le_iSup _ g)
  rw [L2.pull_iInf]
  refine iInf_congr fun x => ?_
  rw [L2.pull_himp, L2.pull_iSup]

variable {C W U : Type} [Preorder C] [Preorder W] [OrderTop W] [Preorder U]
  {L : TwoStep.LegalData C W}

/-- The first coordinate of a representation of `C * Ṡ` is a projection. -/
theorem PairRep.isProj_c (R : TwoStep.PairRep L P) : L2.IsProj R.c where
  mono _ _ h := R.c_le h
  lift z c hc := by
    obtain ⟨z', hz'c, hz'w⟩ := R.exists_rep c (R.w z) ((R.ok z).mono hc)
    exact ⟨z', R.le_of (hz'c.trans hc) (le_of_eq hz'w), hz'c⟩

/-- Compatibility of two words of `B * K` in the `C` extension. -/
def compat₂ (legal₂ : U → RO C) (u v : U) : RO C :=
  ⨆ (t : U) (_ : t ≤ u) (_ : t ≤ v), legal₂ t

/-- `B * K` (words `U`, legality `legal₂ : U → RO C`) is ccc in the `C` extension. -/
def CCC₂ (legal₂ : U → RO C) : Prop :=
  ∀ A : SName U C, SName.subset A legal₂ ⊓
    (⨅ (u : U) (v : U) (_ : u ≠ v), (A u ⊓ A v ⇨ (compat₂ legal₂ u v)ᶜ)) ≤ SName.countable A

/-- **`K` is ccc in the `B` extension because `B * K` is ccc** (in the `C` extension).  The
base `P` represents `C * B` (`R`); `join b a` is the word of `B * K` made of `b ∈ B` and `a ∈ K`
(`h1`: a pair of `C * B` forcing `a ∈ K` makes `join b a` legal over `C`; `h2`: compatibility of
two joined words over `C` gives, densely, a pair below both `B`-parts forcing the `K`-parts
compatible). -/
theorem iccc_of_ccc₂ [Nonempty U] (R : TwoStep.PairRep L P) {K : KData P} (legal₂ : U → RO C)
    (hccc : CCC₂ legal₂) (join : W → KC → U) (projK : U → KC)
    (hproj : ∀ z : P, ∀ a, z ⊩ K.inK a → projK (join (R.w z) a) = a)
    (h1 : ∀ z : P, ∀ a, z ⊩ K.inK a → R.c z ⊩ legal₂ (join (R.w z) a))
    (h2 : ∀ (c : C) (y y' : P) a a', y ⊩ K.inK a → y' ⊩ K.inK a' →
      c ⊩ compat₂ legal₂ (join (R.w y) a) (join (R.w y') a') →
      ∃ z : P, R.c z ≤ c ∧ R.w z ≤ R.w y ∧ R.w z ≤ R.w y' ∧ z ⊩ K.inK (a ∪ a')) :
    K.toData.ICCC := by
  classical
  intro A
  rw [le_iff_forall_forces]
  intro y hy
  obtain ⟨hsub, hanti⟩ := forces_inf.1 hy
  let S : U → Set C := fun u =>
    {c | ∃ z : P, R.c z = c ∧ z ≤ y ∧ ∃ a, join (R.w z) a = u ∧ z ⊩ A a}
  let A₂ : SName U C := fun u => RO.reg (S u)
  let 𝒢 := greedyW A₂ (compat₂ legal₂)
  have hcomm : ∀ u v, compat₂ legal₂ u v = compat₂ legal₂ v u := fun u v => by
    unfold compat₂
    exact iSup_congr fun _ => iSup_comm
  have hA₂ : ∀ u, A₂ u ≤ legal₂ u := fun u => RO.reg_subset fun c hc => by
    obtain ⟨z, rfl, hzy, a, rfl, hza⟩ := hc
    exact h1 z a (SName.forces_subset.1 hsub a z hzy hza)
  have hctbl : SName.countable 𝒢 = ⊤ := by
    refine eq_top_iff.2 (le_trans ?_ (hccc 𝒢))
    refine le_inf (le_iInf fun u => le_himp_iff.2 ?_) (le_iInf fun u => le_iInf fun v =>
      le_iInf fun huv => le_himp_iff.2 ?_)
    · exact inf_le_right.trans ((greedyW_le A₂ _ u).trans (hA₂ u))
    · rw [le_compl_iff_disjoint_right, disjoint_iff]
      have := greedyW_pairwise A₂ (compat₂ legal₂) hcomm u v huv
      exact le_bot_iff.1 ((inf_le_inf_right _ inf_le_right).trans (le_of_eq this))
  let hπ := PairRep.isProj_c R
  let A' : SName KC P := fun a => L2.pull hπ (SName.image projK 𝒢 a)
  have hcA' : y ⊩ SName.countable A' := by
    have h0 : SName.countable (SName.image projK 𝒢) = ⊤ :=
      eq_top_iff.2 (hctbl ▸ SName.countable_image projK 𝒢)
    have : y ⊩ L2.pull hπ (SName.countable (SName.image projK 𝒢)) := by
      rw [h0, L2.pull_top]
      exact forces_top _
    exact countable_pull hπ _ this
  have hsubA : y ⊩ SName.subset A A' := by
    refine SName.forces_subset.2 fun a z hzy hza => ?_
    show R.c z ⊩ SName.image projK 𝒢 a
    have hS : R.c z ⊩ A₂ (join (R.w z) a) := RO.subset_reg ⟨z, rfl, hzy, a, rfl, hza⟩
    refine forces_of_dense fun c₁ hc₁ => ?_
    obtain ⟨c₂, hc₂, hor⟩ := forces_sup.1 (greedyW_maximal A₂ _ _ hS) c₁ hc₁
    rcases hor with hG | hex
    · exact ⟨c₂, hc₂, forces_iSup_of (join (R.w z) a)
        (forces_iSup_of (hproj z a (SName.forces_subset.1 hsub a z hzy hza)) hG)⟩
    · obtain ⟨c₃, hc₃, u', h3⟩ := forces_iSup.1 hex c₂ le_rfl
      obtain ⟨hGu', hcu⟩ := forces_inf.1 h3
      obtain ⟨c₄, hc₄, c', ⟨z', rfl, hz'y, a', hju', hz'a⟩, hc₄c'⟩ :=
        forces_reg.1 ((greedyW_le A₂ _ u') hGu') c₃ le_rfl
      have hcu4 : c₄ ⊩ compat₂ legal₂ (join (R.w z) a) (join (R.w z') a') := by
        rw [hju']
        exact hcu.mono hc₄
      obtain ⟨z'', hz''c, hz''w, hz''w', hz''K⟩ := h2 c₄ z z' a a'
        (SName.forces_subset.1 hsub a z hzy hza) (SName.forces_subset.1 hsub a' z' hz'y hz'a) hcu4
      have hc₄z : c₄ ≤ R.c z := hc₄.trans (hc₃.trans (hc₂.trans hc₁))
      have hz''z : z'' ≤ z := R.le_of (hz''c.trans hc₄z) hz''w
      have hz''z' : z'' ≤ z' := R.le_of (hz''c.trans hc₄c') hz''w'
      have haa : a = a' := by
        by_contra hne
        have hc := (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 hanti a) a') hne).mono
          (hz''z.trans hzy)
        have h5 := forces_himp.1 hc z'' le_rfl (forces_inf.2 ⟨hza.mono hz''z, hz'a.mono hz''z'⟩)
        rw [KData.compat_eq] at h5
        exact (hz''K.not_compl h5).elim
      subst haa
      refine ⟨c₄, hc₄.trans (hc₃.trans hc₂), forces_iSup_of u' (forces_iSup_of ?_ (hGu'.mono hc₄))⟩
      rw [← hju', hproj z' a (SName.forces_subset.1 hsub a z' hz'y hz'a)]
  exact (forces_inf.2 ⟨hsubA, hcA'⟩).of_le SName.countable_mono

end CCCTransfer

/-! ## Names of colors have countable tree codes (§6.1) -/

section TreeCode

variable {P : Type} [Preorder P]

/-- The raw tree statement with arbitrary box atoms `A` (König form). -/
def rawF (d : Finset ℕ) (A : Stem → BForm P) (σ : Stem) : BForm P :=
  BF.bigAnd fun m : ℕ => BF.bigOr fun ρ : LevelStem d m =>
    BF.and (BF.ofProp (Consistent d ρ.toStem σ)) (BF.bigAnd fun k : Fin (m + 1) => A (ρ.trunc k))

/-- The membership formula of a tree code on `d`, with arbitrary box atoms `A`. -/
def treeMemF (d : Finset ℕ) (A : Stem → BForm P) (x : ℕ → Bits P) : BForm P :=
  BF.bigAnd fun m : ℕ => BF.bigOr fun ρ : LevelStem d m =>
    BF.and (tupleStemF x d m ρ) (BF.and (rawF d A ρ.toStem) (indepOf d (rawF d A)))

omit [Preorder P] in
theorem memF_tree_eq {W : Type} (atom : W → Set P) (d : Finset ℕ) (T : Set (Stem × W))
    (x : ℕ → Bits P) :
    memF atom (ColorCode.tree d T) x = treeMemF d (fun τ => anyIn atom {w | (τ, w) ∈ T}) x := rfl

theorem inf_iInf_congr {ι : Sort*} {c : RO P} {f g : ι → RO P} (h : ∀ i, c ⊓ f i = c ⊓ g i) :
    c ⊓ ⨅ i, f i = c ⊓ ⨅ i, g i := by
  have key : ∀ {f g : ι → RO P}, (∀ i, c ⊓ f i = c ⊓ g i) → c ⊓ ⨅ i, f i ≤ c ⊓ ⨅ i, g i :=
    fun {f g} h => le_inf inf_le_left (le_iInf fun i =>
      (inf_le_inf_left c (iInf_le f i)).trans ((h i).le.trans inf_le_right))
  exact le_antisymm (key h) (key fun i => (h i).symm)

theorem inf_iSup_congr {ι : Sort*} {c : RO P} {f g : ι → RO P} (h : ∀ i, c ⊓ f i = c ⊓ g i) :
    c ⊓ ⨆ i, f i = c ⊓ ⨆ i, g i := by
  rw [inf_iSup_eq, inf_iSup_eq]
  exact iSup_congr h

theorem inf_inf_congr {c f f' g g' : RO P} (h : c ⊓ f = c ⊓ g) (h' : c ⊓ f' = c ⊓ g') :
    c ⊓ (f ⊓ f') = c ⊓ (g ⊓ g') := by
  rw [inf_inf_distrib_left, h, h', ← inf_inf_distrib_left]

theorem inf_compl_congr {c f g : RO P} (h : c ⊓ f = c ⊓ g) : c ⊓ fᶜ = c ⊓ gᶜ := by
  have e : ∀ f : RO P, c ⊓ fᶜ = c ⊓ (c ⊓ f)ᶜ := fun f => by
    rw [compl_inf, inf_sup_left, inf_compl_self, bot_sup_eq]
  rw [e f, e g, h]

theorem val_rawF_congr {d : Finset ℕ} {c : RO P} {A A' : Stem → BForm P}
    (h : ∀ m (ρ : LevelStem d m) (k : Fin (m + 1)), c ⊓ (A (ρ.trunc k)).val = c ⊓ (A' (ρ.trunc k)).val)
    (σ : Stem) : c ⊓ (rawF d A σ).val = c ⊓ (rawF d A' σ).val := by
  simp only [rawF, BF.val_bigAnd, BF.val_bigOr, BF.val_and]
  exact inf_iInf_congr fun m => inf_iSup_congr fun ρ =>
    inf_inf_congr rfl (inf_iInf_congr fun k => h m ρ k)

theorem val_treeMemF_congr {d : Finset ℕ} {c : RO P} {A A' : Stem → BForm P}
    (h : ∀ m (ρ : LevelStem d m) (k : Fin (m + 1)), c ⊓ (A (ρ.trunc k)).val = c ⊓ (A' (ρ.trunc k)).val)
    (x : ℕ → Bits P) : c ⊓ (treeMemF d A x).val = c ⊓ (treeMemF d A' x).val := by
  classical
  have hraw := val_rawF_congr h
  have hind : c ⊓ (indepOf d (rawF d A)).val = c ⊓ (indepOf d (rawF d A')).val := by
    simp only [indepOf, BF.val_bigAnd]
    refine inf_iInf_congr fun στ => ?_
    by_cases hc : Crossing d στ.1.toStem στ.2.toStem
    · simp only [ite_eq_left hc, BForm.val_not, BF.val_and]
      exact inf_compl_congr (inf_inf_congr (hraw _) (hraw _))
    · simp only [ite_eq_right hc]
  simp only [treeMemF, BF.val_bigAnd, BF.val_bigOr, BF.val_and]
  exact inf_iInf_congr fun m => inf_iSup_congr fun ρ =>
    inf_inf_congr rfl (inf_inf_congr (hraw _) hind)

/-- A tree code whose box atoms are those of an independent name `N`: its membership statement is
`memB d N`. -/
theorem val_treeMemF_carrier {d : Finset ℕ} (N : Stem → RO P)
    (hN : ∀ σ τ, Crossing d σ τ → N σ ⊓ N τ = ⊥) (x : ℕ → Bits P) :
    (treeMemF d (fun τ => BForm.meets (N τ).carrier) x).val = memB d N x := by
  classical
  rw [memB_eq_val]
  refine BForm.val_eq_of_holds fun G hG _ _ => ?_
  set S : Set Stem := {τ | (G ∩ (N τ).carrier).Nonempty}
  have hraw : ∀ σ, (rawF d (fun τ => BForm.meets (N τ).carrier) σ).Holds G ↔
      (treeSet d S ∩ boxSet d σ).Nonempty := by
    intro σ
    rw [treeSet_inter_boxSet_nonempty_iff_levelStems]
    simp only [rawF, BF.holds_bigAnd, BF.holds_bigOr, BF.holds_and, BF.holds_ofProp,
      BForm.holds_meets]
    rfl
  have hind : IndepOn d (treeSet d S) := by
    by_contra hn
    obtain ⟨σ, τ, hc, ⟨z, hz, hzσ⟩, ⟨z', hz', hz'τ⟩⟩ := not_indepOn_iff.1 hn
    obtain ⟨M, hM⟩ := exists_crossing_restr ((hc.gAdjOn hzσ hz'τ))
    obtain ⟨g, hgG, hg⟩ := hz M
    obtain ⟨g', hg'G, hg'⟩ := hz' M
    obtain ⟨r, -, hrg, hrg'⟩ := hG.directed hgG hg'G
    have := forces_inf.2 ⟨(show g ⊩ N _ from hg).mono hrg, (show g' ⊩ N _ from hg').mono hrg'⟩
    rw [hN _ _ hM] at this
    exact not_forces_bot _ this
  rw [holds_memBF]
  simp only [treeMemF, BF.holds_bigAnd, BF.holds_bigOr, BF.holds_and, holds_tupleStemF, hraw,
    holds_indepOf hraw, BForm.holds_meets]
  constructor
  · intro h m
    obtain ⟨ρ, hρ, hne, -⟩ := h m
    have hz : readTuple x G ∈ treeSet d S := by
      rw [mem_iff_forall_boxSet_restr (isClosed_treeSet d S) (isCyl_treeSet d S)]
      intro m'
      obtain ⟨ρ', hρ', hne', -⟩ := h m'
      rw [hρ']
      exact hne'
    exact hz m
  · intro h m
    have hz : readTuple x G ∈ treeSet d S := fun m' => h m'
    refine ⟨fun i k => readTuple x G i k, (toStem_restr _ m _).symm, ?_, hind⟩
    rw [toStem_restr]
    exact ⟨readTuple x G, hz, mem_boxSet_restr_self _ _ _⟩

theorem val_meets_iUnion {ι : Sort*} (A : ι → Set P) :
    (BForm.meets (⋃ i, A i)).val = ⨆ i, (BForm.meets (A i)).val := by
  simp only [BForm.val_meets]
  apply le_antisymm
  · refine iSup₂_le fun a ha => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    exact le_iSup_of_le i (le_iSup₂_of_le a hi le_rfl)
  · exact iSup_le fun i => iSup₂_le fun a ha => le_iSup₂_of_le a (Set.mem_iUnion.2 ⟨i, ha⟩) le_rfl

theorem LevelStem.trunc_eq_toStem {d : Finset ℕ} {m : ℕ} (ρ : LevelStem d m) (k : Fin (m + 1)) :
    ∃ ρ' : LevelStem d k, ρ.trunc k = ρ'.toStem := by
  obtain ⟨z, hz⟩ := ρ.exists_restr_eq
  refine ⟨fun i j => z i j, ?_⟩
  rw [LevelStem.trunc_eq_restr hz (Nat.lt_succ_iff.1 k.2), toStem_restr]

/-- **Names of colors have countable tree codes.**  In a two-step `C * Ṡ` (`R : PairRep L P`) with
`C` countably closed and `Ṡ` ccc in the `C` extension, let `N` be a name of a closed set on `d`
(box values) that never meets two everywhere-crossing boxes.  Below some `(p', s)` under any
`(p, s)` there is a countable tree code `T` (words legal below `p'`, below `s`) whose membership
statement agrees with `memB d N` for every tuple of point names. -/
theorem exists_tree_code {C W : Type} [Preorder C] [Preorder W] [OrderTop W]
    {L : TwoStep.LegalData C W} (R : TwoStep.PairRep L P) (hcc : CountablyClosed C)
    (hccc : L.ICCC) (d : Finset ℕ) (N : Stem → RO P) (hN : ∀ σ τ, Crossing d σ τ → N σ ⊓ N τ = ⊥)
    (p : C) (s : W) :
    ∃ p' ≤ p, ∃ T : Set (Stem × W), T.Countable ∧ (∀ e ∈ T, p' ⊩ L.legal e.2 ∧ e.2 ≤ s) ∧
      ∀ z : P, R.c z ≤ p' → R.w z ≤ s → ∀ x : ℕ → Bits P,
        ι z ⊓ (memF R.atom (ColorCode.tree d T) x).val = ι z ⊓ memB d N x := by
  classical
  let I : Type := Σ m : ℕ, LevelStem d m
  have : Nonempty I := ⟨⟨0, fun _ k => k.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨p', hp', U, hU, hdec⟩ :=
    R.exists_decide_code hcc hccc (fun n => N (e n).2.toStem) p s
  let T : Set (Stem × W) := {σw | ∃ n, σw.1 = (e n).2.toStem ∧ σw.2 ∈ U n}
  have hTc : T.Countable := by
    refine (Set.countable_iUnion fun n => (Set.countable_singleton (e n).2.toStem).prod
      (hU n).1).mono ?_
    rintro ⟨σ, w⟩ ⟨n, h1, h2⟩
    exact Set.mem_iUnion.2 ⟨n, Set.mem_prod.2 ⟨h1, h2⟩⟩
  refine ⟨p', hp', T, hTc, fun σw hσw => ?_, fun z hz hzs x => ?_⟩
  · obtain ⟨n, -, hw⟩ := hσw
    exact (hU n).2 _ hw
  -- the atoms of the code agree with `N` below `z`
  have hatom : ∀ τ, (∃ n, (e n).2.toStem = τ) →
      ι z ⊓ (anyIn R.atom {w | (τ, w) ∈ T}).val = ι z ⊓ (BForm.meets (N τ).carrier).val := by
    intro τ ⟨n₀, hn₀⟩
    have hset : (⋃ w ∈ {w | (τ, w) ∈ T}, R.atom w) =
        ⋃ (n : ℕ) (_ : (e n).2.toStem = τ), ⋃ w ∈ U n, R.atom w := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, T]
      constructor
      · rintro ⟨w, ⟨n, h1, h2⟩, hy⟩
        exact ⟨n, h1.symm, w, h2, hy⟩
      · rintro ⟨n, h1, w, h2, hy⟩
        exact ⟨w, ⟨n, h1.symm, h2⟩, hy⟩
    have hz' : ∀ n, ι z ⊓ (BForm.meets (⋃ w ∈ U n, R.atom w)).val = ι z ⊓ N (e n).2.toStem := by
      intro n
      have h := hdec n z hz hzs
      obtain ⟨h1, h2⟩ := forces_inf.1 h
      apply le_antisymm
      · exact le_inf inf_le_left (le_himp_iff.1 ((forces_iff_ι_le.1 h2)))
      · exact le_inf inf_le_left (le_himp_iff.1 ((forces_iff_ι_le.1 h1)))
    have hval : (anyIn R.atom {w | (τ, w) ∈ T}).val =
        ⨆ (n : ℕ) (_ : (e n).2.toStem = τ), (BForm.meets (⋃ w ∈ U n, R.atom w)).val := by
      rw [anyIn, hset, val_meets_iUnion]
      exact iSup_congr fun n => val_meets_iUnion _
    rw [hval, val_meets_carrier]
    calc ι z ⊓ ⨆ (n : ℕ) (_ : (e n).2.toStem = τ), (BForm.meets (⋃ w ∈ U n, R.atom w)).val
        = ⨆ (n : ℕ) (_ : (e n).2.toStem = τ),
            ι z ⊓ (BForm.meets (⋃ w ∈ U n, R.atom w)).val := by simp only [inf_iSup_eq]
      _ = ⨆ (n : ℕ) (_ : (e n).2.toStem = τ), ι z ⊓ N τ :=
          iSup_congr fun n => iSup_congr fun hn => by rw [hz' n, hn]
      _ = ι z ⊓ N τ := le_antisymm (iSup₂_le fun _ _ => le_rfl) (le_iSup₂_of_le n₀ hn₀ le_rfl)
  rw [memF_tree_eq, ← val_treeMemF_carrier N hN x]
  refine val_treeMemF_congr (fun m ρ k => ?_) x
  obtain ⟨ρ', hρ'⟩ := LevelStem.trunc_eq_toStem ρ k
  obtain ⟨n, hn⟩ := he ⟨k, ρ'⟩
  exact hatom _ ⟨n, by rw [hn, hρ']⟩

/-- **Countably many names of colors have countable tree codes at once** (one strengthening of the
`C`-part for all of them). -/
theorem exists_tree_codes {C W : Type} [Preorder C] [Preorder W] [OrderTop W]
    {L : TwoStep.LegalData C W} (R : TwoStep.PairRep L P) (hcc : CountablyClosed C)
    (hccc : L.ICCC) (d : ℕ → Finset ℕ) (N : ℕ → Stem → RO P)
    (hN : ∀ i σ τ, Crossing (d i) σ τ → N i σ ⊓ N i τ = ⊥) (p : C) (s : W) :
    ∃ p' ≤ p, ∃ T : ℕ → Set (Stem × W), (∀ i, (T i).Countable ∧ ∀ e ∈ T i, p' ⊩ L.legal e.2 ∧
      e.2 ≤ s) ∧ ∀ z : P, R.c z ≤ p' → R.w z ≤ s → ∀ i (x : ℕ → Bits P),
        ι z ⊓ (memF R.atom (ColorCode.tree (d i) (T i)) x).val = ι z ⊓ memB (d i) (N i) x := by
  classical
  let I : Type := Σ i : ℕ, Σ m : ℕ, LevelStem (d i) m
  have : Nonempty I := ⟨⟨0, 0, fun _ k => k.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨p', hp', U, hU, hdec⟩ :=
    R.exists_decide_code hcc hccc (fun n => N (e n).1 (e n).2.2.toStem) p s
  let T : ℕ → Set (Stem × W) := fun i =>
    {σw | ∃ n, (e n).1 = i ∧ σw.1 = (e n).2.2.toStem ∧ σw.2 ∈ U n}
  have hTc : ∀ i, (T i).Countable := fun i => by
    refine (Set.countable_iUnion fun n => (Set.countable_singleton (e n).2.2.toStem).prod
      (hU n).1).mono ?_
    rintro ⟨σ, w⟩ ⟨n, -, h1, h2⟩
    exact Set.mem_iUnion.2 ⟨n, Set.mem_prod.2 ⟨h1, h2⟩⟩
  refine ⟨p', hp', T, fun i => ⟨hTc i, fun σw hσw => ?_⟩, fun z hz hzs i x => ?_⟩
  · obtain ⟨n, -, -, hw⟩ := hσw
    exact (hU n).2 _ hw
  have hz' : ∀ n, ι z ⊓ (BForm.meets (⋃ w ∈ U n, R.atom w)).val =
      ι z ⊓ N (e n).1 (e n).2.2.toStem := by
    intro n
    obtain ⟨h1, h2⟩ := forces_inf.1 (hdec n z hz hzs)
    apply le_antisymm
    · exact le_inf inf_le_left (le_himp_iff.1 (forces_iff_ι_le.1 h2))
    · exact le_inf inf_le_left (le_himp_iff.1 (forces_iff_ι_le.1 h1))
  have hatom : ∀ τ, (∃ n, (e n).1 = i ∧ (e n).2.2.toStem = τ) →
      ι z ⊓ (anyIn R.atom {w | (τ, w) ∈ T i}).val = ι z ⊓ (BForm.meets (N i τ).carrier).val := by
    intro τ ⟨n₀, hi₀, hn₀⟩
    have hset : (⋃ w ∈ {w | (τ, w) ∈ T i}, R.atom w) =
        ⋃ (n : ℕ) (_ : (e n).1 = i ∧ (e n).2.2.toStem = τ), ⋃ w ∈ U n, R.atom w := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, T]
      constructor
      · rintro ⟨w, ⟨n, h0, h1, h2⟩, hy⟩
        exact ⟨n, ⟨h0, h1.symm⟩, w, h2, hy⟩
      · rintro ⟨n, ⟨h0, h1⟩, w, h2, hy⟩
        exact ⟨w, ⟨n, h0, h1.symm, h2⟩, hy⟩
    have hval : (anyIn R.atom {w | (τ, w) ∈ T i}).val =
        ⨆ (n : ℕ) (_ : (e n).1 = i ∧ (e n).2.2.toStem = τ),
          (BForm.meets (⋃ w ∈ U n, R.atom w)).val := by
      rw [anyIn, hset, val_meets_iUnion]
      exact iSup_congr fun n => val_meets_iUnion _
    rw [hval, val_meets_carrier]
    calc ι z ⊓ ⨆ (n : ℕ) (_ : (e n).1 = i ∧ (e n).2.2.toStem = τ),
          (BForm.meets (⋃ w ∈ U n, R.atom w)).val
        = ⨆ (n : ℕ) (_ : (e n).1 = i ∧ (e n).2.2.toStem = τ),
            ι z ⊓ (BForm.meets (⋃ w ∈ U n, R.atom w)).val := by simp only [inf_iSup_eq]
      _ = ⨆ (n : ℕ) (_ : (e n).1 = i ∧ (e n).2.2.toStem = τ), ι z ⊓ N i τ :=
          iSup_congr fun n => iSup_congr fun hn => by rw [hz' n, hn.2, hn.1]
      _ = ι z ⊓ N i τ :=
          le_antisymm (iSup₂_le fun _ _ => le_rfl) (le_iSup₂_of_le n₀ ⟨hi₀, hn₀⟩ le_rfl)
  rw [memF_tree_eq, ← val_treeMemF_carrier (N i) (hN i) x]
  refine val_treeMemF_congr (fun m ρ k => ?_) x
  obtain ⟨ρ', hρ'⟩ := LevelStem.trunc_eq_toStem ρ k
  obtain ⟨n, hn⟩ := he ⟨i, k, ρ'⟩
  exact hatom _ ⟨n, by rw [hn], by rw [hn, hρ']⟩

end TreeCode

end Pair

end

end OCA
