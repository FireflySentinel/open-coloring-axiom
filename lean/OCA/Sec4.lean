import OCA.Construction.API
import OCA.Forcing.Names
import OCA.Codes.Eval
import OCA.Forcing.TwoStep
import OCA.L2.Proj
import OCA.L2.Words
import OCA.Lemma1
import OCA.Layers.T
import OCA.Layers.R

/-!
# PROOF.md §4: projecting closed sets with two conditions

We work over an arbitrary base preorder `Q`; "in `V[H][G_B]`" statements are elements of `RO Q`
(in the application `Q` is the concrete two-step preorder `C_γ * B` with `B = S[J]`, `PB γ J`).

Abstract part (any base `Q`):

* `KC`: the conditions of the clique product `K = ∏^{fs}_{r ∈ L, n < ω} K_r` of (7): a finite slot
  set at each factor `(r, n)`, ordered by reverse inclusion.
* `KData Q`: the data of `K` over `Q` — the numbering set `L` of the factors' nodes, the names
  `inA r ξ = ⟦ξ ∈ A_r` and the slot `(t(r), ξ)` is nonempty`⟧` and the point names `pt t ξ` of the
  slots.  `K.inK a = ⟦a ∈ K⟧`.
* `BK K`: the two-step preorder `B * K` of concrete pairs `(q, a)`, `q ⊩ a ∈ K`, as the
  two-step iteration `K.toData.Cond` of `OCA/Forcing/TwoStep.lean`; `kForces K a φ = ⟦a ⊩_K φ⟧`.
* Names of closed sets are given by their box-meeting values `Stem → RO _`; `memB d N x` is
  `⟦x ∈ N⟧` for a tuple `x` of point names; `inPa K d M a x = ⟦x ∈ P_a^K(F)⟧` (formula (2));
  `forces_memB_lift_iff`: `(q, a) ⊩ x ∈ F ↔ q ⊩ x ∈ P_a^K(F)`.
* `IsCover`: the opening observations of §4 (countably many pairwise compatible families),
  produced from generic cliques of siblings by `SibData.isCover`; `iccc_of_ccc₂`: `K` is ccc in the
  `B` extension because `B * K` is ccc.
* The colors `Γ(p, F)` of (9) (`Gamma`, `gamma_indep`), **Lemma 4** (`lemma4_E4`, `lemma4`), the
  remark after it (`lemma4_ground`, `lemma4_ground_par`: a ground countable `E` chosen before `B`,
  through `exists_countable_cover`), **Lemma 5** (`lemma5`, formula (10)), and countable tree codes
  for names of colors (`exists_tree_code`, `exists_tree_codes`).

Concrete part (the construction, `R` layer `β < γ`, `B = S[J]`, `D_{<β} ⊆ J`):

* `LJ γ J`, `repB γ J` (`C_γ * S[J]` as concrete pairs `PB γ J = PJ γ γ J`), `LJ_iccc`;
* `projR`: `(p, b) ↦ (p|β+1, b|<β)` to `C_{β+1} * S_β`, a projection (`projR_isProj`);
* `Kc hβγ L ν`: the clique product of (7) (factors numbered by `L`, nodes `ν r`), with
  `forces_Kc_inK` (its membership is the clique statement `cliqueRO`), `Kc_iccc`,
  `Kc_isCover_old` (B extension, nodes with an old sibling) and `Kc_isCover_full` (full `S`
  extension, the whole `K`);
* (7): `bkcIso : B * Kc ≃o C_γ * S[J ∪ ν L]`, `kAtom`, `roMap_memF_kAtom`, `mapBits_liftBits`.
-/

namespace OCA

noncomputable section

namespace Sec4

open Classical

/-! ## Conditions of the clique product -/

/-- A condition of the clique product: a finite slot set at each factor `(r, n)`. -/
@[ext]
structure KC where
  fin : Node → ℕ → Finset Om1

namespace KC

/-- `a ≤ b`: `a` is stronger (every slot set of `b` is contained in that of `a`). -/
instance : PartialOrder KC where
  le a b := ∀ r n, b.fin r n ⊆ a.fin r n
  le_refl a := fun _ _ => subset_refl _
  le_trans a b c hab hbc := fun r n => (hbc r n).trans (hab r n)
  le_antisymm a b hab hba := KC.ext (funext fun r => funext fun n =>
    Finset.Subset.antisymm (hba r n) (hab r n))

theorem le_def {a b : KC} : a ≤ b ↔ ∀ r n, b.fin r n ⊆ a.fin r n := Iff.rfl

/-- The largest condition. -/
def empty : KC := ⟨fun _ _ => ∅⟩

instance : Inhabited KC := ⟨empty⟩

/-- Union (the greatest lower bound in the ground order). -/
def union (a b : KC) : KC := ⟨fun r n => a.fin r n ∪ b.fin r n⟩

instance : Union KC := ⟨union⟩

@[simp] theorem union_fin (a b : KC) (r : Node) (n : ℕ) :
    (a ∪ b).fin r n = a.fin r n ∪ b.fin r n := rfl

/-- Restriction to a set of nodes. -/
def restrict (a : KC) (S : Set Node) : KC := ⟨fun r n => if r ∈ S then a.fin r n else ∅⟩

/-- Finite support. -/
def Fin (a : KC) : Prop := {rn : Node × ℕ | a.fin rn.1 rn.2 ≠ ∅}.Finite

/-- The nodes used. -/
def supp (a : KC) : Set Node := {r | ∃ n, a.fin r n ≠ ∅}

/-- The used slots, as triples `(r, n, ξ)`. -/
def trip (a : KC) : Set (Node × ℕ × Om1) := {τ | τ.2.2 ∈ a.fin τ.1 τ.2.1}

/-- As a word of `S` (no Cohen strings). -/
def toWord (a : KC) : Word := ⟨fun _ => [], a.fin⟩

/-- The clique part of a word. -/
def ofWord (w : Word) : KC := ⟨w.fin⟩

theorem union_le_left (a b : KC) : a ∪ b ≤ a := fun _ _ => Finset.subset_union_left
theorem union_le_right (a b : KC) : a ∪ b ≤ b := fun _ _ => Finset.subset_union_right

theorem le_union {a b c : KC} (ha : c ≤ a) (hb : c ≤ b) : c ≤ a ∪ b :=
  fun r n => Finset.union_subset (ha r n) (hb r n)

theorem restrict_le_restrict {a b : KC} (h : a ≤ b) (S : Set Node) :
    a.restrict S ≤ b.restrict S := fun r n => by
  by_cases hr : r ∈ S <;> simp [restrict, hr, h r n]

theorem le_restrict (a : KC) (S : Set Node) : a ≤ a.restrict S := fun r n => by
  by_cases hr : r ∈ S <;> simp [restrict, hr]

theorem mem_trip {a : KC} {τ : Node × ℕ × Om1} : τ ∈ a.trip ↔ τ.2.2 ∈ a.fin τ.1 τ.2.1 := Iff.rfl

theorem trip_union (a b : KC) : (a ∪ b).trip = a.trip ∪ b.trip := by
  ext τ
  simp [trip]

theorem trip_restrict (a : KC) (S : Set Node) : (a.restrict S).trip = {τ ∈ a.trip | τ.1 ∈ S} := by
  ext τ
  by_cases h : τ.1 ∈ S <;> simp [trip, restrict, h]

theorem trip_mono {a b : KC} (h : a ≤ b) : b.trip ⊆ a.trip := fun τ hτ => h τ.1 τ.2.1 hτ

theorem le_of_trip_subset {a b : KC} (h : b.trip ⊆ a.trip) : a ≤ b := fun r n ξ hξ =>
  h (show (r, n, ξ) ∈ b.trip from hξ)

theorem Fin.trip_finite {a : KC} (ha : a.Fin) : a.trip.Finite := by
  have : a.trip ⊆ ⋃ rn ∈ {rn : Node × ℕ | a.fin rn.1 rn.2 ≠ ∅},
      (fun ξ => (rn.1, rn.2, ξ)) '' (a.fin rn.1 rn.2 : Set Om1) := by
    intro τ hτ
    refine Set.mem_iUnion₂.2 ⟨(τ.1, τ.2.1), ?_, ⟨τ.2.2, hτ, rfl⟩⟩
    exact Finset.ne_empty_of_mem hτ
  exact (ha.biUnion fun rn _ => (Finset.finite_toSet _).image _).subset this

theorem Fin.restrict {a : KC} (ha : a.Fin) (S : Set Node) : (a.restrict S).Fin :=
  ha.subset fun rn h => by
    by_cases hr : rn.1 ∈ S <;> simp_all [KC.restrict]

theorem Fin.union {a b : KC} (ha : a.Fin) (hb : b.Fin) : (a ∪ b).Fin :=
  (Set.Finite.union ha hb).subset fun rn h => by
    by_contra hn
    rw [Set.mem_union, not_or] at hn
    have h1 : a.fin rn.1 rn.2 = ∅ := not_not.1 hn.1
    have h2 : b.fin rn.1 rn.2 = ∅ := not_not.1 hn.2
    exact h (by simp [h1, h2])

end KC

/-! ## The clique product over a base -/

variable {Q : Type} [Preorder Q]

/-- The data of the clique product `K` over `Q`. -/
structure KData (Q : Type) [Preorder Q] where
  /-- the nodes numbering the factors -/
  L : Set Node
  /-- `⟦ξ ∈ A_r` and the slot `(t(r), ξ)` is nonempty`⟧` -/
  inA : Node → Om1 → RO Q
  /-- the point filled in the slot `(t, ξ)` of the parent `t` -/
  pt : Node → Om1 → Bits Q

namespace KData

variable (K : KData Q)

/-- Ground requirements on a condition: finite support inside `L`. -/
def Ok (a : KC) : Prop := a.Fin ∧ a.supp ⊆ K.L

/-- The clique requirements: every listed slot is allowed and the points in distinct slots of a
factor are `G`-adjacent. -/
def cliq (a : KC) : RO Q :=
  ⨅ (r : Node) (n : ℕ) (ξ : Om1) (_ : ξ ∈ a.fin r n),
    K.inA r ξ ⊓ ⨅ (ξ' : Om1) (_ : ξ' ∈ a.fin r n) (_ : ξ ≠ ξ'),
      (adjF (K.pt r.par ξ) (K.pt r.par ξ')).val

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
    q ⊩ K.cliq a ↔ ∀ r n ξ, ξ ∈ a.fin r n → q ⊩ K.inA r ξ ∧
      ∀ ξ', ξ' ∈ a.fin r n → ξ ≠ ξ' → q ⊩ (adjF (K.pt r.par ξ) (K.pt r.par ξ')).val := by
  simp only [cliq, forces_iInf, forces_inf]

theorem forces_inK {q : Q} {a : KC} :
    q ⊩ K.inK a ↔ K.Ok a ∧ ∀ r n ξ, ξ ∈ a.fin r n → q ⊩ K.inA r ξ ∧
      ∀ ξ', ξ' ∈ a.fin r n → ξ ≠ ξ' → q ⊩ (adjF (K.pt r.par ξ) (K.pt r.par ξ')).val := by
  constructor
  · intro h
    have hok := ok_of_forces h
    rw [inK_of_ok hok] at h
    exact ⟨hok, forces_cliq.1 h⟩
  · rintro ⟨hok, h⟩
    rw [inK_of_ok hok]
    exact forces_cliq.2 h

theorem Ok.anti {a b : KC} (hab : a ≤ b) (ha : K.Ok a) : K.Ok b := by
  refine ⟨ha.1.subset fun rn hb h0 => hb ?_, fun r ⟨n, hn⟩ => ha.2 ⟨n, fun h0 => hn ?_⟩⟩
  · exact Finset.subset_empty.1 (h0 ▸ hab rn.1 rn.2)
  · exact Finset.subset_empty.1 (h0 ▸ hab r n)

theorem inK_anti {a b : KC} (hab : a ≤ b) : K.inK a ≤ K.inK b := by
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hok, h⟩ := forces_inK.1 hq
  refine forces_inK.2 ⟨hok.anti hab, fun r n ξ hξ => ?_⟩
  obtain ⟨h1, h2⟩ := h r n ξ (hab r n hξ)
  exact ⟨h1, fun ξ' hξ' hne => h2 ξ' (hab r n hξ') hne⟩

theorem ok_empty : K.Ok KC.empty :=
  ⟨by simp [KC.empty, KC.Fin], fun r ⟨n, hn⟩ => (hn rfl).elim⟩

theorem inK_empty : K.inK KC.empty = ⊤ :=
  eq_top_iff_forall_forces.2 fun _ =>
    forces_inK.2 ⟨ok_empty, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩

theorem Ok.union {a b : KC} (ha : K.Ok a) (hb : K.Ok b) : K.Ok (a ∪ b) := by
  refine ⟨ha.1.union hb.1, fun r ⟨n, hn⟩ => ?_⟩
  by_cases h : a.fin r n = ∅
  · have : b.fin r n ≠ ∅ := fun h' => hn (by simp [h, h'])
    exact hb.2 ⟨n, this⟩
  · exact ha.2 ⟨n, h⟩

theorem Ok.restrict {a : KC} (ha : K.Ok a) (S : Set Node) : K.Ok (a.restrict S) :=
  ha.anti (KC.le_restrict a S)

end KData

/-! ## The two-step preorder `B * K` -/

/-- The empty condition is the largest one. -/
instance : OrderTop KC where
  top := KC.empty
  le_top a := KC.le_def.2 fun _ _ => Finset.empty_subset _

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
  ⟨fun hx q' hq' h => hx.mono ⟨hq', le_rfl⟩, fun hx => hx x.c le_rfl x.ok⟩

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

/-! ## Names of closed sets by their box values -/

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

/-! ## `P_a^K(F)` and the colors `Γ(p, F)` of (9) -/

section Gamma

variable (K : KData Q)

/-- `⟦x ∈ P_a^K(F)⟧`, formula (2), for `F` given by its box values `M` in `B * K`. -/
def inPa (d : Finset ℕ) (M : Stem → RO (BK K)) (a : KC) (x : ℕ → Bits Q) : RO Q :=
  memB d (fun σ => kForces K a (M σ)) x

/-- A position of a free slot: its factor `(r, n)` (`r` free) and a box of `Z` for its point. -/
abbrev Pos (free : Set Node) : Type := ↥free × ℕ × List (Fin 3)

/-- A finite list of positions, indexed by `Fin k`. -/
abbrev PList (free : Set Node) : Type := Σ k : ℕ, Fin k → Pos free

/-- The slots `ξs` list the free slots of `a` outside the root `p`, at the factors of `ℓ`. -/
def Lists (free : Set Node) (a p : KC) (ℓ : PList free) (ξs : Fin ℓ.1 → Om1) : Prop :=
  Function.Injective (fun i => (((ℓ.2 i).1 : Node), (ℓ.2 i).2.1, ξs i)) ∧
  Set.range (fun i => (((ℓ.2 i).1 : Node), (ℓ.2 i).2.1, ξs i)) =
    (a.restrict free).trip \ p.trip

/-- `a` conforms to the list of positions `ℓ` over the root `p`: its free slots outside `p` are
listed by `ℓ` and their points lie in the boxes of `ℓ`. -/
def conform (free : Set Node) (a p : KC) (ℓ : PList free) : RO Q :=
  ⨆ (ξs : Fin ℓ.1 → Om1) (_ : Lists free a p ℓ ξs),
    ⨅ i : Fin ℓ.1, inBox (K.pt ((ℓ.2 i).1 : Node).par (ξs i)) (ℓ.2 i).2.2

/-- Positions of the two sides at a common factor have crossing boxes. -/
def CrossOK {free : Set Node} (ℓ ℓ' : PList free) : Prop :=
  ∀ (i : Fin ℓ.1) (i' : Fin ℓ'.1), (ℓ.2 i).1 = (ℓ'.2 i').1 →
    (ℓ.2 i).2.1 = (ℓ'.2 i').2.1 → listCross (ℓ.2 i).2.2 (ℓ'.2 i').2.2

/-- The specifications: a family index `m` and the position lists of the two sides. -/
abbrev Spec (free : Set Node) : Type := ℕ × PList free × PList free

/-- The pairs `(a, b)` of (9) for the root `p` and the specification `j`. -/
def conf (free : Set Node) (cov : ℕ → KC → RO Q) (p : KC) (j : Spec free) (a b : KC) : RO Q :=
  ⨆ (_ : p.trip ⊆ a.trip ∧ p.trip ⊆ b.trip ∧ CrossOK j.2.1 j.2.2),
    K.inK a ⊓ K.inK b ⊓ cov j.1 (a.restrict (K.L \ free)) ⊓ cov j.1 (b.restrict (K.L \ free)) ⊓
      conform K free a p j.2.1 ⊓ conform K free b p j.2.2

/-- The color (9): the closure of the union of the sets `P_a(F) ∩ P_b(F)` over the pairs
`conf … p j`, given by its box values. -/
def Gamma (free : Set Node) (cov : ℕ → KC → RO Q) (d : Finset ℕ) (M : Stem → RO (BK K))
    (p : KC) (j : Spec free) : Stem → RO Q :=
  fun σ => ⨆ (a : KC) (b : KC), conf K free cov p j a b ⊓
    interMeets d (fun τ => kForces K a (M τ)) (fun τ => kForces K b (M τ)) σ

/-- A countable cover of the part of `K` outside `free` (the nodes with an old sibling) by
pairwise compatible families `cov m`. -/
structure IsCover (free : Set Node) (cov : ℕ → KC → RO Q) : Prop where
  compat : ∀ m a b, cov m a ⊓ cov m b ≤ K.inK (a ∪ b)
  cover : ∀ a, K.inK a ≤ ⨆ m, cov m (a.restrict (K.L \ free))

/-- The finite free parts with all slots below `η` (the roots `p` of Lemma 4). -/
def LowRoot (free : Set Node) (η : Om1) (p : KC) : Prop :=
  p.Fin ∧ p.supp ⊆ free ∧ ∀ τ ∈ p.trip, τ.2.2 < η

/-- The free triples with slot `≥ η`. -/
def highFree (free : Set Node) (η : Om1) : Set (Node × ℕ × Om1) :=
  {τ | τ.1 ∈ free ∧ η ≤ τ.2.2}

/-- `⟦x avoids every Γ(p, F)` with `p` a free part with all slots `< η`⟧`. -/
def avoidGamma (free : Set Node) (cov : ℕ → KC → RO Q) (d : Finset ℕ) (M : Stem → RO (BK K))
    (η : Om1) (x : ℕ → Bits Q) : RO Q :=
  ⨅ (p : KC) (_ : LowRoot free η p) (j : Spec free), (memB d (Gamma K free cov d M p j) x)ᶜ

variable {K}

theorem listCross_symm {s s' : List (Fin 3)} (h : listCross s s') : listCross s' s := by
  obtain ⟨k, hk, hk', hc⟩ := h
  exact ⟨k, hk', hk, hc.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩

/-- A free slot of `a` outside the root is listed. -/
theorem Lists.exists_of_mem {free : Set Node} {a p : KC} {ℓ : PList free}
    {ξs : Fin ℓ.1 → Om1} (h : Lists free a p ℓ ξs) {r : Node} {n : ℕ} {ξ : Om1}
    (hr : r ∈ free) (hξ : ξ ∈ a.fin r n) (hp : (r, n, ξ) ∉ p.trip) :
    ∃ i, ((ℓ.2 i).1 : Node) = r ∧ (ℓ.2 i).2.1 = n ∧ ξs i = ξ := by
  have hmem : (r, n, ξ) ∈ (a.restrict free).trip \ p.trip := by
    refine ⟨?_, hp⟩
    rw [KC.trip_restrict]
    exact ⟨hξ, hr⟩
  rw [← h.2] at hmem
  obtain ⟨i, hi⟩ := hmem
  simp only [Prod.mk.injEq] at hi
  exact ⟨i, hi.1, hi.2.1, hi.2.2⟩

theorem conf_of {free : Set Node} {cov : ℕ → KC → RO Q} {p : KC} {j : Spec free} {a b : KC}
    (h : p.trip ⊆ a.trip ∧ p.trip ⊆ b.trip ∧ CrossOK j.2.1 j.2.2) :
    conf K free cov p j a b = K.inK a ⊓ K.inK b ⊓ cov j.1 (a.restrict (K.L \ free)) ⊓
      cov j.1 (b.restrict (K.L \ free)) ⊓ conform K free a p j.2.1 ⊓ conform K free b p j.2.2 := by
  rw [conf, iSup_pos h]

theorem conf_of_not {free : Set Node} {cov : ℕ → KC → RO Q} {p : KC} {j : Spec free} {a b : KC}
    (h : ¬ (p.trip ⊆ a.trip ∧ p.trip ⊆ b.trip ∧ CrossOK j.2.1 j.2.2)) :
    conf K free cov p j a b = ⊥ := by
  rw [conf, iSup_neg h]

theorem forces_conform_elim {free : Set Node} {a p : KC} {ℓ : PList free} {q : Q}
    (h : q ⊩ conform K free a p ℓ) :
    ∃ q' ≤ q, ∃ ξs, Lists free a p ℓ ξs ∧
      ∀ i, q' ⊩ inBox (K.pt ((ℓ.2 i).1 : Node).par (ξs i)) (ℓ.2 i).2.2 := by
  obtain ⟨q1, hq1, ξs, h1⟩ := forces_iSup.1 h q le_rfl
  obtain ⟨q2, hq2, hL, h2⟩ := forces_iSup.1 h1 q1 le_rfl
  exact ⟨q2, hq2.trans hq1, ξs, hL, forces_iInf.1 h2⟩

/-- The point of a listed free slot lies in the box of its position. -/
theorem forces_inBox_of_listed {free : Set Node} {a p : KC} {ℓ : PList free}
    {ξs : Fin ℓ.1 → Om1} (hL : Lists free a p ℓ ξs) {q : Q}
    (hq : ∀ i, q ⊩ inBox (K.pt ((ℓ.2 i).1 : Node).par (ξs i)) (ℓ.2 i).2.2)
    {r : Node} {n : ℕ} {ξ : Om1} (hr : r ∈ free) (hξ : ξ ∈ a.fin r n) (hp : (r, n, ξ) ∉ p.trip) :
    ∃ i, ((ℓ.2 i).1 : Node) = r ∧ (ℓ.2 i).2.1 = n ∧
      q ⊩ inBox (K.pt r.par ξ) (ℓ.2 i).2.2 := by
  obtain ⟨i, h1, h2, h3⟩ := hL.exists_of_mem hr hξ hp
  refine ⟨i, h1, h2, ?_⟩
  have := hq i
  rwa [h1, h3] at this

/-- Compatibility of the two sides of two pairs of (9): the core computation. -/
theorem core_compat {free : Set Node} {cov : ℕ → KC → RO Q} (hcov : IsCover K free cov)
    {p a b : KC} {m : ℕ} {ℓ ℓ' : PList free} (hcr : CrossOK ℓ ℓ') (hpa : p.trip ⊆ a.trip)
    (hpb : p.trip ⊆ b.trip)
    {q : Q} (ha : q ⊩ K.inK a) (hb : q ⊩ K.inK b) (hca : q ⊩ cov m (a.restrict (K.L \ free)))
    (hcb : q ⊩ cov m (b.restrict (K.L \ free))) (hfa : q ⊩ conform K free a p ℓ)
    (hfb : q ⊩ conform K free b p ℓ') : q ⊩ K.inK (a ∪ b) := by
  obtain ⟨hoka, ha'⟩ := KData.forces_inK.1 ha
  obtain ⟨hokb, hb'⟩ := KData.forces_inK.1 hb
  have hold : q ⊩ K.inK (a.restrict (K.L \ free) ∪ b.restrict (K.L \ free)) :=
    (hcov.compat m _ _) (forces_inf.2 ⟨hca, hcb⟩)
  obtain ⟨-, ho⟩ := KData.forces_inK.1 hold
  refine KData.forces_inK.2 ⟨hoka.union hokb, fun r n ξ hξ => ?_⟩
  rw [KC.union_fin, Finset.mem_union] at hξ
  refine ⟨hξ.elim (fun h => (ha' r n ξ h).1) (fun h => (hb' r n ξ h).1), fun ξ' hξ' hne => ?_⟩
  rw [KC.union_fin, Finset.mem_union] at hξ'
  -- both in `a`, or both in `b`
  by_cases haa : ξ ∈ a.fin r n ∧ ξ' ∈ a.fin r n
  · exact (ha' r n ξ haa.1).2 ξ' haa.2 hne
  by_cases hbb : ξ ∈ b.fin r n ∧ ξ' ∈ b.fin r n
  · exact (hb' r n ξ hbb.1).2 ξ' hbb.2 hne
  -- one in `a` only, the other in `b` only
  have hrL : r ∈ K.L := by
    rcases hξ with h | h
    · exact hoka.2 ⟨n, Finset.ne_empty_of_mem h⟩
    · exact hokb.2 ⟨n, Finset.ne_empty_of_mem h⟩
  have hres : ∀ c : KC, r ∉ free → (c.restrict (K.L \ free)).fin r n = c.fin r n := fun c hr => by
    simp [KC.restrict, hrL, hr]
  by_cases hrf : r ∈ free
  · -- free factor: the two slots are listed on the two sides, at the same factor
    have npb : ∀ {ζ : Om1}, ζ ∉ b.fin r n → (r, n, ζ) ∉ p.trip := fun hζ hp => hζ (hpb hp)
    have npa : ∀ {ζ : Om1}, ζ ∉ a.fin r n → (r, n, ζ) ∉ p.trip := fun hζ hp => hζ (hpa hp)
    refine forces_of_dense fun q1 hq1 => ?_
    obtain ⟨q2, hq2, ξs, hL, hbox⟩ := forces_conform_elim (hfa.mono hq1)
    obtain ⟨q3, hq3, ξs', hL', hbox'⟩ := forces_conform_elim (hfb.mono (hq2.trans hq1))
    have hbox3 : ∀ i, q3 ⊩ inBox (K.pt ((ℓ.2 i).1 : Node).par (ξs i)) (ℓ.2 i).2.2 :=
      fun i => (hbox i).mono hq3
    refine ⟨q3, hq3.trans hq2, ?_⟩
    by_cases hξa : ξ ∈ a.fin r n
    · have hξ'a : ξ' ∉ a.fin r n := fun h => haa ⟨hξa, h⟩
      have hξ'b : ξ' ∈ b.fin r n := hξ'.resolve_left hξ'a
      have hξb : ξ ∉ b.fin r n := fun h => hbb ⟨h, hξ'b⟩
      obtain ⟨i, h1, h2, hin⟩ := forces_inBox_of_listed hL hbox3 hrf hξa (npb hξb)
      obtain ⟨i', h1', h2', hin'⟩ := forces_inBox_of_listed hL' hbox' hrf hξ'b (npa hξ'a)
      have hc := hcr i i' (Subtype.ext (h1.trans h1'.symm)) (h2.trans h2'.symm)
      exact inBox_inf_inBox_le_adj hc (forces_inf.2 ⟨hin, hin'⟩)
    · have hξb : ξ ∈ b.fin r n := hξ.resolve_left hξa
      have hξ'b : ξ' ∉ b.fin r n := fun h => hbb ⟨hξb, h⟩
      have hξ'a : ξ' ∈ a.fin r n := hξ'.resolve_right hξ'b
      obtain ⟨i, h1, h2, hin⟩ := forces_inBox_of_listed hL hbox3 hrf hξ'a (npb hξ'b)
      obtain ⟨i', h1', h2', hin'⟩ := forces_inBox_of_listed hL' hbox' hrf hξb (npa hξa)
      have hc := hcr i i' (Subtype.ext (h1.trans h1'.symm)) (h2.trans h2'.symm)
      exact inBox_inf_inBox_le_adj (listCross_symm hc) (forces_inf.2 ⟨hin', hin⟩)
  · -- old factor: use the compatible families
    have h1 : ξ ∈ (a.restrict (K.L \ free) ∪ b.restrict (K.L \ free)).fin r n := by
      rw [KC.union_fin, Finset.mem_union, hres a hrf, hres b hrf]
      exact hξ
    have h2 : ξ' ∈ (a.restrict (K.L \ free) ∪ b.restrict (K.L \ free)).fin r n := by
      rw [KC.union_fin, Finset.mem_union, hres a hrf, hres b hrf]
      exact hξ'
    exact (ho r n ξ h1).2 ξ' h2 hne

/-- Two pairs of (9) for the same root and specification: the left condition of the first pair
is compatible with the right condition of the second. -/
theorem conf_compat {free : Set Node} {cov : ℕ → KC → RO Q} (hcov : IsCover K free cov) {p : KC}
    {j : Spec free} {a b a' b' : KC} :
    conf K free cov p j a b ⊓ conf K free cov p j a' b' ≤ K.inK (a ∪ b') := by
  by_cases hg : p.trip ⊆ a.trip ∧ p.trip ⊆ b.trip ∧ CrossOK j.2.1 j.2.2
  · by_cases hg' : p.trip ⊆ a'.trip ∧ p.trip ⊆ b'.trip ∧ CrossOK j.2.1 j.2.2
    · rw [conf_of hg, conf_of hg', le_iff_forall_forces]
      intro q hq
      simp only [forces_inf] at hq
      exact core_compat hcov hg.2.2 hg.1 hg'.2.1 hq.1.1.1.1.1.1 hq.2.1.1.1.1.2 hq.1.1.1.1.2
        hq.2.1.1.2 hq.1.1.2 hq.2.2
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

/-- (9) is a color: it never meets two everywhere-crossing boxes. -/
theorem gamma_indep {free : Set Node} {cov : ℕ → KC → RO Q} (hcov : IsCover K free cov)
    {d : Finset ℕ} {M : Stem → RO (BK K)} (hM : ∀ σ τ, Crossing d σ τ → M σ ⊓ M τ = ⊥)
    (p : KC) (j : Spec free) {σ τ : Stem} (hστ : Crossing d σ τ) :
    Gamma K free cov d M p j σ ⊓ Gamma K free cov d M p j τ = ⊥ := by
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
  have hcomp : q4 ⊩ K.inK (a ∪ b') := conf_compat hcov (forces_inf.2 ⟨hc1, hc2⟩)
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

/-- A point of `P_a(F) ∩ P_b(F)` for a pair `(a, b)` of (9) lies in `Γ(p, F)`. -/
theorem conf_inf_inPa_le_gamma {free : Set Node} {cov : ℕ → KC → RO Q} {d : Finset ℕ}
    {M : Stem → RO (BK K)} (p : KC) (j : Spec free) (a b : KC) (x : ℕ → Bits Q) :
    conf K free cov p j a b ⊓ (inPa K d M a x ⊓ inPa K d M b x) ≤
      memB d (Gamma K free cov d M p j) x := by
  refine (inf_le_inf_left _ (memB_inf_le_interMeets d _ _ x)).trans
    ((inf_memB_le d _ _ x).trans (memB_mono (fun σ => ?_) x))
  exact le_iSup₂_of_le a b le_rfl

end Gamma

/-! ## Lemma 4 -/

section Lemma4

instance : Nonempty Node := ⟨Node.cohen (∅ : Set Th)⟩
instance : Nonempty Om1 := ⟨Om1.zero⟩

/-- The free slots `≥ η` of `a` (its "high" free triples). -/
def hiT (free : Set Node) (η : Om1) (a : KC) : Set (Node × ℕ × Om1) :=
  {τ | τ ∈ a.trip ∧ τ.1 ∈ free ∧ η ≤ τ.2.2}

/-- The free slots `< η` of `a`, as a condition (its free low root). -/
def loK (free : Set Node) (η : Om1) (a : KC) : KC :=
  ⟨fun r n => if r ∈ free then (a.fin r n).filter (· < η) else ∅⟩

variable {free : Set Node} {η : Om1}

theorem trip_loK (a : KC) : (loK free η a).trip = {τ | τ ∈ a.trip ∧ τ.1 ∈ free ∧ τ.2.2 < η} := by
  ext τ
  by_cases h : τ.1 ∈ free <;> simp [loK, KC.trip, h, Finset.mem_filter]

theorem le_loK (a : KC) : a ≤ loK free η a :=
  KC.le_of_trip_subset fun τ hτ => by rw [trip_loK] at hτ; exact hτ.1

theorem lowRoot_loK {a : KC} (ha : a.Fin) : LowRoot free η (loK free η a) := by
  refine ⟨ha.subset fun rn hrn h0 => hrn ?_, fun r ⟨n, hn⟩ => ?_, fun τ hτ => ?_⟩
  · show (loK free η a).fin rn.1 rn.2 = ∅
    simp [loK, h0]
  · by_contra hr
    exact hn (by simp [loK, hr])
  · rw [trip_loK] at hτ
    exact hτ.2.2

theorem diff_loK (a : KC) : (a.restrict free).trip \ (loK free η a).trip = hiT free η a := by
  ext τ
  rw [KC.trip_restrict, trip_loK]
  simp only [Set.mem_diff, Set.mem_setOf_eq, hiT, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3 h1 h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun _ _ => h3⟩

theorem hiT_subset (a : KC) : hiT free η a ⊆ (a.restrict free).trip := fun τ hτ => by
  rw [KC.trip_restrict]
  exact ⟨hτ.1, hτ.2.1⟩

theorem hiT_finite {a : KC} (ha : a.Fin) : (hiT free η a).Finite :=
  (KC.Fin.trip_finite ha).subset fun _ hτ => hτ.1

theorem KC.trip_injective : Function.Injective KC.trip := fun a b h =>
  KC.ext (funext fun r => funext fun n => Finset.ext fun ξ => by
    have := congrArg (fun S : Set (Node × ℕ × Om1) => (r, n, ξ) ∈ S) h
    simpa [KC.trip] using this)

/-- The low roots form a countable set. -/
theorem countable_lowRoots (hfc : free.Countable) (η : Om1) :
    {p : KC | LowRoot free η p}.Countable := by
  set U : Set (Node × ℕ × Om1) := free ×ˢ (Set.univ ×ˢ Set.Iio η)
  have hU : U.Countable := hfc.prod (Set.countable_univ.prod (Om1.countable_Iio η))
  refine Set.MapsTo.countable_of_injOn (f := KC.trip) (t := {t | t.Finite ∧ t ⊆ U}) ?_
    KC.trip_injective.injOn (Set.countable_setOf_finite_subset hU)
  intro p hp
  refine ⟨KC.Fin.trip_finite hp.1, fun τ hτ => ⟨hp.2.1 ⟨τ.2.1, Finset.ne_empty_of_mem hτ⟩,
    Set.mem_univ _, hp.2.2 τ hτ⟩⟩

variable {K : KData Q}

theorem conform_nil {a p : KC} (h : (a.restrict free).trip \ p.trip = ∅) :
    conform K free a p ⟨0, Fin.elim0⟩ = ⊤ := by
  refine eq_top_iff.2 (le_iSup_of_le Fin.elim0 (le_iSup_of_le ⟨fun i => i.elim0, ?_⟩ ?_))
  · rw [h]
    exact Set.range_eq_empty _
  · exact le_iInf fun i => i.elim0

/-- The positions listed by a duplicate-free enumeration of the free slots of `a` outside `p`. -/
def listOf (t : List (Node × ℕ × Om1)) (ht : ∀ τ ∈ t, τ.1 ∈ free)
    (s : Fin t.length → List (Fin 3)) : PList free :=
  ⟨t.length, fun i => (⟨(t.get i).1, ht _ (List.get_mem t i)⟩, (t.get i).2.1, s i)⟩

theorem le_conform_listOf {a p : KC} {t : List (Node × ℕ × Om1)} (htn : t.Nodup)
    (ht : ∀ τ ∈ t, τ.1 ∈ free) (hset : {τ | τ ∈ t} = (a.restrict free).trip \ p.trip)
    (s : Fin t.length → List (Fin 3)) :
    ⨅ i, inBox (K.pt (t.get i).1.par (t.get i).2.2) (s i) ≤
      conform K free a p (listOf t ht s) := by
  refine le_iSup_of_le (fun i => (t.get i).2.2) (le_iSup_of_le ⟨?_, ?_⟩ le_rfl)
  · exact List.nodup_iff_injective_get.1 htn
  · rw [← hset]
    ext τ
    simp only [Set.mem_range, Set.mem_setOf_eq]
    rw [List.mem_iff_get]
    rfl

/-- Choosing crossing boxes for finitely many adjacent pairs of points. -/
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


variable {cov : ℕ → KC → RO Q} {d : Finset ℕ} {M : Stem → RO (BK K)} {x : ℕ → Bits Q}

/-- A condition of `K` without free slots `≥ η` cannot put `x` into `P_a(F)` when `x` avoids the
colors (9) of the low roots: use the pair `(a, a)` with the root `a_f`. -/
theorem step0 (hcov : IsCover K free cov) {a : KC} (hhi : hiT free η a = ∅) :
    avoidGamma K free cov d M η x ⊓ (K.inK a ⊓ inPa K d M a x) = ⊥ := by
  refine eq_bot_iff_forall_not_forces.2 fun q hq => ?_
  obtain ⟨hav, hW⟩ := forces_inf.1 hq
  obtain ⟨hK, hP⟩ := forces_inf.1 hW
  have hok := KData.ok_of_forces hK
  obtain ⟨q1, hq1, m, hm⟩ := forces_iSup.1 (hcov.cover a hK) q le_rfl
  have hdiff : (a.restrict free).trip \ (loK free η a).trip = ∅ := by rw [diff_loK]; exact hhi
  let j : Spec free := (m, ⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩)
  have hg : (loK free η a).trip ⊆ a.trip ∧ (loK free η a).trip ⊆ a.trip ∧ CrossOK j.2.1 j.2.2 :=
    ⟨KC.trip_mono (le_loK a), KC.trip_mono (le_loK a), fun i => i.elim0⟩
  have hc0 : q1 ⊩ conform K free a (loK free η a) ⟨0, Fin.elim0⟩ := by
    rw [conform_nil hdiff]
    exact forces_top _
  have hK1 := hK.mono hq1
  have hconf : q1 ⊩ conf K free cov (loK free η a) j a a := by
    rw [conf_of hg]
    exact forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨hK1, hK1⟩, hm⟩,
      hm⟩, hc0⟩, hc0⟩
  have hin : q1 ⊩ memB d (Gamma K free cov d M (loK free η a) j) x :=
    conf_inf_inPa_le_gamma _ j a a x
      (forces_inf.2 ⟨hconf, forces_inf.2 ⟨hP.mono hq1, hP.mono hq1⟩⟩)
  have hout := hav.mono hq1
  simp only [avoidGamma, forces_iInf] at hout
  exact hin.not_compl (hout _ (lowRoot_loK hok.1) j)

/-- The high free triples of the members of a family `G` of conditions. -/
def hiUnion (free : Set Node) (η : Om1) (G : SName KC Q) : SName (Node × ℕ × Om1) Q :=
  fun τ => ⨆ a, G a ⊓ RO.ofProp (τ ∈ hiT free η a)

theorem countable_hiUnion (G : SName KC Q) (hG : ∀ a, G a ≤ K.inK a) :
    SName.countable G ≤ SName.countable (hiUnion free η G) := by
  classical
  let dflt : Node × ℕ × Om1 := (Node.cohen (∅ : Set Th), 0, Om1.zero)
  let hl : KC → List (Node × ℕ × Om1) := fun a =>
    if h : (hiT free η a).Finite then h.toFinset.toList else []
  let f : ℕ → KC → Node × ℕ × Om1 := fun i a => (hl a).getD i dflt
  have htop : (⨅ τ, hiUnion free η G τ ⇨ ⨆ i, SName.image (f i) G τ) = ⊤ := by
    refine eq_top_iff.2 (le_iInf fun τ => le_himp_iff.2 ?_)
    rw [top_inf_eq]
    refine iSup_le fun a => ?_
    by_cases hτ : τ ∈ hiT free η a
    · by_cases hok : K.Ok a
      · have hfin : (hiT free η a).Finite := hiT_finite hok.1
        have hmem : τ ∈ hl a := by
          simp only [hl, dif_pos hfin, Finset.mem_toList, Set.Finite.mem_toFinset]
          exact hτ
        obtain ⟨i, hi, hiτ⟩ := List.mem_iff_getElem.1 hmem
        refine inf_le_left.trans (le_iSup_of_le i (le_iSup_of_le a (le_iSup_of_le ?_ le_rfl)))
        show (hl a).getD i dflt = τ
        rw [List.getD_eq_getElem _ _ hi, hiτ]
      · refine inf_le_left.trans ((hG a).trans ?_)
        rw [KData.inK_of_not_ok hok]
        exact bot_le
    · rw [RO.ofProp_neg hτ, inf_bot_eq]
      exact bot_le
  have h1 := SName.countable_iUnion (A := hiUnion free η G) (fun i => SName.image (f i) G)
  rw [htop, inf_top_eq] at h1
  exact (le_iInf fun i => SName.countable_image (f i) G).trans h1

/-- The conditions `a ∈ K` with `x ∈ P_a^K(F)`. -/
def W4 (K : KData Q) (d : Finset ℕ) (M : Stem → RO (BK K)) (x : ℕ → Bits Q) : SName KC Q :=
  fun a => K.inK a ⊓ inPa K d M a x

/-- Two conditions conflict when their high free parts meet. -/
def R4 (free : Set Node) (η : Om1) : KC → KC → RO Q :=
  fun a b => RO.ofProp ((hiT free η a ∩ hiT free η b).Nonempty)

/-- A maximal family of members of `W4` with pairwise disjoint high free parts. -/
def G4 (K : KData Q) (free : Set Node) (η : Om1) (d : Finset ℕ) (M : Stem → RO (BK K))
    (x : ℕ → Bits Q) : SName KC Q :=
  greedyW (W4 K d M x) (R4 free η)

/-- The countable set `E` of Lemma 4: the high free triples of the members of `G4`. -/
def E4 (K : KData Q) (free : Set Node) (η : Om1) (d : Finset ℕ) (M : Stem → RO (BK K))
    (x : ℕ → Bits Q) : SName (Node × ℕ × Om1) Q :=
  hiUnion free η (G4 K free η d M x)

theorem R4_symm (a b : KC) : (R4 free η a b : RO Q) = R4 free η b a := by
  simp only [R4, Set.inter_comm]

/-- The maximal family `G4` is countable: otherwise two of its members would be compatible with
the same low root and family index, putting `x` into some `Γ(p, F)`. -/
theorem G4_uncountable_false (hfc : free.Countable) (hcov : IsCover K free cov)
    (hccc : K.toData.ICCC) {q1 : Q} (hq : q1 ⊩ avoidGamma K free cov d M η x)
    (hu : q1 ⊩ SName.uncountable (G4 K free η d M x)) : False := by
  classical
  let W := W4 K d M x
  let R : KC → KC → RO Q := R4 free η
  have hR : ∀ a b, R a b = R b a := R4_symm
  let 𝒢 := G4 K free η d M x
  have h𝒢W : ∀ a, 𝒢 a ≤ W a := greedyW_le W R
  have h𝒢K : ∀ a, 𝒢 a ≤ K.inK a := fun a => (h𝒢W a).trans inf_le_left
  -- split by the family index
  let 𝒢m : ℕ → SName KC Q := fun m a => 𝒢 a ⊓ cov m (a.restrict (K.L \ free))
  have hsplit : SName.uncountable 𝒢 ≤ ⨆ m, SName.uncountable (𝒢m m) := by
    have h1 := SName.countable_iUnion (A := 𝒢) 𝒢m
    have h2 : (⨅ a, 𝒢 a ⇨ ⨆ m, 𝒢m m a) = ⊤ := by
      refine eq_top_iff.2 (le_iInf fun a => le_himp_iff.2 ?_)
      rw [top_inf_eq]
      refine (le_inf le_rfl ((h𝒢K a).trans (hcov.cover a))).trans ?_
      rw [inf_iSup_eq]
    rw [h2, inf_top_eq] at h1
    unfold SName.uncountable
    rw [← compl_iInf]
    exact compl_le_compl h1
  obtain ⟨q2, hq2, m, h2⟩ := forces_iSup.1 (hsplit hu) q1 le_rfl
  -- split by the low root
  let LR := {p : KC | LowRoot free η p}
  haveI : Countable ↥LR := (countable_lowRoots hfc η).to_subtype
  let g : KC → Option ↥LR := fun a => if h : loK free η a ∈ LR then some ⟨_, h⟩ else none
  obtain ⟨q3, hq3, c, h3⟩ :=
    forces_iSup.1 (SName.uncountable_fiber g (𝒢m m) h2) q2 le_rfl
  let A : SName KC Q := fun a => 𝒢m m a ⊓ SName.check {a | g a = c} a
  have hsub : SName.subset A K.toData.legal = ⊤ := by
    refine eq_top_iff.2 (le_iInf fun a => le_himp_iff.2 ?_)
    rw [top_inf_eq]
    exact (inf_le_left.trans inf_le_left).trans (h𝒢K a)
  -- two compatible members (ccc)
  have h4 := TwoStep.Data.exists_compat_of_uncountable K.toData hccc A
    (forces_inf.2 ⟨by rw [hsub]; exact forces_top _, h3⟩)
  obtain ⟨q4, hq4, a, h4a⟩ := forces_iSup.1 h4 q3 le_rfl
  obtain ⟨q5, hq5, b, h5⟩ := forces_iSup.1 h4a q4 le_rfl
  obtain ⟨q6, hq6, hab, h6⟩ := forces_iSup.1 h5 q5 le_rfl
  obtain ⟨⟨hAa, hAb⟩, hcomp⟩ := forces_inf.1 h6 |>.imp_left forces_inf.1
  rw [KData.compat_eq] at hcomp
  obtain ⟨⟨h𝒢a, hcova⟩, hga⟩ := forces_inf.1 hAa |>.imp_left forces_inf.1
  obtain ⟨⟨h𝒢b, hcovb⟩, hgb⟩ := forces_inf.1 hAb |>.imp_left forces_inf.1
  have hga' : g a = c := SName.forces_check.1 hga
  have hgb' : g b = c := SName.forces_check.1 hgb
  have hWa := h𝒢W a h𝒢a
  have hWb := h𝒢W b h𝒢b
  have hoka := KData.ok_of_forces (forces_inf.1 hWa).1
  have hokb := KData.ok_of_forces (forces_inf.1 hWb).1
  have hloa : loK free η a ∈ LR := lowRoot_loK hoka.1
  have hlob : loK free η b ∈ LR := lowRoot_loK hokb.1
  have hlo : loK free η a = loK free η b := by
    have e : g a = g b := hga'.trans hgb'.symm
    simp only [g, dif_pos hloa, dif_pos hlob, Option.some.injEq, Subtype.mk.injEq] at e
    exact e
  -- the high parts are disjoint (greedy)
  have hdisj : ¬ (hiT free η a ∩ hiT free η b).Nonempty := by
    intro hne
    have h0 : 𝒢 a ⊓ 𝒢 b ⊓ R a b = ⊥ := greedyW_pairwise W R hR a b hab
    have hRab : R a b = ⊤ := RO.ofProp_pos hne
    rw [hRab, inf_top_eq] at h0
    have h1 : q6 ⊩ 𝒢 a ⊓ 𝒢 b := forces_inf.2 ⟨h𝒢a, h𝒢b⟩
    rw [h0] at h1
    exact not_forces_bot _ h1
  -- enumerate the high parts and choose crossing boxes
  let ta := (hiT_finite (free := free) (η := η) hoka.1).toFinset.toList
  let tb := (hiT_finite (free := free) (η := η) hokb.1).toFinset.toList
  have hta : ∀ τ, τ ∈ ta ↔ τ ∈ hiT free η a := fun τ => by
    simp only [ta, Finset.mem_toList, Set.Finite.mem_toFinset]
  have htb : ∀ τ, τ ∈ tb ↔ τ ∈ hiT free η b := fun τ => by
    simp only [tb, Finset.mem_toList, Set.Finite.mem_toFinset]
  let cr : Fin ta.length → Fin tb.length → Prop := fun i i' =>
    (ta.get i).1 = (tb.get i').1 ∧ (ta.get i).2.1 = (tb.get i').2.1
  have hadj : ∀ i i', cr i i' → q6 ⊩ (adjF (K.pt (ta.get i).1.par (ta.get i).2.2)
      (K.pt (tb.get i').1.par (tb.get i').2.2)).val := by
    intro i i' hcr
    have hi : ta.get i ∈ hiT free η a := (hta _).1 (List.get_mem _ _)
    have hi' : tb.get i' ∈ hiT free η b := (htb _).1 (List.get_mem _ _)
    obtain ⟨-, hcl⟩ := KData.forces_inK.1 hcomp
    have hξ : (ta.get i).2.2 ∈ (a ∪ b).fin (ta.get i).1 (ta.get i).2.1 := by
      rw [KC.union_fin]
      exact Finset.mem_union_left _ hi.1
    have hξ' : (tb.get i').2.2 ∈ (a ∪ b).fin (ta.get i).1 (ta.get i).2.1 := by
      rw [KC.union_fin, hcr.1, hcr.2]
      exact Finset.mem_union_right _ hi'.1
    have hne : (ta.get i).2.2 ≠ (tb.get i').2.2 := by
      intro he
      have heq : ta.get i = tb.get i' := Prod.ext hcr.1 (Prod.ext hcr.2 he)
      exact hdisj ⟨ta.get i, hi, heq ▸ hi'⟩
    have := (hcl _ _ _ hξ).2 _ hξ' hne
    rwa [hcr.1] at this ⊢
  obtain ⟨q7, hq7, sa, sb, hcross, hba, hbb⟩ := exists_boxes _ _ cr hadj
  have hfa : ∀ τ ∈ ta, τ.1 ∈ free := fun τ h => ((hta τ).1 h).2.1
  have hfb : ∀ τ ∈ tb, τ.1 ∈ free := fun τ h => ((htb τ).1 h).2.1
  set p := loK free η a
  have hseta : {τ | τ ∈ ta} = (a.restrict free).trip \ p.trip := by
    rw [diff_loK]
    ext τ
    exact hta τ
  have hsetb : {τ | τ ∈ tb} = (b.restrict free).trip \ p.trip := by
    rw [hlo, diff_loK]
    ext τ
    exact htb τ
  have hconfa : q7 ⊩ conform K free a p (listOf ta hfa sa) :=
    le_conform_listOf (Finset.nodup_toList _) hfa hseta sa (forces_iInf.2 hba)
  have hconfb : q7 ⊩ conform K free b p (listOf tb hfb sb) :=
    le_conform_listOf (Finset.nodup_toList _) hfb hsetb sb (forces_iInf.2 hbb)
  let j : Spec free := (m, listOf ta hfa sa, listOf tb hfb sb)
  have hcrossok : CrossOK j.2.1 j.2.2 := by
    intro i i' h1 h2
    exact hcross i i' ⟨congrArg Subtype.val h1, h2⟩
  have hg : p.trip ⊆ a.trip ∧ p.trip ⊆ b.trip ∧ CrossOK j.2.1 j.2.2 :=
    ⟨KC.trip_mono (le_loK a), by rw [hlo]; exact KC.trip_mono (le_loK b), hcrossok⟩
  have h76 : q7 ≤ q6 := hq7
  have hconf : q7 ⊩ conf K free cov p j a b := by
    rw [conf_of hg]
    exact forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2
      ⟨(forces_inf.1 hWa).1.mono h76, (forces_inf.1 hWb).1.mono h76⟩, hcova.mono h76⟩,
      hcovb.mono h76⟩, hconfa⟩, hconfb⟩
  have hin : q7 ⊩ memB d (Gamma K free cov d M p j) x :=
    conf_inf_inPa_le_gamma p j a b x (forces_inf.2 ⟨hconf, forces_inf.2
      ⟨(forces_inf.1 hWa).2.mono h76, (forces_inf.1 hWb).2.mono h76⟩⟩)
  have hq7q : q7 ≤ q1 :=
    h76.trans (hq6.trans (hq5.trans (hq4.trans (hq3.trans hq2))))
  have hout := hq.mono hq7q
  simp only [avoidGamma, forces_iInf] at hout
  exact hin.not_compl (hout p (lowRoot_loK hoka.1) j)

/-- **Lemma 4** (with the explicit countable set `E4`).  `K` is ccc in the base extension
(`hccc`), the part of `K` outside the free nodes is covered by countably many pairwise compatible
families (`hcov`), and the set of free nodes is countable.  Let `F` be a name of a `d`-ary color in
`B * K` (box values `M`; the colors `Γ(p, F)` of (9), `Gamma … p j`, are colors by `gamma_indep`).
If `x` avoids `Γ(p, F)` for every free root `p` with all slots `< η`, then `E4` is a countable set
of free triples with slots `≥ η`, and every `a ∈ K` with `x ∈ P_a^K(F)` uses a triple of `E4`
(formula (8)). -/
theorem lemma4_E4 (hfc : free.Countable) (hcov : IsCover K free cov) (hccc : K.toData.ICCC)
    (η : Om1) (x : ℕ → Bits Q) :
    avoidGamma K free cov d M η x ≤
      SName.countable (E4 K free η d M x) ⊓
        SName.subset (E4 K free η d M x) (SName.check (highFree free η)) ⊓
        ⨅ a : KC, (K.inK a ⊓ inPa K d M a x ⇨ ⨆ τ ∈ (a.restrict free).trip, E4 K free η d M x τ) := by
  classical
  let W := W4 K d M x
  let R : KC → KC → RO Q := R4 free η
  let 𝒢 := G4 K free η d M x
  have h𝒢W : ∀ a, 𝒢 a ≤ W a := greedyW_le W R
  have h𝒢K : ∀ a, 𝒢 a ≤ K.inK a := fun a => (h𝒢W a).trans inf_le_left
  rw [le_iff_forall_forces]
  intro q hq
  have hc : q ⊩ SName.countable 𝒢 := forces_of_not_exists_compl fun ⟨q', hq', hu⟩ =>
    G4_uncountable_false hfc hcov hccc (hq.mono hq') hu
  refine forces_inf.2 ⟨forces_inf.2 ⟨countable_hiUnion 𝒢 h𝒢K hc, ?_⟩, ?_⟩
  · refine SName.forces_subset.2 fun τ r _ hr => SName.forces_check.2 ?_
    obtain ⟨r1, -, a, h1⟩ := forces_iSup.1 hr r le_rfl
    have := forces_ofProp.1 (forces_inf.1 h1).2
    exact ⟨this.2.1, this.2.2⟩
  · refine forces_iInf.2 fun a => forces_himp.2 fun q3 hq3 hWa => ?_
    refine forces_of_dense fun q4 hq4 => ?_
    obtain ⟨q5, hq5, hor⟩ := forces_sup.1 (greedyW_maximal W R a hWa) q4 hq4
    rcases hor with h𝒢a | hex
    · have hne : (hiT free η a).Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty] at hn
        have h := forces_inf.2 ⟨hq.mono (hq5.trans (hq4.trans hq3)), hWa.mono (hq5.trans hq4)⟩
        rw [step0 hcov hn] at h
        exact not_forces_bot _ h
      obtain ⟨τ, hτ⟩ := hne
      refine ⟨q5, hq5, forces_iSup_of τ (forces_iSup_of (hiT_subset a hτ) ?_)⟩
      exact forces_iSup_of a (forces_inf.2 ⟨h𝒢a, forces_ofProp.2 hτ⟩)
    · obtain ⟨q6, hq6, b, hb⟩ := forces_iSup.1 hex q5 le_rfl
      obtain ⟨h𝒢b, hR'⟩ := forces_inf.1 hb
      obtain ⟨τ, hτa, hτb⟩ := forces_ofProp.1 hR'
      refine ⟨q6, hq6.trans hq5, forces_iSup_of τ (forces_iSup_of (hiT_subset a hτa) ?_)⟩
      exact forces_iSup_of b (forces_inf.2 ⟨h𝒢b, forces_ofProp.2 hτb⟩)

/-- **Lemma 4** (PROOF.md form): some countable set `E` of free triples with slots `≥ η` is hit by
every `a ∈ K` with `x ∈ P_a^K(F)`. -/
theorem lemma4 (hfc : free.Countable) (hcov : IsCover K free cov) (hccc : K.toData.ICCC)
    (η : Om1) (x : ℕ → Bits Q) :
    avoidGamma K free cov d M η x ≤
      ⨆ E : SName (Node × ℕ × Om1) Q, SName.countable E ⊓
        SName.subset E (SName.check (highFree free η)) ⊓
        ⨅ a : KC, (K.inK a ⊓ inPa K d M a x ⇨ ⨆ τ ∈ (a.restrict free).trip, E τ) :=
  (lemma4_E4 hfc hcov hccc η x).trans (le_iSup_of_le (E4 K free η d M x) le_rfl)

end Lemma4

/-! ## Choosing `E` before `B` (the remark after Lemma 4) -/

section Descent

variable {C W : Type} [Preorder C] [Preorder W] [OrderTop W]

/-- In a two-step `C * Ṡ` (represented by concrete pairs `P`, `R : PairRep L P`) with `C`
countably closed and `Ṡ` ccc in the `C` extension: if `y` forces a set `E` of ground objects to be
countable, then after strengthening the `C`-part of `y` (keeping its word) a ground countable set
`E₀` covers `E` (PROOF.md, after Lemma 4: 「`B` 为 ccc，对一个可数集名字的枚举逐项取决定反链即可」). -/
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

/-- **The remark after Lemma 4**: the base `P` represents a two-step `C * B` (`R : PairRep L P`)
with `C` countably closed and `B` ccc in the `C` extension.  If `y` forces that `x` avoids the
colors `Γ(p, F)` of the low roots, then after strengthening the `C`-part of `y` a ground countable
set `E₀` of free triples with slots `≥ η` works in (8): `(c', w)` forces that no `a ∈ K` avoiding
`E₀` has `x ∈ P_a^K(F)`. -/
theorem lemma4_ground {L : TwoStep.LegalData C W} {P : Type} [Preorder P] (R : TwoStep.PairRep L P)
    (hcc : CountablyClosed C) (hcccB : L.ICCC)
    {K : KData P} {free : Set Node} {cov : ℕ → KC → RO P} {d : Finset ℕ}
    {M : Stem → RO (BK K)} (hfc : free.Countable) (hcov : IsCover K free cov)
    (hccc : K.toData.ICCC) (η : Om1) (x : ℕ → Bits P) (y : P)
    (hy : y ⊩ avoidGamma K free cov d M η x) :
    ∃ c' ≤ R.c y, ∃ E₀ : Set (Node × ℕ × Om1), E₀.Countable ∧ E₀ ⊆ highFree free η ∧
      ∀ a : KC, (a.restrict free).trip ∩ E₀ = ∅ →
        R.ForcesAt c' (R.w y) (K.inK a ⊓ inPa K d M a x)ᶜ := by
  have h4 := lemma4_E4 hfc hcov hccc η x hy
  obtain ⟨⟨hcE, hsE⟩, hhit⟩ := forces_inf.1 h4 |>.imp_left forces_inf.1
  obtain ⟨c', hc, E₀, hE₀, hsub⟩ := exists_countable_cover R hcc hcccB _ y hcE
  refine ⟨c', hc, E₀ ∩ highFree free η, hE₀.mono Set.inter_subset_left, Set.inter_subset_right,
    fun a ha z hz hzw => forces_compl.2 fun z' hz' hW => ?_⟩
  have hzy : z' ≤ y := R.le_of ((R.c_le hz').trans (hz.trans hc)) ((R.w_le hz').trans hzw)
  have h1 := (forces_iInf.1 hhit a).mono hzy |>.mp hW
  obtain ⟨z1, hz1, τ, h2⟩ := forces_iSup.1 h1 z' le_rfl
  obtain ⟨z2, hz2, hτ, h3⟩ := forces_iSup.1 h2 z1 le_rfl
  have hτ0 : τ ∈ E₀ := SName.forces_check.1 (SName.forces_subset.1
    (hsub z ((R.c_le le_rfl).trans hz) hzw) τ z2 (hz2.trans (hz1.trans hz')) h3)
  have hτ1 : τ ∈ highFree free η := SName.forces_check.1
    (SName.forces_subset.1 (hsE.mono hzy) τ z2 (hz2.trans hz1) h3)
  exact (Set.eq_empty_iff_forall_notMem.1 ha) τ ⟨hτ, hτ0, hτ1⟩

/-- The same with the forbidden slots `(t(r), ξ)` of the parents: forbidding every free node of the
parent `t` to use the slot `ξ` (still countably many forbidden positions). -/
theorem lemma4_ground_par {L : TwoStep.LegalData C W} {P : Type} [Preorder P]
    (R : TwoStep.PairRep L P) (hcc : CountablyClosed C) (hcccB : L.ICCC)
    {K : KData P} {free : Set Node} {cov : ℕ → KC → RO P} {d : Finset ℕ}
    {M : Stem → RO (BK K)} (hfc : free.Countable) (hcov : IsCover K free cov)
    (hccc : K.toData.ICCC) (η : Om1) (x : ℕ → Bits P) (y : P)
    (hy : y ⊩ avoidGamma K free cov d M η x) :
    ∃ c' ≤ R.c y, ∃ E₁ : Set (Node × Om1), E₁.Countable ∧ (∀ e ∈ E₁, η ≤ e.2) ∧
      ∀ a : KC, (∀ τ ∈ (a.restrict free).trip, (τ.1.par, τ.2.2) ∉ E₁) →
        R.ForcesAt c' (R.w y) (K.inK a ⊓ inPa K d M a x)ᶜ := by
  obtain ⟨c', hc, E₀, hE₀, hhigh, hE⟩ := lemma4_ground R hcc hcccB hfc hcov hccc η x y hy
  refine ⟨c', hc, (fun τ => (τ.1.par, τ.2.2)) '' E₀, hE₀.image _, ?_, fun a ha => hE a ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (hhigh hτ).2
  · exact Set.eq_empty_iff_forall_notMem.2 fun τ ⟨h1, h2⟩ => ha τ h1 ⟨τ, h2, rfl⟩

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

/-- Formula (2) in `B * K`: `(q, a) ⊩ x ∈ F` iff `q ⊩ x ∈ P_a^K(F)` (for `x` a tuple of point names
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

/-! ## Covers by generic cliques (the observations opening §4) -/

section CoverOf

/-- An enumeration of all finite subsets of `β` (for `β < ω₁`). -/
theorem exists_enum_finsets (β : Om1) :
    ∃ f : ℕ → Finset Om1, ∀ c : Finset Om1, (∀ ξ ∈ c, ξ < β) → ∃ l, f l = c := by
  have hcnt : {c : Finset Om1 | (c : Set Om1) ⊆ Set.Iio β}.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun c : Finset Om1 => (c : Set Om1))
      (t := {t : Set Om1 | t.Finite ∧ t ⊆ Set.Iio β}) (fun c hc => ⟨c.finite_toSet, hc⟩)
      Finset.coe_injective.injOn (Set.countable_setOf_finite_subset (Om1.countable_Iio β))
  obtain ⟨f, hf⟩ := hcnt.exists_eq_range ⟨∅, by simp⟩
  refine ⟨f, fun c hc => ?_⟩
  have hmem : c ∈ {c : Finset Om1 | (c : Set Om1) ⊆ Set.Iio β} := fun ξ hξ => hc ξ hξ
  rw [hf] at hmem
  exact hmem

/-- A fixed enumeration of the finite subsets of `β`. -/
def fsEnum (β : Om1) : ℕ → Finset Om1 := Classical.choose (exists_enum_finsets β)

theorem fsEnum_surj {β : Om1} {c : Finset Om1} (hc : ∀ ξ ∈ c, ξ < β) : ∃ l, fsEnum β l = c :=
  Classical.choose_spec (exists_enum_finsets β) c hc

variable {K : KData Q}

/-- The data producing a cover of the part of `K` on the nodes `old` (PROOF.md §4: 「旧兄弟 `s` 的可数
个泛型团覆盖 `K_s` 的每个有限团。对 `K_r` 中的有限团，固定它在可数差集 `A_r ∖ A_s` 上的部分，再固定覆盖
其余部分的 `s` 的泛型团编号」): `Gs r k` names the `k`-th generic clique of a sibling of `r` (a clique
of points), `bnd r` names a height from which the retention set of `r` agrees with that of the
sibling, so that a finite clique of `K_r` above `bnd r` lies in some generic clique of the sibling. -/
structure SibData (K : KData Q) (old : Set Node) where
  /-- `⟦ξ ∈` the `k`-th generic clique of the sibling of `r`⟧ -/
  Gs : Node → ℕ → Om1 → RO Q
  /-- a height from which `A_r` and the retention set of the sibling agree -/
  bnd : Node → EName Om1 Q
  /-- the generic cliques are cliques -/
  clique : ∀ r k ξ ξ', ξ ≠ ξ' →
    Gs r k ξ ⊓ Gs r k ξ' ≤ (adjF (K.pt r.par ξ) (K.pt r.par ξ')).val
  /-- finite cliques of `K_r` above the bound lie in a generic clique of the sibling -/
  cover : ∀ r ∈ old, ∀ (c : Finset Om1) (β : Om1), (∀ ξ ∈ c, β ≤ ξ) →
    (bnd r).val β ⊓ (⨅ ξ ∈ c, K.inA r ξ) ⊓
        (⨅ ξ ∈ c, ⨅ ξ' ∈ c, ⨅ (_ : ξ ≠ ξ'), (adjF (K.pt r.par ξ) (K.pt r.par ξ')).val) ≤
      ⨆ k, ⨅ ξ ∈ c, Gs r k ξ

namespace SibData

variable {old : Set Node} (D : SibData K old)

/-- An entry `(r, n, k, l)`: at the factor `(r, n)` the part below the bound is the `l`-th finite
set, the part above lies in the `k`-th generic clique of the sibling. -/
abbrev Entry (old : Set Node) : Type := ↥old × ℕ × ℕ × ℕ

/-- `a` satisfies the entry `e`. -/
def ent (e : Entry old) (a : KC) : RO Q :=
  ⨆ β : Om1, (D.bnd e.1).val β ⊓
    RO.ofProp ((a.fin e.1 e.2.1).filter (· < β) = fsEnum β e.2.2.2) ⊓
    ⨅ ξ ∈ a.fin e.1 e.2.1, ⨅ (_ : β ≤ ξ), D.Gs e.1 e.2.2.1 ξ

/-- The family given by a finite set of entries. -/
def covI (ix : Finset (Entry old)) (a : KC) : RO Q :=
  RO.ofProp (∀ r n, a.fin r n ≠ ∅ → ∃ e ∈ ix, (e.1 : Node) = r ∧ e.2.1 = n) ⊓ K.inK a ⊓
    ⨅ e ∈ ix, D.ent e a

/-- An injective numbering of the finite sets of entries (`old` countable). -/
def enc (hold : old.Countable) : Finset (Entry old) → ℕ :=
  haveI : Countable ↥old := hold.to_subtype
  Classical.choose (Countable.exists_injective_nat (Finset (Entry old)))

theorem enc_injective (hold : old.Countable) : Function.Injective (enc (old := old) hold) := by
  haveI : Countable ↥old := hold.to_subtype
  exact Classical.choose_spec (Countable.exists_injective_nat (Finset (Entry old)))

/-- The countably many pairwise compatible families. -/
def cov (hold : old.Countable) (m : ℕ) (a : KC) : RO Q :=
  ⨆ (ix : Finset (Entry old)) (_ : enc hold ix = m), D.covI ix a

theorem covI_compat (ix : Finset (Entry old)) (a b : KC) :
    D.covI ix a ⊓ D.covI ix b ≤ K.inK (a ∪ b) := by
  rw [le_iff_forall_forces]
  intro q hq
  simp only [covI, forces_inf] at hq
  obtain ⟨⟨⟨hsa, ha⟩, hea⟩, ⟨⟨hsb, hb⟩, heb⟩⟩ := hq
  have hsa' := forces_ofProp.1 hsa
  obtain ⟨hoka, ha'⟩ := KData.forces_inK.1 ha
  obtain ⟨hokb, hb'⟩ := KData.forces_inK.1 hb
  refine KData.forces_inK.2 ⟨hoka.union hokb, fun r n ξ hξ => ?_⟩
  rw [KC.union_fin, Finset.mem_union] at hξ
  refine ⟨hξ.elim (fun h => (ha' r n ξ h).1) (fun h => (hb' r n ξ h).1), fun ξ' hξ' hne => ?_⟩
  rw [KC.union_fin, Finset.mem_union] at hξ'
  by_cases haa : ξ ∈ a.fin r n ∧ ξ' ∈ a.fin r n
  · exact (ha' r n ξ haa.1).2 ξ' haa.2 hne
  by_cases hbb : ξ ∈ b.fin r n ∧ ξ' ∈ b.fin r n
  · exact (hb' r n ξ hbb.1).2 ξ' hbb.2 hne
  -- one slot only in `a`, the other only in `b`; the factor has an entry
  have hfa : a.fin r n ≠ ∅ := by
    rcases hξ with h | h
    · exact Finset.ne_empty_of_mem h
    · have : ξ' ∈ a.fin r n := hξ'.resolve_right fun h' => hbb ⟨h, h'⟩
      exact Finset.ne_empty_of_mem this
  obtain ⟨e, he, her, hen⟩ := hsa' r n hfa
  have hea' := forces_iInf.1 (forces_iInf.1 hea e) he
  have heb' := forces_iInf.1 (forces_iInf.1 heb e) he
  refine forces_of_dense fun q1 hq1 => ?_
  obtain ⟨q2, hq2, β, h2⟩ := forces_iSup.1 hea' q1 hq1
  obtain ⟨q3, hq3, β', h3⟩ := forces_iSup.1 heb' q2 (hq2.trans hq1)
  obtain ⟨⟨hbβ, hlowa⟩, hhia⟩ := forces_inf.1 h2 |>.imp_left forces_inf.1
  obtain ⟨⟨hbβ', hlowb⟩, hhib⟩ := forces_inf.1 h3 |>.imp_left forces_inf.1
  have hββ : β = β' := (D.bnd e.1).eq_of_forces (hbβ.mono hq3) hbβ'
  subst hββ
  have hlow : (a.fin r n).filter (· < β) = (b.fin r n).filter (· < β) := by
    rw [← her, ← hen]
    exact (forces_ofProp.1 hlowa).trans (forces_ofProp.1 hlowb).symm
  have hhigh : ∀ ζ, (ζ ∈ a.fin r n ∧ ζ ∉ b.fin r n) ∨ (ζ ∈ b.fin r n ∧ ζ ∉ a.fin r n) →
      q3 ⊩ D.Gs r e.2.2.1 ζ := by
    intro ζ hζ
    have hβζ : β ≤ ζ := by
      by_contra hlt
      push_neg at hlt
      rcases hζ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : ζ ∈ (a.fin r n).filter (· < β) := Finset.mem_filter.2 ⟨h1, hlt⟩
        rw [hlow] at this
        exact h2 (Finset.mem_filter.1 this).1
      · have : ζ ∈ (b.fin r n).filter (· < β) := Finset.mem_filter.2 ⟨h1, hlt⟩
        rw [← hlow] at this
        exact h2 (Finset.mem_filter.1 this).1
    rcases hζ with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (hhia.mono hq3) ζ)
        (by rw [her, hen]; exact h1)) hβζ
      rwa [her] at this
    · have := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 hhib ζ)
        (by rw [her, hen]; exact h1)) hβζ
      rwa [her] at this
  have hξs : (ξ ∈ a.fin r n ∧ ξ ∉ b.fin r n) ∨ (ξ ∈ b.fin r n ∧ ξ ∉ a.fin r n) := by
    rcases hξ with h | h
    · exact Or.inl ⟨h, fun hb' => hbb ⟨hb', hξ'.resolve_left fun ha'' => haa ⟨h, ha''⟩⟩⟩
    · exact Or.inr ⟨h, fun ha'' => haa ⟨ha'', hξ'.resolve_right fun hb'' => hbb ⟨h, hb''⟩⟩⟩
  have hξ's : (ξ' ∈ a.fin r n ∧ ξ' ∉ b.fin r n) ∨ (ξ' ∈ b.fin r n ∧ ξ' ∉ a.fin r n) := by
    rcases hξ' with h | h
    · exact Or.inl ⟨h, fun hb' => hbb ⟨hξ.resolve_left fun ha'' => haa ⟨ha'', h⟩, hb'⟩⟩
    · exact Or.inr ⟨h, fun ha'' => haa ⟨hξ.resolve_right fun hb'' => hbb ⟨hb'', h⟩, ha''⟩⟩
  exact ⟨q3, hq3.trans hq2, D.clique r _ ξ ξ' hne (forces_inf.2 ⟨hhigh ξ hξs, hhigh ξ' hξ's⟩)⟩

/-- Building entries for finitely many factors. -/
theorem exists_entries (hold : old.Countable) {a : KC} (haold : ∀ r n, a.fin r n ≠ ∅ → r ∈ old)
    {q : Q} (hq : q ⊩ K.inK a) (S : Finset (Node × ℕ)) :
    ∀ q1 ≤ q, ∃ q2 ≤ q1, ∃ ix : Finset (Entry old),
      (∀ rn ∈ S, a.fin rn.1 rn.2 ≠ ∅ → ∃ e ∈ ix, (e.1 : Node) = rn.1 ∧ e.2.1 = rn.2) ∧
        q2 ⊩ ⨅ e ∈ ix, D.ent e a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro q1 hq1
    exact ⟨q1, le_rfl, ∅, fun _ h => (Finset.notMem_empty _ h).elim,
      forces_iInf.2 fun e => forces_iInf.2 fun h => (Finset.notMem_empty _ h).elim⟩
  | insert rn S _ IH =>
    intro q1 hq1
    obtain ⟨q2, hq2, ix, hix, hent⟩ := IH q1 hq1
    by_cases hne : a.fin rn.1 rn.2 = ∅
    · refine ⟨q2, hq2, ix, fun rn' hrn' h => ?_, hent⟩
      rcases Finset.mem_insert.1 hrn' with rfl | h'
      · exact (h hne).elim
      · exact hix rn' h' h
    have hr : rn.1 ∈ old := haold rn.1 rn.2 hne
    obtain ⟨q3, hq3, β, hβ⟩ := (D.bnd rn.1).exists_forces q2
    obtain ⟨l, hl⟩ := fsEnum_surj (β := β) (c := (a.fin rn.1 rn.2).filter (· < β))
      fun ξ hξ => (Finset.mem_filter.1 hξ).2
    let c := (a.fin rn.1 rn.2).filter (β ≤ ·)
    have hq3q : q3 ≤ q := hq3.trans (hq2.trans hq1)
    obtain ⟨-, hcl⟩ := KData.forces_inK.1 (hq.mono hq3q)
    have hin : q3 ⊩ (D.bnd rn.1).val β ⊓ (⨅ ξ ∈ c, K.inA rn.1 ξ) ⊓
        (⨅ ξ ∈ c, ⨅ ξ' ∈ c, ⨅ (_ : ξ ≠ ξ'),
          (adjF (K.pt rn.1.par ξ) (K.pt rn.1.par ξ')).val) := by
      refine forces_inf.2 ⟨forces_inf.2 ⟨hβ, forces_iInf.2 fun ξ => forces_iInf.2 fun hξ =>
        (hcl _ _ ξ (Finset.mem_filter.1 hξ).1).1⟩, forces_iInf.2 fun ξ => forces_iInf.2 fun hξ =>
        forces_iInf.2 fun ξ' => forces_iInf.2 fun hξ' => forces_iInf.2 fun hne' =>
          (hcl _ _ ξ (Finset.mem_filter.1 hξ).1).2 ξ' (Finset.mem_filter.1 hξ').1 hne'⟩
    obtain ⟨q4, hq4, k, hk⟩ := forces_iSup.1 (D.cover rn.1 hr c β
      (fun ξ hξ => (Finset.mem_filter.1 hξ).2) hin) q3 le_rfl
    let e : Entry old := (⟨rn.1, hr⟩, rn.2, k, l)
    have hente : q4 ⊩ D.ent e a := by
      refine forces_iSup_of β (forces_inf.2 ⟨forces_inf.2 ⟨hβ.mono hq4, forces_ofProp.2 hl.symm⟩,
        forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => forces_iInf.2 fun hβξ => ?_⟩)
      exact forces_iInf.1 (forces_iInf.1 hk ξ) (Finset.mem_filter.2 ⟨hξ, hβξ⟩)
    refine ⟨q4, hq4.trans (hq3.trans hq2), insert e ix, fun rn' hrn' h => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hrn' with rfl | h'
      · exact ⟨e, Finset.mem_insert_self _ _, rfl, rfl⟩
      · obtain ⟨e', he', h1, h2⟩ := hix rn' h' h
        exact ⟨e', Finset.mem_insert_of_mem he', h1, h2⟩
    · refine forces_iInf.2 fun e' => forces_iInf.2 fun he' => ?_
      rcases Finset.mem_insert.1 he' with rfl | h'
      · exact hente
      · exact forces_iInf.1 (forces_iInf.1 (hent.mono (hq4.trans hq3)) e') h'

/-- **§4, the cover of the old part**: the families `D.cov` are pairwise compatible and cover the
part of `K` on `old = K.L ∖ free`. -/
theorem isCover {free : Set Node} (hold : (K.L \ free).Countable) (D : SibData K (K.L \ free)) :
    IsCover K free (D.cov hold) where
  compat m a b := by
    rw [le_iff_forall_forces]
    intro q hq
    obtain ⟨ha, hb⟩ := forces_inf.1 hq
    refine forces_of_dense fun q1 hq1 => ?_
    obtain ⟨q2, hq2, ix, h2⟩ := forces_iSup.1 ha q1 hq1
    obtain ⟨q3, hq3, hix, h3⟩ := forces_iSup.1 h2 q2 le_rfl
    obtain ⟨q4, hq4, ix', h4⟩ := forces_iSup.1 hb q3 (hq3.trans (hq2.trans hq1))
    obtain ⟨q5, hq5, hix', h5⟩ := forces_iSup.1 h4 q4 le_rfl
    have : ix = ix' := enc_injective hold (hix.trans hix'.symm)
    subst this
    exact ⟨q5, hq5.trans (hq4.trans (hq3.trans hq2)),
      D.covI_compat ix a b (forces_inf.2 ⟨h3.mono (hq5.trans hq4), h5⟩)⟩
  cover a := by
    classical
    rw [le_iff_forall_forces]
    intro q hq
    set a' := a.restrict (K.L \ free)
    have hq' : q ⊩ K.inK a' := (KData.inK_anti (KC.le_restrict a _)) hq
    have hok := KData.ok_of_forces hq'
    have haold : ∀ r n, (a.restrict (K.L \ free)).fin r n ≠ ∅ → r ∈ K.L \ free :=
      fun r n h => by
        by_contra hr
        exact h (if_neg hr)
    refine forces_of_dense fun q1 hq1 => ?_
    obtain ⟨q2, hq2, ix, hix, hent⟩ := D.exists_entries hold haold hq' hok.1.toFinset q1 hq1
    refine ⟨q2, hq2, forces_iSup_of (enc hold ix) (forces_iSup_of ix (forces_iSup_of rfl ?_))⟩
    refine forces_inf.2 ⟨forces_inf.2 ⟨forces_ofProp.2 fun r n h => ?_, hq'.mono (hq2.trans hq1)⟩,
      hent⟩
    exact hix (r, n) (Set.Finite.mem_toFinset _ |>.2 h) h

end SibData

end CoverOf

/-! ## `K` is ccc in the base extension (PROOF.md §4: 「`K` 仍 ccc，因为 `B*K` 是 ccc」) -/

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

/-- **§4: `K` is ccc in the `B` extension because `B * K` is ccc** (in the `C` extension).  The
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

/-! ## Names of colors have countable tree codes (PROOF.md §5「闭集有可数码」) -/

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
    · simp only [if_pos hc, BForm.val_not, BF.val_and]
      exact inf_compl_congr (inf_inf_congr (hraw _) (hraw _))
    · simp only [if_neg hc]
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
  haveI : Nonempty I := ⟨⟨0, fun _ k => k.elim0⟩⟩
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
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, T]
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
  haveI : Nonempty I := ⟨⟨0, 0, fun _ k => k.elim0⟩⟩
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
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, T]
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

/-! ## Lemma 5 -/

section Lemma5

/-- `K'` keeps a smaller retention set at each factor than `K`: same numbering and points. -/
structure Sub (K' K : KData Q) : Prop where
  L_eq : K'.L = K.L
  pt_eq : K'.pt = K.pt
  inA_le : ∀ r ξ, K'.inA r ξ ≤ K.inA r ξ

/-- `𝒜` (a name of a set of conditions with truth values) is a predense family of `K` deciding
`φ`: its members lie in `K`, every condition of `K` is compatible with a member, the members with
value `true` force `φ` and those with value `false` force `φᶜ` (a maximal antichain with truth
values; pairwise incompatibility is not needed). -/
structure Decides (K : KData Q) (𝒜 : KC × Bool → RO Q) (φ : RO (BK K)) : Prop where
  mem : ∀ a t, 𝒜 (a, t) ≤ K.inK a
  max : ∀ c, K.inK c ≤ ⨆ (a : KC) (t : Bool), 𝒜 (a, t) ⊓ K.inK (c ∪ a)
  pos : ∀ a, 𝒜 (a, true) ≤ kForces K a φ
  neg : ∀ a, 𝒜 (a, false) ≤ kForces K a φᶜ

variable {K' K : KData Q}

theorem Sub.ok_iff (h : Sub K' K) {a : KC} : K'.Ok a ↔ K.Ok a := by
  rw [KData.Ok, KData.Ok, h.L_eq]

theorem Sub.inK_le (h : Sub K' K) (a : KC) : K'.inK a ≤ K.inK a := by
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hok, ha⟩ := KData.forces_inK.1 hq
  refine KData.forces_inK.2 ⟨h.ok_iff.1 hok, fun r n ξ hξ => ?_⟩
  obtain ⟨h1, h2⟩ := ha r n ξ hξ
  refine ⟨h1.of_le (h.inA_le r ξ), fun ξ' hξ' hne => ?_⟩
  rw [← h.pt_eq]
  exact h2 ξ' hξ' hne

/-- Two conditions of `K'` compatible in `K` are compatible in `K'`. -/
theorem Sub.inK_union (h : Sub K' K) (a b : KC) :
    K'.inK a ⊓ K'.inK b ⊓ K.inK (a ∪ b) ≤ K'.inK (a ∪ b) := by
  rw [le_iff_forall_forces]
  intro q hq
  simp only [forces_inf] at hq
  obtain ⟨⟨ha, hb⟩, hab⟩ := hq
  obtain ⟨hoka, ha'⟩ := KData.forces_inK.1 ha
  obtain ⟨hokb, hb'⟩ := KData.forces_inK.1 hb
  obtain ⟨-, hab'⟩ := KData.forces_inK.1 hab
  refine KData.forces_inK.2 ⟨hoka.union hokb, fun r n ξ hξ => ?_⟩
  refine ⟨?_, fun ξ' hξ' hne => ?_⟩
  · rw [KC.union_fin, Finset.mem_union] at hξ
    exact hξ.elim (fun h => (ha' r n ξ h).1) (fun h => (hb' r n ξ h).1)
  · rw [h.pt_eq]
    exact (hab' r n ξ hξ).2 ξ' hξ' hne

/-- In the base extension: `c ⊩_K φ` iff `c` is incompatible with every member of the deciding
family with value `false`. -/
theorem Decides.forces_kForces_iff {𝒜 : KC × Bool → RO Q} {φ : RO (BK K)} (h : Decides K 𝒜 φ)
    {c : KC} {q : Q} (hc : q ⊩ K.inK c) :
    q ⊩ kForces K c φ ↔
      ∀ a, ∀ q' ≤ q, q' ⊩ 𝒜 (a, false) → ∀ q'' ≤ q', ¬ q'' ⊩ K.inK (c ∪ a) := by
  constructor
  · intro hq a q' hq' hA q'' hq'' hca
    have h1 : (⟨q'', c, hc.mono (hq''.trans hq')⟩ : BK K) ⊩ φ := hq q'' (hq''.trans hq') _
    have h2 : q'' ⊩ kForces K a φᶜ := (h.neg a (hA.mono hq''))
    have hai : q'' ⊩ K.inK a := (KData.inK_anti (KC.union_le_right c a)) hca
    have h3 : (⟨q'', a, hai⟩ : BK K) ⊩ φᶜ := h2 q'' le_rfl hai
    have z1 : (⟨q'', c ∪ a, hca⟩ : BK K) ⊩ φ := h1.mono ⟨le_rfl, KC.union_le_left c a⟩
    have z2 : (⟨q'', c ∪ a, hca⟩ : BK K) ⊩ φᶜ := h3.mono ⟨le_rfl, KC.union_le_right c a⟩
    exact forces_compl.1 z2 _ le_rfl z1
  · intro H q₁ hq₁ h₁
    refine forces_of_dense fun y hy => ?_
    obtain ⟨q₃, hq₃, a, h₃⟩ := forces_iSup.1 (h.max y.w y.ok) y.c le_rfl
    obtain ⟨q₄, hq₄, t, h₄⟩ := forces_iSup.1 h₃ q₃ le_rfl
    obtain ⟨hA, hca⟩ := forces_inf.1 h₄
    have hle : q₄ ≤ q := hq₄.trans (hq₃.trans (hy.1.trans hq₁))
    cases t with
    | false =>
      have hca' : q₄ ⊩ K.inK (c ∪ a) :=
        (KData.inK_anti (KC.le_union ((KC.union_le_left _ _).trans hy.2)
          (KC.union_le_right _ _))) hca
      exact (H a q₄ hle hA q₄ le_rfl hca').elim
    | true =>
      have hai : q₄ ⊩ K.inK a := (KData.inK_anti (KC.union_le_right y.w a)) hca
      have hpos : (⟨q₄, a, hai⟩ : BK K) ⊩ φ := h.pos a hA q₄ le_rfl hai
      exact ⟨⟨q₄, y.w ∪ a, hca⟩, ⟨hq₄.trans hq₃, KC.union_le_left _ _⟩,
        hpos.mono ⟨le_rfl, KC.union_le_right _ _⟩⟩

/-- **Lemma 5** (formula (10)).  `K'` keeps smaller retention sets than `K` (`Sub K' K`), and for
every box `σ` the same name `𝒜 σ` is a deciding family for `⟦F' meets σ⟧` in `K'` and for
`⟦F meets σ⟧` in `K`, with members in `K'`.  Then `P_a^{K'}(F') = P_a^K(F)` for `a ∈ K'`. -/
theorem lemma5 (hs : Sub K' K) {d : Finset ℕ} {M' : Stem → RO (BK K')} {M : Stem → RO (BK K)}
    (𝒜 : Stem → KC × Bool → RO Q) (h' : ∀ σ, Decides K' (𝒜 σ) (M' σ))
    (h : ∀ σ, Decides K (𝒜 σ) (M σ)) (a : KC) (x : ℕ → Bits Q) :
    K'.inK a ⊓ inPa K' d M' a x = K'.inK a ⊓ inPa K d M a x := by
  refine memB_congr_inf (fun σ => RO.ext_forces fun q => ?_) x
  simp only [forces_inf]
  refine and_congr_right fun hq => ?_
  have hqK : q ⊩ K.inK a := hs.inK_le a hq
  rw [(h' σ).forces_kForces_iff hq, (h σ).forces_kForces_iff hqK]
  refine forall_congr' fun b => forall_congr' fun q' => forall_congr' fun hq' =>
    forall_congr' fun hA => forall_congr' fun q'' => forall_congr' fun hq'' => ?_
  refine not_congr ⟨fun h1 => hs.inK_le _ h1, fun h1 => ?_⟩
  have hb : q'' ⊩ K'.inK b := ((h' σ).mem b false) (hA.mono hq'')
  exact hs.inK_union a b (forces_inf.2 ⟨forces_inf.2 ⟨hq.mono (hq''.trans hq'), hb⟩, h1⟩)

/-- `Decides` below a value `c` of the base (the deciding family is given below the condition
that decided it, e.g. `g_i|γ` in §5). -/
structure DecidesUnder (K : KData Q) (c : RO Q) (𝒜 : KC × Bool → RO Q) (φ : RO (BK K)) :
    Prop where
  mem : ∀ a t, c ⊓ 𝒜 (a, t) ≤ K.inK a
  max : ∀ x, c ⊓ K.inK x ≤ ⨆ (a : KC) (t : Bool), 𝒜 (a, t) ⊓ K.inK (x ∪ a)
  pos : ∀ a, c ⊓ 𝒜 (a, true) ≤ kForces K a φ
  neg : ∀ a, c ⊓ 𝒜 (a, false) ≤ kForces K a φᶜ

theorem Decides.under {K : KData Q} {𝒜 : KC × Bool → RO Q} {φ : RO (BK K)} (h : Decides K 𝒜 φ)
    (c : RO Q) : DecidesUnder K c 𝒜 φ :=
  ⟨fun a t => inf_le_right.trans (h.mem a t), fun x => inf_le_right.trans (h.max x),
    fun a => inf_le_right.trans (h.pos a), fun a => inf_le_right.trans (h.neg a)⟩

theorem DecidesUnder.forces_kForces_iff {c : RO Q} {𝒜 : KC × Bool → RO Q} {φ : RO (BK K)}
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

/-- **Lemma 5 below a condition**: as `lemma5`, with the deciding families given below `c`. -/
theorem lemma5_under (hs : Sub K' K) {d : Finset ℕ} {M' : Stem → RO (BK K')}
    {M : Stem → RO (BK K)} (c : RO Q) (𝒜 : Stem → KC × Bool → RO Q)
    (h' : ∀ σ, DecidesUnder K' c (𝒜 σ) (M' σ)) (h : ∀ σ, DecidesUnder K c (𝒜 σ) (M σ))
    (a : KC) (x : ℕ → Bits Q) :
    c ⊓ K'.inK a ⊓ inPa K' d M' a x = c ⊓ K'.inK a ⊓ inPa K d M a x := by
  refine memB_congr_inf (fun σ => RO.ext_forces fun q => ?_) x
  simp only [forces_inf]
  refine and_congr_right fun hq => ?_
  have hqK : q ⊩ K.inK a := hs.inK_le a hq.2
  rw [(h' σ).forces_kForces_iff hq.1 hq.2, (h σ).forces_kForces_iff hq.1 hqK]
  refine forall_congr' fun b => forall_congr' fun q' => forall_congr' fun hq' =>
    forall_congr' fun hA => forall_congr' fun q'' => forall_congr' fun hq'' => ?_
  refine not_congr ⟨fun h1 => hs.inK_le _ h1, fun h1 => ?_⟩
  have hb : q'' ⊩ K'.inK b :=
    ((h' σ).mem b false) (forces_inf.2 ⟨hq.1.mono (hq''.trans hq'), hA.mono hq''⟩)
  exact hs.inK_union a b
    (forces_inf.2 ⟨forces_inf.2 ⟨hq.2.mono (hq''.trans hq'), hb⟩, h1⟩)

end Lemma5

/-! # The clique products of the construction

`B = S[J]` over `C_γ` is represented by the concrete pairs `PB γ J = PJ γ γ J` (`repB`).  For an
`R` layer `β < γ` with `D_{<β} ⊆ J`, the map `(p, b) ↦ (p|β+1, b|<β)` (`projR`) is a projection to
`C_{β+1} * S_β` (`L1.PR β`), where the clique statements of the layer `β` live; the concrete clique
product `Kc` pulls its atoms back along it. -/

section Concrete

open L1

/-- `Word.empty` is the largest word. -/
@[reducible] def wordTop : OrderTop Word where
  top := Word.empty
  le_top _ := Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩

attribute [local instance] wordTop

/-- `⟦w ∈ S[J]⟧` in `C_γ`: `w` is legal and supported by `J`. -/
def legJ (γ : Th) (J : Set Node) (w : Word) : RO (C γ) :=
  RO.reg {p : C γ | p.val ∈ Sok γ w ∧ w.supp ⊆ J}

theorem supp_empty_subset (J : Set Node) : Word.empty.supp ⊆ J := by
  rintro n (⟨i, -, hi⟩ | ⟨k, hk⟩)
  · exact absurd rfl hi
  · exact absurd rfl hk

theorem legJ_top {γ : Th} {J : Set Node} : legJ γ J Word.empty = ⊤ :=
  eq_top_iff.2 fun p _ => RO.subset_reg ⟨L2.Sok_empty _ _, supp_empty_subset J⟩

/-- `S[J]` over `C_γ`. -/
def LJ (γ : Th) (J : Set Node) : TwoStep.LegalData (C γ) Word := ⟨legJ γ J, legJ_top⟩

/-- `C_γ * S[J]` as concrete pairs. -/
abbrev PB (γ : Th) (J : Set Node) : Type := PJ (γ : WithTop Th) γ J

variable {γ : Th} {J : Set Node}

theorem supp_of_forces_legJ {p : C γ} {w : Word} (h : p ⊩ legJ γ J w) : w.supp ⊆ J := by
  obtain ⟨_, -, t, ht, -⟩ := RO.mem_reg.1 h p le_rfl
  exact ht.2

/-- The pairs `PB γ J` represent `C_γ * S[J]`. -/
def repB (γ : Th) (J : Set Node) : TwoStep.PairRep (LJ γ J) (PB γ J) where
  c z := ⟨z.val.val.1, z.val.mem.1⟩
  w z := z.val.val.2
  ok z := RO.subset_reg ⟨z.val.mem.2, z.prop⟩
  le_iff _ _ := Iff.rfl
  exists_rep p s h := by
    obtain ⟨r, hr, t, ht, hrt⟩ := RO.mem_reg.1 h p le_rfl
    have hsok : r.val ∈ Sok γ s := L2.Sok_mono le_rfl (L2.Cle.of_le hrt) ht.1
    exact ⟨⟨⟨(r.val, s), r.mem, hsok⟩, ht.2⟩, hr, rfl⟩

/-- `⟦w ∈ S_γ⟧` in `C_γ` (as `legalRO γ γ` of `OCA/Lemma2.lean`). -/
def legS (γ : Th) (w : Word) : RO (C γ) := RO.reg {p : C γ | p.val ∈ Sok γ w}

theorem legS_top {γ : Th} : legS γ Word.empty = ⊤ :=
  eq_top_iff.2 fun p _ => RO.subset_reg (L2.Sok_empty _ _)

/-- `S_γ` over `C_γ`. -/
def LS (γ : Th) : TwoStep.LegalData (C γ) Word := ⟨legS γ, legS_top⟩

/-- `S[J]` is ccc in `V[H_γ]`, from the ccc of `S_γ` there (Lemma 2: `(LS γ).ICCC` is
`lemma2_ccc γ`) through Lemma 1. -/
theorem LJ_iccc (hS : (LS γ).ICCC) (hJ : J ⊆ Dlt γ) (hJd : DownClosed J) : (LJ γ J).ICCC := by
  intro A
  refine le_trans ?_ (hS A)
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hs, ha⟩ := forces_inf.1 hq
  have hsub : ∀ w, ∀ r ≤ q, r ⊩ A w → r ⊩ legJ γ J w := SName.forces_subset.1 hs
  refine forces_inf.2 ⟨SName.forces_subset.2 fun w r hr hA => ?_, ?_⟩
  · have h1 := hsub w r hr hA
    refine RO.mem_reg.2 fun r' hr' => ?_
    obtain ⟨r'', hr'', t, ht, hrt⟩ := RO.mem_reg.1 h1 r' hr'
    exact ⟨r'', hr'', t, ht.1, hrt⟩
  · refine forces_iInf.2 fun v => forces_iInf.2 fun w => forces_iInf.2 fun hvw =>
      forces_himp.2 fun r hr hAvw => forces_compl.2 fun r' hr' hc => ?_
    obtain ⟨hAv, hAw⟩ := forces_inf.1 hAvw
    have hvJ := supp_of_forces_legJ (hsub v r hr hAv)
    have hwJ := supp_of_forces_legJ (hsub w r hr hAw)
    have hcJ : r' ⊩ (LJ γ J).compat v w := by
      refine forces_of_dense fun r1 hr1 => ?_
      obtain ⟨r2, hr2, u, hu⟩ := forces_iSup.1 (hc.mono hr1) r1 le_rfl
      obtain ⟨r3, hr3, huv, hu'⟩ := forces_iSup.1 hu r2 le_rfl
      obtain ⟨r4, hr4, huw, hleg⟩ := forces_iSup.1 hu' r3 le_rfl
      obtain ⟨r5, hr5, t, ht, hrt⟩ := RO.mem_reg.1 hleg r4 le_rfl
      have hr5u : r5.val ∈ Sok γ u := L2.Sok_mono le_rfl (L2.Cle.of_le hrt) ht
      refine ⟨r5, hr5.trans (hr4.trans (hr3.trans hr2)), ?_⟩
      refine forces_iSup_of (u.restrict J) (forces_iSup_of (L1.restrict_le_of_supp huv hvJ)
        (forces_iSup_of (L1.restrict_le_of_supp huw hwJ) ?_))
      exact RO.subset_reg ⟨lemma1_restrict hJ hJd r5.mem hr5u, L1.supp_restrict_subset u J⟩
    have hanti := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 ha v) w) hvw
    exact hcJ.not_compl (forces_himp.1 hanti r' (hr'.trans hr) (hAvw.mono hr'))

/-! ## `D_{<α}` is downward closed -/

theorem pred_subset_Dlt' {ξ : Th} {n : Node} (hn : n ∈ D ξ) : n.pred ⊆ Dlt ξ := by
  have typeImage_sub : ∀ {ξ : Th} {j i : Dl}, Node.parent ξ j i ∈ D ξ → typeImage j ⊆ Dlt ξ := by
    intro ξ j i hn
    have hn' : Node.parent ξ j i ∈ layerNodes (Layers.Hs ξ) ξ := by
      rw [← Layers.spec_nodes]; exact hn
    unfold layerNodes at hn'
    split_ifs at hn' with h0 hT hR
    · obtain ⟨i', h'⟩ := hn'
      cases h'
    · obtain ⟨j', i', τ, h', hj, hinc⟩ := hn'
      cases h'
      have : typeImage j = Set.range τ.e := by
        unfold typeImage; rw [hj]
      rw [this, ← Layers.nodesBelow_Hs]
      exact hinc.2.2.1
    · obtain ⟨γ, j', i', k, h', -⟩ := hn'
      cases h'
    · exact hn'.elim
  have hn' : n ∈ layerNodes (Layers.Hs ξ) ξ := by
    rw [← Layers.spec_nodes]; exact hn
  unfold layerNodes at hn'
  split_ifs at hn' with h0 hT hR
  · obtain ⟨i, rfl⟩ := hn'
    simp [Node.pred]
  · obtain ⟨j, i, τ, rfl, -, -⟩ := hn'
    exact typeImage_sub hn
  · obtain ⟨γ, j, i, k, rfl, -, hγξ, hpar⟩ := hn'
    have hlt : γ < ξ := by rw [← hγξ]; exact Th.lt_succ γ
    rw [Layers.Hs_of_lt hlt] at hpar
    have hpD : Node.parent γ j i ∈ Dlt ξ := ⟨γ, Th.coe_lt_coe.2 hlt, hpar⟩
    intro m hm
    simp only [Node.pred, Set.mem_insert_iff] at hm
    rcases hm with rfl | hm
    · exact hpD
    · exact L2.Dlt_mono (Th.coe_le_coe.2 hlt.le) (typeImage_sub hpar hm)
  · exact hn'.elim

theorem Dlt_downClosed' (α : WithTop Th) : DownClosed (Dlt α) := by
  rintro n ⟨η, hη, hn⟩
  exact (pred_subset_Dlt' hn).trans (L2.Dlt_mono hη.le)

/-! ## The projection to `C_{β+1} * S_β` -/

variable {β : Th}

/-- `(p, b) ↦ (p|β+1, b|<β)`: from `C_γ * S[J]` to `C_{β+1} * S_β`. -/
def projR (hβγ : β < γ) (z : PB γ J) : L1.PR β :=
  ⟨(z.val.val.1.restrict β.succ, z.val.val.2.below β),
    restrict_mem_Cset z.val.mem.1 (Th.succ_le_of_coe_lt (Th.coe_lt_coe.2 hβγ)),
    L1.sok_below z.val.mem.2 (Th.coe_lt_coe.2 hβγ) (Th.lt_succ β).le⟩

theorem projR_val (hβγ : β < γ) (z : PB γ J) :
    (projR hβγ z).val = (z.val.val.1.restrict β.succ, z.val.val.2.below β) := rfl

/-- A word legal in `S_β` (under `q`) is legal in `S_γ` under any `p'` with the same prefixes. -/
theorem sok_up {β : Th} {γ' : WithTop Th} (hβγ : (β : WithTop Th) ≤ γ') {q p' : Cond} {v : Word}
    (hv : q ∈ Sok β v) (h : ∀ ρ : Th, ρ.IsR → ρ < β → p'.restrict ρ.succ = q.restrict ρ.succ) :
    p' ∈ Sok γ' v := by
  rw [L2.Sok_def] at hv ⊢
  obtain ⟨hF, hsupp, hR, hcl⟩ := hv
  refine ⟨hF, hsupp.trans (L2.Dlt_mono hβγ), hR, fun ρ hρR hργ hne => ?_⟩
  have hρβ : ρ < β := by
    obtain ⟨n, hn⟩ := L1.exists_mem_supp hne
    have hn' := L1.supp_restrict v _ hn
    have h1 := (L2.mem_Dlt_iff.1 (hsupp hn'.1)).1
    have h2 : n.layer = ρ := hn'.2
    rw [h2] at h1
    exact Th.coe_lt_coe.1 h1
  rw [h ρ hρR hρβ]
  exact hcl ρ hρR (Th.coe_lt_coe.2 hρβ) hne

/-- Words supported by `D_{<β}` are their own restriction below `β`. -/
theorem below_eq_self {v : Word} (hv : v.supp ⊆ Dlt β) : v.below β = v := by
  rw [L1.below_def]
  refine L1.restrict_eq_self fun n hn => ?_
  exact Th.coe_lt_coe.1 (L2.mem_Dlt_iff.1 (hv hn)).1

/-- `(p, b) ↦ (p|β+1, b|<β)` is a projection (Lemma 1: a strengthening of `b|<β` merges with `b`). -/
theorem projR_isProj (hβγ : β < γ) (hDJ : Dlt β ⊆ J) : L2.IsProj (projR (J := J) hβγ) where
  mono x y h := by
    have hc : Cle γ x.val.val.1 y.val.val.1 := ⟨x.val.mem.1, y.val.mem.1, h.1⟩
    exact ⟨(CLe.restrict (Th.succ_le_of_coe_lt (Th.coe_lt_coe.2 hβγ)) hc).2.2,
      L2.W.below_mono h.2 β⟩
  lift z y hy := by
    have hβγ' : ((β.succ : Th) : WithTop Th) ≤ (γ : WithTop Th) :=
      Th.succ_le_of_coe_lt (Th.coe_lt_coe.2 hβγ)
    have hqle : Cle β.succ y.val.1 (z.val.val.1.restrict β.succ) :=
      ⟨y.mem.1, (projR hβγ z).mem.1, hy.1⟩
    have hvle : y.val.2 ≤ z.val.val.2.below β := hy.2
    obtain ⟨hsp, hspq⟩ := L2.I.Cle_splice hβγ' z.val.mem.1 hqle
    have hp'C : Cond.splice y.val.1 z.val.val.1 β.succ ∈ Cs γ := hsp.1
    have hp'b : Cond.splice y.val.1 z.val.val.1 β.succ ∈ Sok γ z.val.val.2 :=
      L2.Sok_mono le_rfl hsp z.val.mem.2
    have hvD : y.val.2.supp ⊆ Dlt β := (L2.Sok_def.1 y.mem.2).2.1
    have hp'v : Cond.splice y.val.1 z.val.val.1 β.succ ∈ Sok γ y.val.2 :=
      sok_up (Th.coe_le_coe.2 hβγ.le) y.mem.2 fun ρ _ hρβ =>
        L2.Cond.restrict_splice (Th.succ_le_succ_iff.2 hρβ.le)
    have hvw : y.val.2 ≤ z.val.val.2.restrict (Dlt β) := by
      have e : z.val.val.2.restrict (Dlt β) = z.val.val.2.below β := by
        rw [L1.below_def]
        refine L1.restrict_congr fun n hn => ?_
        have hnγ := (L2.Sok_def.1 z.val.mem.2).2.1 hn
        rw [L2.mem_Dlt_iff] at hnγ
        rw [L2.mem_Dlt_iff]
        exact ⟨fun h => Th.coe_lt_coe.1 h.1, fun h => ⟨Th.coe_lt_coe.2 h, hnγ.2⟩⟩
      rw [e]
      exact hvle
    obtain ⟨hmerge, -, hm2⟩ := lemma1_reduction (L2.Dlt_mono (Th.coe_le_coe.2 hβγ.le))
      (Dlt_downClosed' β) hp'C hp'b hp'v hvD hvw
    have hsuppJ : (y.val.2.merge z.val.val.2).supp ⊆ J :=
      (L1.supp_merge _ _).trans (Set.union_subset (hvD.trans hDJ) z.prop)
    refine ⟨⟨⟨(Cond.splice y.val.1 z.val.val.1 β.succ, y.val.2.merge z.val.val.2), hp'C, hmerge⟩,
      hsuppJ⟩, ⟨hsp.2.2, hm2⟩, ⟨hspq.2.2, ?_⟩⟩
    show (y.val.2.merge z.val.val.2).below β ≤ y.val.2
    rw [L1.below_merge, below_eq_self hvD]
    have hvJ : y.val.2.supp ⊆ {n : Node | n.layer < β} := fun n hn =>
      Th.coe_lt_coe.1 (L2.mem_Dlt_iff.1 (hvD hn)).1
    refine L1.merge_le_left hvJ ?_
    rw [L1.below_def, L1.restrict_restrict, Set.inter_self, ← L1.below_def]
    exact hvle

/-! ## The concrete clique product -/

/-- The word of a condition `a` of the clique product with the factor nodes renamed by `ν`. -/
def KC.relab (L : Set Node) (ν : Node → Node) (a : KC) : Word :=
  ⟨fun _ => [], fun r' n => if h : ∃ r ∈ L, ν r = r' then a.fin (Classical.choose h) n else ∅⟩

theorem KC.relab_fin_of_mem {L : Set Node} {ν : Node → Node} (hν : Set.InjOn ν L) (a : KC)
    {r : Node} (hr : r ∈ L) (n : ℕ) : (a.relab L ν).fin (ν r) n = a.fin r n := by
  have h : ∃ r' ∈ L, ν r' = ν r := ⟨r, hr, rfl⟩
  show (if h : ∃ r' ∈ L, ν r' = ν r then a.fin (Classical.choose h) n else ∅) = a.fin r n
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  rw [hν hs.1 hr hs.2]

theorem KC.relab_fin_of_not {L : Set Node} {ν : Node → Node} (a : KC) {r' : Node}
    (h : ¬ ∃ r ∈ L, ν r = r') (n : ℕ) : (a.relab L ν).fin r' n = ∅ := by
  show (if h : ∃ r ∈ L, ν r = r' then a.fin (Classical.choose h) n else ∅) = ∅
  rw [dif_neg h]

/-- The clique product at the `R` layer `β` over `C_γ * S[J]` (PROOF.md (7)): the factors `(r, n)`,
`r ∈ L`, use the retention set `A_{ν r}` of the node `ν r` and the slots of the parent `t(r)`; all
atoms are pulled back from `C_{β+1} * S_β` along `projR`. -/
def Kc (hβγ : β < γ) (L : Set Node) (ν : Node → Node) : KData (PB γ J) where
  L := L
  inA r ξ := (BForm.meets (L2.pre (projR hβγ) (inAAtom β (ν r) ξ))).val ⊓
    (BForm.meets (L2.pre (projR hβγ) (filledAtom (Th.pred β) r.par ξ))).val
  pt t ξ := L2.preBits (projR hβγ) (slotBits (Th.pred β) t ξ)

variable {hβγ : β < γ} {L : Set Node} {ν : Node → Node}

theorem forces_Kc_inA (hπ : L2.IsProj (projR (J := J) hβγ)) {z : PB γ J} {r : Node} {ξ : Om1} :
    z ⊩ (Kc hβγ L ν).inA r ξ ↔ projR hβγ z ⊩ (BForm.meets (inAAtom β (ν r) ξ)).val ∧
      projR hβγ z ⊩ (BForm.meets (filledAtom (Th.pred β) r.par ξ)).val := by
  show z ⊩ (BForm.meets _).val ⊓ (BForm.meets _).val ↔ _
  rw [forces_inf, ← L2.pull_meets hπ, ← L2.pull_meets hπ]
  rfl

theorem forces_Kc_adj (hπ : L2.IsProj (projR (J := J) hβγ)) {z : PB γ J} {t : Node} {ξ ξ' : Om1} :
    z ⊩ (adjF ((Kc hβγ L ν).pt t ξ) ((Kc hβγ L ν).pt t ξ')).val ↔
      projR hβγ z ⊩ (adjF (slotBits (Th.pred β) t ξ) (slotBits (Th.pred β) t ξ')).val := by
  show z ⊩ (adjF (L2.preBits _ _) (L2.preBits _ _)).val ↔ _
  rw [← L2.preF_adjF, L2.val_preF hπ]
  rfl

/-- The clique requirements of `Kc` are the clique statements at the layer `β`. -/
theorem forces_Kc_cliq (hπ : L2.IsProj (projR (J := J) hβγ))
    (hpar : ∀ r ∈ L, (ν r).par = r.par) {z : PB γ J} {a : KC} (ha : a.supp ⊆ L) :
    z ⊩ (Kc hβγ L ν).cliq a ↔ ∀ r ∈ L, ∀ n, CliqueAt β (projR hβγ z) (ν r) (a.fin r n) := by
  rw [KData.forces_cliq]
  constructor
  · intro h r hr n
    refine ⟨fun ξ hξ => ?_, fun ξ hξ ξ' hξ' hne => ?_⟩
    · have := (forces_Kc_inA hπ).1 (h r n ξ hξ).1
      rw [hpar r hr]
      exact this
    · have := (forces_Kc_adj hπ).1 ((h r n ξ hξ).2 ξ' hξ' hne)
      rw [hpar r hr]
      exact this
  · intro h r n ξ hξ
    have hr : r ∈ L := ha ⟨n, Finset.ne_empty_of_mem hξ⟩
    have hc := h r hr n
    obtain ⟨h1, h2⟩ := hc.1 ξ hξ
    rw [hpar r hr] at h2
    refine ⟨(forces_Kc_inA hπ).2 ⟨h1, h2⟩, fun ξ' hξ' hne => ?_⟩
    have h3 := hc.2 ξ hξ ξ' hξ' hne
    rw [hpar r hr] at h3
    exact (forces_Kc_adj hπ).2 h3

/-- `z ⊩ a ∈ Kc` is the clique statement of the renamed word at the layer `β` (and `a` finite on
`L`). -/
theorem forces_Kc_inK (hπ : L2.IsProj (projR (J := J) hβγ)) (hν : Set.InjOn ν L)
    (hpar : ∀ r ∈ L, (ν r).par = r.par) (hLD : ν '' L ⊆ D β) {z : PB γ J} {a : KC} :
    z ⊩ (Kc hβγ L ν).inK a ↔ (Kc (J := J) hβγ L ν).Ok a ∧
      projR hβγ z ⊩ cliqueRO spec (cliqueVal spec) β (a.relab L ν) := by
  constructor
  · intro h
    have hok := KData.ok_of_forces h
    rw [KData.inK_of_ok hok, forces_Kc_cliq hπ hpar hok.2] at h
    refine ⟨hok, L1.forces_cliqueRO.2 fun r' n _ => ?_⟩
    by_cases hr' : ∃ r ∈ L, ν r = r'
    · obtain ⟨r, hr, rfl⟩ := hr'
      rw [KC.relab_fin_of_mem hν a hr]
      exact h r hr n
    · rw [KC.relab_fin_of_not a hr']
      exact CliqueAt.empty
  · rintro ⟨hok, h⟩
    rw [KData.inK_of_ok hok, forces_Kc_cliq hπ hpar hok.2]
    intro r hr n
    have hl : (ν r).layer = β := layer_of_mem_spec_nodes (hLD ⟨r, hr, rfl⟩)
    have := L1.forces_cliqueRO.1 h (ν r) n hl
    rwa [KC.relab_fin_of_mem hν a hr] at this

theorem KC.relab_supp (L : Set Node) (ν : Node → Node) (a : KC) :
    (a.relab L ν).supp ⊆ ν '' L := by
  rintro r' (⟨i, -, hi⟩ | ⟨n, hn⟩)
  · exact absurd rfl hi
  · by_contra h
    apply hn
    refine KC.relab_fin_of_not a (fun ⟨r, hr, hrr⟩ => h ⟨r, hr, hrr⟩) n

theorem KC.relab_Fin {L : Set Node} {ν : Node → Node} (hν : Set.InjOn ν L) {a : KC}
    (ha : a.Fin) (haL : a.supp ⊆ L) : (a.relab L ν).Fin := by
  refine ⟨by simp [KC.relab], ?_⟩
  refine (ha.image fun rn => (ν rn.1, rn.2)).subset fun rn h => ?_
  by_cases hr : ∃ r ∈ L, ν r = rn.1
  · obtain ⟨r, hr, hrr⟩ := hr
    refine ⟨(r, rn.2), ?_, ?_⟩
    swap
    · show (ν r, rn.2) = rn
      rw [hrr]
    show a.fin r rn.2 ≠ ∅
    have h' : (a.relab L ν).fin (ν r) rn.2 ≠ ∅ := by rw [hrr]; exact h
    rwa [KC.relab_fin_of_mem hν a hr] at h'
  · exact (h (KC.relab_fin_of_not a hr rn.2)).elim

/-- **§4: `Kc` is ccc in the `B` extension** (because `B * K = S[J ∪ ν L]` is ccc over `C_γ`). -/
theorem Kc_iccc (hS : (LS γ).ICCC) (hβR : β.IsR) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
    (hν : Set.InjOn ν L) (hpar : ∀ r ∈ L, (ν r).par = r.par) (hLD : ν '' L ⊆ D β)
    (hdisj : Disjoint J (ν '' L)) (hJL : J ∪ ν '' L ⊆ Dlt γ) (hJLd : DownClosed (J ∪ ν '' L)) :
    (Kc (J := J) hβγ L ν).toData.ICCC := by
  classical
  have hπ := projR_isProj (J := J) hβγ hDJ
  let join : Word → KC → Word := fun b a => b.merge (a.relab L ν)
  let projK : Word → KC := fun u => ⟨fun r n => if r ∈ L then u.fin (ν r) n else ∅⟩
  refine iccc_of_ccc₂ (repB γ J) (legJ γ (J ∪ ν '' L)) (LJ_iccc hS hJL hJLd) join projK ?_ ?_ ?_
  · -- `projK` recovers the condition
    intro z a hz
    have hok := KData.ok_of_forces hz
    refine KC.ext (funext fun r => funext fun n => ?_)
    show (if r ∈ L then (z.val.val.2.merge (a.relab L ν)).fin (ν r) n else ∅) = a.fin r n
    by_cases hr : r ∈ L
    · rw [if_pos hr, L1.merge_fin, KC.relab_fin_of_mem hν a hr,
        L1.fin_empty_of_not_mem (fun h => Set.disjoint_left.1 hdisj (z.prop h) ⟨r, hr, rfl⟩),
        Finset.empty_union]
    · rw [if_neg hr]
      by_contra hne
      exact hr (hok.2 ⟨n, Ne.symm hne⟩)
  · -- a pair forcing `a ∈ K` makes the joined word legal
    intro z a hz
    obtain ⟨hok, hcl⟩ := (forces_Kc_inK hπ hν hpar hLD).1 hz
    have hrelL := KC.relab_supp L ν a
    have hw : (join z.val.val.2 a).supp ⊆ J ∪ ν '' L :=
      (L1.supp_merge _ _).trans (Set.union_subset_union z.prop hrelL)
    refine RO.subset_reg ⟨?_, hw⟩
    have hF : (join z.val.val.2 a).Fin := L1.fin_merge z.val.mem.2.1 (KC.relab_Fin hν hok.1 hok.2)
    show z.val.val.1 ∈ Sok γ (z.val.val.2.merge (a.relab L ν))
    rw [lemma1_decomp_R hβR hJd hLD z.val.mem.1 hF hw, L1.merge_restrict_left z.prop hrelL hdisj,
      L1.merge_restrict_right z.prop hrelL hdisj]
    refine ⟨z.val.mem.2, fun _ => ⟨Th.coe_lt_coe.2 hβγ, ?_⟩⟩
    exact mem_cliqueVal_of hβR (projR hβγ z).mem hcl
  · -- compatibility of joined words gives compatibility in `K`
    intro c y y' a a' hya hya' hc
    have hoka := KData.ok_of_forces hya
    have hoka' := KData.ok_of_forces hya'
    obtain ⟨c₁, hc₁, t, h1⟩ := forces_iSup.1 hc c le_rfl
    obtain ⟨c₂, hc₂, htu, h2⟩ := forces_iSup.1 h1 c₁ le_rfl
    obtain ⟨c₃, hc₃, htv, h3⟩ := forces_iSup.1 h2 c₂ le_rfl
    obtain ⟨c₄, hc₄, t', ht', hc₄t'⟩ := RO.mem_reg.1 h3 c₃ le_rfl
    have hsok : c₄.val ∈ Sok γ t := L2.Sok_mono le_rfl (L2.Cle.of_le hc₄t') ht'.1
    have htsupp : t.supp ⊆ J ∪ ν '' L := ht'.2
    have hdec := (lemma1_decomp_R hβR hJd hLD c₄.mem hsok.1 htsupp).1 hsok
    let z : PB γ J := ⟨⟨(c₄.val, t.restrict J), c₄.mem, hdec.1⟩, L1.supp_restrict_subset t J⟩
    have hrelL := KC.relab_supp L ν a
    have hrelL' := KC.relab_supp L ν a'
    refine ⟨z, hc₄.trans (hc₃.trans (hc₂.trans hc₁)), ?_, ?_, ?_⟩
    · show t.restrict J ≤ y.val.val.2
      have htu' : t ≤ y.val.val.2.merge (a.relab L ν) := htu
      have := L1.restrict_mono (J := J) htu'
      rwa [L1.merge_restrict_left y.prop hrelL hdisj] at this
    · show t.restrict J ≤ y'.val.val.2
      have htv' : t ≤ y'.val.val.2.merge (a'.relab L ν) := htv
      have := L1.restrict_mono (J := J) htv'
      rwa [L1.merge_restrict_left y'.prop hrelL' hdisj] at this
    · -- the clique statement for `a ∪ a'` is part of that of `t`
      have hsubfin : ∀ r ∈ L, ∀ n, (a ∪ a').fin r n ⊆ (t.restrict (ν '' L)).fin (ν r) n := by
        intro r hr n ξ hξ
        rw [KC.union_fin, Finset.mem_union] at hξ
        rw [L1.restrict_fin, if_pos ⟨r, hr, rfl⟩]
        rcases hξ with hξ | hξ
        · have h' : ξ ∈ (y.val.val.2.merge (a.relab L ν)).fin (ν r) n := by
            rw [L1.merge_fin, KC.relab_fin_of_mem hν a hr]
            exact Finset.mem_union_right _ hξ
          exact htu.2 _ _ h'
        · have h' : ξ ∈ (y'.val.val.2.merge (a'.relab L ν)).fin (ν r) n := by
            rw [L1.merge_fin, KC.relab_fin_of_mem hν a' hr]
            exact Finset.mem_union_right _ hξ
          exact htv.2 _ _ h'
      have hokU : (Kc (J := J) hβγ L ν).Ok (a ∪ a') := hoka.union hoka'
      refine (forces_Kc_inK hπ hν hpar hLD).2 ⟨hokU, L1.forces_cliqueRO.2 fun r' n hr'l => ?_⟩
      by_cases hr' : ∃ r ∈ L, ν r = r'
      · obtain ⟨r, hr, rfl⟩ := hr'
        rw [KC.relab_fin_of_mem hν _ hr]
        by_cases hne : t.restrict (ν '' L) = Word.empty
        · have hsub := hsubfin r hr n
          rw [hne] at hsub
          rw [Finset.subset_empty.1 hsub]
          exact CliqueAt.empty
        · obtain ⟨-, hcv⟩ := hdec.2 hne
          obtain ⟨hm, hfc⟩ := exists_of_mem_cliqueVal hβR hcv
          have heq : (⟨_, hm⟩ : L1.PR β) = projR hβγ z := L1.PT.ext' rfl
          rw [heq] at hfc
          exact (L1.forces_cliqueRO.1 hfc (ν r) n hr'l).subset (hsubfin r hr n)
      · rw [KC.relab_fin_of_not _ hr']
        exact CliqueAt.empty

/-! ## Generic cliques of `S[J]` and the covers of §4 -/

/-- The word with the single finite set `c` at the factor `(s, k)`. -/
def singleW (s' : Node) (k : ℕ) (c : Finset Om1) : Word :=
  ⟨fun _ => [], fun r n => if r = s' ∧ n = k then c else ∅⟩

theorem singleW_supp (s' : Node) (k : ℕ) (c : Finset Om1) : (singleW s' k c).supp ⊆ {s'} := by
  rintro r (⟨i, -, hi⟩ | ⟨n, hn⟩)
  · exact absurd rfl hi
  · by_contra h
    exact hn (by simp [singleW, show r ≠ s' from h])

theorem singleW_Fin (s' : Node) (k : ℕ) (c : Finset Om1) : (singleW s' k c).Fin := by
  refine ⟨by simp [singleW], (Set.finite_singleton (s', k)).subset fun rn h => ?_⟩
  by_contra hne
  apply h
  show (if rn.1 = s' ∧ rn.2 = k then c else ∅) = ∅
  rw [if_neg fun h' => hne (Prod.ext h'.1 h'.2)]

/-- Adding to a legal word a set at a fresh factor `(s', k)` of the `R` layer `β` keeps it legal as
soon as `(p|β+1, b|<β)` forces the set to be a clique (the definition of `S`, §2.1/§2.4). -/
theorem sok_add_factor (hβR : β.IsR) (hβγ : β < γ) {p : Cond} (hp : p ∈ Cs γ) {b : Word}
    (hb : p ∈ Sok γ b) {s' : Node} (hs'D : s' ∈ D β) {k : ℕ} (hk : b.fin s' k = ∅)
    {c : Finset Om1}
    (hcl : ∀ hm, CliqueAt β (⟨(p.restrict β.succ, b.below β), hm⟩ : L1.PR β) s' c) :
    p ∈ Sok γ ((singleW s' k c).merge b) := by
  have hs'l : s'.layer = β := layer_of_mem_spec_nodes hs'D
  obtain ⟨γ', j', i', k', hs'eq, -, -, -⟩ := Layers.mem_D_R hβR hs'D
  have hs'R : s'.IsRNode := by rw [hs'eq]; trivial
  have hb0 := hb
  rw [L2.Sok_iff le_rfl hp] at hb ⊢
  obtain ⟨hF, hsupp, hR, -⟩ := hb
  have hbelow : ((singleW s' k c).merge b).below β = b.below β := by
    rw [L1.below_merge, L1.below_def (singleW s' k c),
      L1.restrict_eq_empty fun n hn hnl => ?_, L1.merge_empty_left]
    have : n = s' := singleW_supp s' k c hn
    subst this
    exact (lt_irrefl β) (hs'l ▸ hnl)
  refine ⟨L1.fin_merge (singleW_Fin s' k c) hF, (L1.supp_merge _ _).trans
    (Set.union_subset ((singleW_supp s' k c).trans (Set.singleton_subset_iff.2
      ⟨β, Th.coe_lt_coe.2 hβγ, hs'D⟩)) hsupp), fun r n hrn => ?_, fun ρ hρR hργ _ hmem => ?_⟩
  · rw [L1.merge_fin] at hrn
    by_cases h : r = s' ∧ n = k
    · rw [h.1]; exact hs'R
    · have : (singleW s' k c).fin r n = ∅ := if_neg h
      rw [this, Finset.empty_union] at hrn
      exact hR r n hrn
  · refine L1.forces_cliqueRO.2 fun r n hrl => ?_
    rw [L1.merge_fin]
    by_cases h : r = s' ∧ n = k
    · obtain ⟨rfl, rfl⟩ := h
      have hρβ : ρ = β := hrl.symm.trans hs'l
      subst hρβ
      have hsingle : (singleW r n c).fin r n = c := if_pos ⟨rfl, rfl⟩
      rw [hsingle, hk, Finset.union_empty]
      have hm' : (p.restrict ρ.succ, b.below ρ) ∈ PSet spec (cliqueVal spec) ρ.succ ρ := by
        rw [← hbelow]; exact hmem
      have heq : (⟨_, hmem⟩ : L1.PR ρ) = ⟨_, hm'⟩ := L1.PT.ext' (Prod.ext rfl hbelow)
      rw [heq]
      exact hcl hm'
    · have hs0 : (singleW s' k c).fin r n = ∅ := if_neg h
      rw [hs0, Finset.empty_union]
      by_cases hbe : b.fin r n = ∅
      · rw [hbe]; exact CliqueAt.empty
      · obtain ⟨hm, hf⟩ := L1.sok_get hb0 hρR hργ (L1.atLayer_ne_of_fin hrl hbe)
        refine (L1.forces_cliqueRO.1 hf r n hrl).mono ?_
        exact ⟨le_rfl, L2.W.below_mono (L1.merge_le_right _ _) ρ⟩

/-- `⟦ξ ∈` the `k`-th generic clique of the node `s'`⟧ in `C_γ * S[J]`. -/
def genCl (s' : Node) (k : ℕ) (ξ : Om1) : RO (PB γ J) :=
  (BForm.meets {z : PB γ J | ξ ∈ z.val.val.2.fin s' k}).val

theorem forces_genCl_iff {s' : Node} {k : ℕ} {ξ : Om1} {z : PB γ J} :
    z ⊩ genCl s' k ξ ↔ ∀ z₁ ≤ z, ∃ z₂ ≤ z₁, ξ ∈ z₂.val.val.2.fin s' k := by
  rw [genCl, BForm.val_meets, forces_iSup_ι]
  refine forall₂_congr fun z₁ _ => ⟨fun ⟨z₂, hz₂, a, ha, hz₂a⟩ => ⟨z₂, hz₂, hz₂a.2.2 _ _ ha⟩,
    fun ⟨z₂, hz₂, h⟩ => ⟨z₂, hz₂, z₂, h, le_rfl⟩⟩

/-- The generic cliques of `S[J]` are cliques of points. -/
theorem genCl_clique (hβR : β.IsR) (hDJ : Dlt β ⊆ J) {s' : Node} (hs'D : s' ∈ D β) (k : ℕ)
    {ξ ξ' : Om1} (hne : ξ ≠ ξ') {t : Node} (ht : s'.par = t) :
    genCl (J := J) s' k ξ ⊓ genCl s' k ξ' ≤
      (adjF ((Kc hβγ L ν).pt t ξ) ((Kc hβγ L ν).pt t ξ')).val := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  have hs'l : s'.layer = β := layer_of_mem_spec_nodes hs'D
  rw [le_iff_forall_forces]
  intro z hz
  obtain ⟨h1, h2⟩ := forces_inf.1 hz
  refine forces_of_dense fun z₁ hz₁ => ?_
  obtain ⟨z₂, hz₂, hξ⟩ := forces_genCl_iff.1 h1 z₁ hz₁
  obtain ⟨z₃, hz₃, hξ'⟩ := forces_genCl_iff.1 h2 z₂ (hz₂.trans hz₁)
  have hξ3 : ξ ∈ z₃.val.val.2.fin s' k := hz₃.2.2 _ _ hξ
  obtain ⟨hm, hf⟩ := L1.sok_get z₃.val.mem.2 hβR (Th.coe_lt_coe.2 hβγ)
    (L1.atLayer_ne_of_fin hs'l (Finset.ne_empty_of_mem hξ3))
  have heq : (⟨_, hm⟩ : L1.PR β) = projR hβγ z₃ := L1.PT.ext' rfl
  rw [heq] at hf
  have := (L1.forces_cliqueRO.1 hf s' k hs'l).2 ξ hξ3 ξ' hξ' hne
  rw [ht] at this
  exact ⟨z₃, hz₃.trans hz₂, (forces_Kc_adj hπ).2 this⟩

/-- **§4, the cover by generic cliques of siblings (concrete).**  For nodes `r ∈ old` with a
sibling `s r ∈ J` (same parent, in `D(β)`) and names `bnd r` of heights from which the retention set
`A_{ν r}` is contained in that of the sibling, the generic cliques of the siblings form `SibData`. -/
def sibData (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (old : Set Node) (s' : Node → Node)
    (hs : ∀ r ∈ old, s' r ∈ J ∧ s' r ∈ D β ∧ (s' r).par = r.par)
    (bnd : Node → EName Om1 (PB γ J))
    (hagree : ∀ r ∈ old, ∀ β₀ ξ, β₀ ≤ ξ → (bnd r).val β₀ ⊓ (Kc hβγ L ν).inA r ξ ≤
      (BForm.meets (L2.pre (projR hβγ) (inAAtom β (s' r) ξ))).val) :
    SibData (Kc (J := J) hβγ L ν) old where
  Gs r k ξ := if r ∈ old then genCl (s' r) k ξ else ⊥
  bnd := bnd
  clique r k ξ ξ' hne := by
    by_cases hr : r ∈ old
    · simp only [if_pos hr]
      exact genCl_clique hβR hDJ (hs r hr).2.1 k hne (hs r hr).2.2
    · simp only [if_neg hr, bot_inf_eq, bot_le]
  cover r hr c β₀ hβ₀ := by
    classical
    have hπ := projR_isProj (J := J) hβγ hDJ
    obtain ⟨hsJ, hsD, hspar⟩ := hs r hr
    rw [le_iff_forall_forces]
    intro z hz
    obtain ⟨⟨hb, hA⟩, hadj⟩ := forces_inf.1 hz |>.imp_left forces_inf.1
    -- the clique statement for `c` at the sibling, at `projR z`
    have hcl : CliqueAt β (projR hβγ z) (s' r) c := by
      refine ⟨fun ξ hξ => ?_, fun ξ hξ ξ' hξ' hne => ?_⟩
      · have hAξ := forces_iInf.1 (forces_iInf.1 hA ξ) hξ
        have h1 := hagree r hr β₀ ξ (hβ₀ ξ hξ) (forces_inf.2 ⟨hb, hAξ⟩)
        rw [← L2.pull_meets hπ] at h1
        have h2 := ((forces_Kc_inA hπ).1 hAξ).2
        rw [← hspar] at h2
        exact ⟨h1, h2⟩
      · have h3 := (forces_Kc_adj hπ).1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1
          (forces_iInf.1 (forces_iInf.1 hadj ξ) hξ) ξ') hξ') hne)
        rw [← hspar] at h3
        exact h3
    refine forces_of_dense fun z₁ hz₁ => ?_
    have hcl₁ : CliqueAt β (projR hβγ z₁) (s' r) c := hcl.mono (hπ.mono hz₁)
    -- a fresh copy `k` of the sibling's factors
    have hfin : {n : ℕ | z₁.val.val.2.fin (s' r) n ≠ ∅}.Finite :=
      (z₁.val.mem.2.1.2.preimage (f := fun n => (s' r, n)) fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
    obtain ⟨k, -, hk⟩ := ((Set.infinite_univ (α := ℕ)).diff hfin).nonempty
    have hk' : z₁.val.val.2.fin (s' r) k = ∅ := not_not.1 hk
    have hsok := sok_add_factor hβR hβγ z₁.val.mem.1 z₁.val.mem.2 hsD hk'
      (c := c) fun hm => by
        have heq : (⟨_, hm⟩ : L1.PR β) = projR hβγ z₁ := L1.PT.ext' rfl
        rw [heq]; exact hcl₁
    let z₂ : PB γ J := ⟨⟨(z₁.val.val.1, (singleW (s' r) k c).merge z₁.val.val.2),
      z₁.val.mem.1, hsok⟩, (L1.supp_merge _ _).trans (Set.union_subset
        ((singleW_supp _ _ _).trans (Set.singleton_subset_iff.2 hsJ)) z₁.prop)⟩
    have hz₂ : z₂ ≤ z₁ := ⟨le_rfl, L1.merge_le_right _ _⟩
    refine ⟨z₂, hz₂, forces_iSup_of k (forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => ?_)⟩
    show z₂ ⊩ if r ∈ old then genCl (s' r) k ξ else ⊥
    rw [if_pos hr]
    refine forces_genCl_iff.2 fun z₃ hz₃ => ⟨z₃, le_rfl, hz₃.2.2 _ _ ?_⟩
    show ξ ∈ ((singleW (s' r) k c).merge z₁.val.val.2).fin (s' r) k
    rw [L1.merge_fin]
    exact Finset.mem_union_left _ (by simp [singleW, hξ])

/-! ## The bound from which siblings agree, as a name -/

/-- `p` lists `r₁`, `r₂` at the layer `β` with height `β₀`, and in every stronger condition their
strings agree from `β₀` on. -/
def AgreeFrom (β : Th) (r₁ r₂ : Node) (p : Cond) (β₀ : Om1) : Prop :=
  r₁ ∈ (p β).r.nodes ∧ r₂ ∈ (p β).r.nodes ∧ (p β).r.height = β₀ ∧
    ∀ q', Cle γ q' p → ∀ ζ, β₀ ≤ ζ → ζ < (q' β).r.height → (q' β).r.str r₁ ζ = (q' β).r.str r₂ ζ

/-- The name of a height from which `A_{r₁}` and `A_{r₂}` agree (`r₁`, `r₂` siblings at `β`). -/
def agreeName (β : Th) (r₁ r₂ : Node) : Om1 → RO (PB γ J) :=
  fun β₀ => (BForm.meets {z : PB γ J | AgreeFrom (γ := γ) β r₁ r₂ z.val.val.1 β₀}).val

theorem agreeName_top (hβR : β.IsR) (hβγ : β < γ) {r₁ r₂ : Node} (h₁ : r₁ ∈ D β)
    (h₂ : r₂ ∈ D β) (hpar : r₁.par = r₂.par) : ⨆ β₀, agreeName (J := J) (γ := γ) β r₁ r₂ β₀ = ⊤ := by
  refine eq_top_iff_forall_forces.2 fun z => forces_of_dense fun z₁ _ => ?_
  obtain ⟨q, hq, hqz, hq1, hq2, hq3⟩ := Layers.R.modBounded hβR (Th.coe_lt_coe.2 hβγ)
    z₁.val.mem.1 h₁ h₂ hpar
  let z₂ : PB γ J := ⟨⟨(q, z₁.val.val.2), hq, L2.Sok_mono le_rfl hqz z₁.val.mem.2⟩, z₁.prop⟩
  refine ⟨z₂, ⟨hqz.2.2, le_rfl⟩, forces_iSup_of (q β).r.height ?_⟩
  exact forces_iSup_ι.2 fun z₃ hz₃ => ⟨z₃, le_rfl, z₂, ⟨hq1, hq2, rfl, hq3⟩, hz₃⟩

/-- The bound as a name of an element of `ω₁` (a disjoint refinement of `agreeName`). -/
def bndName (hβR : β.IsR) (hβγ : β < γ) {r₁ r₂ : Node} (h₁ : r₁ ∈ D β) (h₂ : r₂ ∈ D β)
    (hpar : r₁.par = r₂.par) : EName Om1 (PB γ J) where
  val := disjointRefine (agreeName β r₁ r₂)
  disj := disjointRefine_disj _
  cover := eq_top_iff.2 ((agreeName_top hβR hβγ h₁ h₂ hpar).ge.trans (le_iSup_disjointRefine _))

/-- From the bound on, membership in `A_{r₁}` gives membership in `A_{r₂}` (and the slot stays
nonempty). -/
theorem bndName_agree (hβR : β.IsR) (hDJ : Dlt β ⊆ J) {r₁ r₂ : Node} (h₁ : r₁ ∈ D β)
    (h₂ : r₂ ∈ D β) (hpar : r₁.par = r₂.par) {β₀ ξ : Om1} (hβ₀ : β₀ ≤ ξ) :
    (bndName (J := J) hβR hβγ h₁ h₂ hpar).val β₀ ⊓
        (BForm.meets (L2.pre (projR (J := J) hβγ) (inAAtom β r₁ ξ))).val ≤
      (BForm.meets (L2.pre (projR (J := J) hβγ) (inAAtom β r₂ ξ))).val := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  have hβs : (β : WithTop Th) < (β.succ : WithTop Th) := Th.coe_lt_coe.2 (Th.lt_succ β)
  rw [le_iff_forall_forces]
  intro z hz
  obtain ⟨hb, hA⟩ := forces_inf.1 hz
  have hb' : z ⊩ agreeName β r₁ r₂ β₀ := hb.of_le (disjointRefine_le _ _)
  rw [BForm.val_meets, forces_iSup_ι]
  intro z₁ hz₁
  obtain ⟨z₂, hz₂, g, hg, hz₂g⟩ := forces_iSup_ι.1 hb' z₁ hz₁
  obtain ⟨z₃, hz₃, a, ha, hz₃a⟩ := forces_iSup_ι.1 (hA.mono (hz₂.trans hz₁)) z₂ le_rfl
  obtain ⟨a', ha', hpa'⟩ := ha
  -- the `R` datum of `z₃` at `β`
  have hcle_a : Cle (β.succ : WithTop Th) (z₃.val.val.1.restrict β.succ) a'.val.1 :=
    ⟨(projR hβγ z₃).mem.1, a'.mem.1, ((hπ.mono hz₃a).trans hpa').1⟩
  have hext_a := Layers.R.ext_of_cle hβR hβs hcle_a
  rw [L2.Cond.restrict_lt' _ (Th.lt_succ β)] at hext_a
  have hcle_g : Cle γ z₃.val.val.1 g.val.val.1 := ⟨z₃.val.mem.1, g.val.mem.1, (hz₃.trans hz₂g).1⟩
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg
  have hext_g := Layers.R.ext_of_cle hβR (Th.coe_lt_coe.2 hβγ) hcle_g
  obtain ⟨ha1, ha2, ha3⟩ := ha'
  have ha1' : r₁ ∈ (a'.val.1 β).r.nodes := ha1
  have hξa : ξ < (a'.val.1 β).r.height := ha2
  have hstr : (z₃.val.val.1 β).r.str r₁ ξ = true := by
    rw [hext_a.str r₁ ha1' ξ hξa]; exact ha3
  have hξz : ξ < (z₃.val.val.1 β).r.height := lt_of_lt_of_le hξa hext_a.height
  have hagree := hg4 z₃.val.val.1 hcle_g ξ hβ₀ hξz
  refine ⟨z₃, hz₃.trans hz₂, z₃, ⟨projR hβγ z₃, ?_, le_rfl⟩, le_rfl⟩
  show r₂ ∈ ((z₃.val.val.1.restrict β.succ) β).r.nodes ∧
    ξ < ((z₃.val.val.1.restrict β.succ) β).r.height ∧
      ((z₃.val.val.1.restrict β.succ) β).r.str r₂ ξ = true
  rw [L2.Cond.restrict_lt' _ (Th.lt_succ β)]
  exact ⟨hext_g.nodes hg2, hξz, hagree ▸ hstr⟩

/-! ## The two covers of §4 for the concrete clique products -/

/-- **§4 (B extension): the part of `K` on the nodes with an old sibling is a countable union of
pairwise compatible families.**  `L ∖ free` is countable, each `r ∈ L ∖ free` has a sibling
`s' r ∈ J` (an `R` node of the layer `β` with the same parent) — its generic cliques lie in the `B`
generic — and `ν r` has the parent of `r`. -/
theorem Kc_isCover_old (hβR : β.IsR) (hDJ : Dlt β ⊆ J) {free : Set Node}
    (hold : (L \ free).Countable) (s' : Node → Node)
    (hs : ∀ r ∈ L \ free, s' r ∈ J ∧ s' r ∈ D β ∧ (s' r).par = r.par)
    (hνD : ∀ r ∈ L, ν r ∈ D β) (hpar : ∀ r ∈ L, (ν r).par = r.par) :
    ∃ cov : ℕ → KC → RO (PB γ J), IsCover (Kc (J := J) hβγ L ν) free cov := by
  classical
  let bnd : Node → EName Om1 (PB γ J) := fun r =>
    if h : r ∈ L \ free then
      bndName hβR hβγ (hνD r h.1) (hs r h).2.1 ((hpar r h.1).trans (hs r h).2.2.symm)
    else EName.const Om1.zero
  have hagree : ∀ r ∈ L \ free, ∀ β₀ ξ, β₀ ≤ ξ → (bnd r).val β₀ ⊓ (Kc hβγ L ν).inA r ξ ≤
      (BForm.meets (L2.pre (projR hβγ) (inAAtom β (s' r) ξ))).val := by
    intro r hr β₀ ξ hβ₀
    have hb : bnd r = bndName hβR hβγ (hνD r hr.1) (hs r hr).2.1
        ((hpar r hr.1).trans (hs r hr).2.2.symm) := dif_pos hr
    rw [hb]
    exact (inf_le_inf_left _ inf_le_left).trans (bndName_agree hβR hDJ _ _ _ hβ₀)
  exact ⟨_, SibData.isCover (K := Kc (J := J) hβγ L ν) (free := free) hold
    (sibData hβR hDJ (L \ free) s' hs bnd hagree)⟩

/-- **§4 (full `S` extension): the whole `K` is a countable union of pairwise compatible
families**, given by the generic cliques of the nodes `ν r` themselves (here the base contains
the nodes `ν r`: `ν r ∈ J`). -/
theorem Kc_isCover_full (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (hLc : L.Countable)
    (hνJ : ∀ r ∈ L, ν r ∈ J) (hνD : ∀ r ∈ L, ν r ∈ D β) (hpar : ∀ r ∈ L, (ν r).par = r.par) :
    ∃ cov : ℕ → KC → RO (PB γ J), IsCover (Kc (J := J) hβγ L ν) ∅ cov := by
  have hold : (L \ (∅ : Set Node)).Countable := by rw [Set.diff_empty]; exact hLc
  have hs : ∀ r ∈ L \ (∅ : Set Node), ν r ∈ J ∧ ν r ∈ D β ∧ (ν r).par = r.par :=
    fun r hr => ⟨hνJ r hr.1, hνD r hr.1, hpar r hr.1⟩
  have hagree : ∀ r ∈ L \ (∅ : Set Node), ∀ β₀ ξ, β₀ ≤ ξ →
      (EName.const Om1.zero : EName Om1 (PB γ J)).val β₀ ⊓ (Kc hβγ L ν).inA r ξ ≤
        (BForm.meets (L2.pre (projR hβγ) (inAAtom β (ν r) ξ))).val :=
    fun _ _ _ _ _ => inf_le_right.trans inf_le_left
  exact ⟨_, SibData.isCover (K := Kc (J := J) hβγ L ν) (free := ∅) hold
    (sibData hβR hDJ (L \ ∅) ν hs (fun _ => EName.const Om1.zero) hagree)⟩

/-! ## `B * K` and `C_γ * S[J ∪ ν L]` (Lemma 1, (7)) -/

/-- The clique part of a word on `ν L`, renumbered by `L`. -/
def KC.unrelab (L : Set Node) (ν : Node → Node) (w : Word) : KC :=
  ⟨fun r n => if r ∈ L then w.fin (ν r) n else ∅⟩

theorem KC.unrelab_relab (hν : Set.InjOn ν L) {a : KC} (ha : a.supp ⊆ L) :
    KC.unrelab L ν (a.relab L ν) = a := by
  refine KC.ext (funext fun r => funext fun n => ?_)
  show (if r ∈ L then (a.relab L ν).fin (ν r) n else ∅) = a.fin r n
  by_cases hr : r ∈ L
  · rw [if_pos hr, KC.relab_fin_of_mem hν a hr]
  · rw [if_neg hr]
    by_contra hne
    exact hr (ha ⟨n, Ne.symm hne⟩)

theorem str_nil_of_supp_D (hβR : β.IsR) {w : Word} {L' : Set Node} (hL' : L' ⊆ D β)
    (hw : w.supp ⊆ L') (i : Dl) : w.str i = [] := by
  by_contra hne
  have h := hL' (hw (L1.mem_supp_of_str hne))
  obtain ⟨_, _, _, _, h', -⟩ := Layers.mem_D_R hβR h
  cases h'

theorem KC.relab_unrelab (hβR : β.IsR) (hLD : ν '' L ⊆ D β) {w : Word}
    (hw : w.supp ⊆ ν '' L) : (KC.unrelab L ν w).relab L ν = w := by
  refine L1.word_ext (fun i => (str_nil_of_supp_D hβR hLD hw i).symm) fun r' n => ?_
  show (if h : ∃ r ∈ L, ν r = r' then (KC.unrelab L ν w).fin (Classical.choose h) n else ∅) =
    w.fin r' n
  by_cases h : ∃ r ∈ L, ν r = r'
  · rw [dif_pos h]
    have hs := Classical.choose_spec h
    show (if Classical.choose h ∈ L then w.fin (ν (Classical.choose h)) n else ∅) = _
    rw [if_pos hs.1, hs.2]
  · rw [dif_neg h]
    exact (L1.fin_empty_of_not_mem fun hm => h (hw hm)).symm

theorem KC.unrelab_Fin (hν : Set.InjOn ν L) {w : Word} (hw : w.Fin) :
    (KC.unrelab L ν w).Fin := by
  let S : Set (Node × ℕ) := {rn | rn.1 ∈ L ∧ w.fin (ν rn.1) rn.2 ≠ ∅}
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun rn : Node × ℕ => (ν rn.1, rn.2))
      (hw.2.subset ?_) ?_
    · rintro _ ⟨rn, hrn, rfl⟩
      exact hrn.2
    · rintro ⟨r₁, n₁⟩ h₁ ⟨r₂, n₂⟩ h₂ he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (hν h₁.1 h₂.1 he.1) he.2
  refine hS.subset fun rn h => ?_
  by_cases hr : rn.1 ∈ L
  · refine ⟨hr, ?_⟩
    have : (KC.unrelab L ν w).fin rn.1 rn.2 = w.fin (ν rn.1) rn.2 := if_pos hr
    rw [← this]; exact h
  · exact (h (if_neg hr)).elim

theorem KC.unrelab_supp {w : Word} : (KC.unrelab L ν w).supp ⊆ L := fun r ⟨n, hn⟩ => by
  by_contra hr
  exact hn (if_neg hr)

theorem relab_isR (hβR : β.IsR) (hLD : ν '' L ⊆ D β) (a : KC) :
    ∀ r n, (a.relab L ν).fin r n ≠ ∅ → r.IsRNode := fun r n h => by
  obtain ⟨_, _, _, _, rfl, -⟩ := Layers.mem_D_R hβR (hLD (KC.relab_supp L ν a (Or.inr ⟨n, h⟩)))
  trivial

/-- The cliqueRO statement of the empty renamed word holds. -/
theorem forces_cliqueRO_of_empty {x : L1.PR β} {w : Word} (hw : ∀ r n, w.fin r n = ∅) :
    x ⊩ cliqueRO spec (cliqueVal spec) β w :=
  L1.forces_cliqueRO.2 fun r n _ => by rw [hw r n]; exact CliqueAt.empty

variable (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hpar : ∀ r ∈ L, (ν r).par = r.par)
  (hLD : ν '' L ⊆ D β)

/-- `(q, a) ↦ (p, b, ν a)`. -/
def bkToL1 (y : BK (Kc (J := J) hβγ L ν)) : _root_.OCA.BK γ β J (ν '' L) :=
  ⟨(y.c.val.val.1, y.c.val.val.2, y.w.relab L ν), by
    have hπ := projR_isProj (J := J) hβγ hDJ
    obtain ⟨hok, hcl⟩ := (forces_Kc_inK hπ hν hpar hLD).1 y.ok
    exact ⟨y.c.val.mem.1, y.c.val.mem.2, y.c.prop, KC.relab_Fin hν hok.1 hok.2,
      KC.relab_supp L ν y.w, relab_isR hβR hLD y.w,
      fun _ => mem_cliqueVal_of hβR (projR hβγ y.c).mem hcl⟩⟩

/-- `(p, b, a') ↦ ((p, b), a')` renumbered. -/
def bkOfL1 (x : _root_.OCA.BK γ β J (ν '' L)) : BK (Kc (J := J) hβγ L ν) :=
  ⟨⟨⟨(x.val.1, x.val.2.1), x.mem.1, x.mem.2.1⟩, x.mem.2.2.1⟩, KC.unrelab L ν x.val.2.2, by
    have hπ := projR_isProj (J := J) hβγ hDJ
    refine (forces_Kc_inK hπ hν hpar hLD).2
      ⟨⟨KC.unrelab_Fin hν x.mem.2.2.2.1, KC.unrelab_supp⟩, ?_⟩
    have hrel : (KC.unrelab L ν x.val.2.2).relab L ν = x.val.2.2 :=
      KC.relab_unrelab hβR hLD x.mem.2.2.2.2.1
    have key : projR hβγ (⟨⟨(x.val.1, x.val.2.1), x.mem.1, x.mem.2.1⟩, x.mem.2.2.1⟩ : PB γ J) ⊩
        cliqueRO spec (cliqueVal spec) β x.val.2.2 := by
      by_cases hne : x.val.2.2 = Word.empty
      · exact forces_cliqueRO_of_empty fun r n => by rw [hne]; rfl
      · obtain ⟨hm, hf⟩ := exists_of_mem_cliqueVal hβR (x.mem.2.2.2.2.2.2 hne)
        have heq : (⟨_, hm⟩ : L1.PR β) =
            projR hβγ (⟨⟨(x.val.1, x.val.2.1), x.mem.1, x.mem.2.1⟩, x.mem.2.2.1⟩ : PB γ J) :=
          L1.PT.ext' rfl
        rwa [heq] at hf
    rw [hrel]
    exact key⟩

theorem BKc_ext {y y' : BK (Kc (J := J) hβγ L ν)} (hc : y.c.val.val = y'.c.val.val)
    (hw : y.w = y'.w) : y = y' := by
  obtain ⟨⟨⟨cv, cm⟩, cp⟩, w, ok⟩ := y
  obtain ⟨⟨⟨cv', cm'⟩, cp'⟩, w', ok'⟩ := y'
  dsimp only at hc hw
  subst hc hw
  rfl

/-- (7) for the concrete clique product: `B * Kc ≃ C_γ * (B * K)` of `OCA/Lemma1.lean`. -/
def bkL1Iso : BK (Kc (J := J) hβγ L ν) ≃o _root_.OCA.BK γ β J (ν '' L) where
  toFun := bkToL1 hβR hDJ hν hpar hLD
  invFun := bkOfL1 hβR hDJ hν hpar hLD
  left_inv y := by
    show bkOfL1 hβR hDJ hν hpar hLD (bkToL1 hβR hDJ hν hpar hLD y) = y
    exact BKc_ext (by rfl) (KC.unrelab_relab hν (KData.ok_of_forces y.ok).2)
  right_inv x := _root_.OCA.BK.ext (by
    show (x.val.1, x.val.2.1, (KC.unrelab L ν x.val.2.2).relab L ν) = x.val
    rw [KC.relab_unrelab hβR hLD x.mem.2.2.2.2.1])
  map_rel_iff' {y y'} := by
    show bkToL1 hβR hDJ hν hpar hLD y ≤ bkToL1 hβR hDJ hν hpar hLD y' ↔ y ≤ y'
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h3' : y.w.relab L ν ≤ y'.w.relab L ν := h3
      refine ⟨⟨h1, h2⟩, fun r n => ?_⟩
      by_cases hr : r ∈ L
      · have := h3'.2 (ν r) n
        rwa [KC.relab_fin_of_mem hν _ hr, KC.relab_fin_of_mem hν _ hr] at this
      · have : y'.w.fin r n = ∅ := by
          by_contra hne
          exact hr ((KData.ok_of_forces y'.ok).2 ⟨n, hne⟩)
        rw [this]; exact Finset.empty_subset _
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      show y.w.relab L ν ≤ y'.w.relab L ν
      refine ⟨fun i => List.prefix_refl _, fun r' n => ?_⟩
      by_cases hr : ∃ r ∈ L, ν r = r'
      · obtain ⟨r, hr, rfl⟩ := hr
        rw [KC.relab_fin_of_mem hν _ hr, KC.relab_fin_of_mem hν _ hr]
        exact h3 r n
      · rw [KC.relab_fin_of_not _ hr]; exact Finset.empty_subset _

/-- `B * Kc ≃ C_γ * S[J ∪ ν L]`: `((p, b), a) ↦ (p, b ∪ ν a)`. -/
def bkcIso (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) :
    BK (Kc (J := J) hβγ L ν) ≃o PJ (γ : WithTop Th) γ (J ∪ ν '' L) :=
  (bkL1Iso hβR hDJ hν hpar hLD).trans (_root_.OCA.bkIso (Th.coe_lt_coe.2 hβγ) hJd hLD hdisj)

theorem bkcIso_val (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L))
    (y : BK (Kc (J := J) hβγ L ν)) :
    (bkcIso hβR hDJ hν hpar hLD hJd hdisj y).val.val =
      (y.c.val.val.1, y.c.val.val.2.merge (y.w.relab L ν)) := rfl

theorem bkcIso_symm_c (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L))
    (z : PJ (γ : WithTop Th) γ (J ∪ ν '' L)) :
    ((bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj).symm z).c.val.val =
      (z.val.val.1, z.val.val.2.restrict J) := rfl

/-- `[w ∈ Ġ]` in `C_γ * S[J']`. -/
def pjAtom {J' : Set Node} (w : Word) : Set (PJ (γ : WithTop Th) γ J') := {z | z.val.val.2 ≤ w}

/-- `[w ∈ Ġ]` in `B * Kc`, for the words of `S[J ∪ ν L]`: codes of `B * K` are read with it. -/
def kAtom (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (w : Word) :
    Set (BK (Kc (J := J) hβγ L ν)) :=
  {y | (bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj y).val.val.2 ≤ w}

theorem image_kAtom (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (w : Word) :
    bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj '' kAtom (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj w = pjAtom w := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hz
    refine ⟨(bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj).symm z, ?_, OrderIso.apply_symm_apply _ _⟩
    show ((bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj)
      ((bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj).symm z)).val.val.2 ≤ w
    rw [OrderIso.apply_symm_apply]
    exact hz

/-- Codes of `B * K` read in `B * Kc` are the codes read in `C_γ * S[J ∪ ν L]` (Lemma 1, (7)). -/
theorem roMap_memF_kAtom (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (F : CCode)
    (x : ℕ → Bits (BK (Kc (J := J) hβγ L ν))) :
    Transport.roMap (bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj)
        (memF (kAtom (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj) F x).val =
      (memF pjAtom F (fun i => Transport.mapBits (bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj) (x i))).val := by
  rw [← Transport.val_bmap, Transport.bmap_memF]
  simp only [image_kAtom]

/-- Point codes of `B` (words supported by `J`) lifted to `B * Kc` are the same point codes read in
`C_γ * S[J ∪ ν L]`. -/
theorem mapBits_liftBits (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L)) (y : PCode)
    (hy : ∀ w ∈ y.words, w.supp ⊆ J) (n : ℕ) (b : Bool) :
    Transport.mapBits (bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj)
        (liftBits (K := Kc (J := J) hβγ L ν) (y.bits (repB γ J).atom)) n b =
      y.bits pjAtom n b := by
  ext z
  simp only [Transport.mapBits, liftBits, PtCode.bits, Set.mem_image, Set.mem_iUnion,
    Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨Y, ⟨w, hw, hYw⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    show Y.c.val.val.2.merge (Y.w.relab L ν) ≤ w
    refine le_trans ?_ hYw
    refine ⟨fun i => ?_, fun r n' => Finset.subset_union_left⟩
    rw [L1.merge_str]
    have : (Y.w.relab L ν).str i = [] := rfl
    rw [this, if_pos List.nil_prefix]
    exact List.prefix_refl _
  · rintro ⟨w, hw, hzw⟩
    refine ⟨(bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj).symm z, ⟨w, hw, ?_⟩,
      OrderIso.apply_symm_apply _ _⟩
    show (z.val.val.2.restrict J) ≤ w
    have hwJ : w.supp ⊆ J := hy w ⟨n, b, hw⟩
    have := L1.restrict_mono (J := J) (show z.val.val.2 ≤ w from hzw)
    rwa [L1.restrict_eq_self hwJ] at this

end Concrete

/-! ## Deciding families given by concrete pairs (PROOF.md §5 「证明的准备」第二类见证) -/

section ConcreteDecides

open L1

attribute [local instance] wordTop

variable {γ : Th} {J : Set Node} {β : Th} {hβγ : β < γ} {L : Set Node} {ν : Node → Node}

theorem KC.unrelab_mono {w w' : Word} (h : w ≤ w') : KC.unrelab L ν w ≤ KC.unrelab L ν w' :=
  fun r n => by
    show (if r ∈ L then w'.fin (ν r) n else ∅) ⊆ (if r ∈ L then w.fin (ν r) n else ∅)
    split_ifs
    · exact h.2 _ _
    · exact subset_rfl

theorem KC.relab_mono {a a' : KC} (h : a ≤ a') : a.relab L ν ≤ a'.relab L ν := by
  refine ⟨fun i => List.prefix_refl _, fun r' n => ?_⟩
  show (if h : ∃ r ∈ L, ν r = r' then a'.fin (Classical.choose h) n else ∅) ⊆
    (if h : ∃ r ∈ L, ν r = r' then a.fin (Classical.choose h) n else ∅)
  split_ifs
  · exact h _ _
  · exact subset_rfl

theorem merge_le_merge {b b₀ a a₀ : Word} (hb : b ≤ b₀) (ha : a ≤ a₀) (has : ∀ i, a.str i = [])
    (ha₀ : ∀ i, a₀.str i = []) : b.merge a ≤ b₀.merge a₀ := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · rw [L1.merge_str, L1.merge_str, has i, ha₀ i, if_pos List.nil_prefix, if_pos List.nil_prefix]
    exact hb.1 i
  · rw [L1.merge_fin, L1.merge_fin]
    exact Finset.union_subset_union (hb.2 r n) (ha.2 r n)

variable (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L) (hpar : ∀ r ∈ L, (ν r).par = r.par)
  (hLD : ν '' L ⊆ D β) (hJd : DownClosed J) (hdisj : Disjoint J (ν '' L))

/-- The `C_γ`-part of a pair of `C_γ * S[J']`. -/
def pjC {J' : Set Node} (z : PJ (γ : WithTop Th) γ J') : C γ := ⟨z.val.val.1, z.val.mem.1⟩

/-- A word `w` of `S[J ∪ ν L]` legal below `p'`: every pair below `p'` whose `B`-word extends `w|J`
forces the clique part `w|ν L` (renumbered) into `K`. -/
theorem forces_inK_of_legal (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L)
    (hpar : ∀ r ∈ L, (ν r).par = r.par) (hLD : ν '' L ⊆ D β) (hJd : DownClosed J)
    {p' : C γ} {w : Word} (hw : p' ⊩ legJ γ (J ∪ ν '' L) w)
    {z : PB γ J} (hzc : (repB γ J).c z ≤ p') (hzw : z.val.val.2 ≤ w.restrict J) :
    z ⊩ (Kc hβγ L ν).inK (KC.unrelab L ν w) := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  have hwL : w.supp ⊆ J ∪ ν '' L := supp_of_forces_legJ hw
  have hwL' : (w.restrict (ν '' L)).supp ⊆ ν '' L := L1.supp_restrict_subset _ _
  have hrel : (KC.unrelab L ν w).relab L ν = w.restrict (ν '' L) := by
    have e : KC.unrelab L ν w = KC.unrelab L ν (w.restrict (ν '' L)) := by
      refine KC.ext (funext fun r => funext fun n => ?_)
      show (if r ∈ L then w.fin (ν r) n else ∅) =
        (if r ∈ L then (w.restrict (ν '' L)).fin (ν r) n else ∅)
      split_ifs with hr
      · rw [L1.restrict_fin, if_pos ⟨r, hr, rfl⟩]
      · rfl
    rw [e, KC.relab_unrelab hβR hLD hwL']
  refine forces_of_dense fun z₁ hz₁ => ?_
  obtain ⟨r, hr, t, ht, hrt⟩ := RO.mem_reg.1 hw ((repB γ J).c z₁) ((R_c_le hz₁).trans hzc)
  have hsok : r.val ∈ Sok γ w := L2.Sok_mono le_rfl (L2.Cle.of_le hrt) ht.1
  have hdec := (lemma1_decomp_R hβR hJd hLD r.mem hsok.1 hwL).1 hsok
  let z₂ : PB γ J := ⟨⟨(r.val, z₁.val.val.2), r.mem, L2.Sok_mono le_rfl (L2.Cle.of_le hr)
    z₁.val.mem.2⟩, z₁.prop⟩
  have hz₂ : z₂ ≤ z₁ := ⟨hr, le_rfl⟩
  refine ⟨z₂, hz₂, (forces_Kc_inK hπ hν hpar hLD).2 ⟨⟨KC.unrelab_Fin hν hsok.1,
    KC.unrelab_supp⟩, ?_⟩⟩
  rw [hrel]
  by_cases hne : w.restrict (ν '' L) = Word.empty
  · exact forces_cliqueRO_of_empty fun r' n => by rw [hne]; rfl
  · obtain ⟨-, hcv⟩ := hdec.2 hne
    obtain ⟨hm, hf⟩ := exists_of_mem_cliqueVal hβR hcv
    refine hf.mono ⟨le_rfl, ?_⟩
    exact L2.W.below_mono ((hz₁.2).trans hzw) β
where
  R_c_le {z₁ z : PB γ J} (h : z₁ ≤ z) : (repB γ J).c z₁ ≤ (repB γ J).c z := h.1

theorem KC.unrelab_le_of_fin {w₁ w₂ : Word} (h : ∀ r ∈ L, ∀ n, w₂.fin (ν r) n ⊆ w₁.fin (ν r) n) :
    KC.unrelab L ν w₁ ≤ KC.unrelab L ν w₂ := fun r n => by
  show (if r ∈ L then w₂.fin (ν r) n else ∅) ⊆ (if r ∈ L then w₁.fin (ν r) n else ∅)
  split_ifs with hr
  · exact h r hr n
  · exact subset_rfl

/-- **Deciding families from concrete pairs.**  `𝒬` is a set of words `w` of `S[J ∪ ν L]` with truth
values `t`, each `(p', w)` a condition of `C_γ * S[J ∪ ν L]` deciding `φ = roMap bkcIso M` with
value `t`, and these conditions are predense below `(p', ∅)`.  Then the family
`𝒜 (a, t) = ⨆ {⟦p' ∈ H, w|J ∈ G_B⟧ : (w, t) ∈ 𝒬, w|ν L renumbered = a}` decides `M` in `Kc` below
`⟦p' ∈ H⟧` (Lemma 5: 「若反链最初在 B*K 和 B*K' 中用相同的具体对 (b,a) 给出，先在 B 泛型中留下第一分量
入滤子的项，得到的正是上述两份相同的极大反链」). -/
theorem decidesUnder_of_words (p' : C γ) (𝒬 : Set (Word × Bool))
    (M : RO (BK (Kc (J := J) hβγ L ν)))
    (hleg : ∀ w t, (w, t) ∈ 𝒬 → p' ⊩ legJ γ (J ∪ ν '' L) w)
    (hdec : ∀ w t, (w, t) ∈ 𝒬 → ∀ z : PJ (γ : WithTop Th) γ (J ∪ ν '' L), pjC z ≤ p' →
      z.val.val.2 ≤ w → z ⊩ cond t (Transport.roMap (bkcIso hβR hDJ hν hpar hLD hJd hdisj) M)
        (Transport.roMap (bkcIso hβR hDJ hν hpar hLD hJd hdisj) M)ᶜ)
    (hpre : ∀ z : PJ (γ : WithTop Th) γ (J ∪ ν '' L), pjC z ≤ p' →
      ∃ w t, (w, t) ∈ 𝒬 ∧ ∃ z' ≤ z, pjC z' ≤ p' ∧ z'.val.val.2 ≤ w) :
    DecidesUnder (Kc (J := J) hβγ L ν)
      (BForm.meets {z : PB γ J | (repB γ J).c z ≤ p'}).val
      (fun at' => ⨆ (w : Word) (_ : (w, at'.2) ∈ 𝒬 ∧ KC.unrelab L ν w = at'.1),
        (BForm.meets {z : PB γ J | (repB γ J).c z ≤ p' ∧ z.val.val.2 ≤ w.restrict J}).val) M := by
  classical
  set E := bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj
  have hsup : ∀ (t : Bool) (a : KC) (z : PB γ J),
      z ⊩ (⨆ (w : Word) (_ : (w, t) ∈ 𝒬 ∧ KC.unrelab L ν w = a),
        (BForm.meets {z : PB γ J | (repB γ J).c z ≤ p' ∧ z.val.val.2 ≤ w.restrict J}).val) →
      ∀ z₁ ≤ z, ∃ z₂ ≤ z₁, ∃ w, ((w, t) ∈ 𝒬 ∧ KC.unrelab L ν w = a) ∧
        (repB γ J).c z₂ ≤ p' ∧ z₂.val.val.2 ≤ w.restrict J := by
    intro t a z hz z₁ hz₁
    obtain ⟨z₂, hz₂, w, h2⟩ := forces_iSup.1 hz z₁ hz₁
    obtain ⟨z₃, hz₃, hw, h3⟩ := forces_iSup.1 h2 z₂ le_rfl
    obtain ⟨z₄, hz₄, a', ha', hz₄a⟩ := forces_iSup_ι.1 h3 z₃ le_rfl
    exact ⟨z₄, hz₄.trans (hz₃.trans hz₂), w, hw, hz₄a.1.trans ha'.1, hz₄a.2.trans ha'.2⟩
  -- the image of a pair of `B * Kc` lying below `(p', w)`
  have himg : ∀ (w : Word) (y : BK (Kc (J := J) hβγ L ν)), w.supp ⊆ J ∪ ν '' L →
      (repB γ J).c y.c ≤ p' → y.c.val.val.2 ≤ w.restrict J → y.w ≤ KC.unrelab L ν w →
      pjC (E y) ≤ p' ∧ (E y).val.val.2 ≤ w := by
    intro w y hwL hc hb ha
    refine ⟨hc, ?_⟩
    show y.c.val.val.2.merge (y.w.relab L ν) ≤ w
    have hrel : (KC.unrelab L ν w).relab L ν = w.restrict (ν '' L) := by
      have e : KC.unrelab L ν w = KC.unrelab L ν (w.restrict (ν '' L)) := by
        refine KC.ext (funext fun r => funext fun n => ?_)
        show (if r ∈ L then w.fin (ν r) n else ∅) =
          (if r ∈ L then (w.restrict (ν '' L)).fin (ν r) n else ∅)
        split_ifs with hr
        · rw [L1.restrict_fin, if_pos ⟨r, hr, rfl⟩]
        · rfl
      rw [e, KC.relab_unrelab hβR hLD (L1.supp_restrict_subset _ _)]
    have h1 := merge_le_merge hb (KC.relab_mono (L := L) (ν := ν) ha) (fun _ => rfl)
      (fun _ => rfl)
    rw [hrel, L1.restrict_merge_self hwL hdisj] at h1
    exact h1
  -- `M` or `Mᶜ` from a member of the family
  have hval : ∀ (t : Bool) (a : KC) (q : PB γ J),
      q ⊩ (⨆ (w : Word) (_ : (w, t) ∈ 𝒬 ∧ KC.unrelab L ν w = a),
        (BForm.meets {z : PB γ J | (repB γ J).c z ≤ p' ∧ z.val.val.2 ≤ w.restrict J}).val) →
      q ⊩ kForces (Kc hβγ L ν) a (cond t M Mᶜ) := by
    intro t a q hq q' hq' h
    refine forces_of_dense fun y hy => ?_
    obtain ⟨z₂, hz₂, w, ⟨hw, ha⟩, hc, hb⟩ := hsup t a q hq y.c (hy.1.trans hq')
    let y' : BK (Kc (J := J) hβγ L ν) := ⟨z₂, y.w, y.ok.mono hz₂⟩
    have hwL : w.supp ⊆ J ∪ ν '' L := supp_of_forces_legJ (hleg w t hw)
    obtain ⟨h1, h2⟩ := himg w y' hwL hc hb (ha ▸ hy.2)
    have h3 := hdec w t hw (E y') h1 h2
    refine ⟨y', ⟨hz₂, le_rfl⟩, ?_⟩
    cases t with
    | true => exact (Transport.forces_roMap_apply E M y').1 h3
    | false =>
      rw [cond_false, ← Transport.roMap_compl] at h3
      exact (Transport.forces_roMap_apply E Mᶜ y').1 h3
  refine ⟨fun a t => ?_, fun x => ?_, fun a => ?_, fun a => ?_⟩
  · -- members lie in `K`
    rw [le_iff_forall_forces]
    intro z hz
    obtain ⟨-, hA⟩ := forces_inf.1 hz
    refine forces_of_dense fun z₁ hz₁ => ?_
    obtain ⟨z₂, hz₂, w, ⟨hw, rfl⟩, hc, hb⟩ := hsup t a z hA z₁ hz₁
    exact ⟨z₂, hz₂, forces_inK_of_legal hβR hDJ hν hpar hLD hJd (hleg w t hw) hc hb⟩
  · -- maximality
    rw [le_iff_forall_forces]
    intro z hz
    obtain ⟨hc, hx⟩ := forces_inf.1 hz
    refine forces_of_dense fun z₁ hz₁ => ?_
    obtain ⟨z₂, hz₂, z₂', hz₂', hz₂z⟩ := forces_iSup_ι.1 hc z₁ hz₁
    have hc₂ : (repB γ J).c z₂ ≤ p' := hz₂z.1.trans hz₂'
    let y : BK (Kc (J := J) hβγ L ν) := ⟨z₂, x, hx.mono (hz₂.trans hz₁)⟩
    obtain ⟨w, t, hw, z', hz', hz'c, hz'w⟩ := hpre (E y) hc₂
    let y' := E.symm z'
    have hy'y : y' ≤ y := by
      have := E.symm.monotone hz'
      rwa [OrderIso.symm_apply_apply] at this
    have hy'c : (repB γ J).c y'.c ≤ p' := hz'c
    have hy'b : y'.c.val.val.2 ≤ w.restrict J := by
      show z'.val.val.2.restrict J ≤ w.restrict J
      exact L1.restrict_mono hz'w
    have hy'a : y'.w ≤ KC.unrelab L ν w := by
      show KC.unrelab L ν (z'.val.val.2.restrict (ν '' L)) ≤ KC.unrelab L ν w
      refine KC.unrelab_le_of_fin fun r hr n => ?_
      rw [L1.restrict_fin, if_pos ⟨r, hr, rfl⟩]
      exact hz'w.2 _ _
    have hA : y'.c ⊩ (⨆ (w' : Word) (_ : (w', t) ∈ 𝒬 ∧ KC.unrelab L ν w' = KC.unrelab L ν w),
        (BForm.meets {z : PB γ J | (repB γ J).c z ≤ p' ∧ z.val.val.2 ≤ w'.restrict J}).val) :=
      forces_iSup_of w (forces_iSup_of ⟨hw, rfl⟩ (forces_iSup_ι.2 fun q hq =>
        ⟨q, le_rfl, y'.c, ⟨hy'c, hy'b⟩, hq⟩))
    have hK : y'.c ⊩ (Kc hβγ L ν).inK (x ∪ KC.unrelab L ν w) :=
      (KData.inK_anti (KC.le_union hy'y.2 hy'a)) y'.ok
    exact ⟨y'.c, hy'y.1.trans hz₂, forces_iSup_of (KC.unrelab L ν w)
      (forces_iSup_of t (forces_inf.2 ⟨hA, hK⟩))⟩
  · -- members with value `true` force `M`
    exact inf_le_right.trans fun q hq => hval true a q hq
  · -- members with value `false` force `Mᶜ`
    exact inf_le_right.trans fun q hq => hval false a q hq

end ConcreteDecides

/-! ## From all conditions of `K` to `1_{B * K}` -/

section AllK

variable {C W : Type} [Preorder C] [Preorder W] [OrderTop W] {L : TwoStep.LegalData C W}
  {P : Type} [Preorder P]

/-- If below `(c, s)` no `a ∈ K` has `x ∈ P_a^K(F)`, then `(c, s)` (read in `B * K`) forces
`x ∉ F` (formula (2)). -/
theorem forces_not_memB_of_forall (R : TwoStep.PairRep L P) {K : KData P} {d : Finset ℕ}
    {M : Stem → RO (BK K)} {x : ℕ → Bits P} {c : C} {s : W}
    (h : ∀ a, R.ForcesAt c s (K.inK a ⊓ inPa K d M a x)ᶜ) (y : BK K) (hyc : R.c y.c ≤ c)
    (hyw : R.w y.c ≤ s) : y ⊩ (memB d M (fun i => liftBits (x i)))ᶜ := by
  refine forces_compl.2 fun y' hy' hm => ?_
  have h1 := (forces_memB_lift_iff y').1 hm
  have h2 := h y'.w y'.c ((R.c_le hy'.1).trans hyc) ((R.w_le hy'.1).trans hyw)
  exact (forces_inf.2 ⟨y'.ok, h1⟩).not_compl h2

end AllK


end Sec4

end

end OCA
