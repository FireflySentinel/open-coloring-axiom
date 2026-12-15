import OCA.Forcing.RO
import OAI.SetTheory.PartitionConsistency.Forcing.SymmetricSets

/-!
# Names for subsets and elements of ground sets, and reasoning inside the extension

Everything PROOF.md says "in `V[G]`" about subsets of ground sets (antichains of words, families of
finite conditions, countable sets of slots, …) is written with names valued in `RO P`:

* `SName X P = X → RO P`: a name for a subset of the ground set `X` (`⟦x ∈ A⟧ = A x`);
* `EName X P`: a name for an element of `X`, i.e. a partition of unity indexed by `X`;
* `⟦A countable⟧`: some `ω`-sequence of element names enumerates a superset of `A`.

The lemmas below are the facts of ZFC used inside the extension, proved once for names:

* mixing of element names along an antichain and the maximum principle for `⟦A countable⟧`
  (`EName.exists_mix`, `SName.exists_countable_eq`);
* countable unions, also indexed by a countable set of the extension
  (`SName.countable_iUnion`, `SName.countable_iUnion_name`), pigeonhole
  (`SName.uncountable_fiber`, `SName.uncountable_fiber_name`), images, two distinct members of an
  uncountable set (`SName.uncountable_le_pair`);
* greedy maximal families along a ground well-order (`greedyR`, `greedy`), replacing the
  `ω₁`-step recursions inside the extension;
* the Δ-system lemma inside the extension (`delta_system_name_gen`, `delta_system_name`);
* countably closed forcings decide countably many names (`countably_closed_meet`,
  `decide_countably`, `decide_countable_cover`, `decide_countable_exact`);
* the bridge to the OpenAI forcing core (`OAI/`): a name `A : SName X Q` gives an OAI name made of
  check names, whose atomic membership is `A` (`SName.toOAI`, `SName.memF_toOAI_iff`).
-/

namespace OCA

universe u v w

noncomputable section

variable {P : Type u} [Preorder P]

/-! ## Small helpers for the forcing relation -/

section Helpers

theorem Forces.iSup_elim {ι : Sort v} {p : P} {φ : ι → RO P} (h : p ⊩ ⨆ i, φ i) :
    ∃ q ≤ p, ∃ i, q ⊩ φ i :=
  forces_iSup.1 h p le_rfl

theorem Forces.sup_elim {p : P} {φ ψ : RO P} (h : p ⊩ φ ⊔ ψ) : ∃ q ≤ p, q ⊩ φ ∨ q ⊩ ψ :=
  forces_sup.1 h p le_rfl

theorem forces_iSup_of {ι : Sort v} {p : P} {φ : ι → RO P} (i : ι) (h : p ⊩ φ i) :
    p ⊩ ⨆ i, φ i :=
  h.of_le (le_iSup φ i)

theorem Forces.mp {p : P} {φ ψ : RO P} (h : p ⊩ φ ⇨ ψ) (h' : p ⊩ φ) : p ⊩ ψ :=
  forces_himp.1 h p le_rfl h'

theorem Forces.not_compl {p : P} {φ : RO P} (h : p ⊩ φ) (h' : p ⊩ φᶜ) : False :=
  forces_compl.1 h' p le_rfl h

theorem forces_of_not_exists_compl {p : P} {φ : RO P} (h : ¬ ∃ q ≤ p, q ⊩ φᶜ) : p ⊩ φ := by
  by_contra hn
  exact h (exists_forces_compl_of_not_forces hn)

theorem forces_compl_of_not_exists {p : P} {φ : RO P} (h : ¬ ∃ q ≤ p, q ⊩ φ) : p ⊩ φᶜ :=
  forces_compl.2 fun q hq hφ => h ⟨q, hq, hφ⟩

theorem Forces.not_of_disjoint {p : P} {φ ψ : RO P} (h : φ ⊓ ψ = ⊥) (h1 : p ⊩ φ)
    (h2 : p ⊩ ψ) : False := by
  have h3 := forces_inf.2 ⟨h1, h2⟩
  rw [h] at h3
  exact not_forces_bot p h3

theorem eq_bot_of_forall {φ : RO P} (h : ∀ p, p ⊩ φ → False) : φ = ⊥ :=
  eq_bot_iff_forall_not_forces.2 h

theorem exists_not_forces_of_not_forces_iInf {ι : Sort v} {p : P} {φ : ι → RO P}
    (h : ¬ p ⊩ ⨅ i, φ i) : ∃ i, ¬ p ⊩ φ i := by
  by_contra hn
  push Not at hn
  exact h (forces_iInf.2 hn)

/-- `⟦h⟧` for a ground proposition `h`: `⊤` if `h` holds, `⊥` otherwise. -/
def RO.ofProp (h : Prop) : RO P := ⨆ (_ : h), ⊤

theorem RO.ofProp_pos {h : Prop} (hh : h) : (RO.ofProp h : RO P) = ⊤ := by
  rw [RO.ofProp, iSup_pos hh]

theorem RO.ofProp_neg {h : Prop} (hh : ¬ h) : (RO.ofProp h : RO P) = ⊥ := by
  rw [RO.ofProp, iSup_neg hh]

theorem forces_ofProp {h : Prop} {p : P} : p ⊩ (RO.ofProp h : RO P) ↔ h := by
  constructor
  · intro hp
    by_contra hn
    rw [RO.ofProp_neg hn] at hp
    exact not_forces_bot p hp
  · intro hh
    rw [RO.ofProp_pos hh]
    exact forces_top p

end Helpers

/-! ## Names -/

/-- A name for a subset of a ground set. -/
abbrev SName (X : Type u) (P : Type u) [Preorder P] : Type u := X → RO P

/-- A name for an element of a ground set. -/
structure EName (X : Type u) (P : Type u) [Preorder P] where
  val : X → RO P
  disj : ∀ x y, x ≠ y → val x ⊓ val y = ⊥
  cover : ⨆ x, val x = ⊤

namespace EName

variable {X Y : Type u}

theorem exists_forces (e : EName X P) (p : P) : ∃ q ≤ p, ∃ x, q ⊩ e.val x := by
  have h : p ⊩ ⨆ x, e.val x := by
    rw [e.cover]
    exact forces_top p
  exact h.iSup_elim

theorem eq_of_forces (e : EName X P) {p : P} {x y : X} (hx : p ⊩ e.val x) (hy : p ⊩ e.val y) :
    x = y := by
  by_contra h
  exact Forces.not_of_disjoint (e.disj x y h) hx hy

theorem forces_compl_of_forces (e : EName X P) {p : P} {x y : X} (hx : p ⊩ e.val x)
    (h : y ≠ x) : p ⊩ (e.val y)ᶜ :=
  forces_compl.2 fun _ hq hy => h (e.eq_of_forces hy (hx.mono hq))

/-- The check name of a ground element. -/
def const (x₀ : X) : EName X P where
  val x := RO.ofProp (x = x₀)
  disj x y hxy := eq_bot_of_forall fun _ hp => by
    obtain ⟨h1, h2⟩ := forces_inf.1 hp
    exact hxy ((forces_ofProp.1 h1).trans (forces_ofProp.1 h2).symm)
  cover := eq_top_iff_forall_forces.2 fun _ => forces_iSup_of x₀ (forces_ofProp.2 rfl)

theorem forces_const {x₀ x : X} {p : P} : p ⊩ (const x₀ : EName X P).val x ↔ x = x₀ :=
  forces_ofProp

/-- Image of an element name under a ground map. -/
def map (g : X → Y) (e : EName X P) : EName Y P where
  val y := ⨆ (x : X) (_ : g x = y), e.val x
  disj y y' hyy' := eq_bot_of_forall fun p hp => by
    obtain ⟨h1, h2⟩ := forces_inf.1 hp
    obtain ⟨q, hq, x, hx⟩ := h1.iSup_elim
    obtain ⟨q', hq', hgx, hx'⟩ := hx.iSup_elim
    obtain ⟨r, hr, x', hx''⟩ := (h2.mono (hq'.trans hq)).iSup_elim
    obtain ⟨r', hr', hgx', hx'''⟩ := hx''.iSup_elim
    have hxx : x = x' := e.eq_of_forces ((hx'.mono hr).mono hr') hx'''
    subst hxx
    exact hyy' (hgx.symm.trans hgx')
  cover := eq_top_iff_forall_forces.2 fun p => forces_iSup.2 fun q _ => by
    obtain ⟨r, hr, x, hx⟩ := e.exists_forces q
    exact ⟨r, hr, g x, forces_iSup_of x (forces_iSup_of (rfl : g x = g x) hx)⟩

theorem forces_map {g : X → Y} {e : EName X P} {x : X} {p : P} (h : p ⊩ e.val x) :
    p ⊩ (e.map g).val (g x) :=
  forces_iSup_of x (forces_iSup_of (rfl : g x = g x) h)

/-- Mixing: element names glued along a disjoint family of Boolean values. -/
theorem exists_mix [Nonempty X] {I : Type v} (c : I → RO P)
    (hc : ∀ i j, i ≠ j → c i ⊓ c j = ⊥) (e : I → EName X P) :
    ∃ m : EName X P, ∀ i x, c i ⊓ m.val x = c i ⊓ (e i).val x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let v : X → RO P := fun x =>
    (⨆ i, c i ⊓ (e i).val x) ⊔ ((⨆ i, c i)ᶜ ⊓ (const x₀ : EName X P).val x)
  have hv : ∀ i x, c i ⊓ (e i).val x ≤ v x := fun i x =>
    le_sup_of_le_left (le_iSup (fun i => c i ⊓ (e i).val x) i)
  have key : ∀ p i x, p ⊩ c i → p ⊩ v x → p ⊩ (e i).val x := by
    intro p i x hci hvx
    refine forces_of_dense fun q hq => ?_
    obtain ⟨r, hr, hor⟩ := (hvx.mono hq).sup_elim
    rcases hor with h | h
    · obtain ⟨r', hr', j, hj⟩ := h.iSup_elim
      obtain ⟨hj1, hj2⟩ := forces_inf.1 hj
      by_cases hij : i = j
      · subst hij
        exact ⟨r', hr'.trans hr, hj2⟩
      · exact (Forces.not_of_disjoint (hc i j hij) ((hci.mono hq).mono (hr'.trans hr)) hj1).elim
    · exact ((forces_iSup_of i ((hci.mono hq).mono hr)).not_compl (forces_inf.1 h).1).elim
  refine ⟨⟨v, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    refine eq_bot_of_forall fun p hp => ?_
    obtain ⟨h1, h2⟩ := forces_inf.1 hp
    obtain ⟨r, hr, hor⟩ := h1.sup_elim
    rcases hor with h | h
    · obtain ⟨r', hr', j, hj⟩ := h.iSup_elim
      obtain ⟨hj1, hj2⟩ := forces_inf.1 hj
      have hy := key r' j y hj1 (h2.mono (hr'.trans hr))
      exact hxy ((e j).eq_of_forces hj2 hy)
    · obtain ⟨hc', hx⟩ := forces_inf.1 h
      obtain ⟨r', hr', hor'⟩ := (h2.mono hr).sup_elim
      rcases hor' with h' | h'
      · obtain ⟨r'', hr'', j, hj⟩ := h'.iSup_elim
        have h5 : r'' ⊩ ⨆ i, c i := forces_iSup_of j (forces_inf.1 hj).1
        exact (h5.not_compl ((hc'.mono hr').mono hr'')).elim
      · have h3 := forces_const.1 (forces_inf.1 h').2
        have h4 := forces_const.1 (hx.mono hr')
        exact hxy (h4.trans h3.symm)
  · refine eq_top_iff_forall_forces.2 fun p => forces_iSup.2 fun q _ => ?_
    by_cases h : ∃ r ≤ q, ∃ i, r ⊩ c i
    · obtain ⟨r, hr, i, hri⟩ := h
      obtain ⟨r', hr', x, hx⟩ := (e i).exists_forces r
      exact ⟨r', hr'.trans hr, x, (forces_inf.2 ⟨hri.mono hr', hx⟩).of_le (hv i x)⟩
    · have hq : q ⊩ (⨆ i, c i)ᶜ := forces_compl_of_not_exists fun ⟨r, hr, hrc⟩ => by
        obtain ⟨r', hr', i, hi⟩ := hrc.iSup_elim
        exact h ⟨r', hr'.trans hr, i, hi⟩
      exact ⟨q, le_rfl, x₀, (forces_inf.2 ⟨hq, forces_const.2 rfl⟩).of_le le_sup_right⟩
  · intro i x
    apply le_antisymm
    · rw [le_iff_forall_forces]
      intro p hp
      exact forces_inf.2 ⟨(forces_inf.1 hp).1, key p i x (forces_inf.1 hp).1 (forces_inf.1 hp).2⟩
    · exact le_inf inf_le_left (hv i x)

end EName

/-! ## Disjoint refinements -/

/-- The disjoint refinement of a family of Boolean values along a ground well-order of the index
type: `φ y` minus all earlier `φ z`. -/
def disjointRefine {Y : Type v} (φ : Y → RO P) (y : Y) : RO P :=
  φ y ⊓ ⨅ (z : Y) (_ : WellOrderingRel z y), (φ z)ᶜ

theorem disjointRefine_le {Y : Type v} (φ : Y → RO P) (y : Y) : disjointRefine φ y ≤ φ y :=
  inf_le_left

theorem disjointRefine_disj {Y : Type v} (φ : Y → RO P) (y z : Y) (hyz : y ≠ z) :
    disjointRefine φ y ⊓ disjointRefine φ z = ⊥ := by
  have aux : ∀ a b : Y, WellOrderingRel a b → disjointRefine φ a ⊓ disjointRefine φ b = ⊥ := by
    intro a b hab
    refine eq_bot_of_forall fun p hp => ?_
    obtain ⟨h1, h2⟩ := forces_inf.1 hp
    have hb := forces_iInf.1 (forces_iInf.1 (forces_inf.1 h2).2 a) hab
    exact (forces_inf.1 h1).1.not_compl hb
  rcases trichotomous_of (WellOrderingRel : Y → Y → Prop) y z with h | h | h
  · exact aux y z h
  · exact (hyz h).elim
  · rw [inf_comm]
    exact aux z y h

theorem le_iSup_disjointRefine {Y : Type v} (φ : Y → RO P) :
    ⨆ y, φ y ≤ ⨆ y, disjointRefine φ y := by
  have hwf : WellFounded (WellOrderingRel : Y → Y → Prop) := inferInstance
  refine iSup_le fun y => ?_
  refine hwf.induction (C := fun y => φ y ≤ ⨆ y, disjointRefine φ y) y fun y ih => ?_
  rw [le_iff_forall_forces]
  intro p hp
  refine forces_of_dense fun q hq => ?_
  by_cases h : q ⊩ ⨅ (z : Y) (_ : WellOrderingRel z y), (φ z)ᶜ
  · exact ⟨q, le_rfl, forces_iSup_of y (forces_inf.2 ⟨hp.mono hq, h⟩)⟩
  · obtain ⟨z, hz⟩ := exists_not_forces_of_not_forces_iInf h
    obtain ⟨hzy, hz'⟩ := exists_not_forces_of_not_forces_iInf hz
    obtain ⟨r, hr, hφz⟩ : ∃ r ≤ q, r ⊩ φ z := by
      by_contra hn
      exact hz' (forces_compl_of_not_exists hn)
    exact ⟨r, hr, hφz.of_le (ih z hzy)⟩

/-- Every family of Boolean values has a disjoint refinement with the same supremum. -/
theorem exists_disjoint_refine {Y : Type v} (φ : Y → RO P) :
    ∃ c : Y → RO P, (∀ y, c y ≤ φ y) ∧ (∀ y z, y ≠ z → c y ⊓ c z = ⊥) ∧
      ⨆ y, φ y ≤ ⨆ y, c y :=
  ⟨disjointRefine φ, disjointRefine_le φ, disjointRefine_disj φ, le_iSup_disjointRefine φ⟩

/-! ## The maximum principle -/

namespace EName

variable {X : Type u}

/-- A Boolean-valued predicate of element names is extensional if names agreeing below `c` have
values agreeing below `c`. -/
def Extensional (φ : EName X P → RO P) : Prop :=
  ∀ (c : RO P) (e e' : EName X P), (∀ x, c ⊓ e.val x = c ⊓ e'.val x) → c ⊓ φ e ≤ φ e'

/-- Extensional predicates of sequences of element names. -/
def ExtensionalSeq (φ : (ℕ → EName X P) → RO P) : Prop :=
  ∀ (c : RO P) (f g : ℕ → EName X P), (∀ n x, c ⊓ (f n).val x = c ⊓ (g n).val x) →
    c ⊓ φ f ≤ φ g

/-- Maximum principle: the supremum of an extensional predicate over all element names is
attained by one name. -/
theorem exists_max [Nonempty X] (φ : EName X P → RO P) (hφ : Extensional φ) :
    ∃ m : EName X P, ⨆ e, φ e = φ m := by
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_disjoint_refine φ
  obtain ⟨m, hm⟩ := exists_mix c hc2 (fun e => e)
  refine ⟨m, le_antisymm (hc3.trans (iSup_le fun e => ?_)) (le_iSup φ m)⟩
  exact le_trans (le_inf le_rfl (hc1 e)) (hφ (c e) e m fun x => (hm e x).symm)

/-- Maximum principle for sequences of element names. -/
theorem exists_max_seq [Nonempty X] (φ : (ℕ → EName X P) → RO P) (hφ : ExtensionalSeq φ) :
    ∃ m : ℕ → EName X P, ⨆ f, φ f = φ m := by
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_disjoint_refine φ
  choose m hm using fun n : ℕ => exists_mix c hc2 (fun f : ℕ → EName X P => f n)
  refine ⟨m, le_antisymm (hc3.trans (iSup_le fun f => ?_)) (le_iSup φ m)⟩
  exact le_trans (le_inf le_rfl (hc1 f)) (hφ (c f) f m fun n x => (hm n f x).symm)

/-- Existential witnesses: if `p` forces that some name satisfies an extensional predicate, then
one name is forced by `p` to satisfy it. -/
theorem exists_forces_of_forces_iSup [Nonempty X] (φ : EName X P → RO P) (hφ : Extensional φ)
    {p : P} (h : p ⊩ ⨆ e, φ e) : ∃ e, p ⊩ φ e := by
  obtain ⟨m, hm⟩ := exists_max φ hφ
  exact ⟨m, hm ▸ h⟩

end EName

/-! ## Names for subsets -/

namespace SName

variable {X Y : Type u}

/-- The check name of a ground subset. -/
def check (K : Set X) : SName X P := fun x => RO.ofProp (x ∈ K)

/-- `⟦A ⊆ B⟧`. -/
def subset (A B : SName X P) : RO P := ⨅ x, A x ⇨ B x

/-- The body of `⟦A countable⟧` for a given enumeration. -/
def countBody (A : SName X P) (f : ℕ → EName X P) : RO P := ⨅ x, A x ⇨ ⨆ n, (f n).val x

/-- `⟦A countable⟧`. -/
def countable (A : SName X P) : RO P :=
  ⨆ f : ℕ → EName X P, ⨅ x, A x ⇨ ⨆ n, (f n).val x

/-- `⟦A uncountable⟧`. -/
def uncountable (A : SName X P) : RO P := (countable A)ᶜ

/-- `⟦A ≠ ∅⟧`. -/
def nonempty (A : SName X P) : RO P := ⨆ x, A x

/-- Intersection with a ground set. -/
def interGround (A : SName X P) (K : Set X) : SName X P := fun x => A x ⊓ check K x

/-- Image under a ground map. -/
def image (g : X → Y) (A : SName X P) : SName Y P := fun y => ⨆ (x : X) (_ : g x = y), A x

theorem countable_eq_iSup (A : SName X P) : countable A = ⨆ f, countBody A f := rfl

theorem forces_check {K : Set X} {x : X} {p : P} : p ⊩ check K x ↔ x ∈ K :=
  forces_ofProp

theorem forces_subset {A B : SName X P} {p : P} :
    p ⊩ subset A B ↔ ∀ x, ∀ q ≤ p, q ⊩ A x → q ⊩ B x := by
  unfold subset
  rw [forces_iInf]
  simp only [forces_himp]

theorem forces_countBody {A : SName X P} {f : ℕ → EName X P} {p : P} :
    p ⊩ countBody A f ↔ ∀ x, ∀ q ≤ p, q ⊩ A x → q ⊩ ⨆ n, (f n).val x := by
  unfold countBody
  rw [forces_iInf]
  simp only [forces_himp]

theorem countBody_le_countable (A : SName X P) (f : ℕ → EName X P) :
    countBody A f ≤ countable A :=
  le_iSup (fun f => countBody A f) f

/-- Transport of the body along names agreeing below `c`. -/
theorem countBody_transfer {c : RO P} {f g : ℕ → EName X P}
    (hfg : ∀ n x, c ⊓ (f n).val x = c ⊓ (g n).val x) (A : SName X P) :
    c ⊓ countBody A f ≤ countBody A g := by
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hc, hf⟩ := forces_inf.1 hp
  refine forces_countBody.2 fun x q hq hA => forces_of_dense fun q' hq' => ?_
  obtain ⟨r, hr, n, hn⟩ := ((forces_countBody.1 hf x q hq hA).mono hq').iSup_elim
  have h1 : r ⊩ c ⊓ (f n).val x := forces_inf.2 ⟨hc.mono ((hr.trans hq').trans hq), hn⟩
  rw [hfg n x] at h1
  exact ⟨r, hr, forces_iSup_of n (forces_inf.1 h1).2⟩

/-- Maximum principle for `⟦A countable⟧`: the supremum is attained by one enumeration. -/
theorem exists_countable_eq [Nonempty X] (A : SName X P) :
    ∃ f : ℕ → EName X P, countable A = countBody A f := by
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_disjoint_refine (fun f : ℕ → EName X P => countBody A f)
  choose m hm using fun n : ℕ => EName.exists_mix c hc2 (fun f : ℕ → EName X P => f n)
  refine ⟨m, le_antisymm ?_ (countBody_le_countable A m)⟩
  refine (hc3 : countable A ≤ _).trans (iSup_le fun f => ?_)
  exact le_trans (le_inf le_rfl (hc1 f))
    (countBody_transfer (fun n x => (hm n f x).symm) A)

/-- Monotonicity. -/
theorem countable_mono {A B : SName X P} : subset A B ⊓ countable B ≤ countable A := by
  rw [countable_eq_iSup, countable_eq_iSup, inf_iSup_eq]
  refine iSup_le fun f => le_iSup_of_le f ?_
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hs, hf⟩ := forces_inf.1 hp
  exact forces_countBody.2 fun x q hq hA =>
    forces_countBody.1 hf x q hq (forces_subset.1 hs x q hq hA)

theorem countable_mono' {A B : SName X P} (h : ∀ x, A x ≤ B x) : countable B ≤ countable A := by
  have hs : subset A B = ⊤ := eq_top_iff.2 (le_iInf fun x => le_himp_iff.2 (inf_le_right.trans (h x)))
  calc countable B = subset A B ⊓ countable B := by rw [hs, top_inf_eq]
    _ ≤ countable A := countable_mono

theorem exists_range_superset [Nonempty X] {K : Set X} (hK : K.Countable) :
    ∃ g : ℕ → X, K ⊆ Set.range g := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨g, hg⟩ := (hK.insert x₀).exists_eq_range (Set.insert_nonempty _ _)
  exact ⟨g, fun x hx => by rw [← hg]; exact Set.mem_insert_of_mem x₀ hx⟩

/-- Countable ground sets are countable. -/
theorem countable_check [Nonempty X] {K : Set X} (hK : K.Countable) :
    countable (check (P := P) K) = ⊤ := by
  obtain ⟨g, hg⟩ := exists_range_superset hK
  refine eq_top_iff.2 ((le_of_eq ?_).trans (countBody_le_countable _ (fun n => EName.const (g n))))
  refine (eq_top_iff_forall_forces.2 fun p => ?_).symm
  refine forces_countBody.2 fun x q _ hq => ?_
  obtain ⟨n, rfl⟩ := hg (forces_check.1 hq)
  exact forces_iSup_of n (EName.forces_const.2 rfl)

/-- The empty name is countable. -/
theorem countable_of_forall_eq_bot [Nonempty X] {A : SName X P} (h : ∀ x, A x = ⊥) :
    countable A = ⊤ := by
  refine eq_top_iff.2 ((countable_check (P := P) (K := (∅ : Set X)) Set.countable_empty).ge.trans
    (countable_mono' fun x => ?_))
  rw [h x]
  exact bot_le

/-- Countable unions of countable sets are countable. -/
theorem countable_iUnion [Nonempty X] {A : SName X P} (B : ℕ → SName X P) :
    (⨅ n, countable (B n)) ⊓ (⨅ x, A x ⇨ ⨆ n, B n x) ≤ countable A := by
  choose f hf using fun n => exists_countable_eq (B n)
  refine le_trans ?_ (countBody_le_countable A (fun k => f k.unpair.1 k.unpair.2))
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hB, hA⟩ := forces_inf.1 hp
  refine forces_countBody.2 fun x q hq hAx => forces_of_dense fun q' hq' => ?_
  obtain ⟨r, hr, n, hn⟩ := ((((forces_iInf.1 hA x).mono hq).mp hAx).mono hq').iSup_elim
  have hc : r ⊩ countBody (B n) (f n) := by
    rw [← hf n]
    exact (forces_iInf.1 hB n).mono ((hr.trans hq').trans hq)
  obtain ⟨r', hr', m, hm⟩ := (forces_countBody.1 hc x r le_rfl hn).iSup_elim
  refine ⟨r', hr'.trans hr, forces_iSup_of (Nat.pair n m) ?_⟩
  simp only [Nat.unpair_pair]
  exact hm

/-- Union of two countable sets. -/
theorem countable_union [Nonempty X] {A : SName X P} (B C : SName X P) :
    countable B ⊓ countable C ⊓ (⨅ x, A x ⇨ B x ⊔ C x) ≤ countable A := by
  refine le_trans ?_ (countable_iUnion (A := A) (fun n => if n = 0 then B else C))
  refine le_inf (le_iInf fun n => ?_) (le_iInf fun x => ?_)
  · by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact inf_le_left.trans inf_le_left
    · simp only [hn, ↓reduceIte]
      exact inf_le_left.trans inf_le_right
  · refine inf_le_right.trans ((iInf_le _ x).trans (himp_le_himp_left (sup_le ?_ ?_)))
    · exact le_iSup_of_le 0 (by simp)
    · exact le_iSup_of_le 1 (by simp)

/-- Countable unions indexed by a countable set of the extension. -/
theorem countable_iUnion_name [Nonempty X] {Y : Type u} [Nonempty Y] (K : SName Y P)
    (B : Y → SName X P) (A : SName X P) :
    countable K ⊓ (⨅ y, K y ⇨ countable (B y)) ⊓ (⨅ x, A x ⇨ ⨆ y, K y ⊓ B y x) ≤
      countable A := by
  obtain ⟨f, hf⟩ := exists_countable_eq K
  choose g hg using fun y => exists_countable_eq (B y)
  choose h hh using fun (n m : ℕ) =>
    EName.exists_mix (fun y => (f n).val y) (fun y y' hyy' => (f n).disj y y' hyy')
      (fun y => g y m)
  refine le_trans ?_ (countBody_le_countable A (fun k => h k.unpair.1 k.unpair.2))
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hp1, hA⟩ := forces_inf.1 hp
  obtain ⟨hK, hKB⟩ := forces_inf.1 hp1
  rw [hf] at hK
  refine forces_countBody.2 fun x q hq hAx => forces_of_dense fun q1 hq1 => ?_
  obtain ⟨r1, hr1, y, hy⟩ := ((((forces_iInf.1 hA x).mono hq).mp hAx).mono hq1).iSup_elim
  obtain ⟨hKy, hBy⟩ := forces_inf.1 hy
  have hr1p : r1 ≤ p := (hr1.trans hq1).trans hq
  obtain ⟨r2, hr2, n, hn⟩ := (forces_countBody.1 hK y r1 hr1p hKy).iSup_elim
  have hcB : r2 ⊩ countBody (B y) (g y) := by
    rw [← hg y]
    exact ((forces_iInf.1 hKB y).mono (hr2.trans hr1p)).mp (hKy.mono hr2)
  obtain ⟨r3, hr3, m, hm⟩ := (forces_countBody.1 hcB x r2 le_rfl (hBy.mono hr2)).iSup_elim
  have h1 : r3 ⊩ (f n).val y ⊓ (g y m).val x := forces_inf.2 ⟨hn.mono hr3, hm⟩
  have e : (f n).val y ⊓ (h n m).val x = (f n).val y ⊓ (g y m).val x := hh n m y x
  rw [← e] at h1
  refine ⟨r3, hr3.trans (hr2.trans hr1), forces_iSup_of (Nat.pair n m) ?_⟩
  simp only [Nat.unpair_pair]
  exact (forces_inf.1 h1).2

/-- Pigeonhole: an uncountable set split by a ground map into countably many pieces has an
uncountable piece. -/
theorem uncountable_fiber [Nonempty X] {Q : Type v} [Countable Q] (g : X → Q) (A : SName X P) :
    uncountable A ≤ ⨆ q, uncountable (fun x => A x ⊓ check {x | g x = q} x) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nonempty Q := ⟨g x₀⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat Q
  unfold uncountable
  rw [compl_le_iff_compl_le, compl_iSup]
  simp only [compl_compl]
  refine le_trans ?_ (countable_iUnion (A := A) (fun n x => A x ⊓ check {x | g x = s n} x))
  refine le_inf (le_iInf fun n => iInf_le _ (s n)) (le_iInf fun x => ?_)
  refine le_himp_iff.2 (inf_le_right.trans ?_)
  obtain ⟨n, hn⟩ := hs (g x)
  refine le_iSup_of_le n (le_inf le_rfl ?_)
  rw [le_iff_forall_forces]
  intro p _
  exact forces_check.2 hn.symm

/-- An uncountable set is not covered by a countable one. -/
theorem exists_not_mem [Nonempty X] (A K : SName X P) :
    uncountable A ⊓ countable K ≤ ⨆ x, A x ⊓ (K x)ᶜ := by
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hA, hK⟩ := forces_inf.1 hp
  refine forces_of_dense fun q hq => ?_
  by_contra hne
  push Not at hne
  have hsub : q ⊩ subset A K := by
    refine forces_subset.2 fun x r hr hAx => forces_of_not_exists_compl ?_
    rintro ⟨r', hr', hK'⟩
    exact hne r' (hr'.trans hr) (forces_iSup_of x (forces_inf.2 ⟨hAx.mono hr', hK'⟩))
  exact ((forces_inf.2 ⟨hsub, hK.mono hq⟩).of_le countable_mono).not_compl (hA.mono hq)

/-- Images of countable sets are countable. -/
theorem countable_image [Nonempty X] [Nonempty Y] (g : X → Y) (A : SName X P) :
    countable A ≤ countable (image g A) := by
  rw [countable_eq_iSup]
  refine iSup_le fun f => le_trans ?_ (countBody_le_countable _ (fun n => (f n).map g))
  rw [le_iff_forall_forces]
  intro p hp
  refine forces_countBody.2 fun y q hq hy => forces_of_dense fun q1 hq1 => ?_
  obtain ⟨r1, hr1, x, hx⟩ := (hy.mono hq1).iSup_elim
  obtain ⟨r2, hr2, hgx, hAx⟩ := hx.iSup_elim
  obtain ⟨r3, hr3, n, hn⟩ :=
    (forces_countBody.1 hp x r2 (hr2.trans ((hr1.trans hq1).trans hq)) hAx).iSup_elim
  subst hgx
  exact ⟨r3, hr3.trans (hr2.trans hr1), forces_iSup_of n (EName.forces_map hn)⟩

/-- A set with no two distinct members is countable. -/
theorem countable_of_subsingleton [Nonempty X] (J : SName X P) :
    (⨆ (i : X) (j : X) (_ : i ≠ j), J i ⊓ J j)ᶜ ≤ countable J := by
  set c : RO P := (⨆ (i : X) (j : X) (_ : i ≠ j), J i ⊓ J j)ᶜ with hcdef
  have hdisj : ∀ i j, i ≠ j → (c ⊓ J i) ⊓ (c ⊓ J j) = ⊥ := by
    intro i j hij
    refine eq_bot_of_forall fun p hp => ?_
    obtain ⟨h1, h2⟩ := forces_inf.1 hp
    have h5 : p ⊩ ⨆ (i : X) (j : X) (_ : i ≠ j), J i ⊓ J j :=
      forces_iSup_of i (forces_iSup_of j (forces_iSup_of hij
        (forces_inf.2 ⟨(forces_inf.1 h1).2, (forces_inf.1 h2).2⟩)))
    exact h5.not_compl (forces_inf.1 h1).1
  obtain ⟨m, hm⟩ := EName.exists_mix (fun i => c ⊓ J i) hdisj (fun i => EName.const i)
  refine le_trans ?_ (countBody_le_countable J (fun _ => m))
  rw [le_iff_forall_forces]
  intro p hp
  refine forces_countBody.2 fun x q hq hJ => forces_iSup_of 0 ?_
  have h1 : q ⊩ (c ⊓ J x) ⊓ (EName.const x : EName X P).val x :=
    forces_inf.2 ⟨forces_inf.2 ⟨hp.mono hq, hJ⟩, EName.forces_const.2 rfl⟩
  have e : (c ⊓ J x) ⊓ m.val x = (c ⊓ J x) ⊓ (EName.const x : EName X P).val x := hm x x
  rw [← e] at h1
  exact (forces_inf.1 h1).2

/-- An uncountable set has two distinct members. -/
theorem uncountable_le_pair [Nonempty X] (J : SName X P) :
    uncountable J ≤ ⨆ (i : X) (j : X) (_ : i ≠ j), J i ⊓ J j := by
  unfold uncountable
  rw [compl_le_iff_compl_le]
  exact countable_of_subsingleton J

/-- Pigeonhole for a map given by element names: if the image of an uncountable set is countable,
some fibre over a member of the image is uncountable. -/
theorem uncountable_fiber_name [Nonempty X] [Nonempty Y] (J : SName X P) (a : X → EName Y P) :
    uncountable J ⊓ countable (fun y => ⨆ i, J i ⊓ (a i).val y) ≤
      ⨆ y, (⨆ i, J i ⊓ (a i).val y) ⊓ uncountable (fun i => J i ⊓ (a i).val y) := by
  set A : SName Y P := fun y => ⨆ i, J i ⊓ (a i).val y with hA
  have hcov : ∀ i, J i ≤ ⨆ y, A y ⊓ (J i ⊓ (a i).val y) := by
    intro i
    rw [le_iff_forall_forces]
    intro p hp
    refine forces_of_dense fun q hq => ?_
    obtain ⟨r, hr, y, hy⟩ := (a i).exists_forces q
    have h1 : r ⊩ J i ⊓ (a i).val y := forces_inf.2 ⟨(hp.mono hq).mono hr, hy⟩
    exact ⟨r, hr, forces_iSup_of y (forces_inf.2 ⟨forces_iSup_of i h1, h1⟩)⟩
  have key := countable_iUnion_name A (fun y i => J i ⊓ (a i).val y) J
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hunc, hctbl⟩ := forces_inf.1 hp
  refine forces_of_not_exists_compl fun ⟨q, hq, hcq⟩ => ?_
  have hall : q ⊩ ⨅ y, A y ⇨ countable (fun i => J i ⊓ (a i).val y) := by
    refine forces_iInf.2 fun y => forces_himp.2 fun r hr hAy => forces_of_not_exists_compl ?_
    rintro ⟨r', hr', hu⟩
    have h5 : r' ⊩ ⨆ y, A y ⊓ uncountable (fun i => J i ⊓ (a i).val y) :=
      forces_iSup_of y (forces_inf.2 ⟨hAy.mono hr', hu⟩)
    exact h5.not_compl (hcq.mono (hr'.trans hr))
  have hJ : q ⊩ ⨅ i, J i ⇨ ⨆ y, A y ⊓ (J i ⊓ (a i).val y) :=
    forces_iInf.2 fun i => forces_himp.2 fun r _ hr => hr.of_le (hcov i)
  have := (forces_inf.2 ⟨forces_inf.2 ⟨hctbl.mono hq, hall⟩, hJ⟩).of_le key
  exact this.not_compl (hunc.mono hq)

end SName

/-! ## Greedy maximal families

PROOF.md chooses families inside the extension by recursions of length `ω₁` ("递归选 `ω₁` 个……,
每一步只需避开此前的可数并").  Inside the Boolean-valued setting these become greedy maximal
families along a ground well-order: `greedyR A R` keeps `x ∈ A` unless an earlier kept `y` is in
conflict `R x y` with it. -/

section Greedy

variable {X : Type u}

/-- The greedy subfamily of `A` avoiding the conflict relation `R`, along a ground well-founded
relation `rel`. -/
def greedyR (rel : X → X → Prop) (hwf : WellFounded rel) (A : SName X P) (R : X → X → RO P) :
    SName X P :=
  hwf.fix fun x M => A x ⊓ ⨅ (y : X) (h : rel y x), (M y h ⊓ R x y)ᶜ

theorem greedyR_eq (rel : X → X → Prop) (hwf : WellFounded rel) (A : SName X P)
    (R : X → X → RO P) (x : X) :
    greedyR rel hwf A R x = A x ⊓ ⨅ (y : X) (_ : rel y x), (greedyR rel hwf A R y ⊓ R x y)ᶜ :=
  hwf.fix_eq _ x

theorem greedyR_le (rel : X → X → Prop) (hwf : WellFounded rel) (A : SName X P)
    (R : X → X → RO P) (x : X) : greedyR rel hwf A R x ≤ A x := by
  rw [greedyR_eq]
  exact inf_le_left

theorem greedyR_pairwise (rel : X → X → Prop) (hwf : WellFounded rel)
    (htri : ∀ x y, rel x y ∨ x = y ∨ rel y x) (A : SName X P) (R : X → X → RO P)
    (hR : ∀ x y, R x y = R y x) (x y : X) (hxy : x ≠ y) :
    greedyR rel hwf A R x ⊓ greedyR rel hwf A R y ⊓ R x y = ⊥ := by
  have aux : ∀ a b, rel a b → greedyR rel hwf A R a ⊓ greedyR rel hwf A R b ⊓ R b a = ⊥ := by
    intro a b hab
    refine eq_bot_of_forall fun p hp => ?_
    obtain ⟨h12, h3⟩ := forces_inf.1 hp
    obtain ⟨h1, h2⟩ := forces_inf.1 h12
    rw [greedyR_eq] at h2
    have hc := forces_iInf.1 (forces_iInf.1 (forces_inf.1 h2).2 a) hab
    exact (forces_inf.2 ⟨h1, h3⟩).not_compl hc
  rcases htri x y with h | h | h
  · rw [hR]
    exact aux x y h
  · exact (hxy h).elim
  · rw [inf_comm (greedyR rel hwf A R x)]
    exact aux y x h

theorem greedyR_maximal (rel : X → X → Prop) (hwf : WellFounded rel) (A : SName X P)
    (R : X → X → RO P) (x : X) :
    A x ≤ greedyR rel hwf A R x ⊔ ⨆ y, greedyR rel hwf A R y ⊓ R x y := by
  rw [le_iff_forall_forces]
  intro p hp
  refine forces_sup.2 fun q hq => ?_
  by_cases h : q ⊩ ⨅ (y : X) (_ : rel y x), (greedyR rel hwf A R y ⊓ R x y)ᶜ
  · refine ⟨q, le_rfl, Or.inl ?_⟩
    rw [greedyR_eq]
    exact forces_inf.2 ⟨hp.mono hq, h⟩
  · obtain ⟨y, hy⟩ := exists_not_forces_of_not_forces_iInf h
    obtain ⟨_, hy'⟩ := exists_not_forces_of_not_forces_iInf hy
    obtain ⟨r, hr, hry⟩ : ∃ r ≤ q, r ⊩ greedyR rel hwf A R y ⊓ R x y := by
      by_contra hn
      exact hy' (forces_compl_of_not_exists hn)
    exact ⟨r, hr, Or.inr (forces_iSup_of y hry)⟩

variable [LinearOrder X] [WellFoundedLT X]

/-- The greedy subfamily of `A` avoiding the (symmetric) conflict relation `R`, along a ground
well-order of `X`. -/
def greedy (A : SName X P) (R : X → X → RO P) : SName X P :=
  greedyR (· < ·) wellFounded_lt A R

theorem greedy_le (A : SName X P) (R : X → X → RO P) (x : X) : greedy A R x ≤ A x :=
  greedyR_le _ _ A R x

theorem greedy_pairwise (A : SName X P) (R : X → X → RO P) (hR : ∀ x y, R x y = R y x)
    (x y : X) (hxy : x ≠ y) : greedy A R x ⊓ greedy A R y ⊓ R x y = ⊥ :=
  greedyR_pairwise _ _ (fun a b => lt_trichotomy a b) A R hR x y hxy

theorem greedy_maximal (A : SName X P) (R : X → X → RO P) (x : X) :
    A x ≤ greedy A R x ⊔ ⨆ y, greedy A R y ⊓ R x y :=
  greedyR_maximal _ _ A R x

end Greedy

/-- The greedy family along the canonical well-order `WellOrderingRel` of an arbitrary type. -/
def greedyW {X : Type u} (A : SName X P) (R : X → X → RO P) : SName X P :=
  greedyR WellOrderingRel inferInstance A R

theorem greedyW_le {X : Type u} (A : SName X P) (R : X → X → RO P) (x : X) :
    greedyW A R x ≤ A x :=
  greedyR_le _ _ A R x

theorem greedyW_pairwise {X : Type u} (A : SName X P) (R : X → X → RO P)
    (hR : ∀ x y, R x y = R y x) (x y : X) (hxy : x ≠ y) :
    greedyW A R x ⊓ greedyW A R y ⊓ R x y = ⊥ :=
  greedyR_pairwise _ _ (trichotomous_of (WellOrderingRel : X → X → Prop)) A R hR x y hxy

theorem greedyW_maximal {X : Type u} (A : SName X P) (R : X → X → RO P) (x : X) :
    A x ≤ greedyW A R x ⊔ ⨆ y, greedyW A R y ⊓ R x y :=
  greedyR_maximal _ _ A R x

/-! ## The Δ-system lemma inside the extension -/

section Delta

variable {X Y : Type u} [DecidableEq Y]

/-- `⟦B` is a Δ-system with root `r` along `s⟧`: distinct members have `s a ∩ s b = r`. -/
def deltaVal (s : X → Finset Y) (B : SName X P) (r : Finset Y) : RO P :=
  ⨅ (a : X) (b : X) (_ : a ≠ b), (B a ⊓ B b ⇨ RO.ofProp (s a ∩ s b = r))

/-- The conclusion of the Δ-system lemma for `A` along `s`. -/
def deltaRHS (s : X → Finset Y) (A : SName X P) : RO P :=
  ⨆ (r : Finset Y) (B : SName X P), SName.subset B A ⊓ SName.uncountable B ⊓ deltaVal s B r

theorem forces_deltaVal {s : X → Finset Y} {B : SName X P} {r : Finset Y} {p : P} :
    p ⊩ deltaVal s B r ↔ ∀ a b, a ≠ b → ∀ q ≤ p, q ⊩ B a → q ⊩ B b → s a ∩ s b = r := by
  constructor
  · intro h a b hab q hq hqa hqb
    exact forces_ofProp.1 (forces_himp.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 h a) b) hab)
      q hq (forces_inf.2 ⟨hqa, hqb⟩))
  · intro h
    exact forces_iInf.2 fun a => forces_iInf.2 fun b => forces_iInf.2 fun hab =>
      forces_himp.2 fun q hq hq' =>
        forces_ofProp.2 (h a b hab q hq (forces_inf.1 hq').1 (forces_inf.1 hq').2)

theorem deltaRHS_mono {s : X → Finset Y} {A A' : SName X P} (h : ∀ a, A a ≤ A' a) :
    deltaRHS s A ≤ deltaRHS s A' :=
  iSup_mono fun _ => iSup_mono fun _ =>
    inf_le_inf_right _ (inf_le_inf_right _ (iInf_mono fun x => himp_le_himp_left (h x)))

theorem delta_aux [Nonempty X] (n : ℕ) :
    ∀ (s : X → Finset Y) (A : SName X P), (∀ a, (s a).card ≠ n → A a = ⊥) →
      SName.uncountable A ≤ deltaRHS s A := by
  induction n with
  | zero =>
    intro s A hA
    unfold deltaRHS
    refine le_iSup_of_le ∅ (le_iSup_of_le A ?_)
    refine le_inf (le_inf ?_ le_rfl) ?_
    · exact le_iInf fun x => le_himp_iff.2 inf_le_right
    · rw [le_iff_forall_forces]
      intro p _
      refine forces_deltaVal.2 fun a b _ q _ hqa _ => ?_
      by_cases ha : (s a).card = 0
      · rw [Finset.card_eq_zero.1 ha, Finset.empty_inter]
      · rw [hA a ha] at hqa
        exact (not_forces_bot q hqa).elim
  | succ n ih =>
    intro s A hA
    by_cases hY : Nonempty Y
    swap
    · have hbot : ∀ a, A a = ⊥ := fun a => by
        refine hA a fun hc => ?_
        have hne : (s a).Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨y, _⟩ := hne
        exact hY ⟨y⟩
      have hc := SName.countable_of_forall_eq_bot hbot
      unfold SName.uncountable
      rw [hc, compl_top]
      exact bot_le
    let Ay : Y → SName X P := fun y a => A a ⊓ RO.ofProp (y ∈ s a)
    have hAyle : ∀ y a, Ay y a ≤ A a := fun _ _ => inf_le_left
    -- Case 1: some point lies in uncountably many members.
    have h1 : ∀ y, SName.uncountable (Ay y) ≤ deltaRHS s A := by
      intro y
      have hIH := ih (fun a => (s a).erase y) (Ay y) (by
        intro a ha
        have ha' : ((s a).erase y).card ≠ n := ha
        by_cases hy : y ∈ s a
        · have hc : (s a).card ≠ n + 1 := by
            rw [Finset.card_erase_of_mem hy] at ha'
            omega
          show A a ⊓ RO.ofProp (y ∈ s a) = ⊥
          rw [hA a hc, bot_inf_eq]
        · show A a ⊓ RO.ofProp (y ∈ s a) = ⊥
          rw [RO.ofProp_neg hy, inf_bot_eq])
      refine hIH.trans ?_
      unfold deltaRHS
      refine iSup_le fun r => iSup_le fun B => le_iSup_of_le (insert y r) (le_iSup_of_le B ?_)
      rw [le_iff_forall_forces]
      intro p hp
      obtain ⟨hp12, hd⟩ := forces_inf.1 hp
      obtain ⟨hsub, hunc⟩ := forces_inf.1 hp12
      refine forces_inf.2 ⟨forces_inf.2 ⟨?_, hunc⟩, ?_⟩
      · exact SName.forces_subset.2 fun x q hq hB =>
          (SName.forces_subset.1 hsub x q hq hB).of_le (hAyle y x)
      · refine forces_deltaVal.2 fun a b hab q hq hqa hqb => ?_
        have h0 : (s a).erase y ∩ (s b).erase y = r := forces_deltaVal.1 hd a b hab q hq hqa hqb
        have hya : y ∈ s a := forces_ofProp.1 (forces_inf.1 (SName.forces_subset.1 hsub a q hq hqa)).2
        have hyb : y ∈ s b := forces_ofProp.1 (forces_inf.1 (SName.forces_subset.1 hsub b q hq hqb)).2
        rw [← Finset.insert_erase hya, ← Finset.insert_erase hyb, ← Finset.insert_inter_distrib,
          h0]
    -- Case 2: every point lies in countably many members; take a greedy disjoint family.
    have := hY
    have h2 : SName.uncountable A ⊓ (⨅ y, SName.countable (Ay y)) ≤ deltaRHS s A := by
      let R : X → X → RO P := fun a b => RO.ofProp ((s a ∩ s b).Nonempty)
      have hR : ∀ a b, R a b = R b a := fun a b => by
        show RO.ofProp ((s a ∩ s b).Nonempty) = RO.ofProp ((s b ∩ s a).Nonempty)
        rw [Finset.inter_comm]
      let G : SName X P := greedyW A R
      have hGA : ∀ a, G a ≤ A a := greedyW_le A R
      -- the union of the supports of `G`
      let U : SName Y P := fun y => ⨆ b, G b ⊓ RO.ofProp (y ∈ s b)
      have hU : SName.countable G ≤ SName.countable U := by
        refine le_trans ?_ (SName.countable_iUnion_name G (fun b => SName.check (↑(s b) : Set Y)) U)
        refine le_inf (le_inf le_rfl ?_) ?_
        · refine le_top.trans (le_iInf fun b => le_of_eq ?_)
          rw [SName.countable_check (s b).countable_toSet, himp_top]
        · refine le_top.trans (le_iInf fun y => le_himp_iff.2 (inf_le_right.trans ?_))
          exact le_rfl
      have hmax : ∀ a, A a ≤ G a ⊔ ⨆ y, U y ⊓ Ay y a := by
        intro a
        rw [le_iff_forall_forces]
        intro p hp
        have hm := hp.of_le (greedyW_maximal A R a)
        refine forces_sup.2 fun q hq => ?_
        obtain ⟨r, hr, hor⟩ := (hm.mono hq).sup_elim
        rcases hor with h | h
        · exact ⟨r, hr, Or.inl h⟩
        · obtain ⟨r', hr', b, hb⟩ := h.iSup_elim
          obtain ⟨hGb, hRab⟩ := forces_inf.1 hb
          obtain ⟨y, hy⟩ := forces_ofProp.1 hRab
          obtain ⟨hya, hyb⟩ := Finset.mem_inter.1 hy
          refine ⟨r', hr'.trans hr, Or.inr (forces_iSup_of y (forces_inf.2 ⟨?_, ?_⟩))⟩
          · exact forces_iSup_of b (forces_inf.2 ⟨hGb, forces_ofProp.2 hyb⟩)
          · exact forces_inf.2 ⟨((hp.mono hq).mono hr).mono hr', forces_ofProp.2 hya⟩
      have hctbl : SName.countable G ⊓ (⨅ y, SName.countable (Ay y)) ≤ SName.countable A := by
        refine le_trans ?_ (SName.countable_union (A := A) G (fun a => ⨆ y, U y ⊓ Ay y a))
        refine le_inf (le_inf inf_le_left ?_) ?_
        · refine le_trans ?_ (SName.countable_iUnion_name U Ay _)
          refine le_inf (le_inf (inf_le_left.trans hU) ?_) ?_
          · exact inf_le_right.trans (le_iInf fun y => (iInf_le _ y).trans le_himp)
          · exact le_top.trans (le_iInf fun a => le_himp_iff.2 (inf_le_right.trans le_rfl))
        · exact le_top.trans (le_iInf fun a => le_himp_iff.2 (inf_le_right.trans (hmax a)))
      unfold deltaRHS
      refine le_iSup_of_le ∅ (le_iSup_of_le G ?_)
      rw [le_iff_forall_forces]
      intro p hp
      obtain ⟨hunc, hcy⟩ := forces_inf.1 hp
      refine forces_inf.2 ⟨forces_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact SName.forces_subset.2 fun x q _ hq => hq.of_le (hGA x)
      · refine forces_compl.2 fun q hq hGq => ?_
        exact ((forces_inf.2 ⟨hGq, hcy.mono hq⟩).of_le hctbl).not_compl (hunc.mono hq)
      · refine forces_deltaVal.2 fun a b hab q _ hqa hqb => ?_
        by_contra hne
        have hR' : q ⊩ R a b := forces_ofProp.2 (Finset.nonempty_iff_ne_empty.2 hne)
        exact Forces.not_of_disjoint (greedyW_pairwise A R hR a b hab)
          (forces_inf.2 ⟨hqa, hqb⟩) hR'
    calc SName.uncountable A
        ≤ (⨆ y, SName.uncountable (Ay y)) ⊔
            (SName.uncountable A ⊓ (⨆ y, SName.uncountable (Ay y))ᶜ) := by
          calc SName.uncountable A
              = SName.uncountable A ⊓ (⨆ y, SName.uncountable (Ay y)) ⊔
                  SName.uncountable A ⊓ (⨆ y, SName.uncountable (Ay y))ᶜ :=
                sup_inf_inf_compl.symm
            _ ≤ _ := sup_le_sup_right inf_le_right _
      _ ≤ deltaRHS s A := by
          refine sup_le (iSup_le h1) ?_
          rw [compl_iSup]
          simp only [SName.uncountable, compl_compl]
          exact h2

/-- The Δ-system lemma inside the extension, along a ground map `s` to finite sets: an uncountable
`A` has an uncountable subset `B` on which `s` is a Δ-system with a ground root. -/
theorem delta_system_name_gen [Nonempty X] (s : X → Finset Y) (A : SName X P) :
    SName.uncountable A ≤ deltaRHS s A := by
  refine (SName.uncountable_fiber (fun a => (s a).card) A).trans (iSup_le fun n => ?_)
  refine (delta_aux n s _ ?_).trans (deltaRHS_mono fun a => inf_le_left)
  intro a ha
  show A a ⊓ RO.ofProp ((s a).card = n) = ⊥
  rw [RO.ofProp_neg ha, inf_bot_eq]

end Delta

/-- Inside the extension, an uncountable family of finite subsets of a ground set has an
uncountable Δ-subfamily (with a ground root, since the root is a finite subset of a ground set).
(PROOF.md 引理 2：「对条件的有限因子支撑取 Δ 系统」.) -/
theorem delta_system_name {Y : Type u} [DecidableEq Y] (A : SName (Finset Y) P) :
    SName.uncountable A ≤
      ⨆ (r : Finset Y) (B : SName (Finset Y) P),
        SName.subset B A ⊓ SName.uncountable B ⊓
          ⨅ (a : Finset Y) (b : Finset Y) (_ : a ≠ b),
            (B a ⊓ B b ⇨ SName.check {_x | a ∩ b = r} a) :=
  delta_system_name_gen (fun a => a) A

/-! ## Countably closed forcings -/

section Closed

/-- A countably closed forcing meets countably many open sets that are dense below `p`, below `p`. -/
theorem countably_closed_meet (hcc : CountablyClosed P) (p : P) (D : ℕ → Set P)
    (hD : ∀ n, ∀ q ≤ p, ∃ q' ≤ q, q' ∈ D n)
    (hdown : ∀ n, ∀ q q', q' ≤ q → q ∈ D n → q' ∈ D n) :
    ∃ q ≤ p, ∀ n, q ∈ D n := by
  have step : ∀ (n : ℕ) (q : {q : P // q ≤ p}), ∃ q' : {q : P // q ≤ p}, q'.1 ≤ q.1 ∧ q'.1 ∈ D n :=
    fun n q => by
      obtain ⟨q', hq', hD'⟩ := hD n q.1 q.2
      exact ⟨⟨q', hq'.trans q.2⟩, hq', hD'⟩
  choose nx hnx1 hnx2 using step
  let s : ℕ → {q : P // q ≤ p} := fun n => @Nat.rec (fun _ => {q : P // q ≤ p}) ⟨p, le_rfl⟩
    (fun k q => nx k q) n
  have hs : ∀ n, s (n + 1) = nx n (s n) := fun _ => rfl
  obtain ⟨q, hq⟩ := hcc (fun n => (s n).1) (fun n => by
    show (s (n + 1)).1 ≤ (s n).1
    rw [hs]
    exact hnx1 n (s n))
  refine ⟨q, hq 0, fun n => hdown n (s (n + 1)).1 q (hq (n + 1)) ?_⟩
  rw [hs]
  exact hnx2 n (s n)

/-- Deciding countably many element names below a condition of a countably closed forcing. -/
theorem decide_countably {X : Type u} (hcc : CountablyClosed P) (f : ℕ → EName X P) (p : P) :
    ∃ q ≤ p, ∃ g : ℕ → X, ∀ n, q ⊩ (f n).val (g n) := by
  obtain ⟨q, hq, hD⟩ := countably_closed_meet hcc p (fun n => {q | ∃ x, q ⊩ (f n).val x})
    (fun n q _ => (f n).exists_forces q)
    (fun n q q' hq' ⟨x, hx⟩ => ⟨x, hx.mono hq'⟩)
  have hD' : ∀ n, ∃ x, q ⊩ (f n).val x := hD
  choose g hg using hD'
  exact ⟨q, hq, g, hg⟩

/-- Deciding countably many Boolean values. -/
theorem decide_values (hcc : CountablyClosed P) (φ : ℕ → RO P) (p : P) :
    ∃ q ≤ p, ∀ n, q ⊩ φ n ∨ q ⊩ (φ n)ᶜ := by
  refine countably_closed_meet hcc p (fun n => {q | q ⊩ φ n ∨ q ⊩ (φ n)ᶜ}) ?_ ?_
  · intro n q _
    by_cases h : ∃ r ≤ q, r ⊩ φ n
    · obtain ⟨r, hr, hφ⟩ := h
      exact ⟨r, hr, Or.inl hφ⟩
    · exact ⟨q, le_rfl, Or.inr (forces_compl_of_not_exists h)⟩
  · intro n q q' hq' h
    exact h.imp (fun h => h.mono hq') (fun h => h.mono hq')

/-- A countable subset of a ground set is covered by a ground countable set, densely. -/
theorem decide_countable_cover {X : Type u} [Nonempty X] (hcc : CountablyClosed P)
    (A : SName X P) (p : P) (hp : p ⊩ SName.countable A) :
    ∃ q ≤ p, ∃ K : Set X, K.Countable ∧ q ⊩ SName.subset A (SName.check K) := by
  obtain ⟨f, hf⟩ := SName.exists_countable_eq A
  rw [hf] at hp
  obtain ⟨q, hq, g, hg⟩ := decide_countably hcc f p
  refine ⟨q, hq, Set.range g, Set.countable_range g, ?_⟩
  refine SName.forces_subset.2 fun x r hr hAx => SName.forces_check.2 ?_
  obtain ⟨r', hr', n, hn⟩ := (SName.forces_countBody.1 hp x r (hr.trans hq) hAx).iSup_elim
  exact ⟨n, (f n).eq_of_forces ((hg n).mono (hr'.trans hr)) hn⟩

/-- A countable subset of a ground set is decided to be a ground countable set, densely
(PROOF.md：「可数闭的 `C` 不增加这种地面字的可数序列」). -/
theorem decide_countable_exact {X : Type u} [Nonempty X] (hcc : CountablyClosed P)
    (A : SName X P) (p : P) (hp : p ⊩ SName.countable A) :
    ∃ q ≤ p, ∃ K : Set X, K.Countable ∧ (∀ x ∈ K, q ⊩ A x) ∧ ∀ x ∉ K, q ⊩ (A x)ᶜ := by
  obtain ⟨q1, hq1, K1, hK1, hsub⟩ := decide_countable_cover hcc A p hp
  obtain ⟨g, hg⟩ := SName.exists_range_superset hK1
  obtain ⟨q, hq, hdec⟩ := decide_values hcc (fun n => A (g n)) q1
  refine ⟨q, hq.trans hq1, {x | x ∈ K1 ∧ q ⊩ A x}, hK1.mono fun x hx => hx.1,
    fun x hx => hx.2, fun x hx => ?_⟩
  by_cases hxK : x ∈ K1
  · obtain ⟨n, rfl⟩ := hg hxK
    rcases hdec n with h | h
    · exact (hx ⟨hxK, h⟩).elim
    · exact h
  · refine forces_compl.2 fun r hr hAx => hxK ?_
    exact SName.forces_check.1 (SName.forces_subset.1 hsub x r (hr.trans hq) hAx)

end Closed

/-! ## Bridge to the OpenAI forcing core

The final model is built with the forcing of `OAI/` (names are `ZFSet` codes, atomic forcing
`MemF`/`EqF`).  A name `A : SName X Q` for a subset of a ground set, together with an injective
coding `enc : X → ZFSet` of the ground set, gives the OAI name
`{(x̌, p) | p ⊩ A x}` (`x̌` the check name of `enc x`); membership of check names in it is forced
exactly where `A` says (`SName.memF_toOAI_iff`), and every member is locally a check name
(`SName.memF_toOAI_cases`). -/

section OAIBridge

open OAI.PartitionConsistency.SetForcingNames

variable {Q : Type u} [PartialOrder Q] [OrderTop Q] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{w} Q Γ)

/-- Check names are fixed by the group. -/
theorem oai_check_smul_eq (g : Γ) (y : ZFSet.{w}) :
    g • (SymmetricSystem.Name.check (S := S) y) = SymmetricSystem.Name.check y :=
  Subtype.ext (ConditionAction.Name.smul_check (S.code_mem ⊤) g (S.code_top_fixed g) y)

/-- Forced equality of check names is equality. -/
theorem oai_eq_of_eqF_check :
    ∀ (a b : ZFSet.{w}) (r : Q),
      S.atomic.EqF r (SymmetricSystem.Name.check a) (SymmetricSystem.Name.check b) → a = b := by
  intro a
  induction a using ZFSet.inductionOn with
  | h a ih =>
    intro b r h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hm : S.atomic.MemF r (SymmetricSystem.Name.check z) (SymmetricSystem.Name.check b) :=
        (S.atomic.mem_congr (S.atomic.eq_refl r _) h).1 (S.check_mem_of_mem hz r)
      obtain ⟨r', _, y, hy, heq⟩ := (S.mem_check b _ r).1 hm r le_rfl
      rwa [ih z hz y r' heq]
    · intro hz
      have hm : S.atomic.MemF r (SymmetricSystem.Name.check z) (SymmetricSystem.Name.check a) :=
        (S.atomic.mem_congr (S.atomic.eq_refl r _) (S.atomic.eq_symm h)).1
          (S.check_mem_of_mem hz r)
      obtain ⟨r', _, y, hy, heq⟩ := (S.mem_check a _ r).1 hm r le_rfl
      rwa [← ih y hy z r' (S.atomic.eq_symm heq)]

theorem oai_eqF_check_iff (a b : ZFSet.{w}) (r : Q) :
    S.atomic.EqF r (SymmetricSystem.Name.check a) (SymmetricSystem.Name.check b) ↔ a = b :=
  ⟨oai_eq_of_eqF_check S a b r, fun h => by subst h; exact S.atomic.eq_refl r _⟩

variable {X : Type u} [Small.{w} X]

/-- The OAI name of `A : SName X Q`: the pairs `(check (enc x), p)` with `p ⊩ A x`.  It is
hereditarily symmetric when `A` is invariant under a subgroup in the filter (for the trivial
group take `H = ⊤`). -/
def SName.toOAI (enc : X → ZFSet.{w}) (A : SName X Q) (H : Subgroup Γ) (hH : H ∈ S.filter)
    (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ A x → S.move g p ⊩ A x) : S.Name :=
  S.collect (fun x => SymmetricSystem.Name.check (enc x)) (fun x p => p ⊩ A x) H hH
    (fun g hg x p hp => ⟨x, (oai_check_smul_eq S g (enc x)).symm, hinv g hg x p hp⟩)

theorem SName.edge_toOAI (enc : X → ZFSet.{w}) (A : SName X Q) (H : Subgroup Γ)
    (hH : H ∈ S.filter) (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ A x → S.move g p ⊩ A x)
    (ν c : ZFSet.{w}) :
    ZFSet.pair ν c ∈ (A.toOAI S enc H hH hinv).raw ↔
      ∃ x p, p ⊩ A x ∧ (SymmetricSystem.Name.check (S := S) (enc x)).raw = ν ∧ S.code p = c :=
  S.edge_collectRaw (fun x => SymmetricSystem.Name.check (enc x)) (fun x p => p ⊩ A x) ν c

/-- Membership of a check name in the bridged name is forced exactly where `A` says. -/
theorem SName.memF_toOAI_iff (enc : X → ZFSet.{w}) (henc : Function.Injective enc)
    (A : SName X Q) (H : Subgroup Γ) (hH : H ∈ S.filter)
    (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ A x → S.move g p ⊩ A x) (x : X) (p : Q) :
    S.atomic.MemF p (SymmetricSystem.Name.check (enc x)) (A.toOAI S enc H hH hinv) ↔ p ⊩ A x := by
  constructor
  · intro h
    refine forces_of_dense fun q hq => ?_
    obtain ⟨r, hr, τ, c, he, hrc, heq⟩ := (S.mem_iff.1 h) q hq
    obtain ⟨x', p', hp', hτ, hc⟩ := (SName.edge_toOAI S enc A H hH hinv _ _).1 he
    have hpc : p' = c := S.code_injective hc
    subst hpc
    have hτ' : SymmetricSystem.Name.check (S := S) (enc x') = τ := SymmetricSystem.Name.ext hτ
    subst hτ'
    have hxx : x = x' := henc (oai_eq_of_eqF_check S _ _ r heq)
    subst hxx
    exact ⟨r, hr, hp'.mono hrc⟩
  · intro h
    exact S.mem_of_edge ((SName.edge_toOAI S enc A H hH hinv _ _).2 ⟨x, p, h, rfl, rfl⟩) le_rfl

/-- Every member of the bridged name is, densely, a check name of a member of `A`. -/
theorem SName.memF_toOAI_cases (enc : X → ZFSet.{w}) (A : SName X Q) (H : Subgroup Γ)
    (hH : H ∈ S.filter) (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ A x → S.move g p ⊩ A x)
    (ν : S.Name) (p : Q) (h : S.atomic.MemF p ν (A.toOAI S enc H hH hinv)) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ x, r ⊩ A x ∧ S.atomic.EqF r ν (SymmetricSystem.Name.check (enc x)) := by
  intro q hq
  obtain ⟨r, hr, τ, c, he, hrc, heq⟩ := (S.mem_iff.1 h) q hq
  obtain ⟨x', p', hp', hτ, hc⟩ := (SName.edge_toOAI S enc A H hH hinv _ _).1 he
  have hpc : p' = c := S.code_injective hc
  subst hpc
  have hτ' : SymmetricSystem.Name.check (S := S) (enc x') = τ := SymmetricSystem.Name.ext hτ
  subst hτ'
  exact ⟨r, hr, x', hp'.mono hrc, heq⟩

/-- In the formula forcing of `OAI/`: `p ⊩ x̌ ∈ A` exactly when `p ⊩ A x`. -/
theorem SName.forces_mem_toOAI (enc : X → ZFSet.{w}) (henc : Function.Injective enc)
    (A : SName X Q) (H : Subgroup Γ) (hH : H ∈ S.filter)
    (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ A x → S.move g p ⊩ A x) (x : X) (p : Q) :
    S.Forces ![SymmetricSystem.Name.check (enc x), A.toOAI S enc H hH hinv] p
        (OAI.PartitionConsistency.Formula.mem 0 1) ↔ p ⊩ A x :=
  SName.memF_toOAI_iff S enc henc A H hH hinv x p

/-- The OAI name of an element name `e : EName X Q`: the pairs `(ž, p)` with `z ∈ enc x` and
`p ⊩ e = x`.  Where `e` takes the value `x`, it is forced equal to the check name of `enc x`
(`EName.eqF_toOAI`). -/
def EName.toOAI (enc : X → ZFSet.{w}) (e : EName X Q) (H : Subgroup Γ) (hH : H ∈ S.filter)
    (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ e.val x → S.move g p ⊩ e.val x) : S.Name :=
  S.collect (ι := Σ x : X, ↥(enc x)) (fun i => SymmetricSystem.Name.check i.2.1)
    (fun i p => p ⊩ e.val i.1) H hH
    (fun g hg i p hp => ⟨i, (oai_check_smul_eq S g i.2.1).symm, hinv g hg i.1 p hp⟩)

theorem EName.eqF_toOAI (enc : X → ZFSet.{w}) (e : EName X Q) (H : Subgroup Γ)
    (hH : H ∈ S.filter) (hinv : ∀ g ∈ H, ∀ x (p : Q), p ⊩ e.val x → S.move g p ⊩ e.val x)
    (x : X) (p : Q) (hp : p ⊩ e.val x) :
    S.atomic.EqF p (e.toOAI S enc H hH hinv) (SymmetricSystem.Name.check (enc x)) := by
  have hedge : ∀ (ν c : ZFSet.{w}), ZFSet.pair ν c ∈ (e.toOAI S enc H hH hinv).raw ↔
      ∃ (i : Σ x : X, ↥(enc x)) (p : Q), p ⊩ e.val i.1 ∧
        (SymmetricSystem.Name.check (S := S) i.2.1).raw = ν ∧ S.code p = c :=
    fun ν c => S.edge_collectRaw (ι := Σ x : X, ↥(enc x))
      (fun i => SymmetricSystem.Name.check i.2.1) (fun i p => p ⊩ e.val i.1) ν c
  refine S.eq_of_same_members fun ν q hq => ⟨fun h => ?_, fun h => ?_⟩
  · refine S.mem_iff.2 fun q' hq' => ?_
    obtain ⟨r, hr, τ, c, he, hrc, heq⟩ := (S.mem_iff.1 h) q' hq'
    obtain ⟨i, p', hp', hτ, hc⟩ := (hedge _ _).1 he
    have hpc : p' = c := S.code_injective hc
    subst hpc
    have hτ' : SymmetricSystem.Name.check (S := S) i.2.1 = τ := SymmetricSystem.Name.ext hτ
    subst hτ'
    have hix : i.1 = x := e.eq_of_forces (hp'.mono hrc) (hp.mono (hr.trans (hq'.trans hq)))
    have hz : i.2.1 ∈ enc x := hix ▸ i.2.2
    refine ⟨r, hr, SymmetricSystem.Name.check i.2.1, ⊤, ?_, le_top, heq⟩
    rw [SymmetricSystem.Name.check_raw, SymmetricSystem.Name.check_raw]
    exact edge_checkName_iff.2 ⟨i.2.1, hz, rfl, rfl⟩
  · refine S.mem_iff.2 fun q' hq' => ?_
    obtain ⟨r, hr, z, hz, heq⟩ := (S.mem_check (enc x) ν q).1 h q' hq'
    have hrp : r ⊩ e.val x := hp.mono (hr.trans (hq'.trans hq))
    exact ⟨r, hr, SymmetricSystem.Name.check z, r,
      (hedge _ _).2 ⟨⟨x, ⟨z, hz⟩⟩, r, hrp, rfl, rfl⟩, le_rfl, heq⟩

end OAIBridge

end

end OCA
