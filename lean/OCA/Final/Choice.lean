import OCA.Final.System
import OCA.Final.Sentences
import OCA.Final.Toolkit

/-!
# The axiom of choice in the final model

The final model is the full forcing extension by `PO` (the symmetric system `sys` has the trivial
group), so it satisfies `AC`.  The proof:

* the maximum principle (`ChoiceProof.exists_name_of_dense`): a property of names which is
  monotone, invariant under forced equality and dense-closed, and which has local witnesses densely
  below `p`, has a single witness at `p`; the witness is the mixture (OAI's `mix`) of local
  witnesses along a maximal antichain;
* for a name `A` forced to consist of nonempty sets, choose for every entry `τᵢ` of `A` a name
  `wᵢ` with `p ⊩ τᵢ ∈ A → wᵢ ∈ τᵢ`; the choice function is the name `cfun A w` whose entries are
  `(τᵢ, wᵢ)`, active at the conditions forcing `τᵢ ∈ A` and forcing that no earlier entry
  (in a fixed well-ordering of the entries) is in `A` and equal to `τᵢ`.
-/

namespace OCA

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames

noncomputable section

namespace ChoiceProof

/-! ## The maximum principle -/

/-- Every set of conditions contains an antichain which is predense in it. -/
theorem maximal_antichain (D : Set PO) :
    ∃ Q : Set PO, Q ⊆ D ∧
      (∀ p ∈ Q, ∀ q ∈ Q, ∀ r : PO, r ≤ p → r ≤ q → p = q) ∧
      ∀ d ∈ D, ∃ a ∈ Q, ∃ r : PO, r ≤ d ∧ r ≤ a := by
  classical
  let C : Set (Set PO) := {Q | Q ⊆ D ∧
    ∀ p ∈ Q, ∀ q ∈ Q, ∀ r : PO, r ≤ p → r ≤ q → p = q}
  obtain ⟨Q, hQ, hmax⟩ := zorn_subset C (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro p ⟨B, hB, hpB⟩
      exact (hc hB).1 hpB
    · rintro p ⟨B, hB, hpB⟩ q ⟨B', hB', hqB'⟩ r hrp hrq
      rcases hchain.total hB hB' with hBB' | hB'B
      · exact (hc hB').2 p (hBB' hpB) q hqB' r hrp hrq
      · exact (hc hB).2 p hpB q (hB'B hqB') r hrp hrq)
  refine ⟨Q, hQ.1, hQ.2, ?_⟩
  intro d hd
  by_contra hn
  have hdQ : d ∉ Q := by
    intro h
    exact hn ⟨d, h, d, le_rfl, le_rfl⟩
  have hi : insert d Q ∈ C := by
    refine ⟨Set.insert_subset hd hQ.1, ?_⟩
    intro p hp q hq r hrp hrq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact False.elim (hn ⟨q, hq, r, hrp, hrq⟩)
    · exact False.elim (hn ⟨p, hp, r, hrq, hrp⟩)
    · exact hQ.2 p hp q hq r hrp hrq
  exact hdQ (hmax hi (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- The maximum principle for a property of names which is monotone, invariant under forced
equality and closed under density: local witnesses densely below `p` give one witness at `p`. -/
theorem exists_name_of_dense (Φ : PO → Nm → Prop)
    (hmono : ∀ (a b : PO) (ν : Nm), b ≤ a → Φ a ν → Φ b ν)
    (hcongr : ∀ (a : PO) (ν ν' : Nm), sys.atomic.EqF a ν ν' → Φ a ν → Φ a ν')
    (hreg : ∀ (a : PO) (ν : Nm), (∀ b, b ≤ a → ∃ c, c ≤ b ∧ Φ c ν) → Φ a ν)
    (p : PO) (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ ν, Φ r ν) : ∃ ν, Φ p ν := by
  classical
  obtain ⟨Q, hQD, hanti, hpred⟩ := maximal_antichain {a : PO | ∃ ν, Φ a ν}
  have hchoose : ∀ a : Q, ∃ ν : Nm, Φ a.1 ν := fun a => hQD a.2
  choose f hf using hchoose
  let act : Q → PO := fun a => a.1
  have hfix : ∀ g ∈ (⊤ : Subgroup Unit), ∀ i,
      @HSMul.hSMul Unit Nm Nm (@instHSMul Unit Nm
        (SymmetricSystem.Name.instMulAction (S := sys)).toSMul) g (f i) = f i := by
    intro g _ i
    rw [show g = 1 from rfl]
    exact @MulAction.one_smul _ _ _ SymmetricSystem.Name.instMulAction (f i)
  have hact : ∀ g ∈ (⊤ : Subgroup Unit), ∀ i, sys.move g (act i) = act i :=
    fun g _ i => sys_move g (act i)
  have hcoh : ∀ i j (r : PO), r ≤ act i → r ≤ act j → sys.atomic.EqF r (f i) (f j) := by
    intro i j r hri hrj
    have hij : i = j := Subtype.ext (hanti i.1 i.2 j.1 j.2 r hri hrj)
    subst hij
    exact sys.atomic.eq_refl _ _
  refine ⟨sys.mix f act ⊤ trivial hfix hact, hreg p _ ?_⟩
  intro t ht
  obtain ⟨r, hrt, μ, hμ⟩ := h t ht
  obtain ⟨a, ha, s, hsr, hsa⟩ := hpred r ⟨μ, hμ⟩
  let a' : Q := ⟨a, ha⟩
  have heq : sys.atomic.EqF s (sys.mix f act ⊤ trivial hfix hact) (f a') :=
    sys.atomic.eq_mono hsa (sys.eq_mix_at f act ⊤ trivial hfix hact hcoh a')
  exact ⟨s, hsr.trans hrt, hcongr s _ _ (sys.atomic.eq_symm heq) (hmono _ s _ hsa (hf a'))⟩

/-! ## The function formula -/

/-- Introduction rule for the internal function formula `functionOn`. -/
theorem forces_functionOn_intro {f d : Nm} {p : PO}
    (hpair : ∀ z : Nm, ∀ r, r ≤ p → sys.atomic.MemF r z f → ∀ q, q ≤ r → ∃ s, s ≤ q ∧
      ∃ x y : Nm, sys.atomic.MemF s x d ∧ sys.atomic.EqF s z (Tk.opair x y))
    (htot : ∀ x : Nm, ∀ r, r ≤ p → sys.atomic.MemF r x d → ∀ q, q ≤ r → ∃ s, s ≤ q ∧
      ∃ y : Nm, Tk.App s f x y ∧
        ∀ z : Nm, ∀ t, t ≤ s → Tk.App t f x z → sys.atomic.EqF t z y) :
    sys.Forces ![f, d] p (SetLanguage.functionOn 0 1) := by
  simp only [SymmetricSystem.Forces, SetLanguage.functionOn,
    sys.atomic.forceFormula_rename sys.atomic_regular,
    sys.atomic.forceFormula_all sys.atomic_regular, sys.atomic.forceFormula_imp sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem, ForcingQuotient.AtomicData.forceFormula_equal,
    Tk.forces_edge, Tk.forces_orderedPair]
  refine ⟨fun z r hr hz q hq => ?_, fun x r hr hx => htot x r hr hx⟩
  obtain ⟨s, hsq, x, y, hx, he⟩ := hpair z r hr hz q hq
  exact ⟨s, hsq, x, fun t hts =>
    ⟨t, le_rfl, y, sys.atomic.mem_mono hts hx, sys.atomic.eq_mono hts he⟩⟩

/-! ## The choice-function name -/

/-- The child name of an entry of `A`. -/
def ent (A : Nm) (i : Edges A.raw) : Nm := A.child i.property

/-- A well-ordering of the entries of `A`, through an injection into the cardinals. -/
def Prec (A : Nm) (j i : Edges A.raw) : Prop :=
  (embeddingToCardinal : Edges A.raw ↪ Cardinal) j < (embeddingToCardinal : Edges A.raw ↪ Cardinal) i

theorem prec_wf (A : Nm) : WellFounded (Prec A) :=
  InvImage.wf (fun i : Edges A.raw => (embeddingToCardinal : Edges A.raw ↪ Cardinal) i)
    wellFounded_lt

theorem prec_trichotomy (A : Nm) (i j : Edges A.raw) : Prec A i j ∨ i = j ∨ Prec A j i := by
  rcases lt_trichotomy ((embeddingToCardinal : Edges A.raw ↪ Cardinal) i)
      ((embeddingToCardinal : Edges A.raw ↪ Cardinal) j) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((embeddingToCardinal : Edges A.raw ↪ Cardinal).injective h))
  · exact Or.inr (Or.inr h)

/-- The activation condition of the entry `i`: `c` forces `τᵢ ∈ A`, and no extension of `c`
forces an earlier entry to be in `A` and equal to `τᵢ`. -/
def Act (A : Nm) (i : Edges A.raw) (c : PO) : Prop :=
  sys.atomic.MemF c (ent A i) A ∧
    ∀ j, Prec A j i → ∀ d : PO, d ≤ c →
      ¬ (sys.atomic.MemF d (ent A j) A ∧ sys.atomic.EqF d (ent A j) (ent A i))

theorem act_down {A : Nm} {i : Edges A.raw} {a b : PO} (h : Act A i a) (hba : b ≤ a) :
    Act A i b :=
  ⟨sys.atomic.mem_mono hba h.1, fun j hj d hdb => h.2 j hj d (hdb.trans hba)⟩

/-- Below a condition forcing `x ∈ A` there is an activated entry forced equal to `x`. -/
theorem exists_act {A x : Nm} {r : PO} (hx : sys.atomic.MemF r x A) :
    ∃ d, d ≤ r ∧ ∃ j, Act A j d ∧ sys.atomic.EqF d x (ent A j) := by
  classical
  obtain ⟨r₁, hr₁, τ, c, he, hr₁c, heq⟩ := sys.mem_iff.mp hx r le_rfl
  let i₀ : Edges A.raw := ⟨(τ.raw, sys.code c), he⟩
  have hi₀ : ent A i₀ = τ := SymmetricSystem.Name.ext rfl
  have hm₀ : sys.atomic.MemF r₁ (ent A i₀) A := by
    rw [hi₀]
    exact sys.mem_of_edge he hr₁c
  have he₀ : sys.atomic.EqF r₁ x (ent A i₀) := by
    rw [hi₀]
    exact heq
  obtain ⟨j, hjJ, hmin⟩ := (prec_wf A).has_min
    {j | ∃ d, d ≤ r₁ ∧ sys.atomic.MemF d (ent A j) A ∧ sys.atomic.EqF d x (ent A j)}
    ⟨i₀, r₁, le_rfl, hm₀, he₀⟩
  obtain ⟨d, hdr, hdm, hde⟩ := hjJ
  refine ⟨d, hdr.trans hr₁, j, ⟨hdm, ?_⟩, hde⟩
  rintro k hk d' hd' ⟨hkm, hke⟩
  exact hmin k ⟨d', hd'.trans hdr, hkm,
    sys.atomic.eq_trans (sys.atomic.eq_mono hd' hde) (sys.atomic.eq_symm hke)⟩ hk

/-- Two entries activated at one condition and forced equal there are the same entry. -/
theorem act_unique {A : Nm} {i j : Edges A.raw} {r : PO} (hi : Act A i r) (hj : Act A j r)
    (he : sys.atomic.EqF r (ent A i) (ent A j)) : i = j := by
  rcases prec_trichotomy A i j with h | h | h
  · exact (hj.2 i h r le_rfl ⟨hi.1, he⟩).elim
  · exact h
  · exact (hi.2 j h r le_rfl ⟨hj.1, sys.atomic.eq_symm he⟩).elim

/-- The choice-function name: the ordered pairs `(τᵢ, wᵢ)`, each active where `i` is activated. -/
def cfun (A : Nm) (w : Edges A.raw → Nm) : Nm :=
  coll (fun i => Tk.opair (ent A i) (w i)) (Act A)

theorem mem_cfun {A : Nm} {w : Edges A.raw → Nm} {z : Nm} {p : PO} :
    sys.atomic.MemF p z (cfun A w) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, Act A i r ∧
        sys.atomic.EqF r z (Tk.opair (ent A i) (w i)) :=
  mem_coll_of_down (fun i => Tk.opair (ent A i) (w i)) (Act A)
    (fun _ _ _ h hba => act_down h hba) z p

theorem app_cfun {A : Nm} {w : Edges A.raw → Nm} {x y : Nm} {p : PO} :
    Tk.App p (cfun A w) x y ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i, Act A i r ∧
        sys.atomic.EqF r x (ent A i) ∧ sys.atomic.EqF r y (w i) := by
  rw [Tk.app_iff_mem_opair, mem_cfun]
  simp only [Tk.eq_opair_iff]

theorem exists_app {A x : Nm} (w : Edges A.raw → Nm) {r : PO} (hx : sys.atomic.MemF r x A) :
    ∃ d, d ≤ r ∧ ∃ j, Act A j d ∧ sys.atomic.EqF d x (ent A j) ∧
      Tk.App d (cfun A w) x (w j) := by
  obtain ⟨d, hdr, j, hj, he⟩ := exists_act hx
  exact ⟨d, hdr, j, hj, he, app_cfun.mpr fun t htd =>
    ⟨t, le_rfl, j, act_down hj htd, sys.atomic.eq_mono htd he, sys.atomic.eq_refl _ _⟩⟩

theorem app_cfun_unique {A x z : Nm} {w : Edges A.raw → Nm} {s : PO} {j : Edges A.raw}
    (hj : Act A j s) (hx : sys.atomic.EqF s x (ent A j)) (hz : Tk.App s (cfun A w) x z) :
    sys.atomic.EqF s z (w j) := by
  apply sys.atomic_regular.1
  intro t hts
  obtain ⟨r, hrt, i, hi, hxi, hzi⟩ := app_cfun.mp hz t hts
  have hrs := hrt.trans hts
  have hij : i = j := act_unique hi (act_down hj hrs)
    (sys.atomic.eq_trans (sys.atomic.eq_symm hxi) (sys.atomic.eq_mono hrs hx))
  subst hij
  exact ⟨r, hrt, hzi⟩

/-- `cfun A w` is forced to be a function with domain `A`. -/
theorem forces_functionOn_cfun (A : Nm) (w : Edges A.raw → Nm) (p : PO) :
    sys.Forces ![cfun A w, A] p (SetLanguage.functionOn 0 1) := by
  apply forces_functionOn_intro
  · intro z r _ hz q hq
    obtain ⟨s, hsq, i, hi, he⟩ := mem_cfun.mp hz q hq
    exact ⟨s, hsq, ent A i, w i, hi.1, he⟩
  · intro x r _ hx q hq
    obtain ⟨d, hdq, j, hj, hxj, happ⟩ := exists_app w (sys.atomic.mem_mono hq hx)
    exact ⟨d, hdq, w j, happ, fun z t htd hz =>
      app_cfun_unique (act_down hj htd) (sys.atomic.eq_mono htd hxj) hz⟩

/-- With witnesses `wᵢ ∈ τᵢ` whenever `τᵢ ∈ A`, the value of `cfun A w` at `x` is in `x`. -/
theorem choice_cfun (A : Nm) (w : Edges A.raw → Nm) (q : PO)
    (hw : ∀ i b, b ≤ q → sys.atomic.MemF b (ent A i) A → sys.atomic.MemF b (w i) (ent A i))
    (x : Nm) (q₁ : PO) (hq₁ : q₁ ≤ q) (hx : sys.atomic.MemF q₁ x A) (r : PO) (hr : r ≤ q₁) :
    ∃ s, s ≤ r ∧ ∃ y : Nm, Tk.App s (cfun A w) x y ∧ sys.atomic.MemF s y x := by
  obtain ⟨d, hdr, j, hj, hxj, happ⟩ := exists_app w (sys.atomic.mem_mono hr hx)
  refine ⟨d, hdr, w j, happ, ?_⟩
  have hm := hw j d (hdr.trans (hr.trans hq₁)) hj.1
  exact (sys.atomic.mem_congr (sys.atomic.eq_refl d (w j)) (sys.atomic.eq_symm hxj)).mp hm

/-- If `q` forces every member of `A` to be nonempty, every entry `τᵢ` of `A` has a name `wᵢ`
with `q ⊩ τᵢ ∈ A → wᵢ ∈ τᵢ`. -/
theorem exists_witnesses (A : Nm) (q : PO)
    (hA : ∀ x : Nm, ∀ r, r ≤ q → sys.atomic.MemF r x A →
      ∀ r', r' ≤ r → ∃ s, s ≤ r' ∧ ∃ y : Nm, sys.atomic.MemF s y x) :
    ∃ w : Edges A.raw → Nm, ∀ i b, b ≤ q → sys.atomic.MemF b (ent A i) A →
      sys.atomic.MemF b (w i) (ent A i) := by
  classical
  have h : ∀ i : Edges A.raw, ∃ y : Nm, ∀ b, b ≤ q → sys.atomic.MemF b (ent A i) A →
      sys.atomic.MemF b y (ent A i) := by
    intro i
    refine exists_name_of_dense (fun a y => ∀ b, b ≤ a → sys.atomic.MemF b (ent A i) A →
      sys.atomic.MemF b y (ent A i)) ?_ ?_ ?_ q ?_
    · intro a b y hba h c hcb hc
      exact h c (hcb.trans hba) hc
    · intro a y y' he h c hca hc
      exact (sys.atomic.mem_congr (sys.atomic.eq_mono hca he) (sys.atomic.eq_refl c _)).mp
        (h c hca hc)
    · intro a y hd c hca hc
      apply sys.atomic_regular.2
      intro t htc
      obtain ⟨e, het, he⟩ := hd t (htc.trans hca)
      exact ⟨e, het, he e le_rfl (sys.atomic.mem_mono het (sys.atomic.mem_mono htc hc))⟩
    · intro t htq
      by_cases hc : ∃ s, s ≤ t ∧ sys.atomic.MemF s (ent A i) A
      · obtain ⟨s, hst, hs⟩ := hc
        obtain ⟨s', hs's, y, hy⟩ := hA (ent A i) s (hst.trans htq) hs s le_rfl
        exact ⟨s', hs's.trans hst, y, fun b hbs' _ => sys.atomic.mem_mono hbs' hy⟩
      · exact ⟨t, le_rfl, SymmetricSystem.Name.empty, fun b hbt hb => (hc ⟨b, hbt, hb⟩).elim⟩
  choose w hw using h
  exact ⟨w, hw⟩

end ChoiceProof

open ChoiceProof in
/-- `AC` is forced in the final model. -/
theorem forces_AC (p : PO) : sys.Forces Fin.elim0 p SetLanguage.AC := by
  unfold SetLanguage.AC
  simp only [SymmetricSystem.Forces, sys.atomic.forceFormula_all sys.atomic_regular,
    sys.atomic.forceFormula_imp sys.atomic_regular, ForcingQuotient.AtomicData.forceFormula_ex,
    ForcingQuotient.AtomicData.forceFormula_mem]
  intro A q _ hne q' hq'
  have hA : ∀ x : Nm, ∀ r, r ≤ q → sys.atomic.MemF r x A →
      ∀ r', r' ≤ r → ∃ s, s ≤ r' ∧ ∃ y : Nm, sys.atomic.MemF s y x :=
    fun x r hr hx => (Tk.forces_nonempty _ _ _).mp (hne x r hr hx)
  obtain ⟨w, hw⟩ := exists_witnesses A q hA
  refine ⟨q', le_rfl, cfun A w, ?_⟩
  apply sys.atomic.forceFormula_mono hq'
  refine (Tk.forces_choiceOn _ q 1 0).mpr ⟨forces_functionOn_cfun A w q, ?_⟩
  intro x q₁ hq₁ hx r hr
  exact choice_cfun A w q hw x q₁ hq₁ hx r hr

end

end OCA
