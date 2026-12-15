import OCA.Final.OCABits
import OCA.Construction.Tables

/-!
# The two alternatives of `OCA` in the final model

* introduction rules for the formulas `indep`, `clique`, `¬ injects`, `ctblCover`;
* the case of a countable cover by ground colors (`cover_case`): if below `d` every point of `X`
  is mapped into one of countably many ground unary colors `E j`, the sets
  `A_j = {x ∈ X | f(x) ∈ E j}` are `U`-independent (a `U`-edge gives a `G`-edge between the images,
  which cannot lie in one color) and cover `X`.
-/

namespace OCA

namespace OF

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk Fn
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)
open scoped symmDiff

noncomputable section

/-! ## Introduction rules -/

theorem forces_indep_intro {n} (v : Fin n → sys.Name) (q : PO) (A U : Fin n)
    (h : ∀ x y : sys.Name, ∀ r : PO, r ≤ q → sys.atomic.MemF r x (v A) →
      sys.atomic.MemF r y (v A) → ¬ sys.atomic.MemF r (x.pair y) (v U)) :
    sys.Forces v q (Sent.indep A U) := by
  simp only [Sent.indep, SymmetricSystem.Forces, sys.atomic.forceFormula_rename sys.atomic_regular]
  apply (forces_bAll _ _ _ _).mpr
  intro x q' hq' hx
  apply (forces_bAll _ _ _ _).mpr
  intro y q'' hq'' hy
  rw [SymmetricSystem.Forces, sys.atomic.forceFormula_neg sys.atomic_regular]
  intro r hr he
  exact h x y r (hr.trans (hq''.trans hq')) (sys.atomic.mem_mono (hr.trans hq'') hx)
    (sys.atomic.mem_mono hr hy)
    ((forces_edgeU_iff (Fin.snoc (Fin.snoc (v ∘ ![A, U]) x) y) r 1 2 3).mp he)

theorem forces_clique_intro {n} (v : Fin n → sys.Name) (p : PO) (C X U : Fin n)
    (hsub : sys.SubsetF p (v C) (v X))
    (hedge : ∀ x y : sys.Name, ∀ q : PO, q ≤ p → sys.atomic.MemF q x (v C) →
      sys.atomic.MemF q y (v C) → q.1 ≤ (eqV x y)ᶜ → q.1 ≤ Uv (v U) x y) :
    sys.Forces v p (Sent.clique C X U) := by
  simp only [Sent.clique, SymmetricSystem.Forces, sys.atomic.forceFormula_rename sys.atomic_regular,
    ForcingQuotient.AtomicData.forceFormula_conj]
  refine ⟨(sys.forces_subset _ _ 0 1).mpr hsub, ?_⟩
  apply (forces_bAll _ _ _ _).mpr
  intro x q hq hx
  apply (forces_bAll _ _ _ _).mpr
  intro y q' hq' hy
  rw [SymmetricSystem.Forces, sys.atomic.forceFormula_imp sys.atomic_regular]
  intro s hs hne
  apply (forces_edgeU_iff (Fin.snoc (Fin.snoc (v ∘ ![C, X, U]) x) y) s 2 3 4).mpr
  refine le_Uv_iff.mp (hedge x y s (hs.trans (hq'.trans hq))
    (sys.atomic.mem_mono (hs.trans hq') hx) (sys.atomic.mem_mono hs hy) ?_)
  apply le_compl_iff_forall.mpr
  intro t ht hteq
  exact hne t ht ⟨eqF_iff_le.mpr hteq, fun _ _ hf => hf⟩

theorem forces_not_injects_intro {n} (v : Fin n → sys.Name) (p : PO) (a b : Fin n)
    (h : ∀ f : sys.Name, ∀ r : PO, r ≤ p →
      ¬ sys.Forces ![f, v a, v b] r (SetLanguage.injection 0 1 2)) :
    sys.Forces v p (Sent.injects a b).neg := by
  rw [SymmetricSystem.Forces, sys.atomic.forceFormula_neg sys.atomic_regular]
  intro q hq hinj
  obtain ⟨r, hr, f, hf⟩ := (forces_injects_iff v q a b).mp hinj q le_rfl
  exact h f r (hr.trans hq) hf

/-- `functionOn` for a graph on `ω` indexed by the natural numbers. -/
theorem funF_natGraph {w : sys.Name} {p : PO} (hw : sys.atomic.EqF p w omegaN)
    (ys : ℕ → sys.Name) :
    FunF p (nGraph (fun k : ULift.{1} ℕ => natN k.down) (fun k => ys k.down)) w := by
  refine funF_intro (fun z q hq hz r hr => ?_) (fun x q hq hx r hr => ?_)
  · obtain ⟨s, hs, i, he⟩ := memF_nGraph.mp hz r hr
    exact ⟨s, hs, natN i.down, ys i.down,
      natN_memF_of_eq hw i.down s (hs.trans (hr.trans hq)), he⟩
  · obtain ⟨s, hs, k, he⟩ := exists_natN_of_memF hw hq hx r hr
    refine ⟨s, hs, ys k, app_nGraph.mpr fun t ht =>
      ⟨t, le_rfl, ⟨k⟩, sys.atomic.eq_mono ht he, sys.atomic.eq_refl _ _⟩, ?_⟩
    intro y' t ht hy'
    apply eqF_of_dense
    intro t' ht'
    obtain ⟨u, hu, j, h1, h2⟩ := app_nGraph.mp hy' t' ht'
    have hjk : (j.down : Ordinal.{0}) = k := eqF_ordN_iff.mp (sys.atomic.eq_trans
      (sys.atomic.eq_symm h1) (sys.atomic.eq_mono (hu.trans (ht'.trans ht)) he))
    have hjk' : j = ⟨k⟩ := ULift.ext (Nat.cast_inj.mp hjk)
    subst hjk'
    exact ⟨u, hu, h2⟩

theorem app_natGraph {ys : ℕ → sys.Name} {p : PO} {k : ℕ} {A : sys.Name}
    (h : App p (nGraph (fun k : ULift.{1} ℕ => natN k.down) (fun k => ys k.down)) (natN k) A) :
    sys.atomic.EqF p A (ys k) := by
  apply eqF_of_dense
  intro q hq
  obtain ⟨r, hr, j, h1, h2⟩ := app_nGraph.mp h q hq
  have hjk : j = ⟨k⟩ := ULift.ext (Nat.cast_inj.mp (eqF_ordN_iff.mp h1).symm)
  subst hjk
  exact ⟨r, hr, h2⟩

theorem forces_ctblCover_intro {n} (v : Fin n → sys.Name) (p : PO) (X U w : Fin n)
    (hw : sys.atomic.EqF p (v w) omegaN) (ys : ℕ → sys.Name)
    (hind : ∀ k : ℕ, ∀ x y : sys.Name, ∀ r : PO, r ≤ p → sys.atomic.MemF r x (ys k) →
      sys.atomic.MemF r y (ys k) → ¬ sys.atomic.MemF r (x.pair y) (v U))
    (hcov : ∀ x : sys.Name, ∀ q : PO, q ≤ p → sys.atomic.MemF q x (v X) →
      ∀ r, r ≤ q → ∃ s, s ≤ r ∧ ∃ k : ℕ, sys.atomic.MemF s x (ys k)) :
    sys.Forces v p (Sent.ctblCover X U w) := by
  let F := nGraph (fun k : ULift.{1} ℕ => natN k.down) (fun k => ys k.down)
  simp only [Sent.ctblCover, SymmetricSystem.Forces,
    sys.atomic.forceFormula_rename sys.atomic_regular, ForcingQuotient.AtomicData.forceFormula_ex]
  intro q hq
  refine ⟨q, le_rfl, F, ?_⟩
  have hwq : sys.atomic.EqF q (v w) omegaN := sys.atomic.eq_mono hq hw
  rw [Sent.coverBody, ForcingQuotient.AtomicData.forceFormula_conj,
    ForcingQuotient.AtomicData.forceFormula_conj]
  refine ⟨(forces_functionOn_iff _ q 3 2).mpr (funF_natGraph hwq ys), ?_, ?_⟩
  · apply (forces_bAll _ _ _ _).mpr
    intro k q1 hq1 hk
    rw [SymmetricSystem.Forces, sys.atomic.forceFormula_all sys.atomic_regular]
    intro A
    rw [sys.atomic.forceFormula_imp sys.atomic_regular]
    intro q2 hq2 hA
    have happ : App q2 F k A := (forces_edge _ q2 3 4 5).mp hA
    apply forces_indep_intro _ q2 5 1
    intro x y r hr hx hy hU
    have hkr : sys.atomic.MemF r k (v w) := sys.atomic.mem_mono (hr.trans hq2) hk
    obtain ⟨s, hs, k', hk'⟩ :=
      exists_natN_of_memF hwq (hr.trans (hq2.trans hq1)) hkr r le_rfl
    have hA' : sys.atomic.EqF s A (ys k') :=
      app_natGraph ((app_congr (sys.atomic.eq_refl _ _) hk' (sys.atomic.eq_refl _ _)).mp
        (app_mono (hs.trans hr) happ))
    exact hind k' x y s (hs.trans (hr.trans (hq2.trans (hq1.trans hq))))
      ((memF_congr_right hA').mp (sys.atomic.mem_mono hs hx))
      ((memF_congr_right hA').mp (sys.atomic.mem_mono hs hy)) (sys.atomic.mem_mono hs hU)
  · apply (forces_bAll _ _ _ _).mpr
    intro x q1 hq1 hx
    apply (forces_bEx _ _ _ _).mpr
    intro q2 hq2
    obtain ⟨s, hs, k, hxk⟩ := hcov x q2 (hq2.trans (hq1.trans hq))
      (sys.atomic.mem_mono hq2 hx) q2 le_rfl
    refine ⟨s, hs, natN k, natN_memF_of_eq hwq k s (hs.trans (hq2.trans hq1)), ?_⟩
    rw [SymmetricSystem.Forces, ForcingQuotient.AtomicData.forceFormula_ex]
    intro q3 hq3
    refine ⟨q3, le_rfl, ys k, ?_⟩
    rw [ForcingQuotient.AtomicData.forceFormula_conj]
    refine ⟨(forces_edge _ q3 3 5 6).mpr (app_nGraph.mpr fun t ht =>
      ⟨t, le_rfl, ⟨k⟩, sys.atomic.eq_refl _ _, sys.atomic.eq_refl _ _⟩), ?_⟩
    exact sys.atomic.mem_mono hq3 hxk

/-! ## The case of a countable cover by ground colors -/

/-- `X ⊆ ⋃_j f⁻¹[E j]` below `d`. -/
def CovBy (R X U : sys.Name) (d : PO) (E : ℕ → CCode) : Prop :=
  ∀ x : sys.Name, d.1 ⊓ Xv X x ≤
    ⨆ j, (memF (wordAtom : Word → Set PP) (E j) (fun _ => fbits R X U x)).val

/-- The activation of the entry `e` of `X` in the piece of the color `Ej`. -/
def pieceAct (R X U : sys.Name) (Ej : CCode) (e : Edges X.raw) (c : PO) : Prop :=
  c.1 ≤ Xv X (X.child e.property) ⊓
    (memF (wordAtom : Word → Set PP) Ej (fun _ => fbits R X U (X.child e.property))).val

/-- The piece `A_j = {x ∈ X | f(x) ∈ E j}`. -/
def piece (R X U : sys.Name) (Ej : CCode) : sys.Name :=
  coll (fun e : Edges X.raw => X.child e.property) (pieceAct R X U Ej)

theorem memF_piece {R X U : sys.Name} {Ej : CCode} {p : PO} {x : sys.Name} :
    sys.atomic.MemF p x (piece R X U Ej) ↔ ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ e : Edges X.raw,
      pieceAct R X U Ej e r ∧ sys.atomic.EqF r x (X.child e.property) :=
  mem_coll_of_down (fun e : Edges X.raw => X.child e.property) (pieceAct R X U Ej)
    (fun _ _ _ h hba => le_trans (PO.le_def.mp hba) h) x p

/-- A countable cover by ground colors gives the second alternative of `OCA`. -/
theorem cover_case (v : Fin 4 → sys.Name) {q : PO} (h : Hyp q (v 1) (v 2) (v 3))
    (hw : sys.atomic.EqF q (v 0) omegaN) {d : PO} (hd : d ≤ q) (E : ℕ → CCode)
    (hE : ∀ j, UnaryColor (E j)) (hcov : CovBy (v 1) (v 2) (v 3) d E) :
    sys.Forces v d (Sent.ctblCover 2 3 0) := by
  apply forces_ctblCover_intro v d 2 3 0 (sys.atomic.eq_mono hd hw)
    (fun j => piece (v 1) (v 2) (v 3) (E j))
  · intro k x y r hr hx hy hU
    obtain ⟨r1, hr1, e1, ha1, hx1⟩ := memF_piece.mp hx r le_rfl
    obtain ⟨r2, hr2, e2, ha2, hy2⟩ := memF_piece.mp (sys.atomic.mem_mono hr1 hy) r1 le_rfl
    have ha1' : r2.1 ≤ _ := le_trans (PO.le_def.mp hr2) ha1
    have hU2 : sys.atomic.MemF r2 (((v 2).child e1.property).pair ((v 2).child e2.property)) (v 3) :=
      (memF_congr_left (eq_pair_congr (sys.atomic.eq_mono hr2 hx1) hy2)).mp
        (sys.atomic.mem_mono (hr2.trans hr1) hU)
    have hr2q : r2.1 ≤ q.1 := PO.le_def.mp (hr2.trans (hr1.trans (hr.trans hd)))
    have hadj : r2.1 ≤ (adjF (fbits (v 1) (v 2) (v 3) ((v 2).child e1.property))
        (fbits (v 1) (v 2) (v 3) ((v 2).child e2.property))).val := by
      rw [val_adjF_fbits]
      exact le_trans (le_inf (le_inf (le_inf hr2q (le_trans ha1' inf_le_left))
        (le_trans ha2 inf_le_left)) (le_Uv_iff.mpr hU2)) (Uv_le_adj h _ _)
    have h0 := unary_indep (wordAtom : Word → Set PP) (E k) (hE k).1
      (fbits (v 1) (v 2) (v 3) ((v 2).child e1.property))
      (fbits (v 1) (v 2) (v 3) ((v 2).child e2.property))
    have : r2.1 ≤ ⊥ :=
      le_trans (le_inf (le_inf (le_trans ha1' inf_le_right) (le_trans ha2 inf_le_right)) hadj) h0.le
    exact r2.2 (le_bot_iff.mp this)
  · intro x q1 hq1 hx r hr
    obtain ⟨s, hs, τ, c, he, hsc, heq⟩ := sys.mem_iff.mp (sys.atomic.mem_mono hr hx) r le_rfl
    have hτX : sys.atomic.MemF s τ (v 2) := sys.mem_of_edge he hsc
    have hsd : s.1 ≤ d.1 := PO.le_def.mp (hs.trans (hr.trans hq1))
    obtain ⟨t, ht, j, hj⟩ := le_iSup_iff_dense.mp
      (le_trans (le_inf hsd (memF_iff_le.mp hτX)) (hcov τ)) s le_rfl
    refine ⟨t, ht.trans hs, j, (memF_congr_left (sys.atomic.eq_mono ht heq)).mpr ?_⟩
    let e : Edges (v 2).raw := ⟨(τ.raw, sys.code c), he⟩
    have hτ : (v 2).child e.property = τ := SymmetricSystem.Name.ext rfl
    apply memF_piece.mpr
    intro u hu
    refine ⟨u, le_rfl, e, ?_, by rw [hτ]; exact sys.atomic.eq_refl _ _⟩
    show u.1 ≤ Xv (v 2) ((v 2).child e.property) ⊓ _
    rw [hτ]
    exact le_trans (PO.le_def.mp hu) (le_inf (le_trans (PO.le_def.mp ht) (memF_iff_le.mp hτX)) hj)

end

end OF

end OCA
