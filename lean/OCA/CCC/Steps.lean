import OCA.CCC.TwoStepInst

/-!
# Proposition 4.2: the steps of the induction other than the successors of positive stages

* stage `0` (`S_0` is trivial);
* the Cohen stage (`S_1` is the Cohen product): Δ-system on Cohen supports and pigeonhole on the
  root strings;
* limits (finite support, Solovay–Tennenbaum): Δ-system on stage supports, the induction
  hypothesis on an initial segment containing the root, gluing.
-/

namespace OCA

noncomputable section

open Classical

namespace L2

instance instNonemptyWord : Nonempty Word := ⟨Word.empty⟩

theorem legalRO_mono_set {α : WithTop Th} {β β' : WithTop Th} {w w' : Word}
    (h : ∀ p : Cond, p ∈ Sok β w → p ∈ Sok β' w') : legalRO α β w ≤ legalRO α β' w' :=
  RO.reg_subset fun p hp => RO.subset_reg (h p.val hp)

theorem subset_mono {α : WithTop Th} {A B B' : SName Word (C α)} (h : ∀ w, B w ≤ B' w) :
    SName.subset A B ≤ SName.subset A B' :=
  iInf_mono fun w => himp_le_himp_left (h w)

/-! ## Stage `0` -/

theorem eq_empty_of_Sok_zero {p : Cond} {w : Word} (hw : p ∈ Sok (Th.zero : WithTop Th) w) :
    w = Word.empty := by
  have hD : ∀ n ∈ w.supp, False := fun n hn => by
    have := (mem_Dlt_iff.1 (Sok.supp hw hn)).1
    exact absurd (Th.coe_lt_coe'.1 this) (not_lt.2 (I.Th_zero_le _))
  refine W.ext' (funext fun i => ?_) (funext fun r => ?_)
  · by_contra h
    exact hD _ (Or.inl ⟨i, rfl, h⟩)
  · by_contra h
    exact hD _ (Or.inr h)

theorem CCCin_zero (α : WithTop Th) (hα : (Th.zero : WithTop Th) ≤ α) :
    CCCin α (Th.zero : WithTop Th) := by
  refine CCCin_of fun q A hsub hanti hunc => ?_
  obtain ⟨q1, hq1, i, h1⟩ := (hunc.of_le (SName.uncountable_le_pair A)).iSup_elim
  obtain ⟨q2, hq2, j, h2⟩ := h1.iSup_elim
  obtain ⟨q3, hq3, hij, h3⟩ := h2.iSup_elim
  obtain ⟨hi, hj⟩ := forces_inf.1 h3
  have hq : q3 ≤ q := hq3.trans (hq2.trans hq1)
  obtain ⟨r, hr, hri⟩ := legalRO_exists hα (forces_legal_of_subset (hsub.mono hq) hi)
  obtain ⟨r', hr', hrj⟩ := legalRO_exists hα
    (forces_legal_of_subset (hsub.mono (hr.trans hq)) (hj.mono hr))
  exact hij ((eq_empty_of_Sok_zero (Sok_mono hα (Cle.of_le hr') hri)).trans
    (eq_empty_of_Sok_zero hrj).symm)

/-! ## Supports -/

theorem Word.supp_finite {w : Word} (h : w.Fin) : w.supp.Finite := by
  refine Set.Finite.union ?_ h.2
  exact (h.1.image Node.cohen).subset (by rintro n ⟨i, rfl, hi⟩; exact ⟨i, hi, rfl⟩)

/-- The stages used by a word. -/
def lsupp (w : Word) : Finset Th :=
  if h : w.supp.Finite then (h.image Node.layer).toFinset else ∅

theorem mem_lsupp {w : Word} (h : w.Fin) {ρ : Th} :
    ρ ∈ lsupp w ↔ ∃ n ∈ w.supp, n.layer = ρ := by
  rw [lsupp, dite_eq_left (Word.supp_finite h), Set.Finite.mem_toFinset]
  rfl

theorem fin_eq_empty_of_not_mem_lsupp {w : Word} (h : w.Fin) {ρ : Th} (hρ : ρ ∉ lsupp w)
    {r : Node} (hr : r.layer = ρ) : w.fin r = ∅ := by
  by_contra hne
  exact hρ ((mem_lsupp h).2 ⟨r, Or.inr hne, hr⟩)

/-! ## Limits -/

/-- At a limit `β` (finite supports): the induction hypothesis on initial segments gives `CCCin`. -/
theorem CCCin_limit {α β : WithTop Th} (hβα : β ≤ α) (h1 : (Th.zero.succ : WithTop Th) < β)
    (hlim : ∀ ρ : Th, (ρ : WithTop Th) < β → (ρ.succ : WithTop Th) < β)
    (ih : ∀ η : Th, (η : WithTop Th) < β → CCCin α η) : CCCin α β := by
  refine CCCin_of fun q A hsub hanti hunc => ?_
  obtain ⟨q1, hq1, r₀, h⟩ := (hunc.of_le (delta_system_name_gen lsupp A)).iSup_elim
  obtain ⟨q1', hq1', B, hB⟩ := h.iSup_elim
  obtain ⟨hB1, hBΔ⟩ := forces_inf.1 hB
  obtain ⟨hBA, hBunc⟩ := forces_inf.1 hB1
  have hqq : q1' ≤ q := hq1'.trans hq1
  -- members of `B` are legal members of `A`
  have hBleg : ∀ x, ∀ r ≤ q1', r ⊩ B x → ∃ r' ≤ r, r'.val ∈ Sok β x ∧ r' ⊩ A x := by
    intro x r hr hx
    have hAx := SName.forces_subset.1 hBA x r hr hx
    obtain ⟨r', hr', hleg⟩ :=
      legalRO_exists hβα (forces_legal_of_subset (hsub.mono (hr.trans hqq)) hAx)
    exact ⟨r', hr', hleg, hAx.mono hr'⟩
  -- the root is below `β`
  obtain ⟨q2, hq2, a, h2⟩ := (hBunc.of_le (SName.uncountable_le_pair B)).iSup_elim
  obtain ⟨q3, hq3, a', h3⟩ := h2.iSup_elim
  obtain ⟨q4, hq4, haa', h4⟩ := h3.iSup_elim
  have hq4 : q4 ≤ q1' := hq4.trans (hq3.trans hq2)
  have hroot : lsupp a ∩ lsupp a' = r₀ :=
    forces_deltaVal.1 hBΔ a a' haa' q4 hq4 (forces_inf.1 h4).1 (forces_inf.1 h4).2
  obtain ⟨q5, hq5, hleg5, -⟩ := hBleg a q4 hq4 (forces_inf.1 h4).1
  have hr₀β : ∀ ρ ∈ r₀, (ρ : WithTop Th) < β := by
    intro ρ hρ
    rw [← hroot] at hρ
    obtain ⟨n, hn, rfl⟩ := (mem_lsupp (Sok.Fin hleg5)).1 (Finset.mem_inter.1 hρ).1
    exact (mem_Dlt_iff.1 (Sok.supp hleg5 hn)).1
  -- the cut
  set η : Th := if h : r₀.Nonempty then (r₀.max' h).succ else Th.zero.succ with hηdef
  have hηβ : (η : WithTop Th) < β := by
    rw [hηdef]
    split_ifs with h
    · exact hlim _ (hr₀β _ (r₀.max'_mem h))
    · exact h1
  have hη0 : Th.zero < η := by
    rw [hηdef]
    split_ifs with h
    · exact lt_of_le_of_lt (I.Th_zero_le _) (I.Th_lt_succ _)
    · exact I.Th_lt_succ _
  have hr₀η : ∀ ρ ∈ r₀, ρ < η := by
    intro ρ hρ
    rw [hηdef, dite_eq_left ⟨ρ, hρ⟩]
    exact I.Th_lt_succ_iff.2 (r₀.le_max' ρ hρ)
  have hηβ' : (η : WithTop Th) ≤ β := hηβ.le
  -- two distinct members of `B` with compatible parts below `η` are compatible
  have key : ∀ x x', x ≠ x' → ∀ r ≤ q1', r ⊩ B x → r ⊩ B x' → ∀ u : Word, u ≤ x.below η →
      u ≤ x'.below η → r.val ∈ Sok η u → False := by
    intro x x' hxx' r hr hx hx' u hux hux' hu
    obtain ⟨r1, hr1, hl1, hA1⟩ := hBleg x r hr hx
    obtain ⟨r2, hr2, hl2, hA2⟩ := hBleg x' r1 (hr1.trans hr) (hx'.mono hr1)
    have hroot' : lsupp x ∩ lsupp x' = r₀ :=
      forces_deltaVal.1 hBΔ x x' hxx' r2 ((hr2.trans hr1).trans hr) (hx.mono (hr2.trans hr1))
        (hx'.mono (hr2.trans hr1))
    have hl1' := Sok_mono hβα (Cle.of_le hr2) hl1
    have hu' := Sok_mono (hηβ'.trans hβα) (Cle.of_le (hr2.trans hr1)) hu
    have hglue := glue_legal hβα r2.mem hη0 hηβ' hu' hl1' hl2 hux hux' fun ρ hρ => by
      by_cases hx1 : ρ ∈ lsupp x
      · by_cases hx2 : ρ ∈ lsupp x'
        · have : ρ ∈ r₀ := hroot' ▸ Finset.mem_inter.2 ⟨hx1, hx2⟩
          exact absurd hρ (not_le.2 (hr₀η ρ this))
        · exact Or.inl fun r hr => by
            rw [fin_eq_empty_of_not_mem_lsupp (Sok.Fin hl2) hx2 hr]
            exact Finset.empty_subset _
      · exact Or.inr fun r hr => by
          rw [fin_eq_empty_of_not_mem_lsupp (Sok.Fin hl1') hx1 hr]
          exact Finset.empty_subset _
    exact not_compat_of_anti (hanti.mono ((hr2.trans hr1).trans (hr.trans hqq))) hxx'
      (hA1.mono hr2) hA2 (glue_le_left hη0 hux) (glue_le_right hη0 hux') hglue
  -- the image below `η`
  set B' : SName Word (C α) := SName.image (fun w => w.below η) B with hB'
  have hsub' : q1' ⊩ SName.subset B' (legalRO α η) := by
    refine SName.forces_subset.2 fun y r hr hy => forces_of_dense fun r0 hr0 => ?_
    obtain ⟨r1, hr1, x, h⟩ := (hy.mono hr0).iSup_elim
    obtain ⟨r2, hr2, hxy, hx⟩ := h.iSup_elim
    obtain ⟨r3, hr3, hl, -⟩ := hBleg x r2 ((hr2.trans hr1).trans (hr0.trans hr)) hx
    refine ⟨r3, hr3.trans (hr2.trans hr1), forces_legalRO_of_mem ?_⟩
    rw [← hxy]
    exact Sok_below hl hηβ'
  have hanti' : q1' ⊩ antiRO α η B' := by
    refine forces_iInf.2 fun y => forces_iInf.2 fun y' => forces_iInf.2 fun hyy' =>
      forces_himp.2 fun r hr hyy => forces_compl.2 fun r0 hr0 hc => ?_
    obtain ⟨r1, hr1, u, h⟩ := hc.iSup_elim
    obtain ⟨r2, hr2, huy, h⟩ := h.iSup_elim
    obtain ⟨r3, hr3, huy', h⟩ := h.iSup_elim
    obtain ⟨r4, hr4, hu⟩ := legalRO_exists (hηβ'.trans hβα) h
    have hr4' : r4 ≤ r := hr4.trans (hr3.trans (hr2.trans (hr1.trans hr0)))
    obtain ⟨r5, hr5, x, h⟩ := ((forces_inf.1 hyy).1.mono hr4').iSup_elim
    obtain ⟨r6, hr6, hxy, hx⟩ := h.iSup_elim
    obtain ⟨r7, hr7, x', h⟩ := ((forces_inf.1 hyy).2.mono ((hr6.trans hr5).trans hr4')).iSup_elim
    obtain ⟨r8, hr8, hxy', hx'⟩ := h.iSup_elim
    have hr8' : r8 ≤ r4 := hr8.trans (hr7.trans (hr6.trans hr5))
    refine key x x' (fun h => hyy' (by rw [← hxy, ← hxy', h])) r8 (hr8'.trans (hr4'.trans hr))
      ((hx.mono (hr8.trans hr7))) hx' u (by rw [show x.below η = y from hxy]; exact huy)
      (by rw [show x'.below η = y' from hxy']; exact huy')
      (Sok_mono (hηβ'.trans hβα) (Cle.of_le hr8') hu)
  have hcount : q1' ⊩ SName.countable B' :=
    (forces_inf.2 ⟨hsub', hanti'⟩).of_le (ih η hηβ B')
  -- an uncountable fibre of the map `x ↦ x.below η`
  have hcount2 : q1' ⊩ SName.countable
      (fun y => ⨆ i, B i ⊓ (EName.const (i.below η) : EName Word (C α)).val y) :=
    hcount.of_le (SName.countable_mono' fun y => iSup_le fun i => by
      rw [le_iff_forall_forces]
      intro r hr
      obtain ⟨h1, h2⟩ := forces_inf.1 hr
      exact forces_iSup_of i (forces_iSup_of (EName.forces_const.1 h2).symm h1))
  obtain ⟨r1, hr1, y, h⟩ := ((forces_inf.2 ⟨hBunc, hcount2⟩).of_le
    (SName.uncountable_fiber_name B fun i => EName.const (i.below η))).iSup_elim
  obtain ⟨r2, hr2, x, h⟩ := ((forces_inf.1 h).2.of_le (SName.uncountable_le_pair _)).iSup_elim
  obtain ⟨r3, hr3, x', h⟩ := h.iSup_elim
  obtain ⟨r4, hr4, hxx', h⟩ := h.iSup_elim
  obtain ⟨h1, h2⟩ := forces_inf.1 h
  obtain ⟨hx, hxy⟩ := forces_inf.1 h1
  obtain ⟨hx', hx'y⟩ := forces_inf.1 h2
  have hxy := EName.forces_const.1 hxy
  have hx'y := EName.forces_const.1 hx'y
  have hr4' : r4 ≤ q1' := hr4.trans (hr3.trans (hr2.trans hr1))
  obtain ⟨r5, hr5, hl, -⟩ := hBleg x r4 hr4' hx
  exact key x x' hxx' r5 (hr5.trans hr4') (hx.mono hr5) (hx'.mono hr5) (x.below η) le_rfl
    (by rw [← hxy, hx'y]) (Sok_below hl hηβ')

/-! ## The Cohen stage -/

/-- The Cohen nodes used by a word. -/
def csupp (w : Word) : Finset Dl :=
  if h : {i | w.str i ≠ []}.Finite then h.toFinset else ∅

theorem mem_csupp {w : Word} (h : w.Fin) {i : Dl} : i ∈ csupp w ↔ w.str i ≠ [] := by
  rw [csupp, dite_eq_left h.1, Set.Finite.mem_toFinset]
  rfl

theorem layer_eq_zero_of_lt_one {n : Node} (h : n.layer < Th.zero.succ) : n.layer = Th.zero :=
  le_antisymm (I.Th_lt_succ_iff.1 h) (I.Th_zero_le _)

theorem fin_eq_empty_of_one {p : Cond} {w : Word}
    (hw : p ∈ Sok (Th.zero.succ : WithTop Th) w) (r : Node) : w.fin r = ∅ := by
  by_contra hne
  have hD := mem_Dlt_iff.1 (Sok.supp hw (Or.inr hne))
  have hl : r.layer = Th.zero := layer_eq_zero_of_lt_one (Th.coe_lt_coe'.1 hD.1)
  have hmem := hD.2
  rw [hl, I.spec_nodes_zero] at hmem
  obtain ⟨i, rfl⟩ := hmem
  exact Sok.onNode hw _ hne

theorem CCCin_one {α : WithTop Th} (hα : (Th.zero.succ : WithTop Th) ≤ α) :
    CCCin α (Th.zero.succ : WithTop Th) := by
  refine CCCin_of fun q A hsub hanti hunc => ?_
  obtain ⟨q1, hq1, r₀, h⟩ := (hunc.of_le (delta_system_name_gen csupp A)).iSup_elim
  obtain ⟨q1', hq1', B, hB⟩ := h.iSup_elim
  obtain ⟨hB1, hBΔ⟩ := forces_inf.1 hB
  obtain ⟨hBA, hBunc⟩ := forces_inf.1 hB1
  have hqq : q1' ≤ q := hq1'.trans hq1
  obtain ⟨q2, hq2, c, h⟩ := (hBunc.of_le (SName.uncountable_fiber
    (fun w : Word => fun i : ↥r₀ => w.str i) B)).iSup_elim
  obtain ⟨r1, hr1, x, h⟩ := (h.of_le (SName.uncountable_le_pair _)).iSup_elim
  obtain ⟨r2, hr2, x', h⟩ := h.iSup_elim
  obtain ⟨r3, hr3, hxx', h⟩ := h.iSup_elim
  obtain ⟨h1, h2⟩ := forces_inf.1 h
  obtain ⟨hx, hxc⟩ := forces_inf.1 h1
  obtain ⟨hx', hx'c⟩ := forces_inf.1 h2
  have hxc := SName.forces_check.1 hxc
  have hx'c := SName.forces_check.1 hx'c
  have hr3' : r3 ≤ q1' := hr3.trans (hr2.trans (hr1.trans hq2))
  have hroot : csupp x ∩ csupp x' = r₀ := forces_deltaVal.1 hBΔ x x' hxx' r3 hr3' hx hx'
  have hAx := SName.forces_subset.1 hBA x r3 hr3' hx
  have hAx' := SName.forces_subset.1 hBA x' r3 hr3' hx'
  obtain ⟨r4, hr4, hl⟩ :=
    legalRO_exists hα (forces_legal_of_subset (hsub.mono (hr3'.trans hqq)) hAx)
  obtain ⟨r5, hr5, hl'⟩ := legalRO_exists hα
    (forces_legal_of_subset (hsub.mono ((hr4.trans hr3').trans hqq)) (hAx'.mono hr4))
  have hl1 := Sok_mono hα (Cle.of_le hr5) hl
  have hstr : ∀ i ∈ r₀, x.str i = x'.str i := fun i hi => by
    have := congrFun (hxc.trans hx'c.symm) ⟨i, hi⟩
    exact this
  let u : Word := ⟨fun i => if x.str i = [] then x'.str i else x.str i, fun _ => ∅⟩
  have hux : u ≤ x := by
    refine ⟨fun i => ?_, fun r => by rw [fin_eq_empty_of_one hl1 r]⟩
    show x.str i <+: (if x.str i = [] then x'.str i else x.str i)
    split_ifs with h
    · rw [h]
      exact List.nil_prefix
    · exact List.prefix_refl _
  have hux' : u ≤ x' := by
    refine ⟨fun i => ?_, fun r => by rw [fin_eq_empty_of_one hl' r]⟩
    show x'.str i <+: (if x.str i = [] then x'.str i else x.str i)
    split_ifs with h
    · exact List.prefix_refl _
    · by_cases h' : x'.str i = []
      · rw [h']
        exact List.nil_prefix
      · have hi : i ∈ r₀ := hroot ▸ Finset.mem_inter.2
          ⟨(mem_csupp (Sok.Fin hl1)).2 h, (mem_csupp (Sok.Fin hl')).2 h'⟩
        rw [hstr i hi]
  have hu : r5.val ∈ Sok (Th.zero.succ : WithTop Th) u := by
    refine ⟨⟨(((Sok.Fin hl1).1.union (Sok.Fin hl').1)).subset fun i hi => ?_,
      Set.finite_empty.subset fun _ h => h rfl⟩, ?_, fun r h => (h rfl).elim,
      fun ρ hR hρ _ => ?_⟩
    · change (if x.str i = [] then x'.str i else x.str i) ≠ [] at hi
      split_ifs at hi with h
      · exact Or.inr hi
      · exact Or.inl h
    · rintro n (⟨i, rfl, hi⟩ | hk)
      · show Node.cohen i ∈ Dlt (Th.zero.succ : WithTop Th)
        change (if x.str i = [] then x'.str i else x.str i) ≠ [] at hi
        split_ifs at hi with h
        · exact Sok.supp hl' (Or.inl ⟨i, rfl, hi⟩)
        · exact Sok.supp hl1 (Or.inl ⟨i, rfl, h⟩)
      · exact (hk rfl).elim
    · exact absurd (le_antisymm (I.Th_lt_succ_iff.1 (Th.coe_lt_coe'.1 hρ)) (I.Th_zero_le _)) hR
  exact not_compat_of_anti (hanti.mono ((hr5.trans hr4).trans (hr3'.trans hqq))) hxx'
    (hAx.mono (hr5.trans hr4)) (hAx'.mono (hr5.trans hr4)) hux hux' hu

end L2

end

end OCA
