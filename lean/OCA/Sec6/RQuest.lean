import OCA.Sec6.RDefs
import OCA.Sec5.Setting

/-!
# PROOF.md §5 「证明的准备」: the second and third kinds of witnesses, chosen in `M`

* `qAntiS` (second kind): for a color code `F` (read as `G = cleanR F`) and a base `J`, sets of words
  with truth values deciding, for every box, whether `G` meets it, valid (`V2`) below the deciding
  condition (`anti_dense`: from the ccc of `S[J ∪ L]` and the countable closure of `C_γ`);
* `qGamS` (third kind): for the reference clique product of an `R` layer, `J`-codes of the colors
  (9) of Lemma 4 for all roots with slots `≤ ζ` and all specifications (`gam_dense`: names of
  colors have codes, `exists_tree_code`).

`anti_witness`, `gam_witness`: such witnesses lie in `M` and are valid below `h`.
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

open Sec5

/-! ## Second kind -/

theorem forces_meets_elim {P : Type} [Preorder P] {A : Set P} {b : P}
    (h : b ⊩ (BForm.meets A).val) : ∃ b' ≤ b, ∃ a ∈ A, b' ≤ a := by
  rw [BForm.val_meets] at h
  exact forces_iSup_ι.1 h b le_rfl

theorem anti_dense {γ : Th} (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) (J : Set Node)
    (F : CCode) : (qAntiBody γ J F).Dense := by
  intro q hq
  by_cases hg : Good2 γ J (cleanR F)
  swap
  · exact ⟨q, fun _ => ∅, cle_refl hq, fun h => (hg h).elim, Set.countable_empty⟩
  set G := cleanR F with hGdef
  set J' := J ∪ RK.nw J G with hJ'
  have hKd : DownClosed J' := hg.2
  have hK : J' ⊆ Dlt (γ : WithTop Th) := hg.1
  have hGJ : G.nodes ⊆ J' := nodes_sub_Jnw J G
  let R := repB (l := γ) (K := J')
  have hccc : (LI γ J').ICCC := iccc h2 hK hKd
  obtain ⟨e, he⟩ := (countable_range_normStem G.dim).exists_eq_range
    ⟨normStem G.dim (fun _ => []), ⟨_, rfl⟩⟩
  let φ : ℕ → RO (PB γ J') := fun k =>
    if k % 2 = 0 then (meetsF R.atom G (e (k / 2))).val else (meetsF R.atom G (e (k / 2))).valᶜ
  obtain ⟨p', hp', U, hU, hdec⟩ := R.exists_decide_code (countablyClosed_C γ) hccc φ ⟨q, hq⟩ ⊤
  have hidx : ∀ σ, ∃ n, e n = normStem G.dim σ := fun σ => by
    have : normStem G.dim σ ∈ Set.range e := by rw [← he]; exact ⟨σ, rfl⟩
    exact this
  let nx : Stem → ℕ := fun σ => Classical.choose (hidx σ)
  have hnx : ∀ σ, e (nx σ) = normStem G.dim σ := fun σ => Classical.choose_spec (hidx σ)
  have hφ0 : ∀ σ, φ (2 * nx σ) = (meetsF R.atom G σ).val := fun σ => by
    have h1 : (2 * nx σ) % 2 = 0 := by omega
    have h2' : (2 * nx σ) / 2 = nx σ := by omega
    simp only [φ, if_pos h1, h2', hnx]
    exact val_meetsF_normStem _ G σ
  have hφ1 : ∀ σ, φ (2 * nx σ + 1) = (meetsF R.atom G σ).valᶜ := fun σ => by
    have h1 : ¬ (2 * nx σ + 1) % 2 = 0 := by omega
    have h2' : (2 * nx σ + 1) / 2 = nx σ := by omega
    simp only [φ, if_neg h1, h2', hnx]
    rw [val_meetsF_normStem _ G σ]
  let 𝒬 : Stem → Set (Word × Bool) := fun σ =>
    {wt | (wt.2 = true ∧ wt.1 ∈ U (2 * nx σ)) ∨ (wt.2 = false ∧ wt.1 ∈ U (2 * nx σ + 1))}
  have hleg : ∀ k, ∀ w ∈ U k, p' ⊩ legI γ J' w := fun k w hw => ((hU k).2 w hw).1
  have hsuppU : ∀ k, ∀ w ∈ U k, w.supp ⊆ J' := fun k w hw => supp_of_forces_legI (hleg k w hw)
  have hpiB : ∀ (z : PG spec γ), Cle (γ : WithTop Th) z.val.1 p'.val → R.c (piB hKd z) ≤ p' :=
    fun z hz => by
      obtain ⟨_, _, hle⟩ := hz
      exact hle
  have htop : ∀ b : PB γ J', R.w b ≤ ⊤ := fun _ => le_top
  -- what a word of `U k` forces
  have hU_forces : ∀ k, ∀ w ∈ U k, ∀ z : PG spec γ, Cle (γ : WithTop Th) z.val.1 p'.val →
      z.val.2 ≤ w → piB hKd z ⊩ φ k := by
    intro k w hw z hz hzw
    have hb : piB hKd z ∈ ⋃ w ∈ U k, R.atom w := by
      refine Set.mem_iUnion₂.2 ⟨w, hw, ?_⟩
      show z.val.2.restrict J' ≤ w
      have := L1.restrict_mono (J := J') hzw
      rwa [L1.restrict_eq_self (hsuppU k w hw)] at this
    exact (forces_inf.1 (hdec k (piB hKd z) (hpiB z hz) (htop _))).2.mp
      (forces_meets_of_mem hb)
  -- a condition forcing `φ k` meets a word of `U k`
  have hU_meet : ∀ k, ∀ b : PB γ J', R.c b ≤ p' → b ⊩ φ k →
      ∃ w ∈ U k, ∃ b' ≤ b, R.w b' ≤ w := by
    intro k b hb hφ
    have hm := (forces_inf.1 (hdec k b hb (htop b))).1.mp hφ
    obtain ⟨b', hb', a, ha, hb'a⟩ := forces_meets_elim hm
    obtain ⟨w, hw, haw⟩ := Set.mem_iUnion₂.1 ha
    exact ⟨w, hw, b', hb', (R.w_le hb'a).trans haw⟩
  refine ⟨p'.val, 𝒬, ⟨p'.mem, hq, hp'⟩, fun _ σ => ⟨?_, ?_, ?_, ?_⟩, Set.countable_empty⟩
  · rintro ⟨w, t⟩ (⟨-, hw⟩ | ⟨-, hw⟩)
    · exact hsuppU _ w hw
    · exact hsuppU _ w hw
  · rintro ⟨w, t⟩ hwt q₁ hq₁
    have hl : p' ⊩ legI γ J' w := by
      rcases hwt with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact hleg _ w hw
      · exact hleg _ w hw
    obtain ⟨m1, _, le1⟩ := hq₁
    obtain ⟨r, hr, hs⟩ := exists_sok_of_forces_legI hl ⟨q₁, m1⟩ le1
    exact ⟨r.val, ⟨r.mem, m1, hr⟩, hs⟩
  · rintro ⟨w, t⟩ hwt z hz hzw
    rcases hwt with ⟨ht, hw⟩ | ⟨ht, hw⟩
    · simp only at ht
      subst ht
      have h1 := hU_forces _ w hw z hz hzw
      rw [hφ0] at h1
      exact (forces_meetsF_iff_B hKd hGJ σ z).2 h1
    · simp only at ht
      subst ht
      have h1 := hU_forces _ w hw z hz hzw
      rw [hφ1] at h1
      exact (forces_meetsF_compl_iff_B hKd hGJ σ z).2 h1
  · intro z hz hzs
    have hbz : (piB hKd z).val = z := piB_eq hKd hzs
    by_cases hex : ∃ b' ≤ piB hKd z, b' ⊩ φ (2 * nx σ)
    · obtain ⟨b', hb', hφb⟩ := hex
      obtain ⟨w, hw, b'', hb'', hw''⟩ :=
        hU_meet _ b' ((R.c_le hb').trans (hpiB z hz)) hφb
      refine ⟨(w, true), Or.inl ⟨rfl, hw⟩, b''.val, ?_, hw''⟩
      rw [← hbz]
      exact hb''.trans hb'
    · have hc : piB hKd z ⊩ φ (2 * nx σ + 1) := by
        rw [hφ1, ← hφ0]
        exact forces_compl_of_not_exists hex
      obtain ⟨w, hw, b'', hb'', hw''⟩ := hU_meet _ (piB hKd z) (hpiB z hz) hc
      refine ⟨(w, false), Or.inr ⟨rfl, hw⟩, b''.val, ?_, hw''⟩
      rw [← hbz]
      exact hb''

/-- Witnesses of the second kind lie in `M` and are valid below `h`. -/
theorem anti_witness {𝒬 : Set QFam} (S : Setting 𝒬) (hQ : qAntiS ∈ 𝒬) {γ : Th}
    (hα : S.α = γ) (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) {J : Set Node}
    (hJM : Obj.nset J ∈ S.M.carrier) {F : CCode} (hFM : F ∈ S.M.codes)
    (hg : Good2 γ J (cleanR F)) :
    ∃ 𝒜 : Stem → Set (Word × Bool), ∃ g : Cond, Cle S.α S.h g ∧
      ∀ σ, V2 γ (J ∪ RK.nw J (cleanR F)) (cleanR F) σ (𝒜 σ) g := by
  have hαM : Obj.lay (γ : WithTop Th) ∈ S.M.carrier := hα ▸ S.α_mem
  obtain ⟨i, W, -, hgood⟩ := S.good.meets qAntiS hQ
    [Obj.lay (γ : WithTop Th), Obj.nset J, Obj.ccode F] (S.M.mem3 hαM hJM hFM)
    (le_of_eq hα.symm) (anti_dense h2 J F)
  have hres : Cond.res (S.g i) (γ : WithTop Th) = S.g i := by
    rw [← hα]
    exact res_eq_self (S.good.mem i)
  have hg' : Cond.res (S.g i) (γ : WithTop Th) ∈ (qAntiBody γ J F).good W := hgood
  rw [hres] at hg'
  exact ⟨W, S.g i, S.h_le i, hg' hg⟩

/-! ## Third kind -/

theorem countable_lowLe {free : Set Node} (hfc : free.Countable) (ζ : Om1) :
    {p : Sec4.KC | LowLe free ζ p}.Countable := by
  set U : Set (Node × ℕ × Om1) := free ×ˢ (Set.univ ×ˢ Set.Iic ζ)
  have hIic : (Set.Iic ζ).Countable := by
    rw [← Set.Iio_union_right]
    exact (Om1.countable_Iio ζ).union (Set.countable_singleton ζ)
  have hU : U.Countable := hfc.prod (Set.countable_univ.prod hIic)
  refine Set.MapsTo.countable_of_injOn (f := Sec4.KC.trip) (t := {t | t.Finite ∧ t ⊆ U}) ?_
    Sec4.KC.trip_injective.injOn (Set.countable_setOf_finite_subset hU)
  intro p hp
  refine ⟨Sec4.KC.Fin.trip_finite hp.1, fun τ hτ => ⟨hp.2.1 ⟨τ.2.1, Finset.ne_empty_of_mem hτ⟩,
    Set.mem_univ _, hp.2.2 τ hτ⟩⟩

theorem lowLe_empty (free : Set Node) (ζ : Om1) : LowLe free ζ (⟨fun _ _ => ∅⟩ : Sec4.KC) := by
  refine ⟨?_, fun r ⟨n, hn⟩ => (hn rfl).elim, fun τ hτ => ?_⟩
  · show {rn : Node × ℕ | (∅ : Finset Om1) ≠ ∅}.Finite
    simp
  · simp [Sec4.KC.trip] at hτ

theorem gam_dense {γ β : Th} (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th)) (J I : Set Node)
    (F : CCode) (ζ : Om1) : (qGamBody γ β J I F ζ).Dense := by
  intro q hq
  by_cases hg : RK.Good γ β J I (cleanR F)
  swap
  · refine ⟨q, fun _ _ => ColorCode.tree ∅ ∅, cle_refl hq, fun h => (hg h).elim,
      (Set.countable_singleton (Obj.ccode (ColorCode.tree ∅ ∅))).mono ?_⟩
    rintro _ ⟨c, ⟨p, j, -, rfl⟩, rfl⟩
    rfl
  set G := cleanR F with hGdef
  set free := RK.freeN I J G with hfree
  have hfc : free.Countable := RK.free_countable hg
  haveI : Countable ↥free := hfc.to_subtype
  let S : Set (Sec4.KC × Sec4.Spec free) := {pj | LowLe free ζ pj.1}
  have hSc : S.Countable := by
    have : S = {p | LowLe free ζ p} ×ˢ Set.univ := by
      ext pj
      simp [S]
    rw [this]
    exact (countable_lowLe hfc ζ).prod Set.countable_univ
  have hSne : S.Nonempty :=
    ⟨(⟨fun _ _ => ∅⟩, (0, ⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩)), lowLe_empty free ζ⟩
  obtain ⟨e, he⟩ := hSc.exists_eq_range hSne
  have hcross : ∀ p j σ τ, Crossing G.dim σ τ → ∀ b : PB γ J, b ⊩ RK.Gam hg p j σ →
      b ⊩ RK.Gam hg p j τ → False := by
    intro p j σ τ hστ b h1 h2'
    have := forces_inf.2 ⟨h1, h2'⟩
    rw [RK.Gam_crossing hg p j hστ] at this
    exact not_forces_bot _ this
  obtain ⟨r, hr, hall⟩ := countably_closed_meet (countablyClosed_C γ) ⟨q, hq⟩
    (fun n => {r : C γ | ∃ W, GProp hg (e n).1 (e n).2 W r.val})
    (fun n r _ => by
      obtain ⟨q', hq', W, hWd, hWc, hWw, hWK, hW⟩ := exists_tree_code h2 hg.hJγ hg.hJd G.dim
        (RK.Gam hg (e n).1 (e n).2) (hcross (e n).1 (e n).2) r.val r.mem
      obtain ⟨hq'1, _, hle⟩ := hq'
      exact ⟨⟨q', hq'1⟩, hle, W, hWd, hWc, hWw, hWK, hW⟩)
    (fun n r r' hr' ⟨W, hW⟩ => ⟨W, hW.mono ⟨r'.mem, r.mem, hr'⟩⟩)
  choose Wn hWn using hall
  let Wf : Sec4.KC → Sec4.Spec free → CCode := fun p j =>
    if h : ∃ n, e n = (p, j) then Wn (Nat.find h) else ColorCode.tree ∅ ∅
  refine ⟨r.val, Wf, ⟨r.mem, hq, hr⟩, fun _ p hp j => ?_, ?_⟩
  · have h : ∃ n, e n = (p, j) := by
      have : (p, j) ∈ Set.range e := by rw [← he]; exact hp
      exact this
    have hWf : Wf p j = Wn (Nat.find h) := dif_pos h
    rw [hWf]
    have := hWn (Nat.find h)
    rw [Nat.find_spec h] at this
    exact this
  · refine ((hSc.image (fun pj => Wf pj.1 pj.2)).image Obj.ccode).mono ?_
    rintro _ ⟨c, ⟨p, j, hp, rfl⟩, rfl⟩
    exact ⟨Wf p j, ⟨(p, j), hp, rfl⟩, rfl⟩

theorem mem6 {𝒬 : Set QFam} {M : CModel 𝒬} {a b c d e f : Obj} (ha : a ∈ M.carrier)
    (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) (hd : d ∈ M.carrier) (he : e ∈ M.carrier)
    (hf : f ∈ M.carrier) : ∀ x ∈ [a, b, c, d, e, f], x ∈ M.carrier := by
  intro x hx
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Witnesses of the third kind lie in `M` and are valid below `h`. -/
theorem gam_witness {𝒬 : Set QFam} (S : Setting 𝒬) (hQ : qGamS ∈ 𝒬) {γ β : Th}
    (hα : S.α = γ) (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    (hβM : Obj.lay (β : WithTop Th) ∈ S.M.carrier) {J I : Set Node}
    (hJM : Obj.nset J ∈ S.M.carrier) (hIM : Obj.nset I ∈ S.M.carrier) {F : CCode}
    (hFM : F ∈ S.M.codes) {ζ : Om1} (hζ : ζ ∈ S.M.om) (hg : RK.Good γ β J I (cleanR F)) :
    ∃ W : Sec4.KC → Sec4.Spec (RK.freeN I J (cleanR F)) → CCode,
      ∀ p, LowLe (RK.freeN I J (cleanR F)) ζ p → ∀ j, W p j ∈ S.M.codes ∧
        ∀ q, Cle S.α q S.h → GProp hg p j (W p j) q := by
  have hαM : Obj.lay (γ : WithTop Th) ∈ S.M.carrier := hα ▸ S.α_mem
  obtain ⟨i, W, hobj, hgood⟩ := S.good.meets qGamS hQ
    [Obj.lay (γ : WithTop Th), Obj.lay (β : WithTop Th), Obj.nset J, Obj.nset I, Obj.ccode F,
      Obj.om ζ] (mem6 hαM hβM hJM hIM hFM hζ) (le_of_eq hα.symm) (gam_dense h2 J I F ζ)
  have hres : Cond.res (S.g i) (γ : WithTop Th) = S.g i := by
    rw [← hα]
    exact res_eq_self (S.good.mem i)
  have hg' : Cond.res (S.g i) (γ : WithTop Th) ∈ (qGamBody γ β J I F ζ).good W := hgood
  rw [hres] at hg'
  refine ⟨W, fun p hp j => ⟨hobj ⟨W p j, ⟨p, j, hp, rfl⟩, rfl⟩, fun q hq => ?_⟩⟩
  exact (hg' hg p hp j).mono (by rw [← hα]; exact CLe.trans hq (S.h_le i))

end Sec6

end

end OCA
