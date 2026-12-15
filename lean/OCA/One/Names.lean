import OCA.Construction.API
import OCA.CCC

/-!
# §7: real names have codes and `ω₁` is preserved, for `ℙ = C_θ * S_θ`

`C_θ` is countably closed and `S_θ` is ccc in `V[H_θ]` (Proposition 4.2), so the two-step facts of
`OCA/Forcing/TwoStep.lean` apply to `ℙ`.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace One

/-- Below `c`, an existential statement over a nonempty ground set has an element name as
witness. -/
theorem exists_ename_below {P X : Type} [Preorder P] [Nonempty X] (φ : X → RO P) {c : P}
    (hc : c ⊩ ⨆ x, φ x) : ∃ e : EName X P, ∀ x, ∀ q ≤ c, q ⊩ e.val x → q ⊩ φ x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ψ : X → RO P := fun x => φ x ⊔ (⨆ (_ : x = x₀), (⨆ x, φ x)ᶜ)
  have hψ : ⨆ x, ψ x = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← sup_compl_eq_top (x := ⨆ x, φ x)]
    refine sup_le (iSup_mono fun x => le_sup_left) ?_
    exact (le_iSup_of_le (f := fun _ : x₀ = x₀ => (⨆ x, φ x)ᶜ) rfl le_rfl).trans
      (le_sup_right.trans (le_iSup ψ x₀))
  refine ⟨⟨disjointRefine ψ, disjointRefine_disj ψ,
    eq_top_iff.2 (hψ.symm.le.trans (le_iSup_disjointRefine ψ))⟩, fun x q hq hx => ?_⟩
  refine forces_of_dense fun r hr => ?_
  obtain ⟨s, hs, h | h⟩ := ((hx.mono hr).of_le (disjointRefine_le ψ x)).sup_elim
  · exact ⟨s, hs, h⟩
  · obtain ⟨u, hu, -, h'⟩ := h.iSup_elim
    exact (Forces.not_compl (hc.mono (hu.trans (hs.trans (hr.trans hq)))) h').elim

/-- `ω₁` is preserved. -/
theorem bound_PP (φ : ℕ → Om1 → RO PP) (c : PP) (hc : ∀ n, c ⊩ ⨆ β, φ n β) :
    ∃ c' ≤ c, ∃ β : Om1, ∀ n, c' ⊩ ⨆ (β' : Om1) (_ : β' < β), φ n β' := by
  let := L2.wordTop
  have : Nonempty Om1 := ⟨Om1.zero⟩
  choose f hf using fun n => exists_ename_below (φ n) (hc n)
  obtain ⟨p', hp', β, hβ⟩ := TwoStep.PairRep.exists_bound
    (L2.pairRep (α := ⊤) (β := ⊤) le_rfl) (O := Om1) (fun _ hS => Om1.exists_gt hS)
    (countablyClosed_C ⊤) (L2.iccc_of (prop_ccc ⊤)) f (L2.fstC c) c.val.2
  refine ⟨L2.Pt.withC le_rfl c p' hp', L2.Pt.withC_le le_rfl c p' hp', β, fun n => ?_⟩
  refine forces_of_dense fun q hq => ?_
  have h1 := forces_iInf.1 (hβ (L2.Pt.withC le_rfl c p' hp') le_rfl le_rfl) n
  obtain ⟨r, hr, β', h2⟩ := (h1.mono hq).iSup_elim
  obtain ⟨s, hs, hβ', h3⟩ := h2.iSup_elim
  exact ⟨s, hs.trans hr, forces_iSup_of β' (forces_iSup_of hβ'
    (hf n β' s ((hs.trans (hr.trans hq)).trans (L2.Pt.withC_le le_rfl c p' hp')) h3))⟩

/-- Real names have countable codes, decided by strengthening the preparation condition. -/
theorem code_PP (b : ℕ → Fin 3 → RO PP) (hd : ∀ n v v', v ≠ v' → b n v ⊓ b n v' = ⊥)
    (hc : ∀ n, ⨆ v, b n v = ⊤) (p : Cond) (hp : p ∈ Cs ⊤) :
    ∃ p', Cle ⊤ p' p ∧ ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin ∧ w.supp ⊆ Dlt ⊤) ∧
      ∀ z : PP, Cle ⊤ z.val.1 p' → ∀ n v,
        z ⊩ (b n v ⇨ (bitF (codeBits y) n v).val) ⊓ ((bitF (codeBits y) n v).val ⇨ b n v) := by
  let := L2.wordTop
  obtain ⟨p', hp', y, hyc, hleg, hy⟩ := TwoStep.PairRep.exists_code
    (L2.pairRep (α := ⊤) (β := ⊤) le_rfl) (countablyClosed_C ⊤)
    (L2.iccc_of (prop_ccc ⊤)) b hd hc (⟨p, hp⟩ : C ⊤) ⊤
  refine ⟨p'.val, ⟨p'.mem, hp, hp'⟩, y, hyc, ?_, fun z hz n v => ?_⟩
  · rintro w ⟨n, bb, hw⟩
    obtain ⟨r, -, hr⟩ := L2.legalRO_exists le_rfl (hleg _ hw).1
    exact ⟨hr.1, hr.2.1⟩
  · exact hy n v z hz.2.2 le_top

end One

/-- Real names have countable codes. -/
theorem exists_code_PP (x : Bits PP) (c₀ : PP) :
    ∃ c ≤ c₀, ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧
      c ⊩ (eqF x (codeBits y : Bits PP)).val := by
  let := L2.wordTop
  obtain ⟨p', hp', y, hyc, hleg, hy⟩ := TwoStep.PairRep.exists_code_bits
    (L2.pairRep (α := ⊤) (β := ⊤) le_rfl) (countablyClosed_C ⊤)
    (L2.iccc_of (prop_ccc ⊤)) x (L2.fstC c₀) c₀.val.2
  refine ⟨L2.Pt.withC le_rfl c₀ p' hp', L2.Pt.withC_le le_rfl c₀ p' hp', y, hyc, ?_, ?_⟩
  · rintro w ⟨n, bb, hw⟩
    obtain ⟨r, -, hr⟩ := L2.legalRO_exists le_rfl (hleg _ hw).1
    exact hr.1
  · refine Forces.of_le (hy (L2.Pt.withC le_rfl c₀ p' hp') le_rfl le_rfl) ?_
    exact BForm.val_le_of_holds fun G _ _ _ h => by
      rw [holds_eqF] at h ⊢
      exact h.symm

/-- `ω₁` is preserved: below `b`, an unbounded subset `Q` of `ω₁` has no injective map to `ω`
(Boolean values `v ξ n = ⟦g(ξ) = n⟧`). -/
theorem omega1_Q (Q : Om1 → RO PP) (v : Om1 → ℕ → RO PP) {b : RO PP} (hb : b ≠ ⊥)
    (hunb : b ≤ ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q ξ) (htot : ∀ ξ, b ⊓ Q ξ ≤ ⨆ n, v ξ n)
    (hinj : ∀ n ξ ξ', ξ ≠ ξ' → v ξ n ⊓ v ξ' n ⊓ b = ⊥) : False := by
  obtain ⟨c, hc⟩ := exists_forces_of_ne_bot hb
  -- For each natural number, bound its possible preimage, using a dummy value
  -- when it has no preimage.
  let φ : ℕ → Om1 → RO PP := fun n ξ => v ξ n ⊔ (⨆ η, v η n)ᶜ
  have hall (n : ℕ) : c ⊩ ⨆ ξ, φ n ξ := by
    refine (forces_top c).of_le ?_
    rw [← sup_compl_eq_top (x := ⨆ η, v η n)]
    exact sup_le (iSup_mono fun _ => le_sup_left)
      (le_sup_right.trans (le_iSup (φ n) Om1.zero))
  obtain ⟨d, hd, β, hβ⟩ := One.bound_PP φ c hall
  obtain ⟨e, he, ξ, hξ⟩ := (forces_iInf.mp ((hc.mono hd).of_le hunb) β).iSup_elim
  obtain ⟨f, hf, hlt, hQ⟩ := hξ.iSup_elim
  have hfb := hc.mono (hf.trans (he.trans hd))
  obtain ⟨g, hg, n, hv⟩ := ((forces_inf.mpr ⟨hfb, hQ⟩).of_le (htot ξ)).iSup_elim
  obtain ⟨r, hr, ξ', hξ'⟩ := ((hβ n).mono (hg.trans (hf.trans he))).iSup_elim
  obtain ⟨s, hs, hlt', hs'⟩ := hξ'.iSup_elim
  obtain ⟨t, ht, h | h⟩ := hs'.sup_elim
  · have htb := hfb.mono (ht.trans (hs.trans (hr.trans hg)))
    have htξ := hv.mono (ht.trans (hs.trans hr))
    exact not_forces_bot t ((forces_inf.mpr ⟨forces_inf.mpr ⟨htξ, h⟩, htb⟩).of_le
      (hinj n ξ ξ' (hlt'.trans hlt).ne').le)
  · exact (forces_iSup_of ξ (hv.mono (ht.trans (hs.trans hr)))).not_compl h

/-- There is no injection of an uncountable ground set into `ω`, in Boolean-value form. -/
theorem omega1_values {K : Type} (hK : ¬ (Set.univ : Set K).Countable) (v : K → ℕ → RO PP)
    {b : RO PP} (hb : b ≠ ⊥) (htot : ∀ k, b ≤ ⨆ l, v k l)
    (hinj : ∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ b = ⊥) : False := by
  have hle : #Om1 ≤ #K := by
    have hK' : ¬ #K ≤ ℵ₀ := by
      rw [← mk_univ, le_aleph0_iff_set_countable]
      exact hK
    rw [Om1.mk_eq]
    exact not_lt.mp fun h => hK' (Cardinal.lt_aleph_one_iff.mp h)
  obtain ⟨e⟩ := hle
  refine omega1_Q (fun _ => ⊤) (fun ξ n => v (e ξ) n) hb ?_ (fun ξ => le_trans inf_le_left (htot _))
    (fun n ξ ξ' h => hinj n (e ξ) (e ξ') (fun h' => h (e.injective h')))
  refine le_iInf fun β => ?_
  obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_singleton β)
  exact le_trans le_top (le_iSup₂_of_le (f := fun (ξ : Om1) (_ : β < ξ) => (⊤ : RO PP)) k
    (hk β rfl) le_rfl)

end

end OCA
