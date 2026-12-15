import OCA.Final.OCAValues
import OCA.Codes.Eval

/-!
# The reduction of Observation 2.1 in the final model

Below a condition `p` forcing the hypotheses of `OCA` for `R`, `X`, `U` (with `ω` already replaced
by `omegaN`), every name `x` gets the bits `fbits x` of a point of `Z`:
bit `n = ⟨a, b, c, d⟩` is `0` on `good n ⊓ ⟦x ∈ (a, b)⟧`, `1` on `good n ⊓ ⟦x ∈ (c, d)⟧` (and not
`0`), `2` otherwise, where `good n = ⟦every two distinct points of X in (a,b) × (c,d) are
U-adjacent⟧ ⊓ ⟦b ≤ c⟧`.  For `x, y ∈ X`: `{x, y} ∈ U` iff the points are `G`-adjacent
(`Uv_le_adj`, `adj_le_Uv`).
-/

namespace OCA

namespace OF

open OAI.PartitionConsistency OAI.PartitionConsistency.SetForcingNames Tk Fn
open OAI.PartitionConsistency.SetForcingNames.SymmetricSystem (Forces)
open scoped symmDiff

noncomputable section

/-! ## Monotonicity of the hypotheses in the condition -/

theorem isDLO_mono {c₀ c₁ : RO PP} {R : ℕ → ℕ → RO PP} (h : c₁ ≤ c₀) (hR : OrdCore.IsDLO c₀ R) :
    OrdCore.IsDLO c₁ R where
  irr a := le_bot_iff.mp (le_trans (inf_le_inf_left _ h) (hR.irr a).le)
  trans a b c := le_trans (inf_le_inf_left _ h) (hR.trans a b c)
  total a b hab := le_trans h (hR.total a b hab)
  dense a b := le_trans (inf_le_inf_left _ h) (hR.dense a b)
  noMax a := le_trans h (hR.noMax a)
  noMin a := le_trans h (hR.noMin a)

theorem isCut_mono {c₀ c₁ : RO PP} {R : ℕ → ℕ → RO PP} {L : ℕ → RO PP} (h : c₁ ≤ c₀)
    (hL : OrdCore.IsCut c₀ R L) : OrdCore.IsCut c₁ R L where
  down k l := le_trans (inf_le_inf_left _ h) (hL.down k l)
  noMax k := le_trans (inf_le_inf_left _ h) (hL.noMax k)

theorem isPG_mono {c₀ c₁ : RO PP} {R : ℕ → ℕ → RO PP} {PG : ℕ → ℕ → ℕ → ℕ → RO PP}
    (h : c₁ ≤ c₀) (hPG : OrdCore.IsPG c₀ R PG) : OrdCore.IsPG c₁ R PG where
  mono a b c d b' c' := le_trans (inf_le_inf_left _ h) (hPG.mono a b c d b' c')
  symm a b c d := le_trans (inf_le_inf_left _ h) (hPG.symm a b c d)

/-! ## The hypotheses -/

/-- The forced hypotheses of `OCA` for `R`, `X`, `U` below `p`, as Boolean values. -/
structure Hyp (p : PO) (R X U : sys.Name) : Prop where
  dlo : OrdCore.IsDLO p.1 (Rv R)
  sub : ∀ x : sys.Name, ∀ q, q ≤ p → sys.atomic.MemF q x X → sys.SubsetF q x omegaN
  cut : ∀ x : sys.Name, OrdCore.IsCut (p.1 ⊓ Xv X x) (Rv R) (Lv x)
  pairs : ∀ x y : sys.Name, p.1 ⊓ Uv U x y ≤ Xv X x ⊓ Xv X y ⊓ (eqV x y)ᶜ
  isOpen : ∀ x y : sys.Name, p.1 ⊓ Xv X x ⊓ Xv X y ⊓ Uv U x y ≤
    ⨆ i : ℕ × ℕ × ℕ × ℕ, IvN R x i.1 i.2.1 ⊓ IvN R y i.2.2.1 i.2.2.2 ⊓
      PGv R X U i.1 i.2.1 i.2.2.1 i.2.2.2

theorem Hyp.mono {p q : PO} {R X U : sys.Name} (h : Hyp p R X U) (hq : q ≤ p) : Hyp q R X U where
  dlo := isDLO_mono (PO.le_def.mp hq) h.dlo
  sub x r hr := h.sub x r (hr.trans hq)
  cut x := isCut_mono (inf_le_inf_right _ (PO.le_def.mp hq)) (h.cut x)
  pairs x y := le_trans (inf_le_inf_right _ (PO.le_def.mp hq)) (h.pairs x y)
  isOpen x y := le_trans (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _
    (PO.le_def.mp hq)))) (h.isOpen x y)

/-! ## `PGv` is monotone and symmetric -/

theorem PGv_apply (R X U x y : sys.Name) (a b c d : ℕ) :
    PGv R X U a b c d ⊓ (Xv X x ⊓ Xv X y ⊓ IvN R x a b ⊓ IvN R y c d ⊓ (eqV x y)ᶜ) ≤
      Uv U x y := by
  rw [← le_himp_iff]
  unfold PGv
  apply iInf_le_of_le x
  apply iInf_le_of_le y
  exact le_rfl

theorem le_PGv_of {R X U : sys.Name} {a b c d : ℕ} {e : RO PP}
    (h : ∀ x y : sys.Name, e ⊓ (Xv X x ⊓ Xv X y ⊓ IvN R x a b ⊓ IvN R y c d ⊓ (eqV x y)ᶜ) ≤
      Uv U x y) : e ≤ PGv R X U a b c d := by
  unfold PGv
  refine le_iInf fun x => le_iInf fun y => ?_
  exact le_himp_iff.mpr (h x y)

theorem isPG_PGv {p : PO} {R X U : sys.Name} (h : Hyp p R X U) :
    OrdCore.IsPG p.1 (Rv R) (PGv R X U) := by
  constructor
  · intro a b c d b' c'
    refine le_PGv_of fun x y => ?_
    apply ro_le_of_forall
    intro e he
    have hA : e.1 ≤ PGv R X U a b c d ⊓ OrdCore.ivLe (Rv R) b' b ⊓
        OrdCore.ivLe (Rv R) c c' ⊓ p.1 := le_trans he inf_le_left
    have hH : e.1 ≤ Xv X x ⊓ Xv X y ⊓ IvN R x a b' ⊓ IvN R y c' d ⊓ (eqV x y)ᶜ :=
      le_trans he inf_le_right
    have hPG : e.1 ≤ PGv R X U a b c d :=
      le_trans hA (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
    have hb : e.1 ≤ OrdCore.ivLe (Rv R) b' b :=
      le_trans hA (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
    have hc : e.1 ≤ OrdCore.ivLe (Rv R) c c' := le_trans hA (le_trans inf_le_left inf_le_right)
    have hp : e.1 ≤ p.1 := le_trans hA inf_le_right
    have hxX : e.1 ≤ Xv X x := le_trans hH (le_trans inf_le_left (le_trans inf_le_left
      (le_trans inf_le_left inf_le_left)))
    have hyX : e.1 ≤ Xv X y := le_trans hH (le_trans inf_le_left (le_trans inf_le_left
      (le_trans inf_le_left inf_le_right)))
    have hIx' : e.1 ≤ IvN R x a b' :=
      le_trans hH (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
    have hIy' : e.1 ≤ IvN R y c' d := le_trans hH (le_trans inf_le_left inf_le_right)
    have hne : e.1 ≤ (eqV x y)ᶜ := le_trans hH inf_le_right
    have hIx : e.1 ≤ IvN R x a b :=
      le_trans (le_inf (le_inf hp hIx') hb) (OrdCore.iv_mono_right p.1 (Rv R) h.dlo a b b')
    have hIy : e.1 ≤ IvN R y c d :=
      le_trans (le_inf (le_inf (le_inf hp hyX) hIy') hc)
        (OrdCore.iv_mono_left (p.1 ⊓ Xv X y) (Rv R) (isDLO_mono inf_le_left h.dlo) (h.cut y)
          c c' d)
    exact le_trans (le_inf hPG (le_inf (le_inf (le_inf (le_inf hxX hyX) hIx) hIy) hne))
      (PGv_apply R X U x y a b c d)
  · intro a b c d
    refine le_PGv_of fun x y => ?_
    apply ro_le_of_forall
    intro e he
    have hPG : e.1 ≤ PGv R X U a b c d := le_trans he (le_trans inf_le_left inf_le_left)
    have hH : e.1 ≤ Xv X x ⊓ Xv X y ⊓ IvN R x c d ⊓ IvN R y a b ⊓ (eqV x y)ᶜ :=
      le_trans he inf_le_right
    have hxX : e.1 ≤ Xv X x := le_trans hH (le_trans inf_le_left (le_trans inf_le_left
      (le_trans inf_le_left inf_le_left)))
    have hyX : e.1 ≤ Xv X y := le_trans hH (le_trans inf_le_left (le_trans inf_le_left
      (le_trans inf_le_left inf_le_right)))
    have hIx : e.1 ≤ IvN R x c d :=
      le_trans hH (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
    have hIy : e.1 ≤ IvN R y a b := le_trans hH (le_trans inf_le_left inf_le_right)
    have hne : e.1 ≤ (eqV y x)ᶜ := by rw [eqV_comm]; exact le_trans hH inf_le_right
    rw [Uv_comm]
    exact le_trans (le_inf hPG (le_inf (le_inf (le_inf (le_inf hyX hxX) hIy) hIx) hne))
      (PGv_apply R X U y x a b c d)

/-! ## The two directions of the reduction -/

/-- An edge of `U` gives adjacent points. -/
theorem Uv_le_adj {p : PO} {R X U : sys.Name} (h : Hyp p R X U) (x y : sys.Name) :
    p.1 ⊓ Xv X x ⊓ Xv X y ⊓ Uv U x y ≤ OrdCore.adjV (Rv R) (PGv R X U) (Lv x) (Lv y) := by
  apply ro_le_of_forall
  intro d hd
  have hdp : d ≤ p := PO.le_def.mpr (le_trans hd (le_trans inf_le_left
    (le_trans inf_le_left inf_le_left)))
  have hx : d.1 ≤ Xv X x := le_trans hd (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have hy : d.1 ≤ Xv X y := le_trans hd (le_trans inf_le_left inf_le_right)
  have hU : d.1 ≤ Uv U x y := le_trans hd inf_le_right
  have hne : d.1 ≤ (eqV x y)ᶜ :=
    le_trans (le_inf (PO.le_def.mp hdp) hU) (le_trans (h.pairs x y) inf_le_right)
  have hdiff := compl_eqV_le (h.sub x d hdp (memF_iff_le.mpr hx))
    (h.sub y d hdp (memF_iff_le.mpr hy))
  have hNeq : d.1 ≤ (⨆ k, Lv x k ⊓ (Lv y k)ᶜ) ⊔ (⨆ k, Lv y k ⊓ (Lv x k)ᶜ) :=
    le_trans (le_inf le_rfl hne) hdiff
  have hopen := le_trans hd (h.isOpen x y)
  apply PO.le_of_dense
  intro e he
  obtain ⟨f, hf, i, hi⟩ := le_iSup_iff_dense.mp hopen e he
  refine ⟨f, hf, ?_⟩
  have hfd : f.1 ≤ d.1 := PO.le_def.mp (hf.trans he)
  set c₀ : RO PP := p.1 ⊓ Xv X x ⊓ Xv X y
  have hc₀ : f.1 ≤ c₀ := le_inf (le_inf (le_trans hfd (PO.le_def.mp hdp)) (le_trans hfd hx))
    (le_trans hfd hy)
  have hsep := OrdCore.sep_le_adj c₀ (Rv R) (PGv R X U)
    (isDLO_mono (le_trans inf_le_left inf_le_left) h.dlo)
    (isPG_mono (le_trans inf_le_left inf_le_left) (isPG_PGv h))
    (isCut_mono (le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_left inf_le_right))
      (h.cut x))
    (isCut_mono (le_inf (le_trans inf_le_left inf_le_left) inf_le_right) (h.cut y))
    i.1 i.2.1 i.2.2.1 i.2.2.2
  exact le_trans (le_inf (le_inf (le_inf (le_inf hc₀ (le_trans hi (le_trans inf_le_left
    inf_le_left))) (le_trans hi (le_trans inf_le_left inf_le_right))) (le_trans hi inf_le_right))
    (le_trans hfd hNeq)) hsep

/-- Adjacent points give an edge of `U`. -/
theorem adj_le_Uv {p : PO} {R X U : sys.Name} (h : Hyp p R X U) (x y : sys.Name) :
    p.1 ⊓ Xv X x ⊓ Xv X y ⊓ OrdCore.adjV (Rv R) (PGv R X U) (Lv x) (Lv y) ≤ Uv U x y := by
  apply ro_le_of_forall
  intro d hd
  have hdp : d ≤ p := PO.le_def.mpr (le_trans hd (le_trans inf_le_left
    (le_trans inf_le_left inf_le_left)))
  have hx : d.1 ≤ Xv X x := le_trans hd (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have hy : d.1 ≤ Xv X y := le_trans hd (le_trans inf_le_left inf_le_right)
  have hadj : d.1 ≤ OrdCore.adjV (Rv R) (PGv R X U) (Lv x) (Lv y) := le_trans hd inf_le_right
  -- the abstract disjointness, at `(u, v)` with `u ∈ (a, b)`, `v ∈ (c, d)`
  have key : ∀ (g : PO) (n : ℕ) (u v : sys.Name), g.1 ≤ p.1 → g.1 ≤ Xv X u → g.1 ≤ Xv X v →
      g.1 ≤ OrdCore.good (Rv R) (PGv R X U) n →
      g.1 ≤ IvN R u (OrdCore.quad n).1 (OrdCore.quad n).2.1 →
      g.1 ≤ IvN R v (OrdCore.quad n).2.2.1 (OrdCore.quad n).2.2.2 → g.1 ≤ Uv U u v := by
    intro g n u v hgp hu hv hg hiu hiv
    have hc₀ : g.1 ≤ p.1 ⊓ Xv X u ⊓ Xv X v := le_inf (le_inf hgp hu) hv
    have hdisj := OrdCore.iv_disjoint (p.1 ⊓ Xv X u ⊓ Xv X v) (Rv R)
      (isDLO_mono (le_trans inf_le_left inf_le_left) h.dlo)
      (isCut_mono (le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_left inf_le_right))
        (h.cut u))
      (isCut_mono (le_inf (le_trans inf_le_left inf_le_left) inf_le_right) (h.cut v))
      (OrdCore.quad n).1 (OrdCore.quad n).2.1 (OrdCore.quad n).2.2.1 (OrdCore.quad n).2.2.2
    have hne : g.1 ≤ (eqV u v)ᶜ := by
      apply le_compl_iff_forall.mpr
      intro t ht hteq
      have ht' : t.1 ≤ g.1 := PO.le_def.mp ht
      have : t.1 ≤ ⊥ :=
        le_trans (le_inf (le_inf (le_inf (le_inf (le_trans ht' hc₀) (le_trans ht' hiu))
          (le_trans ht' hiv)) (le_trans ht' (le_trans hg inf_le_right)))
          (le_trans hteq (eqV_le_bihimp u v))) hdisj.le
      exact t.2 (le_bot_iff.mp this)
    have hPG : g.1 ≤ PGv R X U (OrdCore.quad n).1 (OrdCore.quad n).2.1 (OrdCore.quad n).2.2.1
        (OrdCore.quad n).2.2.2 := le_trans hg inf_le_left
    exact le_trans (le_inf hPG (le_inf (le_inf (le_inf (le_inf hu hv) hiu) hiv) hne))
      (PGv_apply R X U u v _ _ _ _)
  apply PO.le_of_dense
  intro e he
  obtain ⟨f, hf, n, hn⟩ := le_iSup_iff_dense.mp hadj e he
  obtain ⟨g, hg, h1 | h1⟩ := le_sup_dense hn f le_rfl
  · refine ⟨g, hg.trans hf, ?_⟩
    have hgd : g.1 ≤ d.1 := PO.le_def.mp ((hg.trans hf).trans he)
    exact key g n x y (le_trans hgd (PO.le_def.mp hdp)) (le_trans hgd hx) (le_trans hgd hy)
      (le_trans h1 (le_trans inf_le_left inf_le_left))
      (le_trans h1 (le_trans inf_le_left inf_le_right))
      (le_trans h1 (le_trans inf_le_right (le_trans inf_le_right inf_le_right)))
  · refine ⟨g, hg.trans hf, ?_⟩
    have hgd : g.1 ≤ d.1 := PO.le_def.mp ((hg.trans hf).trans he)
    rw [Uv_comm]
    exact key g n y x (le_trans hgd (PO.le_def.mp hdp)) (le_trans hgd hy) (le_trans hgd hx)
      (le_trans h1 (le_trans inf_le_right inf_le_left))
      (le_trans h1 (le_trans inf_le_right inf_le_right))
      (le_trans h1 (le_trans inf_le_left (le_trans inf_le_right inf_le_right)))

end

end OF

end OCA
