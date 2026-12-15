import OCA.Final.System
import OCA.Codes.Forcing

/-!
# The order-theoretic core of the reduction of Observation 2.1, in `RO ℙ`

Everything here is about Boolean values in `RO ℙ` only (no names, no formulas).  For a dense
linear order `R` without endpoints on `ω` and Dedekind cuts `L` of `(ω, R)` (all given by Boolean
values, valid below a condition `c₀`):

* `Iv R L a b = ⟦a < x < b⟧` for the real `x` with cut `L`;
* `ivLe R b c = ⟦b ≤ c⟧`;
* `PG a b c d`: an abstract family of values (in the application: "every two distinct points of `X`
  in `(a, b)` and `(c, d)` are `U`-adjacent"), monotone under shrinking the intervals and symmetric;
* `good PG n = PG a b c d ⊓ ⟦b ≤ c⟧` for `n = ⟨a, b, c, d⟩`, and the bits of the reduction map:
  `b0 x n = good n ⊓ ⟦x ∈ (a, b)⟧`, `b1 x n = good n ⊓ ⟦x ∈ (c, d)⟧`.

Main statements:

* `sep_le_adj`: two different reals `x ≠ y` (some `k` lies in one cut and not in the other) with
  `x ∈ (a, b)`, `y ∈ (c, d)`, `PG a b c d` give an index `n` with `x(n) = 0`, `y(n) = 1` or
  `x(n) = 1`, `y(n) = 0` for the bits `0 ↔ b0`, `1 ↔ ¬b0 ∧ b1`;
* `iv_disjoint`: `x ∈ (a, b)`, `y ∈ (c, d)`, `b ≤ c` and `x = y` (same cut values) is impossible.
-/

namespace OCA

namespace OrdCore

open scoped symmDiff

noncomputable section

variable (c₀ : RO PP) (R : ℕ → ℕ → RO PP)

/-- `R` is (below `c₀`) a dense linear order without endpoints on `ω`. -/
structure IsDLO : Prop where
  irr : ∀ a, R a a ⊓ c₀ = ⊥
  trans : ∀ a b c, R a b ⊓ R b c ⊓ c₀ ≤ R a c
  total : ∀ a b, a ≠ b → c₀ ≤ R a b ⊔ R b a
  dense : ∀ a b, R a b ⊓ c₀ ≤ ⨆ e, R a e ⊓ R e b
  noMax : ∀ a, c₀ ≤ ⨆ b, R a b
  noMin : ∀ a, c₀ ≤ ⨆ b, R b a

/-- `L` is (below `c₀`) a Dedekind cut of `(ω, R)`: downward closed without largest element. -/
structure IsCut (L : ℕ → RO PP) : Prop where
  down : ∀ k l, L k ⊓ R l k ⊓ c₀ ≤ L l
  noMax : ∀ k, L k ⊓ c₀ ≤ ⨆ l, L l ⊓ R k l

/-- `⟦a < x < b⟧` for the real with cut `L`. -/
def Iv (L : ℕ → RO PP) (a b : ℕ) : RO PP := L a ⊓ ⨆ e, (L e)ᶜ ⊓ R e b

open Classical in
/-- `⟦b ≤ c⟧`. -/
def ivLe (b c : ℕ) : RO PP := R b c ⊔ (if b = c then ⊤ else ⊥)

variable (PG : ℕ → ℕ → ℕ → ℕ → RO PP)

/-- `PG` is monotone under shrinking the intervals and symmetric (below `c₀`). -/
structure IsPG : Prop where
  mono : ∀ a b c d b' c', PG a b c d ⊓ ivLe R b' b ⊓ ivLe R c c' ⊓ c₀ ≤ PG a b' c' d
  symm : ∀ a b c d, PG a b c d ⊓ c₀ ≤ PG c d a b

/-- The quadruple coded by `n`. -/
def quad (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((Nat.unpair n).1, (Nat.unpair (Nat.unpair n).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1, (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2)

/-- The code of a quadruple. -/
def code4 (a b c d : ℕ) : ℕ := Nat.pair a (Nat.pair b (Nat.pair c d))

theorem quad_code4 (a b c d : ℕ) : quad (code4 a b c d) = (a, b, c, d) := by
  simp [quad, code4]

/-- `good n = PG a b c d ⊓ ⟦b ≤ c⟧`. -/
def good (n : ℕ) : RO PP :=
  PG (quad n).1 (quad n).2.1 (quad n).2.2.1 (quad n).2.2.2 ⊓ ivLe R (quad n).2.1 (quad n).2.2.1

/-- The value of bit `n` being `0`: `good n ⊓ ⟦x ∈ (a, b)⟧`. -/
def b0 (L : ℕ → RO PP) (n : ℕ) : RO PP := good R PG n ⊓ Iv R L (quad n).1 (quad n).2.1

/-- The value of bit `n` being `1` (when it is not `0`): `good n ⊓ ⟦x ∈ (c, d)⟧`. -/
def b1 (L : ℕ → RO PP) (n : ℕ) : RO PP := good R PG n ⊓ Iv R L (quad n).2.2.1 (quad n).2.2.2

/-- The value of "`x` and `y` are adjacent" for the bits `0 ↔ b0`, `1 ↔ ¬ b0 ∧ b1`. -/
def adjV (Lx Ly : ℕ → RO PP) : RO PP :=
  ⨆ n, (b0 R PG Lx n ⊓ ((b0 R PG Ly n)ᶜ ⊓ b1 R PG Ly n)) ⊔
    (((b0 R PG Lx n)ᶜ ⊓ b1 R PG Lx n) ⊓ b0 R PG Ly n)

/-! ### Auxiliary lemmas (forcing-style reasoning in `RO ℙ`) -/

section Aux

variable {c₀ R PG}

theorem oc_elim_iSup {ι' : Sort*} {p : PP} {f : ι' → RO PP} {ψ : RO PP}
    (h : p ⊩ ⨆ i, f i) (H : ∀ i, ∀ q ≤ p, q ⊩ f i → q ⊩ ψ) : p ⊩ ψ :=
  forces_of_dense fun q hq => by
    obtain ⟨r, hr, i, hri⟩ := forces_iSup.1 h q hq
    exact ⟨r, hr, H i r (hr.trans hq) hri⟩

theorem oc_elim_sup {p : PP} {φ₁ φ₂ ψ : RO PP} (h : p ⊩ φ₁ ⊔ φ₂)
    (H₁ : ∀ q ≤ p, q ⊩ φ₁ → q ⊩ ψ) (H₂ : ∀ q ≤ p, q ⊩ φ₂ → q ⊩ ψ) : p ⊩ ψ :=
  forces_of_dense fun q hq => by
    obtain ⟨r, hr, hor⟩ := forces_sup.1 h q hq
    rcases hor with h' | h'
    · exact ⟨r, hr, H₁ r (hr.trans hq) h'⟩
    · exact ⟨r, hr, H₂ r (hr.trans hq) h'⟩

theorem oc_iSup_intro {ι' : Sort*} {p : PP} {f : ι' → RO PP} (i : ι') (h : p ⊩ f i) :
    p ⊩ ⨆ i, f i :=
  h.of_le (le_iSup f i)

theorem oc_Iv {L : ℕ → RO PP} {a b : ℕ} {p : PP} :
    p ⊩ Iv R L a b ↔ p ⊩ L a ∧ p ⊩ ⨆ e, (L e)ᶜ ⊓ R e b := by
  unfold Iv
  exact forces_inf

theorem oc_Iv_le {L : ℕ → RO PP} (a b : ℕ) : Iv R L a b ≤ ⨆ e, (L e)ᶜ ⊓ R e b := by
  unfold Iv
  exact inf_le_right

theorem oc_ivLe_self (b : ℕ) : ivLe R b b = ⊤ := by
  simp [ivLe]

theorem oc_ivLe_of_ne {b c : ℕ} (h : b ≠ c) : ivLe R b c = R b c := by
  simp [ivLe, h]

theorem oc_R_le_ivLe (b c : ℕ) : R b c ≤ ivLe R b c := by
  unfold ivLe
  exact le_sup_left

theorem oc_ivLe_refl {p : PP} (b : ℕ) : p ⊩ ivLe R b b := by
  rw [oc_ivLe_self]
  exact forces_top p

theorem oc_ivLe_of_R {p : PP} {b c : ℕ} (h : p ⊩ R b c) : p ⊩ ivLe R b c :=
  h.of_le (oc_R_le_ivLe b c)

theorem oc_ivLe_cases {p : PP} {b c : ℕ} (h : p ⊩ ivLe R b c) : b = c ∨ p ⊩ R b c := by
  by_cases hbc : b = c
  · exact Or.inl hbc
  · rw [oc_ivLe_of_ne hbc] at h
    exact Or.inr h

theorem oc_trans (hR : IsDLO c₀ R) {p : PP} {a b c : ℕ} (h0 : p ⊩ c₀) (h1 : p ⊩ R a b)
    (h2 : p ⊩ R b c) : p ⊩ R a c :=
  (forces_inf.2 ⟨forces_inf.2 ⟨h1, h2⟩, h0⟩).of_le (hR.trans a b c)

theorem oc_trans_lt_le (hR : IsDLO c₀ R) {p : PP} {a b c : ℕ} (h0 : p ⊩ c₀) (h1 : p ⊩ R a b)
    (h2 : p ⊩ ivLe R b c) : p ⊩ R a c := by
  rcases oc_ivLe_cases h2 with rfl | h2
  · exact h1
  · exact oc_trans hR h0 h1 h2

theorem oc_trans_le_le (hR : IsDLO c₀ R) {p : PP} {a b c : ℕ} (h0 : p ⊩ c₀)
    (h1 : p ⊩ ivLe R a b) (h2 : p ⊩ ivLe R b c) : p ⊩ ivLe R a c := by
  rcases oc_ivLe_cases h1 with rfl | h1
  · exact h2
  · exact oc_ivLe_of_R (oc_trans_lt_le hR h0 h1 h2)

theorem oc_total (hR : IsDLO c₀ R) {p : PP} (h0 : p ⊩ c₀) (b c : ℕ) :
    p ⊩ ivLe R b c ⊔ R c b := by
  by_cases hbc : b = c
  · subst hbc
    exact (oc_ivLe_refl (R := R) (p := p) b).of_le le_sup_left
  · exact (h0.of_le (hR.total b c hbc)).of_le (sup_le_sup_right (oc_R_le_ivLe b c) _)

theorem oc_down {L : ℕ → RO PP} (hL : IsCut c₀ R L) {p : PP} {k l : ℕ} (h0 : p ⊩ c₀)
    (hk : p ⊩ L k) (hlk : p ⊩ R l k) : p ⊩ L l :=
  (forces_inf.2 ⟨forces_inf.2 ⟨hk, hlk⟩, h0⟩).of_le (hL.down k l)

theorem oc_down_le {L : ℕ → RO PP} (hL : IsCut c₀ R L) {p : PP} {k l : ℕ} (h0 : p ⊩ c₀)
    (hk : p ⊩ L k) (hlk : p ⊩ ivLe R l k) : p ⊩ L l := by
  rcases oc_ivLe_cases hlk with rfl | hlk
  · exact hk
  · exact oc_down hL h0 hk hlk

/-- If `k ∈ L` and `b ≤ k` then `x < b` fails for the real `x` with cut `L`. -/
theorem oc_not_below (hR : IsDLO c₀ R) {L : ℕ → RO PP} (hL : IsCut c₀ R L) {p : PP} {b k : ℕ}
    (h0 : p ⊩ c₀) (hk : p ⊩ L k) (hbk : p ⊩ ivLe R b k) : p ⊩ (⨆ e, (L e)ᶜ ⊓ R e b)ᶜ := by
  refine forces_compl.2 fun q hq hq' => ?_
  obtain ⟨r, hr, e, hre⟩ := forces_iSup.1 hq' q le_rfl
  obtain ⟨hre1, hre2⟩ := forces_inf.1 hre
  have hrq := hr.trans hq
  have hek : r ⊩ R e k := oc_trans_lt_le hR (h0.mono hrq) hre2 (hbk.mono hrq)
  exact forces_compl.1 hre1 r le_rfl (oc_down hL (h0.mono hrq) (hk.mono hrq) hek)

theorem oc_good_code4 (a b c d : ℕ) : good R PG (code4 a b c d) = PG a b c d ⊓ ivLe R b c := by
  simp only [good, quad_code4]

theorem oc_b0_code4 (L : ℕ → RO PP) (a b c d : ℕ) :
    b0 R PG L (code4 a b c d) = (PG a b c d ⊓ ivLe R b c) ⊓ Iv R L a b := by
  simp only [b0, oc_good_code4, quad_code4]

theorem oc_b1_code4 (L : ℕ → RO PP) (a b c d : ℕ) :
    b1 R PG L (code4 a b c d) = (PG a b c d ⊓ ivLe R b c) ⊓ Iv R L c d := by
  simp only [b1, oc_good_code4, quad_code4]

/-- The last step of the separation lemma: the shrunken rectangle `(a, b') × (c', d)` with
`b' ≤ k' ≤ c'` and `k' ∈ Lv`. -/
theorem oc_sep_final (hR : IsDLO c₀ R) (hPG : IsPG c₀ R PG) {Lu Lv : ℕ → RO PP}
    (hv : IsCut c₀ R Lv) {a b c d b' c' k' : ℕ} {p : PP}
    (h0 : p ⊩ c₀) (hP : p ⊩ PG a b c d)
    (hb' : p ⊩ ivLe R b' b) (hc' : p ⊩ ivLe R c c')
    (hbk : p ⊩ ivLe R b' k') (hkc : p ⊩ ivLe R k' c')
    (hIu : p ⊩ Iv R Lu a b') (hLvc' : p ⊩ Lv c') (hvd : p ⊩ ⨆ e, (Lv e)ᶜ ⊓ R e d)
    (hk' : p ⊩ Lv k') :
    p ⊩ ⨆ n, b0 R PG Lu n ⊓ ((b0 R PG Lv n)ᶜ ⊓ b1 R PG Lv n) := by
  have hgood : p ⊩ PG a b' c' d ⊓ ivLe R b' c' :=
    forces_inf.2 ⟨(forces_inf.2 ⟨forces_inf.2 ⟨forces_inf.2 ⟨hP, hb'⟩, hc'⟩, h0⟩).of_le
      (hPG.mono a b c d b' c'), oc_trans_le_le hR h0 hbk hkc⟩
  have hout : p ⊩ (Iv R Lv a b')ᶜ :=
    (oc_not_below hR hv h0 hk' hbk).of_le (compl_le_compl (oc_Iv_le a b'))
  refine oc_iSup_intro (code4 a b' c' d) ?_
  simp only [oc_b0_code4, oc_b1_code4]
  exact forces_inf.2 ⟨forces_inf.2 ⟨hgood, hIu⟩,
    forces_inf.2 ⟨hout.of_le (compl_le_compl inf_le_right),
      forces_inf.2 ⟨hgood, oc_Iv.2 ⟨hLvc', hvd⟩⟩⟩⟩

/-- The separation lemma for an ordered pair: `u ∈ (a, b)`, `v ∈ (c, d)`, `PG a b c d` and some
`k` with `k ∈ Lv`, `k ∉ Lu` (so `u ≤ k < v`). -/
theorem oc_sep_core (hR : IsDLO c₀ R) (hPG : IsPG c₀ R PG) {Lu Lv : ℕ → RO PP}
    (hv : IsCut c₀ R Lv) {a b c d k : ℕ} {p : PP}
    (h0 : p ⊩ c₀) (hIu : p ⊩ Iv R Lu a b) (hIv : p ⊩ Iv R Lv c d) (hP : p ⊩ PG a b c d)
    (hk : p ⊩ Lv k) (hnk : p ⊩ (Lu k)ᶜ) :
    p ⊩ ⨆ n, b0 R PG Lu n ⊓ ((b0 R PG Lv n)ᶜ ⊓ b1 R PG Lv n) := by
  obtain ⟨hua, hub⟩ := oc_Iv.1 hIu
  obtain ⟨hvc, hvd⟩ := oc_Iv.1 hIv
  refine oc_elim_iSup ((forces_inf.2 ⟨hk, h0⟩).of_le (hv.noMax k)) fun k' q hq hqk' => ?_
  obtain ⟨hk'1, hk'2⟩ := forces_inf.1 hqk'
  replace h0 := h0.mono hq
  replace hP := hP.mono hq
  replace hua := hua.mono hq
  replace hub := hub.mono hq
  replace hvc := hvc.mono hq
  replace hvd := hvd.mono hq
  replace hnk := hnk.mono hq
  have Iu' : ∀ {r : PP}, r ≤ q → r ⊩ Iv R Lu a k' := fun hr =>
    oc_Iv.2 ⟨hua.mono hr, oc_iSup_intro k (forces_inf.2 ⟨hnk.mono hr, hk'2.mono hr⟩)⟩
  refine oc_elim_sup (oc_total hR h0 b k') (fun q₁ hq₁ hb => ?_) (fun q₁ hq₁ hb => ?_)
  · refine oc_elim_sup (oc_total hR (h0.mono hq₁) k' c) (fun q₂ hq₂ hc => ?_)
      (fun q₂ hq₂ hc => ?_)
    · have h := hq₂.trans hq₁
      exact oc_sep_final hR hPG hv (b' := b) (c' := c) (h0.mono h) (hP.mono h)
        (oc_ivLe_refl b) (oc_ivLe_refl c) (hb.mono hq₂) hc (oc_Iv.2 ⟨hua.mono h, hub.mono h⟩)
        (hvc.mono h) (hvd.mono h) (hk'1.mono h)
    · have h := hq₂.trans hq₁
      exact oc_sep_final hR hPG hv (b' := b) (c' := k') (h0.mono h) (hP.mono h)
        (oc_ivLe_refl b) (oc_ivLe_of_R hc) (hb.mono hq₂) (oc_ivLe_refl k')
        (oc_Iv.2 ⟨hua.mono h, hub.mono h⟩) (hk'1.mono h) (hvd.mono h) (hk'1.mono h)
  · refine oc_elim_sup (oc_total hR (h0.mono hq₁) k' c) (fun q₂ hq₂ hc => ?_)
      (fun q₂ hq₂ hc => ?_)
    · have h := hq₂.trans hq₁
      exact oc_sep_final hR hPG hv (b' := k') (c' := c) (h0.mono h) (hP.mono h)
        (oc_ivLe_of_R (hb.mono hq₂)) (oc_ivLe_refl c) (oc_ivLe_refl k') hc (Iu' h)
        (hvc.mono h) (hvd.mono h) (hk'1.mono h)
    · have h := hq₂.trans hq₁
      exact oc_sep_final hR hPG hv (b' := k') (c' := k') (h0.mono h) (hP.mono h)
        (oc_ivLe_of_R (hb.mono hq₂)) (oc_ivLe_of_R hc) (oc_ivLe_refl k') (oc_ivLe_refl k')
        (Iu' h) (hk'1.mono h) (hvd.mono h) (hk'1.mono h)

end Aux

/-- **The separation lemma.**  Two different reals in a `PG` rectangle are adjacent for the bits of
the reduction map. -/
theorem sep_le_adj (hR : IsDLO c₀ R) (hPG : IsPG c₀ R PG) {Lx Ly : ℕ → RO PP}
    (hx : IsCut c₀ R Lx) (hy : IsCut c₀ R Ly) (a b c d : ℕ) :
    c₀ ⊓ Iv R Lx a b ⊓ Iv R Ly c d ⊓ PG a b c d ⊓
      ((⨆ k, Lx k ⊓ (Ly k)ᶜ) ⊔ (⨆ k, Ly k ⊓ (Lx k)ᶜ)) ≤ adjV R PG Lx Ly := by
  refine le_iff_forall_forces.2 fun p hp => ?_
  obtain ⟨hp, hsep⟩ := forces_inf.1 hp
  obtain ⟨hp, hP⟩ := forces_inf.1 hp
  obtain ⟨hp, hIy⟩ := forces_inf.1 hp
  obtain ⟨h0, hIx⟩ := forces_inf.1 hp
  unfold adjV
  refine oc_elim_sup hsep (fun q hq hq1 => ?_) (fun q hq hq2 => ?_)
  · -- some `k` with `k ∈ Lx`, `k ∉ Ly`: `y < x`; use the symmetric rectangle
    refine oc_elim_iSup hq1 fun k r hr hrk => ?_
    obtain ⟨hk1, hk2⟩ := forces_inf.1 hrk
    have h := hr.trans hq
    have hP' : r ⊩ PG c d a b :=
      (forces_inf.2 ⟨hP.mono h, h0.mono h⟩).of_le (hPG.symm a b c d)
    exact (oc_sep_core hR hPG hx (h0.mono h) (hIy.mono h) (hIx.mono h) hP' hk1 hk2).of_le
      (iSup_mono fun n => le_sup_of_le_right (inf_comm _ _).le)
  · -- some `k` with `k ∈ Ly`, `k ∉ Lx`: `x < y`
    refine oc_elim_iSup hq2 fun k r hr hrk => ?_
    obtain ⟨hk1, hk2⟩ := forces_inf.1 hrk
    have h := hr.trans hq
    exact (oc_sep_core hR hPG hy (h0.mono h) (hIx.mono h) (hIy.mono h) (hP.mono h) hk1
      hk2).of_le (iSup_mono fun n => le_sup_left)

/-- **Disjointness.**  `x ∈ (a, b)`, `y ∈ (c, d)`, `b ≤ c` and equal cuts is impossible. -/
theorem iv_disjoint (hR : IsDLO c₀ R) {Lx Ly : ℕ → RO PP}
    (_hx : IsCut c₀ R Lx) (hy : IsCut c₀ R Ly) (a b c d : ℕ) :
    c₀ ⊓ Iv R Lx a b ⊓ Iv R Ly c d ⊓ ivLe R b c ⊓ (⨅ k, (Lx k ⇔ Ly k)) = ⊥ := by
  refine eq_bot_iff_forall_not_forces.2 fun p hp => ?_
  obtain ⟨hp, heq⟩ := forces_inf.1 hp
  obtain ⟨hp, hbc⟩ := forces_inf.1 hp
  obtain ⟨hp, hIy⟩ := forces_inf.1 hp
  obtain ⟨h0, hIx⟩ := forces_inf.1 hp
  obtain ⟨-, hxb⟩ := oc_Iv.1 hIx
  obtain ⟨hyc, -⟩ := oc_Iv.1 hIy
  obtain ⟨r, hr, e, hre⟩ := forces_iSup.1 hxb p le_rfl
  obtain ⟨hre1, hre2⟩ := forces_inf.1 hre
  have hec : r ⊩ R e c := oc_trans_lt_le hR (h0.mono hr) hre2 (hbc.mono hr)
  have hye : r ⊩ Ly e := oc_down hy (h0.mono hr) (hyc.mono hr) hec
  have hbi : r ⊩ (Ly e ⇨ Lx e) ⊓ (Lx e ⇨ Ly e) := (forces_iInf.1 heq e).mono hr
  have hxe : r ⊩ Lx e := forces_himp.1 (forces_inf.1 hbi).1 r le_rfl hye
  exact forces_compl.1 hre1 r le_rfl hxe

/-- Shrinking the right end of an interval. -/
theorem iv_mono_right (hR : IsDLO c₀ R) {L : ℕ → RO PP} (a b b' : ℕ) :
    c₀ ⊓ Iv R L a b' ⊓ ivLe R b' b ≤ Iv R L a b := by
  refine le_iff_forall_forces.2 fun p hp => ?_
  obtain ⟨hp, hle⟩ := forces_inf.1 hp
  obtain ⟨h0, hI⟩ := forces_inf.1 hp
  obtain ⟨hLa, hsup⟩ := oc_Iv.1 hI
  refine oc_Iv.2 ⟨hLa, oc_elim_iSup hsup fun e q hq hqe => ?_⟩
  obtain ⟨he1, he2⟩ := forces_inf.1 hqe
  exact oc_iSup_intro e (forces_inf.2 ⟨he1, oc_trans_lt_le hR (h0.mono hq) he2 (hle.mono hq)⟩)

/-- Shrinking the left end of an interval. -/
theorem iv_mono_left (_hR : IsDLO c₀ R) {L : ℕ → RO PP} (hL : IsCut c₀ R L) (c c' d : ℕ) :
    c₀ ⊓ Iv R L c' d ⊓ ivLe R c c' ≤ Iv R L c d := by
  refine le_iff_forall_forces.2 fun p hp => ?_
  obtain ⟨hp, hle⟩ := forces_inf.1 hp
  obtain ⟨h0, hI⟩ := forces_inf.1 hp
  obtain ⟨hLc', hsup⟩ := oc_Iv.1 hI
  exact oc_Iv.2 ⟨oc_down_le hL h0 hLc' hle, hsup⟩

end

end OrdCore

end OCA
