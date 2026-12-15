import OCA.Forcing.Names
import OCA.Codes.Forcing

/-!
# Two-step iterations `C * Ṡ` whose second step is given by ground words

PROOF.md uses throughout two-step forcings `C * Ṡ` with `C` a countably closed preparation forcing
and `Ṡ` a forcing made of ground finite words `w`, legal when a condition of `C` forces it:
`C_α * S_β`, `B * K` of (7), `C_θ * S_θ` of §7.  Here this is abstracted:

* `C` is a preorder, `W` a preorder of words with a largest element `⊤`, and
  `legal : W → RO C` satisfies `legal ⊤ = ⊤` (`TwoStep.LegalData`; no monotonicity is assumed; `TwoStep.Data` adds it);
* `L.Cond` is the concrete two-step preorder of pairs `(p, w)` with `p ⊩ legal w`, ordered
  coordinatewise (PROOF.md §2.5, §7 「使用具体对 `(p,s)` 的稠密表示，`p` 迫使 `s` 为合法字」);
* `L.compat v w = ⨆ u ≤ v, w, legal u` is compatibility in `Ṡ`, and
  `L.ICCC` says that `Ṡ` is ccc in the `C` extension: every name of an antichain of `Ṡ` is
  countable.

The concrete two-step preorders of the construction (`C_α * S_β`, `PG`, `PP`, `B * K`) are
connected through `TwoStep.PairRep L P` (`P` represents `C * Ṡ` by pairs); `R.ForcesAt p s φ` is
"`(p, s) ⊩ φ`".  Results (interfaces for Lemmas 2, 4, 7 and §7; (b)–(d) are stated for any
`PairRep`, and for `L.Cond` through `LegalData.condRep`):

* (a) `emb_complete`: `p ↦ (p, ⊤)` is a complete embedding of `C` into `L.Cond`;
* (b) `PairRep.exists_good`, `PairRep.exists_good_seq`, `LegalData.exists_countable_predense`: for `C` countably closed and `Ṡ` ccc in the
  extension, below any `(p, s)` a dense set has, after strengthening `p`, a countable predense
  family `{(p', w) | w ∈ Q}` of members below it;
* (c) `PairRep.exists_code`, `PairRep.exists_code_bits`, `PairRep.exists_decide_code`: every real name (bits valued in `Fin 3`) is forced below some `(p', s)` to be
  read by a countable point code;
* (d) `PairRep.exists_bound`, `PairRep.countable_bounded` (and `_om1`): countably many names of countable ordinals are bounded
  below some `(p', s)` (`ω₁` is preserved);
* (e) `exists_compat_of_uncountable`, `exists_compat_pair`: an uncountable family of conditions of
  `Ṡ` in the `C` extension has two compatible members;
* `ccc_preserved`: a countably closed forcing preserves the ccc of ground preorders (the ground
  `ω₁`-recursion of Lemma 2, `cccSeq`);
* `PairRep.countable_proj`: a countable set of the `C * Ṡ` extension has a countable set of
  possible members in the `C` extension.
-/

namespace OCA

universe u

noncomputable section

namespace TwoStep

/-- The data of a two-step iteration `C * Ṡ`: legality of the ground words as values in `RO C`.
No monotonicity of `legal` is assumed (word legality in PROOF.md is not monotone: dropping a
Cohen string can make a word illegal). -/
structure LegalData (C : Type u) [Preorder C] (W : Type u) [Preorder W] [OrderTop W] where
  /-- `⟦w ∈ Ṡ⟧` -/
  legal : W → RO C
  /-- the largest word is legal -/
  legal_top : legal ⊤ = ⊤

/-- `LegalData` with monotone legality (used by `OCA/Sec4.lean`; no result here needs
`legal_mono`, everything is stated for `LegalData`). -/
structure Data (C : Type u) [Preorder C] (W : Type u) [Preorder W] [OrderTop W]
    extends LegalData C W where
  /-- weaker words are more legal -/
  legal_mono : ∀ ⦃u w : W⦄, u ≤ w → legal u ≤ legal w

variable {C : Type u} [Preorder C] {W : Type u} [Preorder W] [OrderTop W]

namespace LegalData

variable (L : LegalData C W)

/-- The concrete pairs `(p, w)` of `C * Ṡ`: `p ⊩ w ∈ Ṡ`. -/
structure Cond where
  /-- the condition of `C` -/
  c : C
  /-- the word -/
  w : W
  /-- `c` forces `w` legal -/
  ok : c ⊩ L.legal w

instance : Preorder L.Cond where
  le x y := x.c ≤ y.c ∧ x.w ≤ y.w
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Cond.le_def {x y : L.Cond} : x ≤ y ↔ x.c ≤ y.c ∧ x.w ≤ y.w := Iff.rfl

instance : Nonempty W := ⟨⊤⟩

/-! ### (a) The first step is a complete suborder -/

/-- `p ↦ (p, ⊤)`. -/
def emb (p : C) : L.Cond := ⟨p, ⊤, by rw [L.legal_top]; exact forces_top p⟩

/-- (a) `p ↦ (p, ⊤)` is a complete embedding of `C` into `C * Ṡ` (PROOF.md §2.5「每个初段都是完备
子序」; 约定 2：「`p ⊩_C (1_S ⊩ φ)` 写成 `(p, ∅) ⊩ φ`」, via `CompleteEmb.lift`,
`CompleteEmb.interior`). -/
theorem emb_complete : CompleteEmb L.emb where
  mono _ _ h := ⟨h, le_rfl⟩
  incompat a b hab := by
    rintro ⟨r, h1, h2⟩
    exact hab ⟨r.c, h1.1, h2.1⟩
  reduction x := ⟨x.c, fun q hq => ⟨⟨q, x.w, x.ok.mono hq⟩, ⟨le_rfl, le_top⟩, ⟨hq, le_rfl⟩⟩⟩

/-! ### Compatibility and the chain condition of `Ṡ` in the `C` extension -/

/-- `⟦v, w compatible in Ṡ⟧`. -/
def compat (v w : W) : RO C := ⨆ (u : W) (_ : u ≤ v) (_ : u ≤ w), L.legal u

theorem compat_comm (v w : W) : L.compat v w = L.compat w v := by
  unfold compat
  exact iSup_congr fun _ => iSup_comm

theorem legal_le_compat (w : W) : L.legal w ≤ L.compat w w :=
  le_iSup_of_le w (le_iSup_of_le le_rfl (le_iSup_of_le le_rfl le_rfl))

/-- `⟦A is an antichain of Ṡ⟧`. -/
def antichain (A : SName W C) : RO C :=
  ⨅ (v : W) (w : W) (_ : v ≠ w), (A v ⊓ A w ⇨ (L.compat v w)ᶜ)

/-- `Ṡ` is ccc in the `C` extension: every antichain of `Ṡ` there is countable. -/
def ICCC : Prop := ∀ A : SName W C, SName.subset A L.legal ⊓ L.antichain A ≤ SName.countable A

/-- `p'` forces that the words of `Q` are pairwise incompatible in `Ṡ`. -/
def Anti (p' : C) (Q : Set W) : Prop := ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → p' ⊩ (L.compat v w)ᶜ

theorem Anti.mono {p' p'' : C} {Q : Set W} (h : L.Anti p' Q) (hp : p'' ≤ p') : L.Anti p'' Q :=
  fun v hv w hw hvw => (h v hv w hw hvw).mono hp

/-! ### (e) Two compatible members of an uncountable family -/

/-- (e) In the `C` extension, an uncountable subset of `Ṡ` has two distinct compatible members
(PROOF.md 引理 4：「由 ccc 取两个相容的」). -/
theorem exists_compat_of_uncountable (h : L.ICCC) (A : SName W C) :
    SName.subset A L.legal ⊓ SName.uncountable A ≤
      ⨆ (v : W) (w : W) (_ : v ≠ w), A v ⊓ A w ⊓ L.compat v w := by
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hs, hu⟩ := forces_inf.1 hp
  refine forces_of_not_exists_compl fun ⟨q, hq, hcq⟩ => ?_
  have ha : q ⊩ L.antichain A := by
    refine forces_iInf.2 fun v => forces_iInf.2 fun w => forces_iInf.2 fun hvw =>
      forces_himp.2 fun r hr hAvw => forces_compl.2 fun r' hr' hc => ?_
    have h5 : r' ⊩ ⨆ (v : W) (w : W) (_ : v ≠ w), A v ⊓ A w ⊓ L.compat v w :=
      forces_iSup_of v (forces_iSup_of w (forces_iSup_of hvw (forces_inf.2 ⟨hAvw.mono hr', hc⟩)))
    exact h5.not_compl (hcq.mono (hr'.trans hr))
  exact ((forces_inf.2 ⟨hs.mono hq, ha⟩).of_le (h A)).not_compl (hu.mono hq)

/-- (e), indexed form: an uncountable set `J` of indices whose members `i` carry names `a i` of
legal words has two distinct members whose words are compatible
(PROOF.md 引理 4：「递归选 `ω₁` 个……仍余不可数多个。由 ccc 取两个相容的」). -/
theorem exists_compat_pair (h : L.ICCC) {I : Type u} [Nonempty I] (J : SName I C)
    (a : I → EName W C) :
    SName.uncountable J ⊓ (⨅ i, J i ⇨ ⨆ w, (a i).val w ⊓ L.legal w) ≤
      ⨆ (i : I) (j : I) (_ : i ≠ j),
        J i ⊓ J j ⊓ ⨆ (v : W) (w : W), (a i).val v ⊓ (a j).val w ⊓ L.compat v w := by
  rw [le_iff_forall_forces]
  intro p hp
  obtain ⟨hunc, hleg⟩ := forces_inf.1 hp
  -- members of `J` carry legal words
  have hlegal : ∀ r ≤ p, ∀ i w, r ⊩ J i → r ⊩ (a i).val w → r ⊩ L.legal w := by
    intro r hr i w hJ ha
    refine forces_of_dense fun q hq => ?_
    obtain ⟨q', hq', w', hw'⟩ := (((forces_iInf.1 hleg i).mono hr).mp hJ |>.mono hq).iSup_elim
    obtain ⟨h1, h2⟩ := forces_inf.1 hw'
    have hww : w = w' := (a i).eq_of_forces ((ha.mono hq).mono hq') h1
    subst hww
    exact ⟨q', hq', h2⟩
  let A : SName W C := fun w => ⨆ i, J i ⊓ (a i).val w
  refine forces_of_dense fun q hq => ?_
  by_cases hcase : ∃ r ≤ q, r ⊩ SName.uncountable A
  · obtain ⟨r, hr, hrA⟩ := hcase
    have hrp : r ≤ p := hr.trans hq
    have hsub : r ⊩ SName.subset A L.legal := by
      refine SName.forces_subset.2 fun w r1 hr1 hAw => forces_of_dense fun r2 hr2 => ?_
      obtain ⟨r3, hr3, i, hi⟩ := (hAw.mono hr2).iSup_elim
      obtain ⟨hJ, ha⟩ := forces_inf.1 hi
      exact ⟨r3, hr3, hlegal r3 (hr3.trans (hr2.trans (hr1.trans hrp))) i w hJ ha⟩
    have h1 := (forces_inf.2 ⟨hsub, hrA⟩).of_le (L.exists_compat_of_uncountable h A)
    obtain ⟨r1, hr1, v, h1'⟩ := h1.iSup_elim
    obtain ⟨r2, hr2, w, h2'⟩ := h1'.iSup_elim
    obtain ⟨r3, hr3, hvw, h3'⟩ := h2'.iSup_elim
    obtain ⟨h4, hc⟩ := forces_inf.1 h3'
    obtain ⟨hAv, hAw⟩ := forces_inf.1 h4
    obtain ⟨r4, hr4, i, hi⟩ := hAv.iSup_elim
    obtain ⟨r5, hr5, j, hj⟩ := (hAw.mono hr4).iSup_elim
    obtain ⟨hJi, hai⟩ := forces_inf.1 hi
    obtain ⟨hJj, haj⟩ := forces_inf.1 hj
    have hij : i ≠ j := by
      rintro rfl
      exact hvw ((a i).eq_of_forces (hai.mono hr5) haj)
    refine ⟨r5, hr5.trans (hr4.trans (hr3.trans (hr2.trans (hr1.trans hr)))), ?_⟩
    refine forces_iSup_of i (forces_iSup_of j (forces_iSup_of hij (forces_inf.2
      ⟨forces_inf.2 ⟨hJi.mono hr5, hJj⟩, forces_iSup_of v (forces_iSup_of w ?_)⟩)))
    exact forces_inf.2 ⟨forces_inf.2 ⟨hai.mono hr5, haj⟩, (hc.mono hr4).mono hr5⟩
  · have hctbl : q ⊩ SName.countable A := forces_of_not_exists_compl hcase
    have h1 := (forces_inf.2 ⟨hunc.mono hq, hctbl⟩).of_le (SName.uncountable_fiber_name J a)
    obtain ⟨r1, hr1, w, h1'⟩ := h1.iSup_elim
    have h2 := (forces_inf.1 h1').2.of_le (SName.uncountable_le_pair _)
    obtain ⟨r2, hr2, i, h2'⟩ := h2.iSup_elim
    obtain ⟨r3, hr3, j, h3'⟩ := h2'.iSup_elim
    obtain ⟨r4, hr4, hij, h4'⟩ := h3'.iSup_elim
    obtain ⟨hi, hj⟩ := forces_inf.1 h4'
    obtain ⟨hJi, hai⟩ := forces_inf.1 hi
    obtain ⟨hJj, haj⟩ := forces_inf.1 hj
    have hr4p : r4 ≤ p := hr4.trans (hr3.trans (hr2.trans (hr1.trans hq)))
    refine ⟨r4, hr4.trans (hr3.trans (hr2.trans hr1)), ?_⟩
    refine forces_iSup_of i (forces_iSup_of j (forces_iSup_of hij (forces_inf.2
      ⟨forces_inf.2 ⟨hJi, hJj⟩, forces_iSup_of w (forces_iSup_of w ?_)⟩)))
    exact forces_inf.2 ⟨forces_inf.2 ⟨hai, haj⟩,
      (hlegal r4 hr4p i w hJi hai).of_le (L.legal_le_compat w)⟩

end LegalData

/-- (e) for `Data` (as used in `OCA/Sec4.lean`). -/
theorem Data.exists_compat_of_uncountable (L : Data C W) (h : L.ICCC) (A : SName W C) :
    SName.subset A L.legal ⊓ SName.uncountable A ≤
      ⨆ (v : W) (w : W) (_ : v ≠ w), A v ⊓ A w ⊓ L.compat v w :=
  L.toLegalData.exists_compat_of_uncountable h A

/-! ## Concrete representations of `C * Ṡ`

The two-step preorders of the construction (`C_α * S_β` of `Stage.lean`, `PG`, `PP`, `B * K`)
consist of concrete pairs.  `PairRep L P` says that the preorder `P` represents `C * Ṡ`: each element
is a pair `(c x, w x)` with `c x ⊩ legal (w x)`, the order is coordinatewise, and every pair
`(p, s)` with `p ⊩ legal s` has a representative whose first coordinate is below `p` and whose word
is `s`.  `R.ForcesAt p s φ` is "`(p, s) ⊩ φ`" (every representative below `(p, s)` forces `φ`);
"`(p, ∅) ⊩ φ`" of 约定 2 is `R.ForcesAt p ⊤ φ`. -/

/-- `P` represents `C * Ṡ` as concrete pairs. -/
structure PairRep (L : LegalData C W) (P : Type u) [Preorder P] where
  /-- the condition of `C` -/
  c : P → C
  /-- the word -/
  w : P → W
  /-- `c x ⊩ w x ∈ Ṡ` -/
  ok : ∀ x, c x ⊩ L.legal (w x)
  /-- the order is coordinatewise -/
  le_iff : ∀ x y, x ≤ y ↔ c x ≤ c y ∧ w x ≤ w y
  /-- representatives exist densely -/
  exists_rep : ∀ p s, p ⊩ L.legal s → ∃ x, c x ≤ p ∧ w x = s

/-- The pairs `L.Cond` represent `C * Ṡ`. -/
def LegalData.condRep (L : LegalData C W) : PairRep L L.Cond where
  c := LegalData.Cond.c
  w := LegalData.Cond.w
  ok := LegalData.Cond.ok
  le_iff _ _ := Iff.rfl
  exists_rep p s h := ⟨⟨p, s, h⟩, le_rfl, rfl⟩

namespace PairRep

variable {L : LegalData C W} {P : Type u} [Preorder P] (R : PairRep L P)

/-- `(p, s) ⊩ φ`: every representative below `(p, s)` forces `φ`. -/
def ForcesAt (p : C) (s : W) (φ : RO P) : Prop := ∀ z : P, R.c z ≤ p → R.w z ≤ s → z ⊩ φ

/-- `[w ∈ Ġ]`: the representatives whose word extends `w`. -/
def atom (w : W) : Set P := {z | R.w z ≤ w}

/-- `⟦some representative with first coordinate in the generic of `C` forces `φ`⟧` (in `RO C`). -/
def proj (φ : RO P) : RO C := RO.reg (R.c '' {x | x ⊩ φ})

theorem le_of {x y : P} (hc : R.c x ≤ R.c y) (hw : R.w x ≤ R.w y) : x ≤ y :=
  (R.le_iff x y).2 ⟨hc, hw⟩

theorem c_le {x y : P} (h : x ≤ y) : R.c x ≤ R.c y := ((R.le_iff x y).1 h).1

theorem w_le {x y : P} (h : x ≤ y) : R.w x ≤ R.w y := ((R.le_iff x y).1 h).2

theorem ForcesAt.mono {p p' : C} {s : W} {φ : RO P} (h : R.ForcesAt p s φ) (hp : p' ≤ p) :
    R.ForcesAt p' s φ :=
  fun z hz hzs => h z (hz.trans hp) hzs

/-! ### (b) Countable predense families -/

/-- The outcome of (b) for one set `D` dense below `(p, s)`: `Q` is countable, each `(p', w)` with
`w ∈ Q` is a pair below `s` and below a member of `D`, and every `y` below `(p', s)` is compatible
with some `(p', w)`, `w ∈ Q`. -/
def Good (s : W) (D : Set P) (p' : C) (Q : Set W) : Prop :=
  Q.Countable ∧ (∀ w ∈ Q, p' ⊩ L.legal w ∧ w ≤ s ∧ ∃ d ∈ D, p' ≤ R.c d ∧ w ≤ R.w d) ∧
    ∀ y : P, R.c y ≤ p' → R.w y ≤ s → ∃ w ∈ Q, ∃ z ≤ y, R.c z ≤ p' ∧ R.w z ≤ w

theorem Good.mono {s : W} {D : Set P} {p' p'' : C} {Q : Set W} (h : R.Good s D p' Q)
    (hp : p'' ≤ p') : R.Good s D p'' Q := by
  refine ⟨h.1, fun w hw => ?_, fun y hy hys => ?_⟩
  · obtain ⟨h1, h2, d, hd, h3, h4⟩ := h.2.1 w hw
    exact ⟨h1.mono hp, h2, d, hd, hp.trans h3, h4⟩
  · obtain ⟨w, hw, z, hz, _, hzw⟩ := h.2.2 y (hy.trans hp) hys
    exact ⟨w, hw, z, hz, (R.c_le hz).trans hy, hzw⟩

/-- Below `(p', w)`, `w ∈ Q`, everything is below a member of `D`. -/
theorem Good.below {s : W} {D : Set P} {p' : C} {Q : Set W} (h : R.Good s D p' Q) {w : W}
    (hw : w ∈ Q) : ∃ d ∈ D, ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ≤ d := by
  obtain ⟨_, _, d, hd, h3, h4⟩ := h.2.1 w hw
  exact ⟨d, hd, fun z hz hzw => R.le_of (hz.trans h3) (hzw.trans h4)⟩

/-- (b) For `C` countably closed and `Ṡ` ccc in the `C` extension: given `(p, s)` and a set `D`
dense below `(p, s)`, there are `p' ≤ p` and a countable set `Q` of words such that the pairs
`(p', w)`, `w ∈ Q`, are below `s` and below members of `D`, and are predense below `(p', s)`
(PROOF.md §2.1「`S[J]` 为 ccc 时，它的任意实数名字都可用这样的可数码表示，只须逐位取决定值的极大反链。
可数闭的 `C` 不增加这种地面字的可数序列」; 引理 4 后「对一个可数集名字的枚举逐项取决定反链」).
The maximal antichain is the greedy family `greedyW`, countable by `ICCC`, decided by
`decide_countable_exact`. -/
theorem exists_good_anti (hcc : CountablyClosed C) (hccc : L.ICCC) (p : C) (s : W) (D : Set P)
    (hD : ∀ y : P, R.c y ≤ p → R.w y ≤ s → ∃ z ≤ y, z ∈ D) :
    ∃ p' ≤ p, ∃ Q : Set W, R.Good s D p' Q ∧ L.Anti p' Q := by
  let δ : W → RO C := fun w => ⨆ (d : P) (_ : d ∈ D) (_ : w ≤ R.w d), ι (R.c d)
  let E : SName W C := fun w => L.legal w ⊓ RO.ofProp (w ≤ s) ⊓ δ w
  let A : SName W C := greedyW E L.compat
  have hAE : ∀ w, A w ≤ E w := greedyW_le E L.compat
  have hctbl : SName.countable A = ⊤ := by
    refine eq_top_iff.2 (le_trans ?_ (hccc A))
    refine le_inf ?_ ?_
    · exact le_iInf fun w => le_himp_iff.2
        (inf_le_right.trans ((hAE w).trans (inf_le_left.trans inf_le_left)))
    · refine le_iInf fun v => le_iInf fun w => le_iInf fun hvw => ?_
      rw [le_iff_forall_forces]
      intro q _
      refine forces_himp.2 fun r _ hr => forces_compl.2 fun r' hr' hc => ?_
      exact Forces.not_of_disjoint (greedyW_pairwise E L.compat L.compat_comm v w hvw)
        (hr.mono hr') hc
  obtain ⟨q1, hq1, K, hK, hKin, hKout⟩ :=
    decide_countable_exact hcc A p (by rw [hctbl]; exact forces_top _)
  have hδ : ∀ w ∈ K, q1 ⊩ δ w := fun w hw => (((hKin w hw).of_le (hAE w)).of_le inf_le_right)
  -- choose members of `D` above the pairs, for all `w ∈ K` at once
  obtain ⟨p', hp', hp'd⟩ : ∃ p' ≤ q1, ∀ w ∈ K, ∃ d ∈ D, p' ≤ R.c d ∧ w ≤ R.w d := by
    by_cases hKne : K.Nonempty
    · obtain ⟨k, hk⟩ := hK.exists_eq_range hKne
      have hD' : ∀ n, ∀ q ≤ q1, ∃ q' ≤ q, q' ∈ {q : C | ∃ d ∈ D, q ≤ R.c d ∧ k n ≤ R.w d} := by
        intro n q hq
        have hkn : k n ∈ K := by rw [hk]; exact ⟨n, rfl⟩
        obtain ⟨r, hr, d, hdD⟩ := ((hδ _ hkn).mono hq).iSup_elim
        obtain ⟨r1, hr1, hd, hr1'⟩ := hdD.iSup_elim
        obtain ⟨r2, hr2, hkd, hr2'⟩ := hr1'.iSup_elim
        obtain ⟨r3, hr3, hr3d⟩ := forces_ι_iff.1 hr2' r2 le_rfl
        exact ⟨r3, hr3.trans (hr2.trans (hr1.trans hr)), d, hd, hr3d, hkd⟩
      have hdown : ∀ n, ∀ q q' : C, q' ≤ q →
          q ∈ {q : C | ∃ d ∈ D, q ≤ R.c d ∧ k n ≤ R.w d} →
          q' ∈ {q : C | ∃ d ∈ D, q ≤ R.c d ∧ k n ≤ R.w d} := by
        rintro n q q' hq' ⟨d, hd, h1, h2⟩
        exact ⟨d, hd, hq'.trans h1, h2⟩
      obtain ⟨p', hp', hall⟩ := countably_closed_meet hcc q1 _ hD' hdown
      refine ⟨p', hp', fun w hw => ?_⟩
      rw [hk] at hw
      obtain ⟨n, rfl⟩ := hw
      exact hall n
    · exact ⟨q1, le_rfl, fun w hw => (hKne ⟨w, hw⟩).elim⟩
  have hinK : ∀ r ≤ q1, ∀ w, r ⊩ A w → w ∈ K := by
    intro r hr w hw
    by_contra hwK
    exact hw.not_compl ((hKout w hwK).mono hr)
  refine ⟨p', hp'.trans hq1, K, ⟨hK, fun w hw => ?_, fun y hy hys => ?_⟩, ?_⟩
  · have hE := ((hKin w hw).mono hp').of_le (hAE w)
    obtain ⟨hE1, _⟩ := forces_inf.1 hE
    obtain ⟨hleg, hws⟩ := forces_inf.1 hE1
    exact ⟨hleg, forces_ofProp.1 hws, hp'd w hw⟩
  · obtain ⟨z1, hz1y, hz1D⟩ := hD y (hy.trans (hp'.trans hq1)) hys
    have hz1c : R.c z1 ≤ R.c y := R.c_le hz1y
    have hz1w : R.w z1 ≤ R.w y := R.w_le hz1y
    have hz1q : R.c z1 ≤ q1 := hz1c.trans (hy.trans hp')
    have hE : R.c z1 ⊩ E (R.w z1) := by
      refine forces_inf.2 ⟨forces_inf.2 ⟨R.ok z1, forces_ofProp.2 (hz1w.trans hys)⟩, ?_⟩
      exact forces_iSup_of z1 (forces_iSup_of hz1D (forces_iSup_of le_rfl (forces_ι (R.c z1))))
    obtain ⟨r, hr, hor⟩ := (hE.of_le (greedyW_maximal E L.compat (R.w z1))).sup_elim
    rcases hor with h | h
    · obtain ⟨z0, hz0c, hz0w⟩ := R.exists_rep r (R.w z1) ((R.ok z1).mono hr)
      exact ⟨R.w z1, hinK r (hr.trans hz1q) (R.w z1) h, z0,
        R.le_of (hz0c.trans (hr.trans hz1c)) ((le_of_eq hz0w).trans hz1w),
        hz0c.trans (hr.trans (hz1c.trans hy)), le_of_eq hz0w⟩
    · obtain ⟨r', hr', u, hu⟩ := h.iSup_elim
      obtain ⟨hAu, hc⟩ := forces_inf.1 hu
      obtain ⟨r1, hr1, t, ht⟩ := hc.iSup_elim
      obtain ⟨r2, hr2, htz, ht'⟩ := ht.iSup_elim
      obtain ⟨r3, hr3, htu, hleg⟩ := ht'.iSup_elim
      have hr3z : r3 ≤ R.c z1 := hr3.trans (hr2.trans (hr1.trans (hr'.trans hr)))
      obtain ⟨z0, hz0c, hz0w⟩ := R.exists_rep r3 t hleg
      exact ⟨u, hinK r' ((hr'.trans hr).trans hz1q) u hAu, z0,
        R.le_of (hz0c.trans (hr3z.trans hz1c)) ((le_of_eq hz0w).trans (htz.trans hz1w)),
        hz0c.trans (hr3z.trans (hz1c.trans hy)), (le_of_eq hz0w).trans htu⟩
  · intro v hv w hw hvw
    refine forces_compl.2 fun r hr hc => ?_
    exact Forces.not_of_disjoint (greedyW_pairwise E L.compat L.compat_comm v w hvw)
      (forces_inf.2 ⟨(hKin v hv).mono (hr.trans hp'), (hKin w hw).mono (hr.trans hp')⟩) hc

/-- (b), without the antichain clause. -/
theorem exists_good (hcc : CountablyClosed C) (hccc : L.ICCC) (p : C) (s : W) (D : Set P)
    (hD : ∀ y : P, R.c y ≤ p → R.w y ≤ s → ∃ z ≤ y, z ∈ D) :
    ∃ p' ≤ p, ∃ Q : Set W, R.Good s D p' Q :=
  let ⟨p', hp', Q, hQ, _⟩ := R.exists_good_anti hcc hccc p s D hD
  ⟨p', hp', Q, hQ⟩

/-- Distinct members of an antichain clause give incompatible pairs. -/
theorem not_compat_of_anti {p' : C} {Q : Set W} (h : L.Anti p' Q) {v w : W} (hv : v ∈ Q)
    (hw : w ∈ Q) (hvw : v ≠ w) {x y : P} (hx : R.c x ≤ p') (hxv : R.w x ≤ v) (hy : R.c y ≤ p')
    (hyw : R.w y ≤ w) : ¬ Compat x y := by
  rintro ⟨z, hzx, hzy⟩
  have hc : R.c z ⊩ L.compat v w :=
    (R.ok z).of_le (le_iSup_of_le (R.w z) (le_iSup_of_le ((R.w_le hzx).trans hxv)
      (le_iSup_of_le ((R.w_le hzy).trans hyw) le_rfl)))
  exact hc.not_compl ((h v hv w hw hvw).mono ((R.c_le hzx).trans hx))

/-- The pairs `(p', w)`, `w ∈ Q`, are predense below `(p', s)`: `(p', s)` forces that the
generic of `Ṡ` meets `Q`. -/
theorem Good.forcesAt_meets {s : W} {D : Set P} {p' : C} {Q : Set W} (h : R.Good s D p' Q) :
    R.ForcesAt p' s (BForm.meets (⋃ w ∈ Q, R.atom w)).val := by
  intro z hz hzs
  rw [BForm.val_meets, forces_iSup_ι]
  intro q hq
  obtain ⟨w, hw, r, hr, _, hrw⟩ := h.2.2 q ((R.c_le hq).trans hz) ((R.w_le hq).trans hzs)
  exact ⟨r, hr, r, Set.mem_iUnion₂.2 ⟨w, hw, hrw⟩, le_rfl⟩

/-- (b) with antichains, for countably many dense sets at once. -/
theorem exists_good_seq_anti (hcc : CountablyClosed C) (hccc : L.ICCC) (p : C) (s : W)
    (D : ℕ → Set P) (hD : ∀ n, ∀ y : P, R.c y ≤ p → R.w y ≤ s → ∃ z ≤ y, z ∈ D n) :
    ∃ p' ≤ p, ∃ Q : ℕ → Set W, ∀ n, R.Good s (D n) p' (Q n) ∧ L.Anti p' (Q n) := by
  have hD' : ∀ n, ∀ q ≤ p, ∃ q' ≤ q,
      q' ∈ {q' : C | ∃ Q, R.Good s (D n) q' Q ∧ L.Anti q' Q} := by
    intro n q hq
    obtain ⟨p'', hp'', Q, hQ⟩ :=
      R.exists_good_anti hcc hccc q s (D n) fun y hy hys => hD n y (hy.trans hq) hys
    exact ⟨p'', hp'', Q, hQ⟩
  have hdown : ∀ n, ∀ q q' : C, q' ≤ q →
      q ∈ {q' : C | ∃ Q, R.Good s (D n) q' Q ∧ L.Anti q' Q} →
      q' ∈ {q' : C | ∃ Q, R.Good s (D n) q' Q ∧ L.Anti q' Q} := by
    rintro n q q' hq' ⟨Q, hQ, hA⟩
    exact ⟨Q, Good.mono R hQ hq', hA.mono L hq'⟩
  obtain ⟨p', hp', hall⟩ := countably_closed_meet hcc p _ hD' hdown
  have hall' : ∀ n, ∃ Q, R.Good s (D n) p' Q ∧ L.Anti p' Q := hall
  choose Q hQ using hall'
  exact ⟨p', hp', Q, hQ⟩

/-- (b) for countably many dense sets at once (iterating (b) along a descending sequence and
using countable closure). -/
theorem exists_good_seq (hcc : CountablyClosed C) (hccc : L.ICCC) (p : C) (s : W)
    (D : ℕ → Set P) (hD : ∀ n, ∀ y : P, R.c y ≤ p → R.w y ≤ s → ∃ z ≤ y, z ∈ D n) :
    ∃ p' ≤ p, ∃ Q : ℕ → Set W, ∀ n, R.Good s (D n) p' (Q n) := by
  have hD' : ∀ n, ∀ q ≤ p, ∃ q' ≤ q, q' ∈ {q' : C | ∃ Q, R.Good s (D n) q' Q} := by
    intro n q hq
    obtain ⟨p'', hp'', Q, hQ⟩ :=
      R.exists_good hcc hccc q s (D n) fun y hy hys => hD n y (hy.trans hq) hys
    exact ⟨p'', hp'', Q, hQ⟩
  have hdown : ∀ n, ∀ q q' : C, q' ≤ q → q ∈ {q' : C | ∃ Q, R.Good s (D n) q' Q} →
      q' ∈ {q' : C | ∃ Q, R.Good s (D n) q' Q} := by
    rintro n q q' hq' ⟨Q, hQ⟩
    exact ⟨Q, Good.mono R hQ hq'⟩
  obtain ⟨p', hp', hall⟩ := countably_closed_meet hcc p _ hD' hdown
  have hall' : ∀ n, ∃ Q, R.Good s (D n) p' Q := hall
  choose Q hQ using hall'
  exact ⟨p', hp', Q, hQ⟩

/-! ### (d) `ω₁` is preserved -/

/-- (d) Countably many names of elements of a linear order in which countable sets are bounded
(e.g. `ω₁`) are bounded below some `(p', s)` (PROOF.md：「`C_θ` 可数闭……保持 `ω₁`」「`S_θ` 为 ccc，
亦保持」; 引理 2：「只要 `ω₁` 保持不变」; §5.5「`ω₁` 保持正则」). -/
theorem exists_bound {O : Type u} [LinearOrder O]
    (hO : ∀ S : Set O, S.Countable → ∃ β, ∀ ξ ∈ S, ξ < β) (hcc : CountablyClosed C)
    (hccc : L.ICCC) (f : ℕ → EName O P) (p : C) (s : W) :
    ∃ p' ≤ p, ∃ β : O, R.ForcesAt p' s (⨅ n, ⨆ (ξ : O) (_ : ξ < β), (f n).val ξ) := by
  obtain ⟨p', hp, Q, hQ⟩ := R.exists_good_seq hcc hccc p s
    (fun n => {z | ∃ ξ, z ⊩ (f n).val ξ}) (fun n y _ _ => (f n).exists_forces y)
  have hv : ∀ n w, w ∈ Q n → ∃ ξ : O, ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ⊩ (f n).val ξ := by
    intro n w hw
    obtain ⟨d, ⟨ξ, hξ⟩, hd⟩ := Good.below R (hQ n) hw
    exact ⟨ξ, fun z hz hzw => hξ.mono (hd z hz hzw)⟩
  obtain ⟨β₀, _⟩ := hO ∅ Set.countable_empty
  have : Nonempty O := ⟨β₀⟩
  choose! ξf hξf using hv
  obtain ⟨β, hβ⟩ := hO (⋃ n, ξf n '' Q n) (Set.countable_iUnion fun n => ((hQ n).1.image _))
  refine ⟨p', hp, β, fun z hz hzs => forces_iInf.2 fun n => forces_iSup.2 fun q hq => ?_⟩
  obtain ⟨w, hw, z', hz', hzc, hzw⟩ := (hQ n).2.2 q ((R.c_le hq).trans hz) ((R.w_le hq).trans hzs)
  exact ⟨z', hz', ξf n w, forces_iSup_of (hβ _ (Set.mem_iUnion.2 ⟨n, w, hw, rfl⟩))
    (hξf n w hw z' hzc hzw)⟩

include R in
/-- `ω₁` is preserved, set form: a countable set of elements of `O` (countable sets bounded) is
bounded (PROOF.md 引理 2：「只要 `ω₁` 保持不变」). -/
theorem countable_bounded {O : Type u} [LinearOrder O]
    (hO : ∀ S : Set O, S.Countable → ∃ β, ∀ ξ ∈ S, ξ < β) (hcc : CountablyClosed C)
    (hccc : L.ICCC) (B : SName O P) :
    SName.countable B ≤ ⨆ β : O, ⨅ (ξ : O) (_ : β < ξ), (B ξ)ᶜ := by
  obtain ⟨β₀, _⟩ := hO ∅ Set.countable_empty
  have : Nonempty O := ⟨β₀⟩
  obtain ⟨f, hf⟩ := SName.exists_countable_eq B
  rw [hf, le_iff_forall_forces]
  intro x hx
  refine forces_of_dense fun y hy => ?_
  obtain ⟨p', hp', β, hβ⟩ := R.exists_bound hO hcc hccc f (R.c y) (R.w y)
  obtain ⟨z, hzc, hzw⟩ := R.exists_rep p' (R.w y) ((R.ok y).mono hp')
  have hzy : z ≤ y := R.le_of (hzc.trans hp') (le_of_eq hzw)
  refine ⟨z, hzy, forces_iSup_of β (forces_iInf.2 fun ξ => forces_iInf.2 fun hβξ =>
    forces_compl.2 fun z1 hz1 hB => ?_)⟩
  obtain ⟨z2, hz2, n, hn⟩ :=
    (SName.forces_countBody.1 hx ξ z1 (hz1.trans (hzy.trans hy)) hB).iSup_elim
  have hb := forces_iInf.1 (hβ z2 ((R.c_le (hz2.trans hz1)).trans hzc)
    ((R.w_le (hz2.trans hz1)).trans (le_of_eq hzw))) n
  obtain ⟨z3, hz3, ξ', hξ'⟩ := hb.iSup_elim
  obtain ⟨z4, hz4, hξ'β, hξ''⟩ := hξ'.iSup_elim
  have hξξ : ξ = ξ' := (f n).eq_of_forces ((hn.mono hz3).mono hz4) hξ''
  subst hξξ
  exact lt_asymm hβξ hξ'β

/-! ### Countable sets of the two-step extension are covered in the `C` extension -/

/-- A countable set of the `C * Ṡ` extension: its possible members (projected to `C`) form a
countable set of the `C` extension (PROOF.md 引理 4 后「`B` 为 ccc，对一个可数集名字的枚举逐项取决定反链
即可」; 引理 2：「该闭集有一个 `V[H_γ]` 中的 `S_γ` 码」). -/
theorem countable_proj (hcc : CountablyClosed C) (hccc : L.ICCC) {X : Type u} [Nonempty X]
    (B : SName X P) (q : C) (h : R.ForcesAt q ⊤ (SName.countable B)) :
    q ⊩ SName.countable (fun x => R.proj (B x)) := by
  obtain ⟨f, hf⟩ := SName.exists_countable_eq B
  refine forces_of_dense fun q1 hq1 => ?_
  obtain ⟨p', hp', Q, hQ⟩ := R.exists_good_seq hcc hccc q1 ⊤
    (fun n => {z | ∃ x, z ⊩ (f n).val x}) (fun n y _ _ => (f n).exists_forces y)
  have hv : ∀ n w, w ∈ Q n → ∃ x : X, ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ⊩ (f n).val x := by
    intro n w hw
    obtain ⟨d, ⟨x, hx⟩, hd⟩ := Good.below R (hQ n) hw
    exact ⟨x, fun z hz hzw => hx.mono (hd z hz hzw)⟩
  choose! xf hxf using hv
  let K : Set X := ⋃ n, xf n '' Q n
  have hK : K.Countable := Set.countable_iUnion fun n => (hQ n).1.image _
  refine ⟨p', hp', ?_⟩
  have hsub : p' ⊩ SName.subset (fun x => R.proj (B x)) (SName.check K) := by
    refine SName.forces_subset.2 fun x r hr hx => SName.forces_check.2 ?_
    obtain ⟨r1, hr1, t, ⟨z, hz, rfl⟩, hr1t⟩ := forces_reg.1 hx r le_rfl
    have hz' : z ⊩ B x := hz
    obtain ⟨z0, hz0c, hz0w⟩ := R.exists_rep r1 (R.w z) ((R.ok z).mono hr1t)
    have hz0z : z0 ≤ z := R.le_of (hz0c.trans hr1t) (le_of_eq hz0w)
    have hz0p : R.c z0 ≤ p' := hz0c.trans (hr1.trans hr)
    have hcB : z0 ⊩ SName.countBody B f := by
      rw [← hf]
      exact h z0 (hz0p.trans (hp'.trans hq1)) le_top
    obtain ⟨z1, hz1, n, hn⟩ := (SName.forces_countBody.1 hcB x z0 le_rfl (hz'.mono hz0z)).iSup_elim
    obtain ⟨w, hw, z2, hz2, hz2c, hz2w⟩ := (hQ n).2.2 z1 ((R.c_le hz1).trans hz0p) le_top
    have hx' : x = xf n w := (f n).eq_of_forces (hn.mono hz2) (hxf n w hw z2 hz2c hz2w)
    exact Set.mem_iUnion.2 ⟨n, w, hw, hx'.symm⟩
  have hc : p' ⊩ SName.countable (SName.check (P := C) K) := by
    rw [SName.countable_check hK]
    exact forces_top _
  exact (forces_inf.2 ⟨hsub, hc⟩).of_le SName.countable_mono

/-- Boolean values of the two-step extension are decided by countable sets of words: below some
`(p', s)` each `φ n` holds exactly when the generic of `Ṡ` meets a ground countable set `U n` of
words legal below `p'` (PROOF.md §2.1「只须逐位取决定值的极大反链」; 引理 5 的「带真值极大反链」). -/
theorem exists_decide_code (hcc : CountablyClosed C) (hccc : L.ICCC) (φ : ℕ → RO P) (p : C)
    (s : W) :
    ∃ p' ≤ p, ∃ U : ℕ → Set W, (∀ n, (U n).Countable ∧ ∀ w ∈ U n, p' ⊩ L.legal w ∧ w ≤ s) ∧
      ∀ n, R.ForcesAt p' s ((φ n ⇨ (BForm.meets (⋃ w ∈ U n, R.atom w)).val) ⊓
        ((BForm.meets (⋃ w ∈ U n, R.atom w)).val ⇨ φ n)) := by
  obtain ⟨p', hp, Q, hQ⟩ := R.exists_good_seq hcc hccc p s
    (fun n => {z | z ⊩ φ n ∨ z ⊩ (φ n)ᶜ}) (fun n y _ _ => by
      by_cases h : ∃ r ≤ y, r ⊩ φ n
      · obtain ⟨r, hr, h'⟩ := h
        exact ⟨r, hr, Or.inl h'⟩
      · exact ⟨y, le_rfl, Or.inr (forces_compl_of_not_exists h)⟩)
  let U : ℕ → Set W := fun n => {w | w ∈ Q n ∧ ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ⊩ φ n}
  have hdec : ∀ n w, w ∈ Q n → w ∉ U n → ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ⊩ (φ n)ᶜ := by
    intro n w hw hwU z hz hzw
    obtain ⟨d, hdD, hd⟩ := Good.below R (hQ n) hw
    rcases hdD with h | h
    · exact (hwU ⟨hw, fun z' hz' hz'w => h.mono (hd z' hz' hz'w)⟩).elim
    · exact h.mono (hd z hz hzw)
  refine ⟨p', hp, U, fun n => ⟨(hQ n).1.mono fun w hw => hw.1, fun w hw =>
    ⟨((hQ n).2.1 w hw.1).1, ((hQ n).2.1 w hw.1).2.1⟩⟩, fun n z hz hzs => ?_⟩
  have hiff : ∀ z' : P, R.c z' ≤ p' → R.w z' ≤ s →
      (z' ⊩ (BForm.meets (⋃ w ∈ U n, R.atom w)).val ↔ z' ⊩ φ n) := by
    intro z' hz' hz's
    rw [BForm.val_meets, forces_iSup_ι]
    constructor
    · intro h
      refine forces_of_dense fun q hq => ?_
      obtain ⟨r, hr, a, ha, hra⟩ := h q hq
      obtain ⟨w, hw, haw⟩ := Set.mem_iUnion₂.1 ha
      have hw' : w ∈ Q n ∧ ∀ z : P, R.c z ≤ p' → R.w z ≤ w → z ⊩ φ n := hw
      have haw' : R.w a ≤ w := haw
      exact ⟨r, hr, hw'.2 r ((R.c_le (hr.trans hq)).trans hz') ((R.w_le hra).trans haw')⟩
    · intro h q hq
      obtain ⟨w, hw, r, hr, hrc, hrw⟩ :=
        (hQ n).2.2 q ((R.c_le hq).trans hz') ((R.w_le hq).trans hz's)
      by_cases hwU : w ∈ U n
      · exact ⟨r, hr, r, Set.mem_iUnion₂.2 ⟨w, hwU, hrw⟩, le_rfl⟩
      · exact ((h.mono (hr.trans hq)).not_compl (hdec n w hw hwU r hrc hrw)).elim
  refine forces_inf.2 ⟨forces_himp.2 fun z' hz' h => ?_, forces_himp.2 fun z' hz' h => ?_⟩
  · exact (hiff z' ((R.c_le hz').trans hz) ((R.w_le hz').trans hzs)).2 h
  · exact (hiff z' ((R.c_le hz').trans hz) ((R.w_le hz').trans hzs)).1 h

end PairRep

/-- For the pairs `L.Cond`, `(p, s) ⊩ φ` is forcing by the pair. -/
theorem LegalData.forcesAt_condRep_iff (L : LegalData C W) {p : C} {s : W} (h : p ⊩ L.legal s)
    {φ : RO L.Cond} : L.condRep.ForcesAt p s φ ↔ (⟨p, s, h⟩ : L.Cond) ⊩ φ :=
  ⟨fun H => H _ le_rfl le_rfl, fun H _ hz hzs => H.mono ⟨hz, hzs⟩⟩

/-- (b) for the pairs `L.Cond`: below `x`, one dense set. -/
theorem LegalData.exists_good (L : LegalData C W) (hcc : CountablyClosed C) (hccc : L.ICCC) (x : L.Cond)
    (D : Set L.Cond) (hD : ∀ y ≤ x, ∃ z ≤ y, z ∈ D) :
    ∃ p' ≤ x.c, ∃ Q : Set W, L.condRep.Good x.w D p' Q :=
  L.condRep.exists_good hcc hccc x.c x.w D fun y hy hys => hD y ⟨hy, hys⟩

/-- (b) for the pairs `L.Cond`: below `x`, countably many dense sets. -/
theorem LegalData.exists_good_seq (L : LegalData C W) (hcc : CountablyClosed C) (hccc : L.ICCC)
    (x : L.Cond) (D : ℕ → Set L.Cond) (hD : ∀ n, ∀ y ≤ x, ∃ z ≤ y, z ∈ D n) :
    ∃ p' ≤ x.c, ∃ Q : ℕ → Set W, ∀ n, L.condRep.Good x.w (D n) p' (Q n) :=
  L.condRep.exists_good_seq hcc hccc x.c x.w D fun n y hy hys => hD n y ⟨hy, hys⟩

/-- (b) for the pairs `L.Cond`, in the form of the specification: `p' ≤ p`, a countable `Q`, the
pairs `(p', w)` (`w ∈ Q`) are conditions below `s` and below members of `D`, and they are predense
below `(p', s)`. -/
theorem LegalData.exists_countable_predense (L : LegalData C W) (hcc : CountablyClosed C) (hccc : L.ICCC)
    (x : L.Cond) (D : Set L.Cond) (hD : ∀ y ≤ x, ∃ z ≤ y, z ∈ D) :
    ∃ p', ∃ hp : p' ≤ x.c, ∃ Q : Set W, Q.Countable ∧
      (∀ w ∈ Q, ∃ h : p' ⊩ L.legal w, w ≤ x.w ∧ ∃ d ∈ D, (⟨p', w, h⟩ : L.Cond) ≤ d) ∧
      ∀ y ≤ (⟨p', x.w, x.ok.mono hp⟩ : L.Cond), ∃ w ∈ Q, ∃ h : p' ⊩ L.legal w,
        Compat y (⟨p', w, h⟩ : L.Cond) := by
  obtain ⟨p', hp, Q, hQc, hQ, hpre⟩ :=
    L.condRep.exists_good hcc hccc x.c x.w D fun y hy hys => hD y ⟨hy, hys⟩
  refine ⟨p', hp, Q, hQc, fun w hw => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2, d, hd, h3, h4⟩ := hQ w hw
    exact ⟨h1, h2, d, hd, h3, h4⟩
  · obtain ⟨w, hw, z, hz, hzc, hzw⟩ := hpre y hy.1 hy.2
    exact ⟨w, hw, (hQ w hw).1, z, hz, hzc, hzw⟩

/-! ### `ω₁` -/

/-- The countable ordinals (order type `ω₁`), as in `OCA/Construction/Basic.lean`. -/
abbrev Om1T : Type := (Cardinal.aleph 1).ord.ToType

open Cardinal in
theorem Om1T.mk_eq : #Om1T = ℵ₁ := by
  show #((aleph 1).ord.ToType) = _
  rw [mk_toType, card_ord]

open Cardinal in
theorem Om1T.countable_Iio (i : Om1T) : (Set.Iio i).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  have h := mk_Iio_lt i (by rw [Om1T.mk_eq]; exact (Ordinal.type_toType _).symm)
  rwa [Om1T.mk_eq] at h

open Cardinal in
/-- Every countable set of countable ordinals is bounded. -/
theorem Om1T.exists_gt (S : Set Om1T) (hS : S.Countable) : ∃ k, ∀ s ∈ S, s < k := by
  have hT : (⋃ s ∈ S, Set.Iic s).Countable :=
    hS.biUnion fun s _ => by
      rw [← Set.insert_Iio]
      exact (Om1T.countable_Iio s).insert s
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set Om1T) ⊆ ⋃ s ∈ S, Set.Iic s := fun k _ => by
    obtain ⟨s, hs, hks⟩ := h k
    exact Set.mem_biUnion hs hks
  have hc := le_aleph0_iff_set_countable.2 (hT.mono hsub)
  rw [mk_univ, Om1T.mk_eq] at hc
  exact absurd hc (not_le.2 aleph0_lt_aleph_one)

/-! ### Countably closed forcings preserve the ccc of ground preorders -/

section CCCPreserved

variable {P : Type u} [Preorder P] {Q : Type u} [Preorder Q] [Nonempty Q]

/-- One step of the `ω₁`-recursion of `ccc_preserved`: below a common lower bound of the earlier
conditions, a condition forcing a new member of `A`. -/
def cccStep (A : SName Q P) (q : P) (ξ : Om1T) (prev : (η : Om1T) → η < ξ → P × Q) : P × Q := by
  classical
  exact if h1 : ∃ r ≤ q, ∀ η (hη : η < ξ), r ≤ (prev η hη).1 then
    if h2 : ∃ r' ≤ Classical.choose h1, ∃ a, r' ⊩ A a ∧ ∀ η (hη : η < ξ), a ≠ (prev η hη).2 then
      (Classical.choose h2, Classical.choose (Classical.choose_spec h2).2)
    else (q, Classical.arbitrary Q)
  else (q, Classical.arbitrary Q)

/-- The `ω₁`-sequence of `ccc_preserved`. -/
def cccSeq (A : SName Q P) (q : P) : Om1T → P × Q :=
  (wellFounded_lt (α := Om1T)).fix (cccStep A q)

omit [Preorder Q] in
theorem cccSeq_eq (A : SName Q P) (q : P) (ξ : Om1T) :
    cccSeq A q ξ = cccStep A q ξ (fun η _ => cccSeq A q η) :=
  (wellFounded_lt (α := Om1T)).fix_eq _ ξ

omit [Preorder Q] in
theorem cccSeq_spec (hcc : CountablyClosed P) (A : SName Q P) (q : P)
    (hq : q ⊩ SName.uncountable A) (ξ : Om1T) :
    (cccSeq A q ξ).1 ≤ q ∧ (cccSeq A q ξ).1 ⊩ A (cccSeq A q ξ).2 ∧
      ∀ η < ξ, (cccSeq A q ξ).1 ≤ (cccSeq A q η).1 ∧ (cccSeq A q ξ).2 ≠ (cccSeq A q η).2 := by
  refine (wellFounded_lt (α := Om1T)).induction (C := fun ξ => (cccSeq A q ξ).1 ≤ q ∧
      (cccSeq A q ξ).1 ⊩ A (cccSeq A q ξ).2 ∧
      ∀ η < ξ, (cccSeq A q ξ).1 ≤ (cccSeq A q η).1 ∧ (cccSeq A q ξ).2 ≠ (cccSeq A q η).2)
    ξ fun ξ ih => ?_
  -- a lower bound of the earlier conditions
  have hlb : ∃ r ≤ q, ∀ η (hη : η < ξ), r ≤ (cccSeq A q η).1 := by
    by_cases hI : (Set.Iio ξ).Nonempty
    · obtain ⟨s, hs⟩ := (Om1T.countable_Iio ξ).exists_eq_range hI
      have hsI : ∀ n, s n < ξ := fun n => by
        have : s n ∈ Set.Iio ξ := by rw [hs]; exact ⟨n, rfl⟩
        exact this
      let t : ℕ → Om1T := fun n => @Nat.rec (fun _ => Om1T) (s 0) (fun k tk => max tk (s (k + 1))) n
      have ht_succ : ∀ n, t (n + 1) = max (t n) (s (n + 1)) := fun _ => rfl
      have htI : ∀ n, t n < ξ := by
        intro n
        induction n with
        | zero => exact hsI 0
        | succ n ihn => rw [ht_succ]; exact max_lt ihn (hsI (n + 1))
      have hst : ∀ n, s n ≤ t n := by
        intro n
        cases n with
        | zero => exact le_rfl
        | succ n => rw [ht_succ]; exact le_max_right _ _
      have hle : ∀ η₁ η₂, η₁ ≤ η₂ → η₂ < ξ → (cccSeq A q η₂).1 ≤ (cccSeq A q η₁).1 := by
        intro η₁ η₂ h12 h2
        rcases lt_or_eq_of_le h12 with h | h
        · exact ((ih η₂ h2).2.2 η₁ h).1
        · rw [h]
      obtain ⟨r, hr⟩ := hcc (fun n => (cccSeq A q (t n)).1) (fun n => by
        show (cccSeq A q (t (n + 1))).1 ≤ (cccSeq A q (t n)).1
        exact hle _ _ (by rw [ht_succ]; exact le_max_left _ _) (htI (n + 1)))
      refine ⟨r, (hr 0).trans (ih (t 0) (htI 0)).1, fun η hη => ?_⟩
      have : η ∈ Set.range s := by rw [← hs]; exact hη
      obtain ⟨n, rfl⟩ := this
      exact (hr n).trans (hle _ _ (hst n) (htI n))
    · exact ⟨q, le_rfl, fun η hη => (hI ⟨η, hη⟩).elim⟩
  have hspec1 := Classical.choose_spec hlb
  -- a new member of `A` below it
  have h2 : ∃ r' ≤ Classical.choose hlb, ∃ a, r' ⊩ A a ∧ ∀ η (hη : η < ξ),
      a ≠ (cccSeq A q η).2 := by
    let K : Set Q := (fun η => (cccSeq A q η).2) '' Set.Iio ξ
    have hK : K.Countable := (Om1T.countable_Iio ξ).image _
    have hu : Classical.choose hlb ⊩ SName.uncountable A := hq.mono hspec1.1
    have hc : Classical.choose hlb ⊩ SName.countable (SName.check (P := P) K) := by
      rw [SName.countable_check hK]
      exact forces_top _
    obtain ⟨r', hr', a, ha⟩ :=
      ((forces_inf.2 ⟨hu, hc⟩).of_le (SName.exists_not_mem A (SName.check K))).iSup_elim
    obtain ⟨hAa, hKa⟩ := forces_inf.1 ha
    refine ⟨r', hr', a, hAa, fun η hη hae => ?_⟩
    exact (SName.forces_check.2 ⟨η, hη, hae.symm⟩ : r' ⊩ SName.check K a).not_compl hKa
  have hspec2 := Classical.choose_spec h2
  have hspec3 := Classical.choose_spec hspec2.2
  rw [cccSeq_eq A q ξ, cccStep, dite_eq_left hlb, dite_eq_left h2]
  refine ⟨hspec2.1.trans hspec1.1, hspec3.1, fun η hη => ⟨hspec2.1.trans (hspec1.2 η hη),
    hspec3.2 η hη⟩⟩

/-- A countably closed forcing preserves the countable chain condition of ground preorders: in its
extension every antichain of a ground ccc preorder is countable (PROOF.md 引理 2：「可数闭强迫保持
已有偏序的 ccc。否则递归 `ω₁` 步，每一可数极限取下界，逐项决定一列不可数反链，便在原偏序中得到不可数
反链」). -/
theorem ccc_preserved (hcc : CountablyClosed P) (hQ : CCC Q) (A : SName Q P) :
    (⨅ (a : Q) (b : Q) (_ : a ≠ b), (A a ⊓ A b ⇨ RO.ofProp (¬ Compat a b))) ≤
      SName.countable A := by
  rw [le_iff_forall_forces]
  intro p hp
  by_contra hnc
  obtain ⟨q, hq, hqu⟩ := exists_forces_compl_of_not_forces hnc
  have spec := cccSeq_spec hcc A q hqu
  let f : Om1T → Q := fun ξ => (cccSeq A q ξ).2
  have hinj : Function.Injective f := by
    intro ξ η h
    rcases lt_trichotomy ξ η with hlt | heq | hgt
    · exact (((spec η).2.2 ξ hlt).2 h.symm).elim
    · exact heq
    · exact (((spec ξ).2.2 η hgt).2 h).elim
  have hinc : ∀ ξ η, η < ξ → ¬ Compat (f ξ) (f η) := by
    intro ξ η hηξ
    have hr : (cccSeq A q ξ).1 ≤ p := (spec ξ).1.trans hq
    have hAξ := (spec ξ).2.1
    have hAη := (spec η).2.1.mono ((spec ξ).2.2 η hηξ).1
    have hne : f ξ ≠ f η := ((spec ξ).2.2 η hηξ).2
    have h1 := forces_himp.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1 hp (f ξ)) (f η)) hne)
      _ hr (forces_inf.2 ⟨hAξ, hAη⟩)
    exact forces_ofProp.1 h1
  have hanti : IsAntichainP (Set.range f) := by
    rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩ hne
    rcases lt_trichotomy ξ η with hlt | heq | hgt
    · exact fun hc => hinc η ξ hlt hc.symm
    · exact (hne (by rw [heq])).elim
    · exact hinc ξ η hgt
  have hcount : (Set.univ : Set Om1T).Countable := by
    have := (hQ _ hanti).preimage hinj
    rwa [Set.preimage_range] at this
  obtain ⟨k, hk⟩ := Om1T.exists_gt Set.univ hcount
  exact lt_irrefl k (hk k trivial)

end CCCPreserved

/-- (d) for `ω₁`: countably many names of countable ordinals have a common countable bound below
some `(p', s)`. -/
theorem PairRep.exists_bound_om1 {C W : Type} [Preorder C] [Preorder W] [OrderTop W] {L : LegalData C W}
    {P : Type} [Preorder P] (R : PairRep L P) (hcc : CountablyClosed C) (hccc : L.ICCC)
    (f : ℕ → EName Om1T P) (p : C) (s : W) :
    ∃ p' ≤ p, ∃ β : Om1T, R.ForcesAt p' s (⨅ n, ⨆ (ξ : Om1T) (_ : ξ < β), (f n).val ξ) :=
  R.exists_bound Om1T.exists_gt hcc hccc f p s

/-- `ω₁` is preserved, set form for `ω₁`. -/
theorem PairRep.countable_bounded_om1 {C W : Type} [Preorder C] [Preorder W] [OrderTop W]
    {L : LegalData C W} {P : Type} [Preorder P] (R : PairRep L P) (hcc : CountablyClosed C)
    (hccc : L.ICCC) (B : SName Om1T P) :
    SName.countable B ≤ ⨆ β : Om1T, ⨅ (ξ : Om1T) (_ : β < ξ), (B ξ)ᶜ :=
  R.countable_bounded Om1T.exists_gt hcc hccc B

/-! ### (c) Real names have countable codes -/

section Codes

theorem val_BFand {P : Type} [Preorder P] (φ ψ : BForm P) : (BF.and φ ψ).val = φ.val ⊓ ψ.val :=
  BForm.val_and φ ψ

theorem val_bigOr' {P : Type} [Preorder P] {ι : Type} [Countable ι] (f : ι → BForm P) :
    (BF.bigOr f).val = ⨆ i, (f i).val := by
  unfold BF.bigOr
  rw [BForm.val_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    split
    · exact le_iSup (fun i => (f i).val) _
    · exact (le_of_eq (BForm.val_bot (P := P))).trans bot_le
  · refine iSup_le fun i => le_iSup_of_le (@Encodable.encode ι (Encodable.ofCountable ι) i) ?_
    simp only [@Encodable.encodek ι (Encodable.ofCountable ι) i, le_refl]

theorem bitF_zero {P : Type} [Preorder P] (x : Bits P) (n : ℕ) :
    bitF x n 0 = BForm.meets (x n false) := by
  rw [bitF, ite_eq_left rfl]

theorem bitF_one {P : Type} [Preorder P] (x : Bits P) (n : ℕ) :
    bitF x n 1 = BF.and (BForm.not (BForm.meets (x n false))) (BForm.meets (x n true)) := by
  rw [bitF, ite_eq_right (by decide), ite_eq_left rfl]

theorem bitF_two {P : Type} [Preorder P] (x : Bits P) (n : ℕ) :
    bitF x n 2 =
      BF.and (BForm.not (BForm.meets (x n false))) (BForm.not (BForm.meets (x n true))) := by
  rw [bitF, ite_eq_right (by decide), ite_eq_right (by decide)]

theorem fin3_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The three values of a bit are disjoint. -/
theorem bitF_disj {P : Type} [Preorder P] (x : Bits P) (n : ℕ) (v v' : Fin 3) (h : v ≠ v') :
    (bitF x n v).val ⊓ (bitF x n v').val = ⊥ := by
  have e0 : (bitF x n 0).val = (BForm.meets (x n false)).val := by rw [bitF_zero]
  have e1 : (bitF x n 1).val = (BForm.meets (x n false)).valᶜ ⊓ (BForm.meets (x n true)).val := by
    rw [bitF_one, val_BFand, BForm.val_not]
  have e2 : (bitF x n 2).val =
      (BForm.meets (x n false)).valᶜ ⊓ (BForm.meets (x n true)).valᶜ := by
    rw [bitF_two, val_BFand, BForm.val_not, BForm.val_not]
  set M0 := (BForm.meets (x n false)).val
  set M1 := (BForm.meets (x n true)).val
  have d01 : M0 ⊓ (M0ᶜ ⊓ M1) = ⊥ := by rw [← inf_assoc, inf_compl_self, bot_inf_eq]
  have d02 : M0 ⊓ (M0ᶜ ⊓ M1ᶜ) = ⊥ := by rw [← inf_assoc, inf_compl_self, bot_inf_eq]
  have d12 : (M0ᶜ ⊓ M1) ⊓ (M0ᶜ ⊓ M1ᶜ) = ⊥ := by
    rw [inf_inf_inf_comm, inf_compl_self, inf_bot_eq]
  rcases fin3_cases v with rfl | rfl | rfl <;> rcases fin3_cases v' with rfl | rfl | rfl
  · exact absurd rfl h
  · rw [e0, e1]; exact d01
  · rw [e0, e2]; exact d02
  · rw [e1, e0, inf_comm]; exact d01
  · exact absurd rfl h
  · rw [e1, e2]; exact d12
  · rw [e2, e0, inf_comm]; exact d02
  · rw [e2, e1, inf_comm]; exact d12
  · exact absurd rfl h

/-- Every bit has one of the three values. -/
theorem bitF_cover {P : Type} [Preorder P] (x : Bits P) (n : ℕ) : ⨆ v, (bitF x n v).val = ⊤ := by
  refine eq_top_iff_forall_forces.2 fun p => forces_iSup.2 fun q _ => ?_
  by_cases h0 : ∃ r ≤ q, r ⊩ (BForm.meets (x n false)).val
  · obtain ⟨r, hr, h⟩ := h0
    exact ⟨r, hr, 0, by rw [bitF_zero]; exact h⟩
  · have hq0 : q ⊩ (BForm.meets (x n false)).valᶜ := forces_compl_of_not_exists h0
    by_cases h1 : ∃ r ≤ q, r ⊩ (BForm.meets (x n true)).val
    · obtain ⟨r, hr, h⟩ := h1
      exact ⟨r, hr, 1, by
        rw [bitF_one, val_BFand, BForm.val_not]
        exact forces_inf.2 ⟨hq0.mono hr, h⟩⟩
    · exact ⟨q, le_rfl, 2, by
        rw [bitF_two, val_BFand, BForm.val_not, BForm.val_not]
        exact forces_inf.2 ⟨hq0, forces_compl_of_not_exists h1⟩⟩

theorem val_eqF {P : Type} [Preorder P] (x x' : Bits P) :
    (eqF x x').val = ⨅ n, ⨆ v : Fin 3, (bitF x n v).val ⊓ (bitF x' n v).val := by
  unfold eqF
  rw [BForm.val_iInf]
  refine iInf_congr fun n => ?_
  rw [val_bigOr']
  exact iSup_congr fun v => val_BFand _ _

/-- Transfer of a local equivalence to complements. -/
theorem forces_compl_congr {P : Type} [Preorder P] (B : P → Prop)
    (hB : ∀ z z', z' ≤ z → B z → B z') {φ ψ : RO P} (h : ∀ z, B z → (z ⊩ φ ↔ z ⊩ ψ)) :
    ∀ z, B z → (z ⊩ φᶜ ↔ z ⊩ ψᶜ) := by
  intro z hz
  rw [forces_compl, forces_compl]
  exact forall₂_congr fun z' hz' => not_congr (h z' (hB z z' hz' hz))

variable {C W : Type} [Preorder C] [Preorder W] [OrderTop W] {L : LegalData C W} {P : Type}
  [Preorder P] (R : PairRep L P)

/-- The bit value `0` or `1` coded by a natural number. -/
def bitIdx (j : ℕ) : Fin 3 := if j = 0 then 0 else 1

/-- (c) Real names have countable codes: a name of a point of `Z = 3^ω` given by its bit values
`b n v` (for each `n` a partition of unity indexed by `Fin 3`) is, below some `(p', s)` under any
`(p, s)`, forced to equal the point read from a countable point code with words legal below `p'`,
whose atoms are `w ↦ {x | w x ≤ w}` (PROOF.md §2.1「`S[J]` 为 ccc 时，它的任意实数名字都可用这样的
可数码表示，只须逐位取决定值的极大反链。可数闭的 `C` 不增加这种地面字的可数序列」; §7「末扩张的每个点都有
这样的地面点码，由 `S_θ` 的 ccc 和 `C_θ` 的可数闭性得到」). -/
theorem PairRep.exists_code (hcc : CountablyClosed C) (hccc : L.ICCC) (b : ℕ → Fin 3 → RO P)
    (hdisj : ∀ n v v', v ≠ v' → b n v ⊓ b n v' = ⊥) (hcov : ∀ n, ⨆ v, b n v = ⊤) (p : C)
    (s : W) :
    ∃ p' ≤ p, ∃ y : PtCode W, y.Ctbl ∧ (∀ e ∈ y.entries, p' ⊩ L.legal e.2.2 ∧ e.2.2 ≤ s) ∧
      ∀ n v, R.ForcesAt p' s
        ((b n v ⇨ (bitF (y.bits R.atom) n v).val) ⊓ ((bitF (y.bits R.atom) n v).val ⇨ b n v)) := by
  obtain ⟨p', hp, U, hU, hdec⟩ :=
    R.exists_decide_code hcc hccc (fun k => b k.unpair.1 (bitIdx k.unpair.2)) p s
  let y : PtCode W := ⟨{e | e.2.2 ∈ U (Nat.pair e.1 e.2.1.toNat)}⟩
  have hyc : y.Ctbl := by
    refine (Set.countable_iUnion fun n => (Set.countable_singleton n).prod
      ((Set.countable_univ (α := Bool)).prod
        ((hU (Nat.pair n 0)).1.union (hU (Nat.pair n 1)).1))).mono ?_
    rintro ⟨n, bb, w⟩ he
    refine Set.mem_iUnion.2 ⟨n, Set.mem_prod.2 ⟨Set.mem_singleton _,
      Set.mem_prod.2 ⟨Set.mem_univ _, ?_⟩⟩⟩
    cases bb
    · exact Or.inl he
    · exact Or.inr he
  have hleg : ∀ e ∈ y.entries, p' ⊩ L.legal e.2.2 ∧ e.2.2 ≤ s := fun e he =>
    (hU (Nat.pair e.1 e.2.1.toNat)).2 e.2.2 he
  let Bl : P → Prop := fun z => R.c z ≤ p' ∧ R.w z ≤ s
  have hBl : ∀ z z', z' ≤ z → Bl z → Bl z' := fun z z' hz' hz =>
    ⟨(R.c_le hz').trans hz.1, (R.w_le hz').trans hz.2⟩
  have hdis : ∀ z : P, ∀ n v v', z ⊩ b n v → z ⊩ b n v' → v = v' := by
    intro z n v v' h1 h2
    by_contra hne
    exact Forces.not_of_disjoint (hdisj n v v' hne) h1 h2
  have hm0 : ∀ n, ∀ z, Bl z →
      (z ⊩ (BForm.meets (y.bits R.atom n false)).val ↔ z ⊩ b n 0) := by
    intro n z hz
    have h1 := hdec (Nat.pair n 0) z hz.1 hz.2
    simp only [Nat.unpair_pair] at h1
    exact ⟨fun h => (forces_inf.1 h1).2.mp h, fun h => (forces_inf.1 h1).1.mp h⟩
  have hm1 : ∀ n, ∀ z, Bl z →
      (z ⊩ (BForm.meets (y.bits R.atom n true)).val ↔ z ⊩ b n 1) := by
    intro n z hz
    have h1 := hdec (Nat.pair n 1) z hz.1 hz.2
    simp only [Nat.unpair_pair] at h1
    exact ⟨fun h => (forces_inf.1 h1).2.mp h, fun h => (forces_inf.1 h1).1.mp h⟩
  have hequiv : ∀ n v, ∀ z, Bl z → (z ⊩ (bitF (y.bits R.atom) n v).val ↔ z ⊩ b n v) := by
    intro n v z hz
    rcases fin3_cases v with rfl | rfl | rfl
    · rw [bitF_zero]
      exact hm0 n z hz
    · rw [bitF_one, val_BFand, BForm.val_not, forces_inf,
        forces_compl_congr Bl hBl (hm0 n) z hz, hm1 n z hz]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨forces_compl.2 fun z' hz' h0 => ?_, h⟩
        exact absurd (hdis z' n 0 1 h0 (h.mono hz')) (by decide)
    · rw [bitF_two, val_BFand, BForm.val_not, BForm.val_not, forces_inf,
        forces_compl_congr Bl hBl (hm0 n) z hz, forces_compl_congr Bl hBl (hm1 n) z hz]
      constructor
      · rintro ⟨h0, h1⟩
        refine forces_of_dense fun q hq => ?_
        have hc : q ⊩ ⨆ v, b n v := by rw [hcov n]; exact forces_top q
        obtain ⟨r, hr, v, hrv⟩ := hc.iSup_elim
        rcases fin3_cases v with rfl | rfl | rfl
        · exact (hrv.not_compl ((h0.mono hq).mono hr)).elim
        · exact (hrv.not_compl ((h1.mono hq).mono hr)).elim
        · exact ⟨r, hr, hrv⟩
      · intro h
        refine ⟨forces_compl.2 fun z' hz' h0 => ?_, forces_compl.2 fun z' hz' h1 => ?_⟩
        · exact absurd (hdis z' n 0 2 h0 (h.mono hz')) (by decide)
        · exact absurd (hdis z' n 1 2 h1 (h.mono hz')) (by decide)
  refine ⟨p', hp, y, hyc, hleg, fun n v z hz hzs => forces_inf.2 ⟨?_, ?_⟩⟩
  · exact forces_himp.2 fun z' hz' hb => (hequiv n v z' (hBl z z' hz' ⟨hz, hzs⟩)).2 hb
  · exact forces_himp.2 fun z' hz' hf => (hequiv n v z' (hBl z z' hz' ⟨hz, hzs⟩)).1 hf

/-- (c) for bit names `yb : Bits P`: below some `(p', s)` under any `(p, s)`, `yb` is forced to
equal a countable point code whose words are legal below `p'` (引理 7：「有一个 `S[I]` 点码 `x`」;
§7「末扩张的每个点都有这样的地面点码」). -/
theorem PairRep.exists_code_bits (hcc : CountablyClosed C) (hccc : L.ICCC) (yb : Bits P) (p : C)
    (s : W) :
    ∃ p' ≤ p, ∃ y : PtCode W, y.Ctbl ∧ (∀ e ∈ y.entries, p' ⊩ L.legal e.2.2 ∧ e.2.2 ≤ s) ∧
      R.ForcesAt p' s (eqF (y.bits R.atom) yb).val := by
  obtain ⟨p', hp, y, hyc, hleg, hy⟩ := R.exists_code hcc hccc (fun n v => (bitF yb n v).val)
    (bitF_disj yb) (bitF_cover yb) p s
  refine ⟨p', hp, y, hyc, hleg, fun z hz hzs => ?_⟩
  rw [val_eqF]
  refine forces_iInf.2 fun n => forces_iSup.2 fun q hq => ?_
  have hc : q ⊩ ⨆ v, (bitF yb n v).val := by rw [bitF_cover yb n]; exact forces_top q
  obtain ⟨r, hr, v, hv⟩ := hc.iSup_elim
  have hrb := forces_inf.1
    (hy n v r ((R.c_le (hr.trans hq)).trans hz) ((R.w_le (hr.trans hq)).trans hzs))
  exact ⟨r, hr, v, forces_inf.2 ⟨hrb.1.mp hv, hv⟩⟩

end Codes

end TwoStep

end

end OCA
