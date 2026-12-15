import OCA.CCC
import OCA.CCC.TwoStepInst
import OCA.ThetaCC

/-!
# The `θ`-chain condition of `ℙ = C_θ * S_θ`

`ℙ` is represented by the concrete pairs `(p, s)`, `p` forcing the word `s` legal (`PP`).

Let `A ⊆ ℙ` be an antichain.  In `V[H]` (`H` generic for `C_θ`) consider the set of words
`W = {s_a : a ∈ A, p_a ∈ H}`, written as the name `wordName A` with values in `RO (C_θ)`.  Two
members of `A` whose `C`-parts both lie in `H` and whose words are distinct and compatible in
`S_θ` would have a common extension in `ℙ`; so `W` is forced to be an antichain of `S_θ`, and by
Proposition 4.2 it is forced to be countable.  An enumeration of `W` by `ω` element names has, by
Lemma 4.3 (`C_θ` has the `θ`-chain condition), a ground support `S` of size `≤ μ`, and every word `s_a`
lies in `S`.  For a fixed word `w`, the `C`-parts of the members of `A` with word `w` form an
antichain of `C_θ`, hence there are at most `μ` of them.  So `|A| ≤ μ < θ`.

The counting lemmas `card_le_of_values`, `card_lt_of_values` bound the size of a ground index set
`K` when below some nonzero `b` every `k ∈ K` takes some value `l ∈ L` and distinct `k` take
distinct values.
-/

namespace OCA

open Cardinal Classical

noncomputable section

/-- Proposition 4.2 for `ℙ`: in `V[H_θ]`, `S_θ` is ccc. -/
theorem ccc_top : CCCin ⊤ ⊤ := prop_ccc ⊤

namespace CC

theorem μc_lt_θc : μc < θc := Order.lt_succ μc

theorem aleph0_lt_θc : ℵ₀ < θc := aleph0_le_μc.trans_lt μc_lt_θc

theorem le_μc_of_lt_θc {a : Cardinal.{0}} (h : a < θc) : a ≤ μc := Order.lt_succ_iff.1 h

/-- A family of pairwise disjoint nonzero elements of `RO P`, `P` with the `θ`-chain condition,
has fewer than `θ` members. -/
theorem card_lt_of_disjoint {P : Type} [Preorder P] (hP : ChainCond θc P) {X : Type}
    (g : X → RO P) (S : Set X) (hS : ∀ x ∈ S, g x ≠ ⊥)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x ⊓ g y = ⊥) : #S < θc := by
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    by_contra hne
    have h := hd x hx y hy hne
    rw [← hxy, inf_idem] at h
    exact hS x hx h
  rw [← mk_image_eq_of_injOn g S hinj]
  refine RO.antichain_card_lt hP aleph0_lt_θc (g '' S) ?_ ?_
  · rintro ⟨x, hx, hgx⟩
    exact hS x hx hgx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact disjoint_iff.2 (hd x hx y hy fun h => hne (congrArg g h))

/-- The counting lemma for any forcing with the `θ`-chain condition, with the bound `|L| · μ`. -/
theorem card_le_mul_of_values {P : Type} [Preorder P] (hP : ChainCond θc P) {K L : Type}
    (v : K → L → RO P) {b : RO P} (hb : b ≠ ⊥) (htot : ∀ k, b ≤ ⨆ l, v k l)
    (hinj : ∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ b = ⊥) : #K ≤ #L * μc := by
  have hU : ∀ l, #{k | v k l ⊓ b ≠ ⊥} ≤ μc := by
    intro l
    refine le_μc_of_lt_θc (card_lt_of_disjoint hP (fun k => v k l ⊓ b) {k | v k l ⊓ b ≠ ⊥}
      (fun k hk => hk) ?_)
    intro k _ k' _ hkk'
    show (v k l ⊓ b) ⊓ (v k' l ⊓ b) = ⊥
    exact eq_bot_iff.2 ((le_inf (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)).trans
      (hinj l k k' hkk').le)
  have hcov : (Set.univ : Set K) ⊆ ⋃ l, {k | v k l ⊓ b ≠ ⊥} := by
    intro k _
    by_contra hk
    have hk' : ∀ l, v k l ⊓ b = ⊥ := fun l => by
      by_contra h
      exact hk (Set.mem_iUnion.2 ⟨l, h⟩)
    have h1 : b ⊓ ⨆ l, v k l = ⊥ := by
      rw [inf_iSup_eq]
      exact iSup_eq_bot.2 fun l => by rw [inf_comm]; exact hk' l
    exact hb (eq_bot_iff.2 ((le_inf le_rfl (htot k)).trans h1.le))
  calc #K = #(Set.univ : Set K) := mk_univ.symm
    _ ≤ #(⋃ l, {k | v k l ⊓ b ≠ ⊥}) := mk_le_mk_of_subset hcov
    _ ≤ #L * ⨆ l, #{k | v k l ⊓ b ≠ ⊥} := mk_iUnion_le _
    _ ≤ #L * μc := by
      gcongr
      exact ciSup_le' hU

/-! ## The antichain name -/

/-- The `C_θ`-part of a condition of `ℙ`. -/
def cpart (x : PP) : C ⊤ := ⟨x.val.1, x.mem.1⟩

theorem cpart_le {x y : PP} (h : x ≤ y) : cpart x ≤ cpart y := h.1

/-- A condition of `C_θ` below the `C`-part of `a` forces the word of `a` legal. -/
theorem mem_Sok_of_le {r : C ⊤} {a : PP} (h : r ≤ cpart a) : r.val ∈ Sok ⊤ a.val.2 :=
  L2.Sok_mono le_rfl ⟨r.mem, a.mem.1, h⟩ a.mem.2

/-- A common extension in `C_θ` forcing a common extension of the two words legal gives a common
extension in `ℙ`. -/
theorem compat_of {a b : PP} {r : C ⊤} {u : Word} (hra : r ≤ cpart a) (hrb : r ≤ cpart b)
    (hu : r.val ∈ Sok ⊤ u) (hua : u ≤ a.val.2) (hub : u ≤ b.val.2) : Compat a b :=
  ⟨⟨(r.val, u), r.mem, hu⟩, ⟨hra, hua⟩, ⟨hrb, hub⟩⟩

/-- The name of `{s_a : a ∈ A, p_a ∈ H}`. -/
def wordName (A : Set PP) : SName Word (C ⊤) :=
  fun w => ⨆ a ∈ {a : PP | a ∈ A ∧ a.val.2 = w}, ι (cpart a)

theorem forces_wordName {A : Set PP} {w : Word} {p : C ⊤} :
    p ⊩ wordName A w ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ a ∈ {a : PP | a ∈ A ∧ a.val.2 = w}, r ≤ cpart a :=
  forces_biSup_ι

theorem ι_le_wordName {A : Set PP} {a : PP} (ha : a ∈ A) : ι (cpart a) ≤ wordName A a.val.2 :=
  forces_iff_ι_le.1 (forces_wordName.2 fun q hq => ⟨q, le_rfl, a, ⟨ha, rfl⟩, hq⟩)

/-- `⟦W ⊆ S_θ⟧ = ⊤`. -/
theorem wordName_subset (A : Set PP) : SName.subset (wordName A) (legalRO ⊤ ⊤) = ⊤ := by
  refine eq_top_iff.2 (le_iInf fun w => le_himp_iff.2 (inf_le_right.trans ?_))
  refine iSup₂_le fun a ha => ?_
  obtain ⟨-, rfl⟩ := ha
  have h : cpart a ⊩ RO.reg {p : C ⊤ | p.val ∈ Sok ⊤ a.val.2} :=
    RO.subset_reg (s := {p : C ⊤ | p.val ∈ Sok ⊤ a.val.2}) (p := cpart a) a.mem.2
  exact forces_iff_ι_le.1 h

/-- Distinct words of `W` are incompatible in `S_θ`. -/
theorem wordName_anti {A : Set PP} (hA : IsAntichainP A) {v w : Word} (hvw : v ≠ w) :
    wordName A v ⊓ wordName A w ⊓ compatRO ⊤ ⊤ v w = ⊥ := by
  refine eq_bot_of_forall fun p hp => ?_
  obtain ⟨hvw', hc⟩ := forces_inf.1 hp
  obtain ⟨hv, hw⟩ := forces_inf.1 hvw'
  obtain ⟨r1, hr1, a, ⟨haA, hav⟩, hra⟩ := forces_wordName.1 hv p le_rfl
  obtain ⟨r2, hr2, b, ⟨hbA, hbw⟩, hrb⟩ := forces_wordName.1 hw r1 hr1
  have hc2 : r2 ⊩ ⨆ (u : Word) (_ : u ≤ v) (_ : u ≤ w), legalRO ⊤ ⊤ u :=
    hc.mono (hr2.trans hr1)
  obtain ⟨r3, hr3, u, hu⟩ := hc2.iSup_elim
  obtain ⟨r4, hr4, huv, hu'⟩ := hu.iSup_elim
  obtain ⟨r5, hr5, huw, hu''⟩ := hu'.iSup_elim
  have hu5 : r5 ⊩ RO.reg {p : C ⊤ | p.val ∈ Sok ⊤ u} := hu''
  obtain ⟨r6, hr6, t, ht, hr6t⟩ := forces_reg.1 hu5 r5 le_rfl
  have hr6u : r6.val ∈ Sok ⊤ u := L2.Sok_mono le_rfl ⟨r6.mem, t.mem, hr6t⟩ ht
  have h62 : r6 ≤ r2 := hr6.trans (hr5.trans (hr4.trans hr3))
  have hab : a ≠ b := by
    rintro rfl
    exact hvw (hav.symm.trans hbw)
  exact hA haA hbA hab (compat_of ((h62.trans hr2).trans hra) (h62.trans hrb) hr6u
    (huv.trans_eq hav.symm) (huw.trans_eq hbw.symm))

end CC

open CC

/-- `ℙ = C_θ * S_θ` has the `θ`-chain condition. -/
theorem PP_chainCond : ChainCond θc PP := by
  intro A hA
  have : Nonempty Word := ⟨Word.empty⟩
  have hsub := wordName_subset A
  have hanti : (⨅ (v : Word) (w : Word) (_ : v ≠ w),
      (wordName A v ⊓ wordName A w ⇨ (compatRO ⊤ ⊤ v w)ᶜ)) = ⊤ := by
    refine eq_top_iff.2 (le_iInf fun v => le_iInf fun w => le_iInf fun hvw =>
      le_himp_iff.2 (inf_le_right.trans ?_))
    exact le_compl_iff_disjoint_right.2 (disjoint_iff.2 (wordName_anti hA hvw))
  -- Proposition 4.2: `W` is forced to be countable.
  have hcount : SName.countable (wordName A) = ⊤ :=
    eq_top_iff.2 ((le_inf hsub.ge hanti.ge).trans (ccc_top (wordName A)))
  obtain ⟨f, hf⟩ := SName.exists_countable_eq (wordName A)
  have hbody : ∀ w, wordName A w ≤ ⨆ n, (f n).val w := by
    intro w
    rw [le_iff_forall_forces]
    intro p hp
    have hpb : p ⊩ SName.countBody (wordName A) f :=
      eq_top_iff_forall_forces.1 (hf.symm.trans hcount) p
    exact SName.forces_countBody.1 hpb w p le_rfl hp
  -- Lemma 4.3: the enumeration has a ground support of size `≤ μ`.
  have hSc : #(⋃ n, {w : Word | (f n).val w ≠ ⊥}) ≤ μc := by
    refine (mk_iUnion_le _).trans (mul_le_of_le aleph0_le_μc ?_ ?_)
    · rw [mk_nat]
      exact aleph0_le_μc
    · refine ciSup_le' fun n => le_μc_of_lt_θc ?_
      exact card_lt_of_disjoint lemma_theta (fun w => (f n).val w) {w : Word | (f n).val w ≠ ⊥}
        (fun w hw => hw) (fun x _ y _ hxy => (f n).disj x y hxy)
  have hAS : ∀ a ∈ A, a.val.2 ∈ ⋃ n, {w : Word | (f n).val w ≠ ⊥} := by
    intro a ha
    by_contra hn
    have h0 : ∀ n, (f n).val a.val.2 = ⊥ := fun n => by
      by_contra h
      exact hn (Set.mem_iUnion.2 ⟨n, h⟩)
    have h1 := (ι_le_wordName ha).trans (hbody a.val.2)
    exact ι_ne_bot _ (le_bot_iff.1 (h1.trans (iSup_eq_bot.2 h0).le))
  -- Lemma 4.3 again: the members of `A` with a fixed word are at most `μ`.
  have hfib : ∀ w : Word, #{a : PP | a ∈ A ∧ a.val.2 = w} ≤ μc := by
    intro w
    refine le_μc_of_lt_θc (card_lt_of_disjoint lemma_theta (fun a => ι (cpart a))
      {a : PP | a ∈ A ∧ a.val.2 = w} (fun a _ => ι_ne_bot _) ?_)
    rintro a ⟨haA, haw⟩ b ⟨hbA, hbw⟩ hab
    show ι (cpart a) ⊓ ι (cpart b) = ⊥
    refine ι_inf_eq_bot_iff.2 ?_
    rintro ⟨r, hra, hrb⟩
    exact hA haA hbA hab (compat_of hra hrb (mem_Sok_of_le hra) le_rfl (haw.trans hbw.symm).le)
  have hAsub : A ⊆ ⋃ w ∈ ⋃ n, {w : Word | (f n).val w ≠ ⊥}, {a : PP | a ∈ A ∧ a.val.2 = w} :=
    fun a ha => Set.mem_biUnion (hAS a ha) ⟨ha, rfl⟩
  calc #A ≤ #(⋃ w ∈ ⋃ n, {w : Word | (f n).val w ≠ ⊥}, {a : PP | a ∈ A ∧ a.val.2 = w}) :=
        mk_le_mk_of_subset hAsub
    _ ≤ #(⋃ n, {w : Word | (f n).val w ≠ ⊥}) *
          ⨆ w : (⋃ n, {w : Word | (f n).val w ≠ ⊥} : Set Word),
            #{a : PP | a ∈ A ∧ a.val.2 = w.1} := mk_biUnion_le _ _
    _ ≤ μc := mul_le_of_le aleph0_le_μc hSc (ciSup_le' fun w => hfib w.1)
    _ < θc := μc_lt_θc

/-! ## Counting with values in `RO ℙ` -/

/-- If below `b ≠ ⊥` every `k ∈ K` takes some value `l ∈ L` (`v k l`) and distinct `k` never take
the same value, then `|K| ≤ |L| · μ`. -/
theorem card_le_mul_μc_of_values {K L : Type} (v : K → L → RO PP) {b : RO PP} (hb : b ≠ ⊥)
    (htot : ∀ k, b ≤ ⨆ l, v k l) (hinj : ∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ b = ⊥) :
    Cardinal.mk K ≤ Cardinal.mk L * μc :=
  card_le_mul_of_values PP_chainCond v hb htot hinj

/-- The same with the bound `|L| · θ`. -/
theorem card_le_of_values {K L : Type} (v : K → L → RO PP) {b : RO PP} (hb : b ≠ ⊥)
    (htot : ∀ k, b ≤ ⨆ l, v k l) (hinj : ∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ b = ⊥) :
    Cardinal.mk K ≤ Cardinal.mk L * θc := by
  refine (card_le_mul_μc_of_values v hb htot hinj).trans ?_
  gcongr
  exact μc_lt_θc.le

/-- If moreover `|L| < θ`, then `|K| < θ` (indeed `|K| ≤ μ`). -/
theorem card_lt_of_values {K L : Type} (v : K → L → RO PP) {b : RO PP} (hb : b ≠ ⊥)
    (htot : ∀ k, b ≤ ⨆ l, v k l) (hinj : ∀ l k k', k ≠ k' → v k l ⊓ v k' l ⊓ b = ⊥)
    (hL : Cardinal.mk L < θc) : Cardinal.mk K < θc :=
  ((card_le_mul_μc_of_values v hb htot hinj).trans
    (mul_le_of_le aleph0_le_μc (le_μc_of_lt_θc hL) le_rfl)).trans_lt μc_lt_θc

end

end OCA

