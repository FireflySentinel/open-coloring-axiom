import OCA.Completion.Legal

/-!
# Including the data of a condition `u` in a condition `k` at the heights of `k` (§6.2, §6.4)

"We will form `q ≤ k` by including the data of `ρ h^ν` at the heights of `k` and closing the color
sets."  For conditions `k, u` of `C_α` with the heights of `u` at most those of `k`,
`glueC k u` lists the nodes of both, keeps the sequences of `k` at the nodes of `k` and those of `u`
at the other nodes, keeps the heights of `k`, and closes the union of the color sets under the
formal operations (1) and the sections at the point codes of the entry (`clColors`).

* `glueC_mem`: `glueC k u ∈ C_α`;
* `glueC_le`: `glueC k u ≤ k` (no height changes, so neither extension rule requires a test);
* `glueC_le_u_at`: the conditions of `glueC k u ≤ u` at a positive stage, except agreement of the
  copies on the new interval and rule (ii), which are the content of §6.4.
-/

namespace OCA

namespace Succ

open Classical

noncomputable section

/-! ## Closure of a color set -/

/-- One closure step: the formal operations (1) and the formal sections at the codes of `x`. -/
def clStep (x : Datum) (S : Set CCode) : Set CCode :=
  S ∪ {G | ∃ F ∈ S, ∃ e : Finset ℕ, e.Nonempty ∧ e ⊂ F.dim ∧ ∃ σ τ : FStem (F.dim \ e),
        Crossing (F.dim \ e) σ.toStem τ.toStem ∧ G = ColorCode.dop F e σ.toStem τ.toStem} ∪
    {G | ∃ F ∈ S, ∃ e : Finset ℕ, e.Nonempty ∧ e ⊂ F.dim ∧ ∃ y ∈ secCodes x e,
        G = ColorCode.sec F e y}

/-- The closure of `S` under (1) and the sections at the codes of `x`. -/
def clColors (x : Datum) (S : Set CCode) : Set CCode := ⋃ n : ℕ, (clStep x)^[n] S

/-- The entry `x` with its colors closed. -/
def closeD (x : Datum) : Datum := ⟨x.listed, x.height, x.seq, clColors x x.colors⟩

theorem subset_clStep (x : Datum) (S : Set CCode) : S ⊆ clStep x S :=
  fun _ h => Or.inl (Or.inl h)

theorem iterate_subset_succ (x : Datum) (S : Set CCode) (n : ℕ) :
    (clStep x)^[n] S ⊆ (clStep x)^[n + 1] S := by
  rw [Function.iterate_succ_apply']
  exact subset_clStep x _

theorem subset_clColors (x : Datum) (S : Set CCode) : S ⊆ clColors x S :=
  fun _F hF => Set.mem_iUnion.2 ⟨0, hF⟩

theorem dop_mem_clColors {x : Datum} {S : Set CCode} {F : CCode} (hF : F ∈ clColors x S)
    {e : Finset ℕ} (he : e.Nonempty) (heF : e ⊂ F.dim) (σ τ : FStem (F.dim \ e))
    (hστ : Crossing (F.dim \ e) σ.toStem τ.toStem) :
    ColorCode.dop F e σ.toStem τ.toStem ∈ clColors x S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inl (Or.inr ⟨F, hn, e, he, heF, σ, τ, hστ, rfl⟩)

theorem sec_mem_clColors {x : Datum} {S : Set CCode} {F : CCode} (hF : F ∈ clColors x S)
    {e : Finset ℕ} (he : e.Nonempty) (heF : e ⊂ F.dim) {y : ℕ → PCode} (hy : y ∈ secCodes x e) :
    ColorCode.sec F e y ∈ clColors x S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hF
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr ⟨F, hn, e, he, heF, y, hy, rfl⟩

theorem clColors_empty (x : Datum) : clColors x ∅ = ∅ := by
  have h : ∀ n : ℕ, (clStep x)^[n] ∅ = ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext G
      simp [clStep]
  simp [clColors, h]

theorem secCodes_countable {x : Datum} (hx : x.codes.Countable) (e : Finset ℕ) :
    (secCodes x e).Countable := by
  have : Countable x.codes := hx.to_subtype
  refine (Set.countable_range (fun g : ↥e → x.codes => fun i : ℕ =>
    if h : i ∈ e then (g ⟨i, h⟩ : PCode) else (⟨∅⟩ : PCode))).mono ?_
  intro y hy
  refine ⟨fun i => ⟨y i, hy.1 i i.2⟩, funext fun i => ?_⟩
  by_cases h : i ∈ e
  · simp [h]
  · simp [h, hy.2 i h]

theorem clStep_countable {x : Datum} (hx : x.codes.Countable) {S : Set CCode} (hS : S.Countable) :
    (clStep x S).Countable := by
  let A : CCode → Set CCode := fun F => ⋃ e ∈ (F.dim.powerset : Set (Finset ℕ)),
    ⋃ σ : FStem (F.dim \ e), ⋃ τ : FStem (F.dim \ e),
      ({ColorCode.dop F e σ.toStem τ.toStem} : Set CCode)
  let B : CCode → Set CCode := fun F => ⋃ e ∈ (F.dim.powerset : Set (Finset ℕ)),
    ColorCode.sec F e '' secCodes x e
  have hA : ∀ F, (A F).Countable := fun F =>
    (F.dim.powerset.countable_toSet).biUnion fun e _ =>
      Set.countable_iUnion fun σ => Set.countable_iUnion fun τ => Set.countable_singleton _
  have hB : ∀ F, (B F).Countable := fun F =>
    (F.dim.powerset.countable_toSet).biUnion fun e _ => (secCodes_countable hx e).image _
  refine (hS.union ((hS.biUnion fun F _ => hA F).mono ?_)).union
    ((hS.biUnion fun F _ => hB F).mono ?_)
  · rintro G ⟨F, hF, e, he, heF, σ, τ, -, rfl⟩
    exact Set.mem_biUnion hF (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_powerset.2 heF.1))
      (Set.mem_iUnion.2 ⟨σ, Set.mem_iUnion.2 ⟨τ, rfl⟩⟩))
  · rintro G ⟨F, hF, e, he, heF, y, hy, rfl⟩
    exact Set.mem_biUnion hF (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_powerset.2 heF.1))
      ⟨y, hy, rfl⟩)

theorem clColors_countable {x : Datum} (hx : x.codes.Countable) {S : Set CCode}
    (hS : S.Countable) : (clColors x S).Countable := by
  refine Set.countable_iUnion fun n => ?_
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact clStep_countable hx ih

/-- A property of colors preserved by the closure. -/
theorem clColors_induction {x : Datum} {S : Set CCode} (P : CCode → Prop) (hS : ∀ F ∈ S, P F)
    (hdop : ∀ F, P F → ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ σ τ : Stem,
      P (ColorCode.dop F e σ τ))
    (hsec : ∀ F, P F → ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ y ∈ secCodes x e,
      P (ColorCode.sec F e y)) :
    ∀ G ∈ clColors x S, P G := by
  intro G hG
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hG
  clear hG
  induction n generalizing G with
  | zero => exact hS G hn
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn
    rcases hn with (hn | ⟨F, hF, e, he, heF, σ, τ, -, rfl⟩) | ⟨F, hF, e, he, heF, y, hy, rfl⟩
    · exact ih G hn
    · exact hdop F (ih F hF) e he heF _ _
    · exact hsec F (ih F hF) e he heF y hy

/-- A closed color set is its own closure. -/
theorem clColors_eq_self {x : Datum} {S : Set CCode}
    (hdop : ∀ F ∈ S, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ σ τ : FStem (F.dim \ e),
      Crossing (F.dim \ e) σ.toStem τ.toStem → ColorCode.dop F e σ.toStem τ.toStem ∈ S)
    (hsec : ∀ F ∈ S, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ y ∈ secCodes x e,
      ColorCode.sec F e y ∈ S) : clColors x S = S := by
  refine Set.Subset.antisymm (fun G hG => ?_) (subset_clColors x S)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hG
  induction n generalizing G with
  | zero => exact hn
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn
    rcases hn with (hn | ⟨F, hF, e, he, heF, σ, τ, hστ, rfl⟩) | ⟨F, hF, e, he, heF, y, hy, rfl⟩
    · exact ih G (Set.mem_iUnion.2 ⟨n, hn⟩) hn
    · exact hdop F (ih F (Set.mem_iUnion.2 ⟨n, hF⟩) hF) e he heF σ τ hστ
    · exact hsec F (ih F (Set.mem_iUnion.2 ⟨n, hF⟩) hF) e he heF y hy

/-! ## Small entries and restrictions -/

theorem datum_empty_small : Datum.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => absurd rfl h,
    fun _ _ _ h => by simp [Datum.empty] at h, fun _ h => absurd h (Set.notMem_empty _)⟩

theorem codes_countable {x : Datum} (hx : x.Small) : x.codes.Countable := by
  refine ((hx.1.prod (Om1.countable_Iio x.height)).image
    fun p : Node × Om1 => (x.seq p.1 p.2).getD ⟨∅⟩).mono ?_
  rintro y ⟨t, ξ, hy⟩
  have h := hx.2.2.1 t ξ (by rw [hy]; exact Option.some_ne_none y)
  exact ⟨(t, ξ), ⟨h.1, h.2⟩, by simp [hy]⟩

theorem restrict_apply_lt (p : Cond) {α ξ : Th} (h : ξ < α) : p.restrict α ξ = p ξ := by
  unfold Cond.restrict
  rw [ite_eq_left h]

theorem restrict_apply_not_lt (p : Cond) {α ξ : Th} (h : ¬ ξ < α) :
    p.restrict α ξ = Datum.empty := by
  unfold Cond.restrict
  rw [ite_eq_right h]

theorem restrict_restrict_le (p : Cond) {a b : Th} (h : b ≤ a) :
    (p.restrict a).restrict b = p.restrict b := by
  funext ξ
  unfold Cond.restrict
  by_cases hb : ξ < b
  · simp [hb, lt_of_lt_of_le hb h]
  · simp [hb]

/-- A small condition whose entries below `η` are legal restricts to a condition of `C_η`. -/
theorem restrict_mem_of_legal {p : Cond} (hp : p.Small) {η : Th}
    (hleg : ∀ η' : Th, η' < η → p.restrict η' ∈ (spec η').legal (p η')) :
    p.restrict η ∈ Cs (η : WithTop Th) := by
  refine ⟨⟨hp.1.mono fun ξ hξ => ?_, fun ξ => ?_⟩, fun η' hη' => ?_, fun η' hη' => ?_⟩
  · by_contra hξp
    apply hξ
    show p.restrict η ξ = Datum.empty
    unfold Cond.restrict
    split_ifs
    · by_contra h
      exact hξp h
    · rfl
  · show (p.restrict η ξ).Small
    unfold Cond.restrict
    split_ifs
    · exact hp.2 ξ
    · exact datum_empty_small
  · exact restrict_apply_not_lt p fun h => hη' (Th.coe_lt_coe.2 h)
  · have hη'' := Th.coe_lt_coe.1 hη'
    rw [restrict_restrict_le p hη''.le, restrict_apply_lt p hη'']
    exact hleg η' hη''

/-! ## Including the data of `y` in `x` -/

/-- `x` together with the nodes of `y` not listed in `x` (with their sequences) and the colors of
`y`, at the height of `x`. -/
def glueD (x y : Datum) : Datum :=
  ⟨x.listed ∪ y.listed, x.height, fun t ξ => if t ∈ x.listed then x.seq t ξ else y.seq t ξ,
    x.colors ∪ y.colors⟩

/-- `k` with the data of `u` included at the heights of `k`, the color sets closed. -/
def glueC (k u : Cond) : Cond := fun γ => closeD (glueD (k γ) (u γ))

theorem glueC_apply (k u : Cond) (γ : Th) : glueC k u γ = closeD (glueD (k γ) (u γ)) := rfl

@[simp] theorem closeD_listed (x : Datum) : (closeD x).listed = x.listed := rfl
@[simp] theorem closeD_height (x : Datum) : (closeD x).height = x.height := rfl
@[simp] theorem closeD_seq (x : Datum) : (closeD x).seq = x.seq := rfl
@[simp] theorem closeD_colors (x : Datum) : (closeD x).colors = clColors x x.colors := rfl
@[simp] theorem glueD_listed (x y : Datum) : (glueD x y).listed = x.listed ∪ y.listed := rfl
@[simp] theorem glueD_height (x y : Datum) : (glueD x y).height = x.height := rfl
@[simp] theorem glueD_colors (x y : Datum) : (glueD x y).colors = x.colors ∪ y.colors := rfl
theorem glueD_seq (x y : Datum) (t : Node) (ξ : Om1) :
    (glueD x y).seq t ξ = if t ∈ x.listed then x.seq t ξ else y.seq t ξ := rfl

theorem glueD_seq_of_mem {x y : Datum} {t : Node} (ht : t ∈ x.listed) (ξ : Om1) :
    (glueD x y).seq t ξ = x.seq t ξ := ite_eq_left ht

theorem glueD_seq_of_not_mem {x y : Datum} {t : Node} (ht : t ∉ x.listed) (ξ : Om1) :
    (glueD x y).seq t ξ = y.seq t ξ := ite_eq_right ht

theorem codes_closeD (x : Datum) : (closeD x).codes = x.codes := rfl

theorem secCodes_closeD (x : Datum) (e : Finset ℕ) : secCodes (closeD x) e = secCodes x e := rfl

theorem closeD_empty : closeD Datum.empty = Datum.empty := by
  show (⟨∅, Om1.zero, fun _ _ => none, clColors Datum.empty ∅⟩ : Datum) = Datum.empty
  rw [clColors_empty]
  rfl

theorem glueD_empty : glueD Datum.empty Datum.empty = Datum.empty := by
  simp [glueD, Datum.empty]

theorem glueC_of_empty {k u : Cond} {γ : Th} (hk : k γ = Datum.empty) (hu : u γ = Datum.empty) :
    glueC k u γ = Datum.empty := by
  rw [glueC_apply, hk, hu, glueD_empty, closeD_empty]

theorem codes_glueD_subset (x y : Datum) : (glueD x y).codes ⊆ x.codes ∪ y.codes := by
  rintro c ⟨t, ξ, h⟩
  rw [glueD_seq] at h
  split_ifs at h
  · exact Or.inl ⟨t, ξ, h⟩
  · exact Or.inr ⟨t, ξ, h⟩

theorem small_glueD {x y : Datum} (hx : x.Small) (hy : y.Small) (hh : y.height ≤ x.height) :
    (glueD x y).Small := by
  refine ⟨hx.1.union hy.1, hx.2.1.union hy.2.1, fun t ξ h => ?_, fun t ξ c h => ?_,
    fun F hF => ?_⟩
  · rw [glueD_seq] at h
    split_ifs at h with ht
    · exact ⟨Or.inl ht, (hx.2.2.1 t ξ h).2⟩
    · obtain ⟨h1, h2⟩ := hy.2.2.1 t ξ h
      exact ⟨Or.inr h1, lt_of_lt_of_le h2 hh⟩
  · rw [glueD_seq] at h
    split_ifs at h
    · exact hx.2.2.2.1 t ξ c h
    · exact hy.2.2.2.1 t ξ c h
  · rcases hF with hF | hF
    · exact hx.2.2.2.2 F hF
    · exact hy.2.2.2.2 F hF

theorem codes_props_of_small {x : Datum} (hx : x.Small) {c : PCode} (hc : c ∈ x.codes) :
    c.Ctbl ∧ ∀ w ∈ c.words, w.Fin := by
  obtain ⟨t, ξ, h⟩ := hc
  exact hx.2.2.2.1 t ξ c h

theorem small_closeD {x : Datum} (hx : x.Small) : (closeD x).Small := by
  refine ⟨hx.1, clColors_countable (codes_countable hx) hx.2.1, hx.2.2.1, hx.2.2.2.1, ?_⟩
  refine clColors_induction (fun G => G.Ctbl ∧ ∀ w ∈ G.words, w.Fin) hx.2.2.2.2
    (fun F hF e _ _ σ τ => hF) (fun F hF e _ _ c hc => ⟨⟨hF.1, fun i => ?_⟩, ?_⟩)
  · by_cases hi : i ∈ e
    · exact (codes_props_of_small hx (hc.1 i hi)).1
    · rw [hc.2 i hi]
      exact Set.countable_empty
  · rintro w (hw | hw)
    · exact hF.2 w hw
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      by_cases he : i ∈ e
      · exact (codes_props_of_small hx (hc.1 i he)).2 w hi
      · rw [hc.2 i he] at hi
        obtain ⟨n, b, hnb⟩ := hi
        exact absurd hnb (Set.notMem_empty _)

/-! ## Legality -/

/-- The datum facts of a legal entry at a positive stage. -/
structure PosFacts (γ : Th) (x : Datum) : Prop where
  small : x.Small
  listed : x.listed ⊆ (spec γ).nodes
  codes : ∀ t ξ c, x.seq t ξ = some c → c.nodes ⊆ t.pred
  colors : ∀ F ∈ x.colors, F.dim.Nonempty ∧ F.nodes ⊆ nodesBelow spec γ
  dop : ∀ F ∈ x.colors, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ σ τ : FStem (F.dim \ e),
    Crossing (F.dim \ e) σ.toStem τ.toStem → ColorCode.dop F e σ.toStem τ.toStem ∈ x.colors
  sec : ∀ F ∈ x.colors, ∀ e : Finset ℕ, e.Nonempty → e ⊂ F.dim → ∀ y ∈ secCodes x e,
    ColorCode.sec F e y ∈ x.colors

theorem posFacts_of_legal {γ : Th} (h0 : ¬ γ.IsZero) {p : Cond} {x : Datum}
    (h : p ∈ (spec γ).legal x) : PosFacts γ x := by
  rw [spec_legal_pos h0] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem legal_of_posFacts {γ : Th} (h0 : ¬ γ.IsZero) {p : Cond} (hp : p ∈ Cs (γ : WithTop Th))
    {x : Datum} (h : PosFacts γ x) : p ∈ (spec γ).legal x := by
  rw [spec_legal_pos h0]
  exact ⟨hp, h.small, h.listed, h.codes, h.colors, h.dop, h.sec⟩

theorem empty_of_legal_zero {γ : Th} (h0 : γ.IsZero) {p : Cond} {x : Datum}
    (h : p ∈ (spec γ).legal x) : x = Datum.empty := by
  rw [spec_legal, ite_eq_left h0] at h
  exact h.2

theorem legal_zero {γ : Th} (h0 : γ.IsZero) {p : Cond} (hp : p ∈ Cs (γ : WithTop Th)) :
    p ∈ (spec γ).legal Datum.empty := by
  rw [spec_legal, ite_eq_left h0]
  exact ⟨hp, rfl⟩

theorem posFacts_closeD_glueD {γ : Th} {x y : Datum} (hx : PosFacts γ x) (hy : PosFacts γ y)
    (hh : y.height ≤ x.height) : PosFacts γ (closeD (glueD x y)) := by
  have hs := small_glueD hx.small hy.small hh
  have hcodes : ∀ t ξ c, (glueD x y).seq t ξ = some c → c.nodes ⊆ t.pred := by
    intro t ξ c h
    rw [glueD_seq] at h
    split_ifs at h
    · exact hx.codes t ξ c h
    · exact hy.codes t ξ c h
  have hcodeD : ∀ c ∈ (glueD x y).codes, c.nodes ⊆ nodesBelow spec γ := by
    rintro c ⟨t, ξ, h⟩
    have ht : t ∈ (glueD x y).listed := (hs.2.2.1 t ξ (by rw [h]; exact Option.some_ne_none c)).1
    have htD : t ∈ (spec γ).nodes := by
      rcases ht with ht | ht
      · exact hx.listed ht
      · exact hy.listed ht
    exact (hcodes t ξ c h).trans (pred_subset_of_mem_spec_nodes htD)
  refine ⟨small_closeD hs, Set.union_subset hx.listed hy.listed, hcodes, ?_, ?_, ?_⟩
  · refine clColors_induction (fun G => G.dim.Nonempty ∧ G.nodes ⊆ nodesBelow spec γ)
      (fun F hF => ?_) (fun F hF e he _ σ τ => ⟨he, hF.2⟩)
      (fun F hF e _ heF c hc => ⟨?_, ?_⟩)
    · rcases hF with hF | hF
      · exact hx.colors F hF
      · exact hy.colors F hF
    · show (F.dim \ e).Nonempty
      rw [Finset.sdiff_nonempty]
      exact heF.2
    · intro n hn
      obtain ⟨w, hw, hnw⟩ := Set.mem_iUnion₂.1 hn
      rcases hw with hw | hw
      · exact hF.2 (Set.mem_iUnion₂.2 ⟨w, hw, hnw⟩)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
        by_cases he : i ∈ e
        · exact hcodeD (c i) (hc.1 i he) (Set.mem_iUnion₂.2 ⟨w, hi, hnw⟩)
        · rw [hc.2 i he] at hi
          obtain ⟨n', b, hnb⟩ := hi
          exact absurd hnb (Set.notMem_empty _)
  · intro F hF e he heF σ τ hστ
    exact dop_mem_clColors hF he heF σ τ hστ
  · intro F hF e he heF c hc
    exact sec_mem_clColors hF he heF hc

/-- `glueC k u` is a condition of `C_α` when the heights of `u` are at most those of `k`. -/
theorem glueC_mem {α : WithTop Th} {k u : Cond} (hk : k ∈ Cs α) (hu : u ∈ Cs α)
    (hh : ∀ γ : Th, (u γ).height ≤ (k γ).height) : glueC k u ∈ Cs α := by
  have hsupp : (glueC k u).supp ⊆ k.supp ∪ u.supp := by
    intro γ hγ
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    exact hγ (glueC_of_empty (not_not.1 hc.1) (not_not.1 hc.2))
  have hS : (glueC k u).Small :=
    ⟨(hk.1.1.union hu.1.1).mono hsupp, fun γ =>
      small_closeD (small_glueD (hk.1.2 γ) (hu.1.2 γ) (hh γ))⟩
  refine ⟨hS, fun η hη => glueC_of_empty (hk.2.1 η hη) (hu.2.1 η hη), ?_⟩
  intro η
  induction η using WellFoundedLT.induction with
  | _ η ih =>
    intro hη
    have hres : (glueC k u).restrict η ∈ Cs (η : WithTop Th) :=
      restrict_mem_of_legal hS fun η' hη' =>
        ih η' hη' (lt_trans (Th.coe_lt_coe.2 hη') hη)
    by_cases h0 : η.IsZero
    · rw [glueC_of_empty (empty_of_legal_zero h0 (hk.2.2 η hη))
        (empty_of_legal_zero h0 (hu.2.2 η hη))]
      exact legal_zero h0 hres
    · exact legal_of_posFacts h0 hres (posFacts_closeD_glueD
        (posFacts_of_legal h0 (hk.2.2 η hη)) (posFacts_of_legal h0 (hu.2.2 η hη)) (hh η))

/-! ## The order -/

theorem posRules_closeD (γ : Th) (x' x : Datum) :
    posRules spec γ (closeD x') x = posRules spec γ x' x := rfl

/-- `glueC k u ≤ k`: the heights do not change, so neither extension rule requires a test. -/
theorem glueC_rle {α : WithTop Th} {k u : Cond} (hk : k ∈ Cs α) (hu : u ∈ Cs α)
    (hh : ∀ γ : Th, (u γ).height ≤ (k γ).height) : Rle spec α (glueC k u) k := by
  have hq := glueC_mem hk hu hh
  intro γ hγ
  have hres : (glueC k u).restrict γ ∈ Cs (γ : WithTop Th) :=
    restrict_mem_of_legal hq.1 fun η' hη' => hq.2.2 η' (lt_trans (Th.coe_lt_coe.2 hη') hγ)
  rw [spec_le]
  split_ifs with h0
  · exact hres
  · have hkf := posFacts_of_legal h0 (hk.2.2 γ hγ)
    refine ⟨hres, Set.subset_union_left, le_rfl, fun t ht ξ _ => glueD_seq_of_mem ht ξ,
      (Set.subset_union_left).trans (subset_clColors _ _), fun t _ t' _ _ ξ h1 h2 =>
        absurd h1 (not_le.2 h2), ?_⟩
    refine forces_iInf.2 fun F => forces_iInf.2 fun hF => forces_iInf.2 fun ts =>
      forces_iInf.2 fun ξs => forces_iInf.2 fun hN => ?_
    exfalso
    obtain ⟨i, hi⟩ := (hkf.colors F hF).1
    obtain ⟨-, h1, h2, -⟩ := hN.1 i hi
    exact absurd h1 (not_le.2 h2)

theorem glueC_le {α : WithTop Th} {k u : Cond} (hk : k ∈ Cs α) (hu : u ∈ Cs α)
    (hh : ∀ γ : Th, (u γ).height ≤ (k γ).height) : Cle α (glueC k u) k :=
  ⟨glueC_mem hk hu hh, hk, Relation.ReflTransGen.single (glueC_rle hk hu hh)⟩

/-- The conditions of `glueC k u ≤ u` at a positive stage `γ`, given agreement of the sequences
below the height of `u`, agreement of the copies listed in `u` on the new interval and rule (ii). -/
theorem glueC_le_u_at {α : WithTop Th} {k u : Cond} (hk : k ∈ Cs α) (hu : u ∈ Cs α)
    (hh : ∀ γ : Th, (u γ).height ≤ (k γ).height) {γ : Th} (hγ : (γ : WithTop Th) < α)
    (h0 : ¬ γ.IsZero)
    (hseq : ∀ t ∈ (u γ).listed, t ∈ (k γ).listed → ∀ ξ < (u γ).height,
      (k γ).seq t ξ = (u γ).seq t ξ)
    (hcop : ∀ t ∈ (u γ).listed, ∀ t' ∈ (u γ).listed, t.pred = t'.pred → ∀ ξ,
      (u γ).height ≤ ξ → ξ < (k γ).height →
        (glueD (k γ) (u γ)).seq t ξ = (glueD (k γ) (u γ)).seq t' ξ)
    (hrules : ∀ hp : (glueC k u).restrict γ ∈ Cs (γ : WithTop Th),
      (⟨(glueC k u).restrict γ, hp⟩ : C (γ : WithTop Th)) ⊩
        posRules spec γ (glueD (k γ) (u γ)) (u γ)) :
    (glueC k u).restrict γ ∈ (spec γ).le (glueC k u γ) (u γ) := by
  have hq := glueC_mem hk hu hh
  have hres : (glueC k u).restrict γ ∈ Cs (γ : WithTop Th) :=
    restrict_mem_of_legal hq.1 fun η' hη' => hq.2.2 η' (lt_trans (Th.coe_lt_coe.2 hη') hγ)
  rw [spec_le_pos h0]
  refine ⟨hres, Set.subset_union_right, hh γ, fun t ht ξ hξ => ?_,
    (Set.subset_union_right).trans (subset_clColors _ _), hcop, hrules hres⟩
  show (glueD (k γ) (u γ)).seq t ξ = (u γ).seq t ξ
  rw [glueD_seq]
  split_ifs with htk
  · exact hseq t ht htk ξ hξ
  · rfl

end

end Succ

end OCA
