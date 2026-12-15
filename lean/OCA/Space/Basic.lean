module

public import Mathlib

@[expose] public section

/-!
# The space `Z = 3^ω`, the open graph `G`, colors, and the operations of §2

Points of `Z^d` (`d : Finset ℕ`) are represented by `Zω = ℕ → Z`; only coordinates in `d` matter,
and sets on `d` are required to be `d`-cylindrical.  The value `2` is read as "undefined".
-/

namespace OCA

/-- `Z = 3^ω`. -/
abbrev Z := ℕ → Fin 3

/-- The open graph `G`: `x G y` iff some coordinate has values `{0,1}`. -/
def GAdj (x y : Z) : Prop := ∃ n, (x n = 0 ∧ y n = 1) ∨ (x n = 1 ∧ y n = 0)

/-- Points of finite powers `Z^d`. -/
abbrev Zω := ℕ → Z

/-- `G^d`: adjacency in every coordinate of `d`. -/
def GAdjOn (d : Finset ℕ) (x y : Zω) : Prop := ∀ i ∈ d, GAdj (x i) (y i)

def AgreeOn (d : Finset ℕ) (x y : Zω) : Prop := ∀ i ∈ d, x i = y i

/-- `F` only depends on the coordinates in `d`. -/
def IsCyl (d : Finset ℕ) (F : Set Zω) : Prop := ∀ x y, AgreeOn d x y → x ∈ F → y ∈ F

def IndepOn (d : Finset ℕ) (F : Set Zω) : Prop := ∀ x ∈ F, ∀ y ∈ F, ¬ GAdjOn d x y

/-- A color on `d`: a closed `G^d`-independent set (`d`-cylindrical). -/
def IsColor (d : Finset ℕ) (F : Set Zω) : Prop := IsClosed F ∧ IsCyl d F ∧ IndepOn d F

/-- Finite stems, one per coordinate. -/
abbrev Stem := ℕ → List (Fin 3)

/-- The basic clopen box determined by a stem on the coordinates in `d`. -/
def boxSet (d : Finset ℕ) (σ : Stem) : Set Zω :=
  {x | ∀ i ∈ d, ∀ k (h : k < (σ i).length), x i k = (σ i).get ⟨k, h⟩}

/-- Two boxes that cross everywhere: in every coordinate of `d` the stems disagree as `{0,1}` at a
common position.  Then every point of one box is `G^d`-adjacent to every point of the other. -/
def Crossing (d : Finset ℕ) (σ τ : Stem) : Prop :=
  ∀ i ∈ d, ∃ k, ∃ h₁ : k < (σ i).length, ∃ h₂ : k < (τ i).length,
    ((σ i).get ⟨k, h₁⟩ = 0 ∧ (τ i).get ⟨k, h₂⟩ = 1) ∨ ((σ i).get ⟨k, h₁⟩ = 1 ∧ (τ i).get ⟨k, h₂⟩ = 0)

/-- `x` on `e`, `z` elsewhere. -/
def merge (e : Finset ℕ) (x z : Zω) : Zω := fun i => if i ∈ e then x i else z i

/-- The projection in (1): `D_{e,U,V}(F)`. -/
def Dop (d e : Finset ℕ) (σ τ : Stem) (F : Set Zω) : Set Zω :=
  {x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) σ} ∩
  {x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) τ}

/-- The section `F[y]` at `y` on the coordinates `e`. -/
def Sec (e : Finset ℕ) (y : Zω) (F : Set Zω) : Set Zω := {z | merge e y z ∈ F}

/-- Level-`n` restriction of a point on the coordinates `d`. -/
def restr (d : Finset ℕ) (n : ℕ) (x : Zω) : Stem :=
  fun i => if i ∈ d then List.ofFn (fun k : Fin n => x i k) else []

/-- The closed set of a (not necessarily prefix-closed) set of level stems. -/
def treeSet (d : Finset ℕ) (T : Set Stem) : Set Zω := {x | ∀ n, restr d n x ∈ T}

/-! ## Topology

`Fin 3` carries Mathlib's discrete topology (`⊥`); `Z = ℕ → Fin 3` and `Zω = ℕ → Z` carry the
product topologies (Mathlib's `Pi.topologicalSpace`).  Both are compact Hausdorff. -/

example : DiscreteTopology (Fin 3) := inferInstance
example : (inferInstance : TopologicalSpace Zω) = Pi.topologicalSpace := rfl
example : CompactSpace Zω := inferInstance
example : T2Space Zω := inferInstance

theorem continuous_coord (i k : ℕ) : Continuous fun x : Zω => x i k :=
  (continuous_apply k).comp (continuous_apply i)

/-! ## `merge` -/

theorem merge_apply_of_mem {e : Finset ℕ} {x z : Zω} {i : ℕ} (hi : i ∈ e) :
    merge e x z i = x i := ite_eq_left hi

theorem merge_apply_of_notMem {e : Finset ℕ} {x z : Zω} {i : ℕ} (hi : i ∉ e) :
    merge e x z i = z i := ite_eq_right hi

theorem continuous_merge_left (e : Finset ℕ) (z : Zω) : Continuous fun x : Zω => merge e x z := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ e
  · have h : (fun x : Zω => merge e x z i) = fun x => x i := funext fun x => merge_apply_of_mem hi
    rw [h]; exact continuous_apply i
  · have h : (fun x : Zω => merge e x z i) = fun _ => z i :=
      funext fun x => merge_apply_of_notMem hi
    rw [h]; exact continuous_const

theorem continuous_merge_right (e : Finset ℕ) (x : Zω) : Continuous fun z : Zω => merge e x z := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ e
  · have h : (fun z : Zω => merge e x z i) = fun _ => x i := funext fun z => merge_apply_of_mem hi
    rw [h]; exact continuous_const
  · have h : (fun z : Zω => merge e x z i) = fun z => z i :=
      funext fun z => merge_apply_of_notMem hi
    rw [h]; exact continuous_apply i

theorem merge_congr_left {e : Finset ℕ} {x x' : Zω} (h : AgreeOn e x x') (z : Zω) :
    merge e x z = merge e x' z := by
  funext i
  by_cases hi : i ∈ e
  · rw [merge_apply_of_mem hi, merge_apply_of_mem hi, h i hi]
  · rw [merge_apply_of_notMem hi, merge_apply_of_notMem hi]

theorem agreeOn_of_merge_eq {e : Finset ℕ} {x x' z : Zω} (h : merge e x z = merge e x' z) :
    AgreeOn e x x' := fun i hi => by
  have h' := congrFun h i
  rwa [merge_apply_of_mem hi, merge_apply_of_mem hi] at h'

theorem agreeOn_merge_left (e : Finset ℕ) (x z : Zω) : AgreeOn e x (merge e x z) :=
  fun _ hi => (merge_apply_of_mem hi).symm

/-! ## Basic boxes -/

theorem isClopen_boxSet (d : Finset ℕ) (σ : Stem) : IsClopen (boxSet d σ) := by
  have h : boxSet d σ = ⋂ i ∈ d, ⋂ k : Fin (σ i).length, {x : Zω | x i k = (σ i).get k} := by
    ext x
    simp only [boxSet, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i hi k
      exact h i hi k k.2
    · intro h i hi k hk
      exact h i hi ⟨k, hk⟩
  rw [h]
  refine isClopen_biInter_finset fun i _ => isClopen_iInter_of_finite fun k => ?_
  exact (isClopen_discrete {(σ i).get k}).preimage (continuous_coord i k)

theorem isCyl_boxSet (d : Finset ℕ) (σ : Stem) : IsCyl d (boxSet d σ) := by
  intro x y hxy hx i hi k hk
  rw [← hxy i hi]
  exact hx i hi k hk

/-- Boxes that cross everywhere: every point of one is `G^d`-adjacent to every point of the
other. -/
theorem Crossing.gAdjOn {d : Finset ℕ} {σ τ : Stem} (h : Crossing d σ τ) {x y : Zω}
    (hx : x ∈ boxSet d σ) (hy : y ∈ boxSet d τ) : GAdjOn d x y := by
  intro i hi
  obtain ⟨k, h₁, h₂, hk⟩ := h i hi
  refine ⟨k, ?_⟩
  rw [hx i hi k h₁, hy i hi k h₂]
  exact hk

/-! ## Level restrictions -/

theorem restr_of_mem {d : Finset ℕ} {n : ℕ} {x : Zω} {i : ℕ} (hi : i ∈ d) :
    restr d n x i = List.ofFn (fun k : Fin n => x i k) := ite_eq_left hi

theorem length_restr {d : Finset ℕ} {n : ℕ} {x : Zω} {i : ℕ} (hi : i ∈ d) :
    (restr d n x i).length = n := by
  rw [restr_of_mem hi, List.length_ofFn]

theorem restr_get {d : Finset ℕ} {n : ℕ} {x : Zω} {i k : ℕ} (hi : i ∈ d)
    (h : k < (restr d n x i).length) : (restr d n x i).get ⟨k, h⟩ = x i k := by
  simp only [restr_of_mem hi, List.get_eq_getElem, List.getElem_ofFn]

theorem restr_congr {d : Finset ℕ} {n : ℕ} {x y : Zω} (h : ∀ i ∈ d, ∀ k < n, x i k = y i k) :
    restr d n x = restr d n y := by
  funext i
  by_cases hi : i ∈ d
  · rw [restr_of_mem hi, restr_of_mem hi]
    exact congrArg List.ofFn (funext fun k => h i hi k k.2)
  · show (if i ∈ d then _ else []) = (if i ∈ d then _ else [])
    rw [ite_eq_right hi, ite_eq_right hi]

/-- Equal restrictions (possibly at different levels) agree below the first level. -/
theorem agree_of_restr_eq {d : Finset ℕ} {n m : ℕ} {x y : Zω} (h : restr d n x = restr d m y) :
    ∀ i ∈ d, ∀ k < n, x i k = y i k := by
  intro i hi k hk
  have h' := congrArg (fun s : Stem => (s i)[k]?) h
  simp only [restr_of_mem hi, List.getElem?_ofFn] at h'
  by_cases hm : k < m
  · simpa [hk, hm] using h'
  · simp [hk, hm] at h'

theorem mem_boxSet_restr {d : Finset ℕ} {n : ℕ} {x y : Zω} :
    y ∈ boxSet d (restr d n x) ↔ ∀ i ∈ d, ∀ k < n, y i k = x i k := by
  constructor
  · intro h i hi k hk
    have hk' : k < (restr d n x i).length := by rw [length_restr hi]; exact hk
    rw [h i hi k hk', restr_get hi]
  · intro h i hi k hk
    rw [restr_get hi]
    exact h i hi k (by rw [length_restr hi] at hk; exact hk)

theorem mem_boxSet_restr_self (d : Finset ℕ) (n : ℕ) (x : Zω) : x ∈ boxSet d (restr d n x) :=
  mem_boxSet_restr.2 fun _ _ _ _ => rfl

/-! ## Non-independence is witnessed by a pair of crossing boxes -/

theorem exists_crossing_of_gAdjOn {d : Finset ℕ} {x y : Zω} (h : GAdjOn d x y) :
    ∃ σ τ, Crossing d σ τ ∧ x ∈ boxSet d σ ∧ y ∈ boxSet d τ := by
  have h' : ∀ i ∈ d, ∃ k, (x i k = 0 ∧ y i k = 1) ∨ (x i k = 1 ∧ y i k = 0) := h
  choose! n hn using h'
  refine ⟨restr d (d.sup n + 1) x, restr d (d.sup n + 1) y, fun i hi => ?_,
    mem_boxSet_restr_self _ _ _, mem_boxSet_restr_self _ _ _⟩
  have hlt : n i < d.sup n + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := n) hi)
  refine ⟨n i, by rw [length_restr hi]; exact hlt, by rw [length_restr hi]; exact hlt, ?_⟩
  rw [restr_get hi, restr_get hi]
  exact hn i hi

/-- Non-independence is witnessed by two everywhere-crossing boxes both meeting `F`
(no cylindricity of `F` is needed). -/
theorem not_indepOn_iff {d : Finset ℕ} {F : Set Zω} :
    ¬ IndepOn d F ↔
      ∃ σ τ, Crossing d σ τ ∧ (F ∩ boxSet d σ).Nonempty ∧ (F ∩ boxSet d τ).Nonempty := by
  constructor
  · intro h
    simp only [IndepOn] at h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    obtain ⟨σ, τ, hc, hxσ, hyτ⟩ := exists_crossing_of_gAdjOn hxy
    exact ⟨σ, τ, hc, ⟨x, hx, hxσ⟩, ⟨y, hy, hyτ⟩⟩
  · rintro ⟨σ, τ, hc, ⟨x, hx, hxσ⟩, ⟨y, hy, hyτ⟩⟩ hI
    exact hI x hx y hy (hc.gAdjOn hxσ hyτ)

/-! ## Closures -/

theorem IndepOn.closure {d : Finset ℕ} {F : Set Zω} (h : IndepOn d F) :
    IndepOn d (closure F) := by
  intro x hx y hy hxy
  obtain ⟨σ, τ, hc, hxσ, hyτ⟩ := exists_crossing_of_gAdjOn hxy
  obtain ⟨x', hx'σ, hx'⟩ := mem_closure_iff.1 hx _ (isClopen_boxSet d σ).isOpen hxσ
  obtain ⟨y', hy'τ, hy'⟩ := mem_closure_iff.1 hy _ (isClopen_boxSet d τ).isOpen hyτ
  exact h x' hx' y' hy' (hc.gAdjOn hx'σ hy'τ)

theorem IsCyl.closure {d : Finset ℕ} {F : Set Zω} (h : IsCyl d F) : IsCyl d (closure F) := by
  intro x y hxy hx
  have hmap : Set.MapsTo (fun z => merge d z y) F F :=
    fun z hz => h z _ (agreeOn_merge_left d z y) hz
  have hy : merge d x y = y := by
    funext i
    by_cases hi : i ∈ d
    · rw [merge_apply_of_mem hi]; exact hxy i hi
    · rw [merge_apply_of_notMem hi]
  have := map_mem_closure (continuous_merge_left d y) hx hmap
  rwa [hy] at this

/-- The closure of an independent cylindrical set is a color. -/
theorem isColor_closure {d : Finset ℕ} {F : Set Zω} (hc : IsCyl d F) (hi : IndepOn d F) :
    IsColor d (closure F) :=
  ⟨isClosed_closure, hc.closure, hi.closure⟩

/-! ## The operation (1) and sections -/

/-- The `e`-saturation of a compact set is closed. -/
theorem isClosed_saturate {e : Finset ℕ} {K : Set Zω} (hK : IsCompact K) :
    IsClosed {x | ∃ z ∈ K, AgreeOn e z x} := by
  have hp : Continuous fun x : Zω => merge e x 0 := continuous_merge_left e 0
  have key : {x | ∃ z ∈ K, AgreeOn e z x} =
      (fun x : Zω => merge e x 0) ⁻¹' ((fun x : Zω => merge e x 0) '' K) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, merge_congr_left hzx 0⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, agreeOn_of_merge_eq hzx⟩
  rw [key]
  exact (hK.image hp).isClosed.preimage hp

theorem isClosed_Dop_half {d e : Finset ℕ} {σ : Stem} {F : Set Zω} (hF : IsClosed F) :
    IsClosed {x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) σ} := by
  have h : {x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) σ} =
      {x | ∃ z ∈ F ∩ boxSet (d \ e) σ, AgreeOn e z x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨z, hz, ha, hb⟩
      exact ⟨z, ⟨hz, hb⟩, ha⟩
    · rintro ⟨z, ⟨hz, hb⟩, ha⟩
      exact ⟨z, hz, ha, hb⟩
  rw [h]
  exact isClosed_saturate (hF.inter (isClopen_boxSet _ _).isClosed).isCompact

/-- (1) gives a color on `e`.  No hypothesis on `e` is needed (`e = ∅`, `e = d`, even `e ⊄ d`
are allowed); closedness comes from compactness. -/
theorem isColor_Dop {d e : Finset ℕ} {σ τ : Stem} {F : Set Zω} (hF : IsColor d F)
    (hc : Crossing (d \ e) σ τ) : IsColor e (Dop d e σ τ F) := by
  obtain ⟨hcl, -, hind⟩ := hF
  refine ⟨(isClosed_Dop_half hcl).inter (isClosed_Dop_half hcl), ?_, ?_⟩
  · rintro x y hxy ⟨⟨z₁, hz₁, ha₁, hb₁⟩, ⟨z₂, hz₂, ha₂, hb₂⟩⟩
    exact ⟨⟨z₁, hz₁, fun i hi => (ha₁ i hi).trans (hxy i hi), hb₁⟩,
      ⟨z₂, hz₂, fun i hi => (ha₂ i hi).trans (hxy i hi), hb₂⟩⟩
  · rintro x ⟨⟨z₁, hz₁, ha₁, hb₁⟩, -⟩ y ⟨-, ⟨z₂, hz₂, ha₂, hb₂⟩⟩ hxy
    refine hind z₁ hz₁ z₂ hz₂ fun i hi => ?_
    by_cases hie : i ∈ e
    · rw [ha₁ i hie, ha₂ i hie]
      exact hxy i hie
    · exact hc.gAdjOn hb₁ hb₂ i (Finset.mem_sdiff.2 ⟨hi, hie⟩)

/-- A point `y` avoiding all the sets (1) has an independent section; the section is a color on
`d \ e`.  No hypothesis on `e` is needed. -/
theorem isColor_Sec {d e : Finset ℕ} {y : Zω} {F : Set Zω} (hF : IsColor d F)
    (hy : ∀ σ τ, Crossing (d \ e) σ τ → y ∉ Dop d e σ τ F) : IsColor (d \ e) (Sec e y F) := by
  obtain ⟨hcl, hcyl, hind⟩ := hF
  refine ⟨hcl.preimage (continuous_merge_right e y), ?_, ?_⟩
  · intro z z' hzz' hz
    refine hcyl _ _ (fun i hi => ?_) hz
    by_cases hie : i ∈ e
    · rw [merge_apply_of_mem hie, merge_apply_of_mem hie]
    · rw [merge_apply_of_notMem hie, merge_apply_of_notMem hie]
      exact hzz' i (Finset.mem_sdiff.2 ⟨hi, hie⟩)
  · intro z₁ hz₁ z₂ hz₂ hzz
    obtain ⟨σ, τ, hc, h₁, h₂⟩ := exists_crossing_of_gAdjOn hzz
    have hbox : ∀ {ρ : Stem} {z : Zω}, z ∈ boxSet (d \ e) ρ → merge e y z ∈ boxSet (d \ e) ρ :=
      fun {ρ z} hz => isCyl_boxSet _ _ z _
        (fun i hi => (merge_apply_of_notMem (Finset.mem_sdiff.1 hi).2).symm) hz
    exact hy σ τ hc
      ⟨⟨merge e y z₁, hz₁, fun i hi => merge_apply_of_mem hi, hbox h₁⟩,
        ⟨merge e y z₂, hz₂, fun i hi => merge_apply_of_mem hi, hbox h₂⟩⟩

/-! ## Trees and König -/

theorem isOpen_restr_mem (d : Finset ℕ) (n : ℕ) (T : Set Stem) :
    IsOpen {x : Zω | restr d n x ∈ T} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨boxSet d (restr d n x), fun y hy => ?_, (isClopen_boxSet _ _).isOpen,
      mem_boxSet_restr_self _ _ _⟩
  have h : restr d n y = restr d n x := restr_congr (mem_boxSet_restr.1 hy)
  show restr d n y ∈ T
  rw [h]
  exact hx

theorem isClosed_restr_mem (d : Finset ℕ) (n : ℕ) (T : Set Stem) :
    IsClosed {x : Zω | restr d n x ∈ T} := by
  rw [← isOpen_compl_iff]
  exact isOpen_restr_mem d n Tᶜ

theorem isClosed_treeSet (d : Finset ℕ) (T : Set Stem) : IsClosed (treeSet d T) := by
  have h : treeSet d T = ⋂ n, {x : Zω | restr d n x ∈ T} := by
    ext x
    simp [treeSet]
  rw [h]
  exact isClosed_iInter fun n => isClosed_restr_mem d n T

theorem isCyl_treeSet (d : Finset ℕ) (T : Set Stem) : IsCyl d (treeSet d T) := by
  intro x y hxy hx n
  have h : restr d n y = restr d n x := restr_congr fun i hi k _ => by rw [hxy i hi]
  show restr d n y ∈ T
  rw [h]
  exact hx n

/-- A `d`-cylindrical closed set is the set of branches of its level stems. -/
theorem eq_treeSet {d : Finset ℕ} {F : Set Zω} (hcl : IsClosed F) (hcyl : IsCyl d F) :
    F = treeSet d {s | ∃ x ∈ F, ∃ n, restr d n x = s} := by
  ext x
  constructor
  · intro hx n
    exact ⟨x, hx, n, rfl⟩
  · intro hx
    have hx' : ∀ n, ∃ x' ∈ F, ∃ m, restr d m x' = restr d n x := hx
    choose z hzF m hm using hx'
    have hagree : ∀ n, ∀ i ∈ d, ∀ k < n, x i k = z n i k :=
      fun n => agree_of_restr_eq (hm n).symm
    have hwF : ∀ n, merge d (z n) x ∈ F :=
      fun n => hcyl (z n) _ (agreeOn_merge_left d (z n) x) (hzF n)
    have ht : Filter.Tendsto (fun n => merge d (z n) x) Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro k
      apply tendsto_nhds_of_eventually_eq
      rw [Filter.eventually_atTop]
      refine ⟨k + 1, fun n hn => ?_⟩
      by_cases hi : i ∈ d
      · rw [merge_apply_of_mem hi]
        exact (hagree n i hi k (by omega)).symm
      · rw [merge_apply_of_notMem hi]
    rw [← hcl.closure_eq]
    exact mem_closure_of_tendsto ht (Filter.Eventually.of_forall hwF)

/-- König's lemma for the finitely branching level stems: the branches of `T` meet a box iff
for every `n` some point of the box has all its restrictions of level `≤ n` in `T`. -/
theorem treeSet_inter_boxSet_nonempty_iff {d : Finset ℕ} {T : Set Stem} {σ : Stem} :
    (treeSet d T ∩ boxSet d σ).Nonempty ↔
      ∀ n, ∃ x ∈ boxSet d σ, ∀ m ≤ n, restr d m x ∈ T := by
  constructor
  · rintro ⟨x, hxT, hxσ⟩ n
    exact ⟨x, hxσ, fun m _ => hxT m⟩
  · intro h
    have hcl : ∀ n, IsClosed (boxSet d σ ∩ {x : Zω | ∀ m ≤ n, restr d m x ∈ T}) := by
      intro n
      refine (isClopen_boxSet d σ).isClosed.inter ?_
      have e : {x : Zω | ∀ m ≤ n, restr d m x ∈ T} =
          ⋂ m, ⋂ (_ : m ≤ n), {x : Zω | restr d m x ∈ T} := by
        ext x
        simp
      rw [e]
      exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_restr_mem d m T
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => boxSet d σ ∩ {x : Zω | ∀ m ≤ n, restr d m x ∈ T})
      (fun n x hx => ⟨hx.1, fun m hm => hx.2 m (Nat.le_succ_of_le hm)⟩)
      (fun n => by
        obtain ⟨x, hx, hx'⟩ := h n
        exact ⟨x, hx, hx'⟩)
      (hcl 0).isCompact hcl
    rw [Set.mem_iInter] at hx
    exact ⟨x, fun n => (hx n).2 n le_rfl, (hx 0).1⟩

/-! ## Compactness lemmas for the code semantics

Stated without the stem notation of `OCA/Codes/Forcing.lean` (which imports this file): the box
of `combine e ρ σ` on `d` is `boxSet (d ∩ e) ρ ∩ boxSet (d \ e) σ` (`boxSet_ite`), a level stem on
`e` is `restr e m p` (`exists_restr_eq_ofFn`, `restr_eq_ofFn`), and consistency of `restr e m p`
with `σ` is `restr_prefix_or_prefix_iff`. -/

theorem getElem?_of_prefix {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {k : ℕ} {a : α}
    (ha : l₁[k]? = some a) : l₂[k]? = some a := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  exact List.prefix_iff_getElem?.1 h k hk

theorem prefix_of_getElem? {α : Type} {l₁ l₂ : List α}
    (h : ∀ (k : ℕ) (a : α), l₁[k]? = some a → l₂[k]? = some a) : l₁ <+: l₂ :=
  List.prefix_iff_getElem?.2 fun k hk => h k _ (List.getElem?_eq_getElem hk)

theorem mem_boxSet_iff_getElem? {d : Finset ℕ} {σ : Stem} {x : Zω} :
    x ∈ boxSet d σ ↔ ∀ i ∈ d, ∀ k v, (σ i)[k]? = some v → x i k = v := by
  constructor
  · intro h i hi k v hv
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hv
    rw [h i hi k hk, List.get_eq_getElem]
  · intro h i hi k hk
    rw [List.get_eq_getElem]
    exact h i hi k _ (List.getElem?_eq_getElem hk)

theorem restr_of_notMem {d : Finset ℕ} {n : ℕ} {x : Zω} {i : ℕ} (hi : i ∉ d) :
    restr d n x i = [] := ite_eq_right hi

theorem restr_eq_ofFn (d : Finset ℕ) (n : ℕ) (x : Zω) :
    restr d n x = fun i => if _h : i ∈ d then List.ofFn (fun k : Fin n => x i k) else [] := by
  funext i
  by_cases hi : i ∈ d
  · rw [restr_of_mem hi, dite_eq_left hi]
  · rw [restr_of_notMem hi, dite_eq_right hi]

/-- Every level stem on `e` is the restriction of a point. -/
theorem exists_restr_eq_ofFn {e : Finset ℕ} {m : ℕ} (ρ : ↥e → Fin m → Fin 3) :
    ∃ p : Zω, restr e m p = fun i => if h : i ∈ e then List.ofFn (ρ ⟨i, h⟩) else [] := by
  refine ⟨fun i k => if h : i ∈ e ∧ k < m then ρ ⟨i, h.1⟩ ⟨k, h.2⟩ else 0, ?_⟩
  funext i
  by_cases hi : i ∈ e
  · rw [restr_of_mem hi, dite_eq_left hi]
    congr 1
    funext k
    exact dite_eq_left ⟨hi, k.2⟩
  · rw [restr_of_notMem hi, dite_eq_right hi]

theorem restr_getElem?_eq_some_iff {d : Finset ℕ} {n : ℕ} {x : Zω} {i k : ℕ} {v : Fin 3}
    (hi : i ∈ d) : (restr d n x i)[k]? = some v ↔ k < n ∧ x i k = v := by
  rw [restr_of_mem hi, List.getElem?_ofFn]
  by_cases hk : k < n
  · simp [hk]
  · simp [hk]

theorem restr_getElem?_eq_some {d : Finset ℕ} {n : ℕ} {x : Zω} {i k : ℕ} {v : Fin 3}
    (h : (restr d n x i)[k]? = some v) : x i k = v := by
  by_cases hi : i ∈ d
  · exact ((restr_getElem?_eq_some_iff hi).1 h).2
  · rw [restr_of_notMem hi] at h
    simp at h

/-- Boxes of restrictions on a part `d'` of the coordinates. -/
theorem mem_boxSet_restr' {d' e : Finset ℕ} {n : ℕ} {x y : Zω} (hsub : d' ⊆ e) :
    y ∈ boxSet d' (restr e n x) ↔ ∀ i ∈ d', ∀ k < n, y i k = x i k := by
  rw [mem_boxSet_iff_getElem?]
  constructor
  · intro h i hi k hk
    exact h i hi k (x i k) ((restr_getElem?_eq_some_iff (hsub hi)).2 ⟨hk, rfl⟩)
  · intro h i hi k v hv
    obtain ⟨hk, rfl⟩ := (restr_getElem?_eq_some_iff (hsub hi)).1 hv
    exact h i hi k hk

theorem boxSet_restr_mono {d e : Finset ℕ} {m n : ℕ} {x : Zω} (hmn : m ≤ n) :
    boxSet d (restr e n x) ⊆ boxSet d (restr e m x) := by
  intro y hy
  rw [mem_boxSet_iff_getElem?] at hy ⊢
  intro i hi k v hv
  by_cases hie : i ∈ e
  · obtain ⟨hk, hxv⟩ := (restr_getElem?_eq_some_iff hie).1 hv
    exact hy i hi k v ((restr_getElem?_eq_some_iff hie).2 ⟨lt_of_lt_of_le hk hmn, hxv⟩)
  · rw [restr_of_notMem hie] at hv
    simp at hv

/-- The box of `combine e ρ σ` (`ρ` on `e`, `σ` elsewhere). -/
theorem boxSet_ite (d e : Finset ℕ) (ρ σ : Stem) :
    boxSet d (fun i => if i ∈ e then ρ i else σ i) = boxSet (d ∩ e) ρ ∩ boxSet (d \ e) σ := by
  ext x
  rw [Set.mem_inter_iff, mem_boxSet_iff_getElem?, mem_boxSet_iff_getElem?,
    mem_boxSet_iff_getElem?]
  constructor
  · intro h
    refine ⟨fun i hi k v hv => h i (Finset.mem_inter.1 hi).1 k v ?_,
      fun i hi k v hv => h i (Finset.mem_sdiff.1 hi).1 k v ?_⟩
    · show (if i ∈ e then ρ i else σ i)[k]? = some v
      rw [ite_eq_left (Finset.mem_inter.1 hi).2]
      exact hv
    · show (if i ∈ e then ρ i else σ i)[k]? = some v
      rw [ite_eq_right (Finset.mem_sdiff.1 hi).2]
      exact hv
  · rintro ⟨h₁, h₂⟩ i hi k v hv
    change (if i ∈ e then ρ i else σ i)[k]? = some v at hv
    by_cases hie : i ∈ e
    · rw [ite_eq_left hie] at hv
      exact h₁ i (Finset.mem_inter.2 ⟨hi, hie⟩) k v hv
    · rw [ite_eq_right hie] at hv
      exact h₂ i (Finset.mem_sdiff.2 ⟨hi, hie⟩) k v hv

/-- `restr e m x` is consistent with `σ` on `e` iff `x` follows `σ` below level `m`. -/
theorem restr_prefix_or_prefix_iff {e : Finset ℕ} {m : ℕ} {x : Zω} {σ : Stem} :
    (∀ i ∈ e, restr e m x i <+: σ i ∨ σ i <+: restr e m x i) ↔
      ∀ i ∈ e, ∀ k v, k < m → (σ i)[k]? = some v → x i k = v := by
  constructor
  · intro h i hi k v hk hv
    have hr : (restr e m x i)[k]? = some (x i k) := (restr_getElem?_eq_some_iff hi).2 ⟨hk, rfl⟩
    rcases h i hi with hp | hp
    · have h' := getElem?_of_prefix hp hr
      rw [hv] at h'
      exact (Option.some.inj h').symm
    · exact ((restr_getElem?_eq_some_iff hi).1 (getElem?_of_prefix hp hv)).2
  · intro h i hi
    by_cases hlen : (σ i).length ≤ m
    · right
      refine prefix_of_getElem? fun k v hv => ?_
      have hk : k < m := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hv).1 hlen
      exact (restr_getElem?_eq_some_iff hi).2 ⟨hk, h i hi k v hk hv⟩
    · left
      refine prefix_of_getElem? fun k v hv => ?_
      obtain ⟨hk, rfl⟩ := (restr_getElem?_eq_some_iff hi).1 hv
      have hk' : k < (σ i).length := by omega
      rw [List.getElem?_eq_getElem hk', h i hi k _ hk (List.getElem?_eq_getElem hk')]

/-- A closed `e`-cylindrical set contains every point whose level boxes all meet it. -/
theorem mem_of_forall_boxSet_restr {e : Finset ℕ} {B : Set Zω} (hcl : IsClosed B)
    (hcyl : IsCyl e B) {x : Zω} (h : ∀ m, (B ∩ boxSet e (restr e m x)).Nonempty) : x ∈ B := by
  rw [eq_treeSet hcl hcyl]
  intro n
  obtain ⟨b, hb, hbx⟩ := h n
  exact ⟨b, hb, n, restr_congr (mem_boxSet_restr.1 hbx)⟩

/-- Compactness for level stems: if `T` is closed under going one level down and has stems on
every level, then some point has all its level restrictions in `T`. -/
theorem treeSet_nonempty_of_levels {e : Finset ℕ} {T : Set Stem}
    (hmono : ∀ m x, restr e (m + 1) x ∈ T → restr e m x ∈ T)
    (hne : ∀ m, ∃ x, restr e m x ∈ T) : (treeSet e T).Nonempty := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => {x : Zω | restr e m x ∈ T}) (fun m x hx => hmono m x hx) hne
    (isClosed_restr_mem e 0 T).isCompact (fun m => isClosed_restr_mem e m T)
  exact ⟨x, fun m => Set.mem_iInter.1 hx m⟩

theorem isCyl_Dop_half {d e : Finset ℕ} {σ : Stem} {F : Set Zω} :
    IsCyl e {x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) σ} := by
  rintro x y hxy ⟨z, hz, ha, hb⟩
  exact ⟨z, hz, fun i hi => (ha i hi).trans (hxy i hi), hb⟩

/-- If `F` meets the box `restr e m p` (on `d ∩ e`) `× σ'` (on `d \ e`), the half
`pr_e(F ∩ {z_{d∖e} ∈ σ'})` of (1) meets the box `restr e m p` on `e`. -/
theorem Dop_half_meets_of_levels {d e : Finset ℕ} {σ' : Stem} {F : Set Zω} (hcyl : IsCyl d F)
    {m : ℕ} {p : Zω} (h : (F ∩ boxSet (d ∩ e) (restr e m p) ∩ boxSet (d \ e) σ').Nonempty) :
    ({x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) σ'} ∩ boxSet e (restr e m p)).Nonempty := by
  obtain ⟨z, ⟨hzF, hz₁⟩, hz₂⟩ := h
  refine ⟨merge d z p, ⟨merge d z p, hcyl z _ (agreeOn_merge_left d z p) hzF, fun _ _ => rfl, ?_⟩,
    ?_⟩
  · exact isCyl_boxSet _ _ z _
      (fun i hi => (merge_apply_of_mem (Finset.mem_sdiff.1 hi).1).symm) hz₂
  · refine mem_boxSet_restr.2 fun i hi k hk => ?_
    by_cases hid : i ∈ d
    · rw [merge_apply_of_mem hid]
      exact (mem_boxSet_restr' Finset.inter_subset_right).1 hz₁ i (Finset.mem_inter.2 ⟨hid, hi⟩)
        k hk
    · rw [merge_apply_of_notMem hid]

/-- (a) Code semantics of (1): for `F` closed and `d`-cylindrical, `D_{e,σ',τ'}(F)` meets the box
`σ` (on `e`) iff on every level `m` some level stem `restr e m p` consistent with `σ` has `F`
meeting both boxes `restr e m p ⊕ σ'` and `restr e m p ⊕ τ'`.  No hypothesis on `e`. -/
theorem Dop_inter_boxSet_nonempty_iff_levels {d e : Finset ℕ} {σ' τ' σ : Stem} {F : Set Zω}
    (hcl : IsClosed F) (hcyl : IsCyl d F) :
    (Dop d e σ' τ' F ∩ boxSet e σ).Nonempty ↔
      ∀ m, ∃ p : Zω, (∀ i ∈ e, ∀ k v, k < m → (σ i)[k]? = some v → p i k = v) ∧
        (F ∩ boxSet (d ∩ e) (restr e m p) ∩ boxSet (d \ e) σ').Nonempty ∧
        (F ∩ boxSet (d ∩ e) (restr e m p) ∩ boxSet (d \ e) τ').Nonempty := by
  constructor
  · rintro ⟨x, ⟨⟨z₁, hz₁, ha₁, hb₁⟩, ⟨z₂, hz₂, ha₂, hb₂⟩⟩, hxσ⟩ m
    refine ⟨x, fun i hi k v _ hv => mem_boxSet_iff_getElem?.1 hxσ i hi k v hv,
      ⟨z₁, ⟨hz₁, ?_⟩, hb₁⟩, ⟨z₂, ⟨hz₂, ?_⟩, hb₂⟩⟩
    · exact (mem_boxSet_restr' Finset.inter_subset_right).2
        fun i hi k _ => congrFun (ha₁ i (Finset.mem_inter.1 hi).2) k
    · exact (mem_boxSet_restr' Finset.inter_subset_right).2
        fun i hi k _ => congrFun (ha₂ i (Finset.mem_inter.1 hi).2) k
  · intro H
    obtain ⟨x, hx⟩ := treeSet_nonempty_of_levels (e := e)
      (T := {s | (∀ i ∈ e, s i <+: σ i ∨ σ i <+: s i) ∧
        ({x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) σ'} ∩ boxSet e s).Nonempty ∧
        ({x | ∃ z ∈ F, AgreeOn e z x ∧ z ∈ boxSet (d \ e) τ'} ∩ boxSet e s).Nonempty})
      (fun m x ⟨hc, h₁, h₂⟩ =>
        ⟨restr_prefix_or_prefix_iff.2 fun i hi k v hk hv =>
            restr_prefix_or_prefix_iff.1 hc i hi k v (Nat.lt_succ_of_lt hk) hv,
          h₁.mono (Set.inter_subset_inter_right _ (boxSet_restr_mono (Nat.le_succ m))),
          h₂.mono (Set.inter_subset_inter_right _ (boxSet_restr_mono (Nat.le_succ m)))⟩)
      (fun m => by
        obtain ⟨p, hc, h₁, h₂⟩ := H m
        exact ⟨p, restr_prefix_or_prefix_iff.2 hc, Dop_half_meets_of_levels hcyl h₁,
          Dop_half_meets_of_levels hcyl h₂⟩)
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · exact mem_of_forall_boxSet_restr (isClosed_Dop_half hcl) isCyl_Dop_half
        fun m => (hx m).2.1
    · exact mem_of_forall_boxSet_restr (isClosed_Dop_half hcl) isCyl_Dop_half
        fun m => (hx m).2.2
    · exact mem_boxSet_iff_getElem?.2 fun i hi k v hv =>
        restr_prefix_or_prefix_iff.1 (hx (k + 1)).1 i hi k v (Nat.lt_succ_self k) hv

/-- (b) Code semantics of sections: for `F` closed and `d`-cylindrical, the section `F[y]` meets
the box `σ` (on `d \ e`) iff for every level `m`, `F` meets the box `restr e m y ⊕ σ`.
No hypothesis on `e`. -/
theorem Sec_inter_boxSet_nonempty_iff_levels {d e : Finset ℕ} {y : Zω} {σ : Stem} {F : Set Zω}
    (hcl : IsClosed F) (hcyl : IsCyl d F) :
    (Sec e y F ∩ boxSet (d \ e) σ).Nonempty ↔
      ∀ m, (F ∩ boxSet (d ∩ e) (restr e m y) ∩ boxSet (d \ e) σ).Nonempty := by
  constructor
  · rintro ⟨z, hz, hzσ⟩ m
    refine ⟨merge e y z, ⟨hz, (mem_boxSet_restr' Finset.inter_subset_right).2
      fun i hi k _ => ?_⟩, ?_⟩
    · rw [merge_apply_of_mem (Finset.mem_inter.1 hi).2]
    · exact isCyl_boxSet _ _ z _
        (fun i hi => (merge_apply_of_notMem (Finset.mem_sdiff.1 hi).2).symm) hzσ
  · intro H
    have hK : ∀ m, IsClosed (F ∩ boxSet (d ∩ e) (restr e m y) ∩ boxSet (d \ e) σ) :=
      fun m => (hcl.inter (isClopen_boxSet _ _).isClosed).inter (isClopen_boxSet _ _).isClosed
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m => F ∩ boxSet (d ∩ e) (restr e m y) ∩ boxSet (d \ e) σ)
      (fun m u hu => ⟨⟨hu.1.1, boxSet_restr_mono (Nat.le_succ m) hu.1.2⟩, hu.2⟩)
      H (hK 0).isCompact hK
    rw [Set.mem_iInter] at hu
    have hagree : ∀ i ∈ d, i ∈ e → u i = y i := fun i hi hie => funext fun k =>
      (mem_boxSet_restr' Finset.inter_subset_right).1 (hu (k + 1)).1.2 i
        (Finset.mem_inter.2 ⟨hi, hie⟩) k (Nat.lt_succ_self k)
    refine ⟨u, hcyl u _ (fun i hi => ?_) (hu 0).1.1, (hu 0).2⟩
    by_cases hie : i ∈ e
    · rw [merge_apply_of_mem hie]
      exact hagree i hi hie
    · rw [merge_apply_of_notMem hie]

end OCA
