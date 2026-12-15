import Mathlib

/-!
# Δ 系统引理

不可数多个有限集组成的族有不可数的 Δ 子系统，并且可同时要求各集合大小恒定；
有限多个有限集族可同时取 Δ 系统。另给不可数集上的鸽巢引理。

* `OCA.IsDeltaSystem A S r`：`S` 中两两不同的指标 `i, j` 都有 `A i ∩ A j = r`。
* `OCA.delta_system`：`S` 不可数，则有不可数 `S' ⊆ S` 与有限 `r` 使 `IsDeltaSystem A S' r`。
* `OCA.delta_system_card`：另要求 `A i` 的大小在 `S'` 上恒定。
* `OCA.delta_system₂`、`OCA.delta_system_finite`：对两个、有限多个族同时取。
* `OCA.exists_uncountable_subset_const`：不可数 `S` 上取值于可数类型的函数在某个不可数子集上为常值。
-/

namespace OCA

open Set

universe u v w x

/-! ### 不可数集上的鸽巢引理 -/

section Pigeonhole

variable {ι : Type u}

/-- 鸽巢：不可数集 `S` 上取值于可数类型的函数有一个不可数纤维。 -/
theorem exists_uncountable_fiber {γ : Type w} [Countable γ] {S : Set ι} (hS : ¬ S.Countable)
    (f : ι → γ) : ∃ c : γ, ¬ {i ∈ S | f i = c}.Countable := by
  by_contra h
  push Not at h
  have hU : (⋃ c, {i ∈ S | f i = c}).Countable := countable_iUnion h
  exact hS (hU.mono fun i hi => mem_iUnion.2 ⟨f i, (⟨hi, rfl⟩ : i ∈ {i ∈ S | f i = f i})⟩)

/-- 鸽巢：不可数集 `S` 上取值于可数类型的函数在某个不可数子集 `S' ⊆ S` 上为常值。 -/
theorem exists_uncountable_subset_const {γ : Type w} [Countable γ] {S : Set ι}
    (hS : ¬ S.Countable) (f : ι → γ) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ c : γ, ∀ i ∈ S', f i = c := by
  obtain ⟨c, hc⟩ := exists_uncountable_fiber hS f
  exact ⟨{i ∈ S | f i = c}, fun i hi => hi.1, hc, c, fun i hi => hi.2⟩

/-- 鸽巢：`f` 把不可数集 `S` 映入可数集 `T`，则 `f` 在某个不可数子集 `S' ⊆ S` 上取常值 `c ∈ T`。 -/
theorem exists_uncountable_subset_const_of_mapsTo {γ : Type w} {S : Set ι}
    (hS : ¬ S.Countable) {T : Set γ} (hT : T.Countable) {f : ι → γ} (hf : MapsTo f S T) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ c ∈ T, ∀ i ∈ S', f i = c := by
  have key : ∃ c ∈ T, ¬ {i ∈ S | f i = c}.Countable := by
    by_contra h
    push Not at h
    have hU : (⋃ c ∈ T, {i ∈ S | f i = c}).Countable := hT.biUnion h
    exact hS (hU.mono fun i hi =>
      mem_biUnion (t := fun c => {i ∈ S | f i = c}) (hf hi) (⟨hi, rfl⟩ : i ∈ {i ∈ S | f i = f i}))
  obtain ⟨c, hcT, hc⟩ := key
  exact ⟨{i ∈ S | f i = c}, fun i hi => hi.1, hc, c, hcT, fun i hi => hi.2⟩

end Pigeonhole

/-! ### Δ 系统 -/

section DeltaSystem

variable {ι : Type u} {α : Type v} [DecidableEq α]

/-- `A` 在 `S` 上构成以 `r` 为根的 Δ 系统：`S` 中两两不同的指标 `i, j` 都有 `A i ∩ A j = r`。 -/
def IsDeltaSystem (A : ι → Finset α) (S : Set ι) (r : Finset α) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A i ∩ A j = r

namespace IsDeltaSystem

variable {A : ι → Finset α} {S T : Set ι} {r : Finset α}

theorem mono (h : IsDeltaSystem A S r) (hTS : T ⊆ S) : IsDeltaSystem A T r :=
  fun i hi j hj hij => h i (hTS hi) j (hTS hj) hij

theorem root_subset (h : IsDeltaSystem A S r) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) : r ⊆ A i := by
  rw [← h i hi j hj hij]
  exact Finset.inter_subset_left

/-- 指标集至少有两个元素时，根包含于每个成员。 -/
theorem root_subset_of_nontrivial (h : IsDeltaSystem A S r) (hS : S.Nontrivial) {i : ι}
    (hi : i ∈ S) : r ⊆ A i := by
  obtain ⟨j, hj, hji⟩ := hS.exists_ne i
  exact h.root_subset hi hj (Ne.symm hji)

/-- 去掉根后，不同成员两两不交。 -/
theorem disjoint_sdiff (h : IsDeltaSystem A S r) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) : Disjoint (A i \ r) (A j \ r) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [Finset.mem_sdiff] at ha hb
  exact ha.2 (by rw [← h i hi j hj hij]; exact Finset.mem_inter.2 ⟨ha.1, hb.1⟩)

end IsDeltaSystem

/-- 不依赖可判定等号实例的逐元素刻画。 -/
theorem isDeltaSystem_iff_mem {A : ι → Finset α} {S : Set ι} {r : Finset α} :
    IsDeltaSystem A S r ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a, (a ∈ A i ∧ a ∈ A j ↔ a ∈ r) := by
  simp only [IsDeltaSystem, Finset.ext_iff, Finset.mem_inter]

/-- 若各 `A i`（`i ∈ S`）非空，且每个元素只属于可数多个 `A i`（`i ∈ S`），
则有不可数的两两不交子族。 -/
theorem exists_uncountable_pairwise_disjoint {A : ι → Finset α} {S : Set ι}
    (hS : ¬ S.Countable) (hne : ∀ i ∈ S, (A i).Nonempty)
    (hcount : ∀ a : α, {i ∈ S | a ∈ A i}.Countable) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ IsDeltaSystem A S' ∅ := by
  -- 由 Zorn 引理取极大的两两不交子族 `M`。
  obtain ⟨M, hM⟩ := zorn_subset {T : Set ι | T ⊆ S ∧ IsDeltaSystem A T ∅} (by
    intro c hcP hc
    have key : ∀ T₁ ∈ c, ∀ T₂ ∈ c, ∃ T ∈ c, T₁ ⊆ T ∧ T₂ ⊆ T := by
      intro T₁ h₁ T₂ h₂
      by_cases h : T₁ = T₂
      · subst h
        exact ⟨_, h₁, subset_rfl, subset_rfl⟩
      · rcases hc h₁ h₂ h with h' | h'
        · exact ⟨T₂, h₂, h', subset_rfl⟩
        · exact ⟨T₁, h₁, subset_rfl, h'⟩
    refine ⟨⋃₀ c, ⟨sUnion_subset fun T hT => (hcP hT).1, ?_⟩, fun T hT => subset_sUnion_of_mem hT⟩
    intro i hi j hj hij
    obtain ⟨T₁, h₁, hi₁⟩ := mem_sUnion.1 hi
    obtain ⟨T₂, h₂, hj₂⟩ := mem_sUnion.1 hj
    obtain ⟨T, hT, h₁T, h₂T⟩ := key T₁ h₁ T₂ h₂
    exact (hcP hT).2 i (h₁T hi₁) j (h₂T hj₂) hij)
  have hMP : M ⊆ S ∧ IsDeltaSystem A M ∅ := hM.prop
  refine ⟨M, hMP.1, ?_, hMP.2⟩
  intro hMc
  -- `M` 可数，则与某个 `A i`（`i ∈ M`）相交的 `A j`（`j ∈ S`）只有可数多个。
  have hU : (⋃ i ∈ M, ((A i : Finset α) : Set α)).Countable :=
    hMc.biUnion fun i _ => (A i).countable_toSet
  have hbad : (⋃ a ∈ ⋃ i ∈ M, ((A i : Finset α) : Set α), {j ∈ S | a ∈ A j}).Countable :=
    hU.biUnion fun a _ => hcount a
  obtain ⟨j, hjS, hjbad⟩ :
      ∃ j ∈ S, j ∉ ⋃ a ∈ ⋃ i ∈ M, ((A i : Finset α) : Set α), {j ∈ S | a ∈ A j} := by
    by_contra h
    push Not at h
    exact hS (hbad.mono fun j hj => h j hj)
  have hjM : j ∉ M := by
    intro hjM
    obtain ⟨a, ha⟩ := hne j hjS
    exact hjbad (mem_biUnion (mem_biUnion hjM (Finset.mem_coe.2 ha)) ⟨hjS, ha⟩)
  have hdisj : ∀ i ∈ M, A i ∩ A j = ∅ := by
    intro i hi
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [Finset.mem_inter] at ha
    exact hjbad (mem_biUnion (mem_biUnion hi (Finset.mem_coe.2 ha.1)) ⟨hjS, ha.2⟩)
  -- `insert j M` 仍两两不交，与 `M` 的极大性矛盾。
  have hins : insert j M ∈ {T : Set ι | T ⊆ S ∧ IsDeltaSystem A T ∅} := by
    refine ⟨insert_subset hjS hMP.1, ?_⟩
    intro i hi k hk hik
    rcases mem_insert_iff.1 hi with rfl | hiM
    · rcases mem_insert_iff.1 hk with rfl | hkM
      · exact absurd rfl hik
      · rw [Finset.inter_comm]
        exact hdisj k hkM
    · rcases mem_insert_iff.1 hk with rfl | hkM
      · exact hdisj i hiM
      · exact hMP.2 i hiM k hkM hik
  have hEq : M = insert j M := hM.eq_of_subset hins (subset_insert j M)
  have hj : j ∈ insert j M := mem_insert j M
  rw [← hEq] at hj
  exact hjM hj

/-- 大小恒为 `n` 的不可数族有不可数的 Δ 子系统（对 `n` 归纳）。 -/
theorem delta_system_of_card_eq (n : ℕ) :
    ∀ (A : ι → Finset α) (S : Set ι), ¬ S.Countable → (∀ i ∈ S, (A i).card = n) →
      ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ r : Finset α, IsDeltaSystem A S' r := by
  induction n with
  | zero =>
    intro A S hS hcard
    refine ⟨S, subset_rfl, hS, ∅, ?_⟩
    intro i hi j _ _
    rw [Finset.card_eq_zero.1 (hcard i hi)]
    exact Finset.empty_inter _
  | succ n ih =>
    intro A S hS hcard
    by_cases hcount : ∀ a : α, {i ∈ S | a ∈ A i}.Countable
    · obtain ⟨S', hS'S, hS', hΔ⟩ := exists_uncountable_pairwise_disjoint hS
        (fun i hi => Finset.card_pos.1 (by rw [hcard i hi]; exact Nat.succ_pos n)) hcount
      exact ⟨S', hS'S, hS', ∅, hΔ⟩
    · push Not at hcount
      obtain ⟨a, ha⟩ := hcount
      -- 某个 `a` 属于不可数多个 `A i`：去掉 `a` 后用归纳假设，根添上 `a`。
      obtain ⟨S', hS'T, hS', r, hΔ⟩ := ih (fun i => (A i).erase a) {i ∈ S | a ∈ A i} ha
        (fun i hi => by
          have h := hcard i hi.1
          rw [Finset.card_erase_of_mem hi.2]
          omega)
      refine ⟨S', fun i hi => (hS'T hi).1, hS', insert a r, ?_⟩
      intro i hi j hj hij
      have h₁ : (A i).erase a ∩ (A j).erase a = r := hΔ i hi j hj hij
      rw [← Finset.insert_erase (hS'T hi).2, ← Finset.insert_erase (hS'T hj).2,
        ← Finset.insert_inter_distrib, h₁]

/-- Δ 系统引理：不可数多个有限集组成的族有不可数的 Δ 子系统。 -/
theorem delta_system {S : Set ι} (hS : ¬ S.Countable) (A : ι → Finset α) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ r : Finset α, IsDeltaSystem A S' r := by
  obtain ⟨S₁, h₁S, hS₁, n, hn⟩ := exists_uncountable_subset_const hS (fun i => (A i).card)
  obtain ⟨S', h'₁, hS', r, hΔ⟩ := delta_system_of_card_eq n A S₁ hS₁ hn
  exact ⟨S', fun i hi => h₁S (h'₁ hi), hS', r, hΔ⟩

/-- Δ 系统引理，并要求 `A i` 的大小在 `S'` 上恒定。 -/
theorem delta_system_card {S : Set ι} (hS : ¬ S.Countable) (A : ι → Finset α) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ (r : Finset α) (n : ℕ),
      IsDeltaSystem A S' r ∧ ∀ i ∈ S', (A i).card = n := by
  obtain ⟨S₁, h₁S, hS₁, n, hn⟩ := exists_uncountable_subset_const hS (fun i => (A i).card)
  obtain ⟨S', h'₁, hS', r, hΔ⟩ := delta_system_of_card_eq n A S₁ hS₁ hn
  exact ⟨S', fun i hi => h₁S (h'₁ hi), hS', r, n, hΔ, fun i hi => hn i (h'₁ hi)⟩

/-- 对两个有限集族 `A : ι → Finset α` 与 `B : ι → Finset β` 同时取 Δ 系统，并要求大小恒定。 -/
theorem delta_system₂ {β : Type w} [DecidableEq β] {S : Set ι} (hS : ¬ S.Countable)
    (A : ι → Finset α) (B : ι → Finset β) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ (r : Finset α) (s : Finset β) (m n : ℕ),
      IsDeltaSystem A S' r ∧ IsDeltaSystem B S' s ∧
        (∀ i ∈ S', (A i).card = m) ∧ ∀ i ∈ S', (B i).card = n := by
  obtain ⟨S₁, h₁S, hS₁, r, m, hA, hAm⟩ := delta_system_card hS A
  obtain ⟨S₂, h₂₁, hS₂, s, n, hB, hBn⟩ := delta_system_card hS₁ B
  exact ⟨S₂, fun i hi => h₁S (h₂₁ hi), hS₂, r, s, m, n, hA.mono h₂₁, hB,
    fun i hi => hAm i (h₂₁ hi), hBn⟩

end DeltaSystem

/-- 对有限多个有限集族 `A k : ι → Finset (α k)`（`k : κ`，`κ` 有限）同时取 Δ 系统，
并要求各族的大小在 `S'` 上恒定。 -/
theorem delta_system_finite {ι : Type u} {κ : Type x} [Finite κ] {α : κ → Type v}
    [∀ k, DecidableEq (α k)] {S : Set ι} (hS : ¬ S.Countable) (A : ∀ k, ι → Finset (α k)) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ (r : ∀ k, Finset (α k)) (n : κ → ℕ),
      ∀ k, IsDeltaSystem (A k) S' (r k) ∧ ∀ i ∈ S', (A k i).card = n k := by
  classical
  have := Fintype.ofFinite κ
  suffices h : ∀ t : Finset κ, ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ (r : ∀ k, Finset (α k)) (n : κ → ℕ),
      ∀ k ∈ t, IsDeltaSystem (A k) S' (r k) ∧ ∀ i ∈ S', (A k i).card = n k by
    obtain ⟨S', hS'S, hS', r, n, h⟩ := h Finset.univ
    exact ⟨S', hS'S, hS', r, n, fun k => h k (Finset.mem_univ k)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨S, subset_rfl, hS, fun _ => ∅, fun _ => 0,
      fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert k₀ t _ ih =>
    obtain ⟨S₁, h₁S, hS₁, r, n, h⟩ := ih
    obtain ⟨S₂, h₂₁, hS₂, r₀, n₀, hΔ, hcard⟩ := delta_system_card hS₁ (A k₀)
    refine ⟨S₂, fun i hi => h₁S (h₂₁ hi), hS₂, Function.update r k₀ r₀,
      Function.update n k₀ n₀, ?_⟩
    intro k hk
    by_cases hkk : k = k₀
    · subst hkk
      rw [Function.update_self, Function.update_self]
      exact ⟨hΔ, hcard⟩
    · rw [Function.update_of_ne hkk, Function.update_of_ne hkk]
      have hkt : k ∈ t := (Finset.mem_insert.1 hk).resolve_left hkk
      exact ⟨(h k hkt).1.mono h₂₁, fun i hi => (h k hkt).2 i (h₂₁ hi)⟩

end OCA
