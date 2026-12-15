import OCA.Layers.T
import OCA.Construction.Unfold
import OCA.Construction.Order

/-!
# PROOF.md §2.4: properties of the `R` layers of the preparation

Statements "in the generic" are written as ground statements (density below a condition) following
`BLUEPRINT.md`.  `A_r` is the set of `1` positions of the generic string of the `R` node `r`; in the
ground a condition `q` that lists `r` decides `ξ ∈ A_r` for `ξ < (q ρ).r.height`.

Main results (for an `R` layer `ρ = γ+1` inside an environment `C_α`, `ρ < α`):

* `R.extend`: new nodes may be added with freely chosen strings, and the height raised, the listed
  nodes with the same parent taking the same bit on the new heights;
* `RData.union`, `R.union_ext`, `R.union_glb`: the union of a countable descending sequence is its
  greatest lower bound;
* `R.agree_after`, `R.modBounded`: nodes with the same parent have the same `A_r` modulo a bounded
  set;
* `R.unboundedA`: every `A_r` keeps unboundedly many nonempty slots;
* `R.five`: the freedom (5), in the form used in §5.5: countably many new nodes in prescribed
  uncountable parts of the fibres (in particular outside any given set of size `< δ`, and in every
  block of a fixed partition of a fibre into blocks of size `δ`), pairwise distinct, are given any
  prescribed countable initial strings followed by a copy of a listed sibling; all strings already
  listed are kept;
* `R.cover`: in the final forcing `ℙ`, every finite clique of `K_r` (`cliqueFac ρ r a`) is contained
  in the generic clique of some factor `(r, n)` (the `genClique r n` of `OCA/Lemma2.lean`).  The proof
  transfers the clique statement from `ℙ` to `C_{ρ+1} * S_ρ` along the projection `projQ` with the
  lifting property `lift_projQ` (`transfer`);
* `T.avoid_of_cle`, `T.section_of_cle`, `T.cor1`: the first corollary of §2.3 along the whole order.
-/

namespace OCA

open Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Layers

/-! ## Nodes of an `R` layer -/

theorem mem_D_R {ρ : Th} (hρ : ρ.IsR) {r : Node} (hr : r ∈ D ρ) :
    ∃ γ j i k, r = Node.rnode γ j i k ∧ γ.IsT ∧ γ.succ = ρ ∧ Node.parent γ j i ∈ D γ := by
  have hr' : r ∈ layerNodes (Hs ρ) ρ := by rw [← spec_nodes]; exact hr
  unfold layerNodes at hr'
  rw [if_neg (show ¬ ρ.IsZero from ThL.ne_zero_of_isR hρ), if_neg (ThL.not_isT_of_isR hρ),
    if_pos hρ] at hr'
  obtain ⟨γ, j, i, k, rfl, hγ, hγρ, hpar⟩ := hr'
  refine ⟨γ, j, i, k, rfl, hγ, hγρ, ?_⟩
  have hlt : γ < ρ := hγρ ▸ ThL.lt_succ γ
  rw [Hs_of_lt hlt] at hpar
  exact hpar

/-- All nodes of a fibre of an `R` layer lie in the layer. -/
theorem rnode_mem_D {γ : Th} {j i k : Dl} (hγ : γ.IsT) (hpar : Node.parent γ j i ∈ D γ) :
    Node.rnode γ j i k ∈ D γ.succ := by
  have hρ : γ.succ.IsR := ThL.isR_succ hγ
  show Node.rnode γ j i k ∈ (spec γ.succ).nodes
  rw [spec_nodes]
  unfold layerNodes
  rw [if_neg (show ¬ γ.succ.IsZero from ThL.ne_zero_of_isR hρ), if_neg (ThL.not_isT_of_isR hρ),
    if_pos hρ]
  refine ⟨γ, j, i, k, rfl, hγ, rfl, ?_⟩
  rw [Hs_of_lt (ThL.lt_succ γ)]
  exact hpar

/-- The parent of a node of the `R` layer `ρ` is a node of the `T` layer `ρ - 1`. -/
theorem par_mem_D {ρ : Th} (hρ : ρ.IsR) {r : Node} (hr : r ∈ D ρ) :
    r.par ∈ D (Th.pred ρ) := by
  obtain ⟨γ, j, i, k, rfl, hγ, rfl, hpar⟩ := mem_D_R hρ hr
  rw [ThL.pred_succ hγ]
  exact hpar

/-! ## The shape of the strengthening relation of `R` data -/

/-- The strengthening relation of `R` data (it does not depend on the prefix). -/
structure RExt (x' x : RData) : Prop where
  nodes : x.nodes ⊆ x'.nodes
  height : x.height ≤ x'.height
  str : ∀ r ∈ x.nodes, ∀ ζ < x.height, x'.str r ζ = x.str r ζ
  same : ∀ r ∈ x.nodes, ∀ r' ∈ x.nodes, r.par = r'.par →
    ∀ ζ, x.height ≤ ζ → ζ < x'.height → x'.str r ζ = x'.str r' ζ

theorem RExt.refl (x : RData) : RExt x x :=
  ⟨subset_rfl, le_rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ h1 h2 => absurd h2 (not_lt.2 h1)⟩

theorem RExt.trans {x'' x' x : RData} (h2 : RExt x'' x') (h1 : RExt x' x) : RExt x'' x := by
  refine ⟨h1.nodes.trans h2.nodes, h1.height.trans h2.height, fun r hr ζ hζ => ?_, ?_⟩
  · rw [h2.str r (h1.nodes hr) ζ (lt_of_lt_of_le hζ h1.height), h1.str r hr ζ hζ]
  · intro r hr r' hr' hpar ζ hζ1 hζ2
    by_cases h : ζ < x'.height
    · rw [h2.str r (h1.nodes hr) ζ h, h2.str r' (h1.nodes hr') ζ h]
      exact h1.same r hr r' hr' hpar ζ hζ1 h
    · exact h2.same r (h1.nodes hr) r' (h1.nodes hr') hpar ζ (not_lt.1 h) hζ2

theorem RExt.of_rLe {H : Th → LayerSpec} {ξ : Th} {x' x : LDatum} {p : Cond}
    (h : p ∈ rLe H ξ x' x) : RExt x'.r x.r :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Two `R` data related by `RExt` both ways agree where both are defined. -/
theorem RExt.str_eq {x' x : RData} (h : RExt x' x) {r : Node} (hr : r ∈ x.nodes) {ζ : Om1}
    (hζ : ζ < x.height) : x'.str r ζ = x.str r ζ := h.str r hr ζ hζ

/-! ## Countable unions -/

/-- The least upper bound of countably many heights. -/
def omSup (h : ℕ → Om1) : Om1 :=
  (wellFounded_lt (α := Om1)).min {z | ∀ n, h n ≤ z}
    (by
      obtain ⟨k, hk⟩ := Om1.exists_gt (Set.countable_range h)
      exact ⟨k, fun n => (hk _ ⟨n, rfl⟩).le⟩)

theorem le_omSup (h : ℕ → Om1) (n : ℕ) : h n ≤ omSup h :=
  (wellFounded_lt (α := Om1)).min_mem {z | ∀ n, h n ≤ z} _ n

theorem omSup_le {h : ℕ → Om1} {z : Om1} (hz : ∀ n, h n ≤ z) : omSup h ≤ z :=
  (wellFounded_lt (α := Om1)).min_le hz

theorem lt_omSup_iff {h : ℕ → Om1} {ζ : Om1} : ζ < omSup h ↔ ∃ n, ζ < h n := by
  constructor
  · intro hζ
    by_contra hne
    push_neg at hne
    exact absurd (omSup_le hne) (not_le.2 hζ)
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le hn (le_omSup h n)

/-- The union of a sequence of `R` data. -/
def _root_.OCA.RData.union (x : ℕ → RData) : RData :=
  ⟨⋃ n, (x n).nodes, omSup fun n => (x n).height,
    fun r ξ => decide (∃ n, r ∈ (x n).nodes ∧ ξ < (x n).height ∧ (x n).str r ξ = true)⟩

namespace R

section Union

variable {x : ℕ → RData} (hx : ∀ n, RExt (x (n + 1)) (x n))
include hx

theorem ext_of_le {n m : ℕ} (h : n ≤ m) : RExt (x m) (x n) := by
  induction h with
  | refl => exact RExt.refl _
  | step _ IH => exact (hx _).trans IH

theorem union_str {n : ℕ} {r : Node} (hr : r ∈ (x n).nodes) {ξ : Om1} (hξ : ξ < (x n).height) :
    (RData.union x).str r ξ = (x n).str r ξ := by
  show decide _ = _
  cases hb : (x n).str r ξ with
  | true => exact decide_eq_true ⟨n, hr, hξ, hb⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨m, hrm, hξm, hbm⟩
    rcases le_total n m with h | h
    · rw [(ext_of_le hx h).str r hr ξ hξ, hb] at hbm
      exact absurd hbm (by decide)
    · rw [(ext_of_le hx h).str r hrm ξ hξm, hbm] at hb
      exact absurd hb (by decide)

theorem height_mono {n m : ℕ} (h : n ≤ m) : (x n).height ≤ (x m).height := (ext_of_le hx h).height

/-- §2.4: "此序的可数递降列以并为最大下界" — the union is below every term. -/
theorem union_ext (n : ℕ) : RExt (RData.union x) (x n) := by
  refine ⟨fun r hr => Set.mem_iUnion.2 ⟨n, hr⟩, le_omSup _ n, fun r hr ξ hξ => union_str hx hr hξ,
    ?_⟩
  intro r hr r' hr' hpar ζ hζ1 hζ2
  obtain ⟨m, hm⟩ := lt_omSup_iff.1 hζ2
  have hm' : ζ < (x (max n m)).height := lt_of_lt_of_le hm (height_mono hx (le_max_right n m))
  have hext := ext_of_le hx (le_max_left n m)
  rw [union_str hx (hext.nodes hr) hm', union_str hx (hext.nodes hr') hm']
  exact hext.same r hr r' hr' hpar ζ hζ1 hm'

/-- §2.4: "此序的可数递降列以并为最大下界" — the union is the greatest lower bound. -/
theorem union_glb {y : RData} (hy : ∀ n, RExt y (x n)) : RExt y (RData.union x) := by
  refine ⟨Set.iUnion_subset fun n => (hy n).nodes, omSup_le fun n => (hy n).height, ?_, ?_⟩
  · intro r hr ξ hξ
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hr
    obtain ⟨m, hm⟩ := lt_omSup_iff.1 hξ
    have hm' : ξ < (x (max n m)).height := lt_of_lt_of_le hm (height_mono hx (le_max_right n m))
    have hrm := (ext_of_le hx (le_max_left n m)).nodes hn
    rw [union_str hx hrm hm']
    exact (hy _).str r hrm ξ hm'
  · intro r hr r' hr' hpar ζ hζ1 hζ2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hr
    obtain ⟨n', hn'⟩ := Set.mem_iUnion.1 hr'
    have h1 := (ext_of_le hx (le_max_left n n')).nodes hn
    have h2 := (ext_of_le hx (le_max_right n n')).nodes hn'
    exact (hy _).same r h1 r' h2 hpar ζ ((le_omSup _ _).trans hζ1) hζ2

theorem union_small (hs : ∀ n, (x n).Small) : (RData.union x).Small := by
  refine ⟨Set.countable_iUnion fun n => (hs n).1, fun r ξ h => ?_⟩
  obtain ⟨n, hrn, hξn, -⟩ := of_decide_eq_true h
  exact ⟨Set.mem_iUnion.2 ⟨n, hrn⟩, lt_of_lt_of_le hξn (le_omSup _ n)⟩

end Union

variable {α : WithTop Th} {ρ : Th}

/-- The `R`-layer data are kept along the order of `C_α` (strings, listed nodes, same bits of
siblings on new heights). -/
theorem ext_of_cle (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {q p : Cond} (h : Cle α q p) :
    RExt (q ρ).r (p ρ).r := by
  obtain ⟨hq, hp, hle⟩ := h
  change Relation.ReflTransGen (fun a b : CT spec α => Rle spec α a.val b.val) ⟨q, hq⟩ ⟨p, hp⟩
    at hle
  suffices H : ∀ b : CT spec α,
      Relation.ReflTransGen (fun a b : CT spec α => Rle spec α a.val b.val) ⟨q, hq⟩ b →
        RExt (q ρ).r (b.val ρ).r from H _ hle
  intro b hb
  induction hb with
  | refl => exact RExt.refl _
  | tail _ hbc IH =>
    have h := hbc ρ hρα
    rw [spec_le_R hρ] at h
    exact IH.trans (RExt.of_rLe h)

/-- §2.4: "此后两者保持一致" — two listed nodes with the same parent take the same bits from the
height of `q` on, in every stronger condition. -/
theorem agree_after (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {q q' : Cond} (h : Cle α q' q)
    {r r' : Node} (hr : r ∈ (q ρ).r.nodes) (hr' : r' ∈ (q ρ).r.nodes) (hpar : r.par = r'.par)
    {ζ : Om1} (h1 : (q ρ).r.height ≤ ζ) (h2 : ζ < (q' ρ).r.height) :
    (q' ρ).r.str r ζ = (q' ρ).r.str r' ζ :=
  (ext_of_cle hρ hρα h).same r hr r' hr' hpar ζ h1 h2

/-- An `R` datum may replace the datum of a condition at an `R` layer as soon as it is countably
determined, lists nodes of the layer and extends the old datum. -/
theorem put (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α) {x : RData}
    (hs : x.Small) (hn : x.nodes ⊆ D ρ) (he : RExt x (p ρ).r) :
    ∃ q ∈ Cs α, Cle α q p ∧ q ρ = ⟨(p ρ).t, x⟩ ∧ ∀ ξ, ξ ≠ ρ → q ξ = p ξ := by
  have hl := hp.2.2 ρ hρα
  rw [spec_legal_R hρ] at hl
  obtain ⟨hc, htE, -, -⟩ := hl
  have hXl : p.restrict ρ ∈ (spec ρ).legal ⟨(p ρ).t, x⟩ := by
    rw [spec_legal_R hρ]
    exact ⟨hc, htE, hs, hn⟩
  have hXle : p.restrict ρ ∈ (spec ρ).le ⟨(p ρ).t, x⟩ (p ρ) := by
    rw [spec_le_R hρ]
    exact ⟨hc, he.nodes, he.height, he.str, he.same⟩
  obtain ⟨hq, hqp⟩ := put_self_mem_le (x := ⟨(p ρ).t, x⟩) hρα hp ⟨(hp.1.2 ρ).1, hs⟩ hXl hXle
  exact ⟨_, hq, hqp, put_self, fun ξ hξ => put_restrict_eq hξ⟩

end R

/-- New nodes `N` with free strings `f`, new height `ζ`; on the new heights each old node takes the
bit `b t ξ` of its parent `t`. -/
def _root_.OCA.RData.extend (x : RData) (N : Set Node) (ζ : Om1) (f : Node → Om1 → Bool)
    (b : Node → Om1 → Bool) : RData :=
  ⟨x.nodes ∪ N, ζ, fun r ξ =>
    if r ∈ x.nodes then (if ξ < x.height then x.str r ξ else if ξ < ζ then b r.par ξ else false)
    else if r ∈ N ∧ ξ < ζ then f r ξ else false⟩

theorem RData.extend_str_old {x : RData} {N : Set Node} {ζ : Om1} {f b : Node → Om1 → Bool}
    {r : Node} (hr : r ∈ x.nodes) {ξ : Om1} (hξ : ξ < x.height) :
    (x.extend N ζ f b).str r ξ = x.str r ξ := by
  simp [RData.extend, hr, hξ]

theorem RData.extend_str_old_new {x : RData} {N : Set Node} {ζ : Om1} {f b : Node → Om1 → Bool}
    {r : Node} (hr : r ∈ x.nodes) {ξ : Om1} (hξ : x.height ≤ ξ) (hξζ : ξ < ζ) :
    (x.extend N ζ f b).str r ξ = b r.par ξ := by
  simp [RData.extend, hr, not_lt.2 hξ, hξζ]

theorem RData.extend_str_new {x : RData} {N : Set Node} {ζ : Om1} {f b : Node → Om1 → Bool}
    {r : Node} (hr : r ∉ x.nodes) (hrN : r ∈ N) {ξ : Om1} (hξζ : ξ < ζ) :
    (x.extend N ζ f b).str r ξ = f r ξ := by
  simp [RData.extend, hr, hrN, hξζ]

namespace R

variable {α : WithTop Th} {ρ : Th}

/-- §2.4: "新加入的节点在这次延伸中可自由选择其串", "在新增的高度区间上，原条件所列的同父节点必须取相同的
位". Countably many nodes of the layer are added with arbitrary strings `f` below the new height
`ζ`, and on the new heights the old nodes take the bits `b t ξ` of their parents. -/
theorem extend (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {N : Set Node} (hN : N.Countable) (hND : N ⊆ D ρ) {ζ : Om1} (hζ : (p ρ).r.height ≤ ζ)
    (f b : Node → Om1 → Bool) :
    ∃ q ∈ Cs α, Cle α q p ∧ (q ρ).r = (p ρ).r.extend N ζ f b ∧ ∀ ξ, ξ ≠ ρ → q ξ = p ξ := by
  have hl := hp.2.2 ρ hρα
  rw [spec_legal_R hρ] at hl
  obtain ⟨-, -, hsm, hnD⟩ := hl
  have hs : ((p ρ).r.extend N ζ f b).Small := by
    refine ⟨hsm.1.union hN, fun r ξ h => ?_⟩
    by_cases h1 : r ∈ (p ρ).r.nodes
    · by_cases h2 : ξ < (p ρ).r.height
      · rw [RData.extend_str_old h1 h2] at h
        exact ⟨Or.inl h1, lt_of_lt_of_le (hsm.2 r ξ h).2 hζ⟩
      · by_cases h3 : ξ < ζ
        · exact ⟨Or.inl h1, h3⟩
        · simp only [RData.extend] at h
          rw [if_pos h1, if_neg h2, if_neg h3] at h
          exact absurd h (by decide)
    · by_cases h4 : r ∈ N ∧ ξ < ζ
      · exact ⟨Or.inr h4.1, h4.2⟩
      · simp only [RData.extend] at h
        rw [if_neg h1, if_neg h4] at h
        exact absurd h (by decide)
  have he : RExt ((p ρ).r.extend N ζ f b) (p ρ).r := by
    refine ⟨Set.subset_union_left, hζ, fun r hr ξ hξ => RData.extend_str_old hr hξ, ?_⟩
    intro r hr r' hr' hpar ξ h1 h2
    have h2' : ξ < ζ := h2
    rw [RData.extend_str_old_new hr h1 h2', RData.extend_str_old_new hr' h1 h2', hpar]
  obtain ⟨q, hq, hqp, hqρ, hqo⟩ := put hρ hρα hp hs (Set.union_subset hnD hND) he
  exact ⟨q, hq, hqp, by rw [hqρ], hqo⟩

/-- §2.4: "同父各 A_r 模有界集相同". Below every condition there is `q` listing `r` and `r'`; if they
have the same parent, their strings agree from the height of `q` on in every stronger condition. -/
theorem modBounded (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {r r' : Node} (hr : r ∈ D ρ) (hr' : r' ∈ D ρ) (hpar : r.par = r'.par) :
    ∃ q ∈ Cs α, Cle α q p ∧ r ∈ (q ρ).r.nodes ∧ r' ∈ (q ρ).r.nodes ∧
      ∀ q', Cle α q' q → ∀ ζ, (q ρ).r.height ≤ ζ → ζ < (q' ρ).r.height →
        (q' ρ).r.str r ζ = (q' ρ).r.str r' ζ := by
  obtain ⟨q, hq, hqp, hqρ, -⟩ := extend hρ hρα hp ((Set.countable_singleton r).insert r')
    (Set.insert_subset hr' (Set.singleton_subset_iff.2 hr)) le_rfl (fun _ _ => false)
    (fun _ _ => false)
  have hrq : r ∈ (q ρ).r.nodes := by rw [hqρ]; exact Or.inr (Or.inr rfl)
  have hr'q : r' ∈ (q ρ).r.nodes := by rw [hqρ]; exact Or.inr (Or.inl rfl)
  exact ⟨q, hq, hqp, hrq, hr'q, fun q' hq' ζ h1 h2 => agree_after hρ hρα hq' hrq hr'q hpar h1 h2⟩

/-- §2.4: "每一份 A_r 都保留了无界多个非空槽，因为可以在任意高的非空槽处给该父节点下已列的串同时填 1".
Below every condition and above every height `ζ` there are `q` and `ξ ≥ ζ` such that `q` lists `r`
with bit `1` at `ξ`, and the slot `(t(r), ξ)` of the `T` layer `ρ - 1` is nonempty in `q`. -/
theorem unboundedA (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {r : Node} (hr : r ∈ D ρ) (ζ : Om1) :
    ∃ q ∈ Cs α, Cle α q p ∧ ∃ ξ, ζ ≤ ξ ∧ r ∈ (q ρ).r.nodes ∧ ξ < (q ρ).r.height ∧
      (q ρ).r.str r ξ = true ∧ (q (Th.pred ρ)).t.stem r.par ξ ≠ none := by
  have hγT : (Th.pred ρ).IsT := ThL.isT_pred hρ
  have hγρ : Th.pred ρ < ρ := ThL.pred_lt hρ
  have hγα : ((Th.pred ρ : Th) : WithTop Th) < α := lt_trans (ThL.coe_lt_coe.2 hγρ) hρα
  obtain ⟨q₁, hq₁, hq₁p, hq₁o, ξ, hξ1, -, -, hne⟩ :=
    T.fill hγT hγα hp (par_mem_D hρ hr) (max ζ (p ρ).r.height)
  have hq₁ρ : q₁ ρ = p ρ := hq₁o ρ hγρ
  obtain ⟨h₁, hh₁⟩ := Om1.exists_gt (Set.countable_singleton ξ)
  have hξh₁ : ξ < h₁ := hh₁ ξ rfl
  have hhξ : (q₁ ρ).r.height ≤ ξ := by rw [hq₁ρ]; exact (le_max_right _ _).trans hξ1
  obtain ⟨q, hq, hqq₁, hqρ, hqo⟩ := extend hρ hρα hq₁ (Set.countable_singleton r)
    (Set.singleton_subset_iff.2 hr) (hhξ.trans hξh₁.le) (fun _ ξ' => decide (ξ' = ξ))
    (fun t ξ' => decide (t = r.par ∧ ξ' = ξ))
  refine ⟨q, hq, Cle.trans hqq₁ hq₁p, ξ, (le_max_left _ _).trans hξ1, ?_, ?_, ?_, ?_⟩
  · rw [hqρ]; exact Or.inr rfl
  · rw [hqρ]; exact hξh₁
  · rw [hqρ]
    by_cases hr1 : r ∈ (q₁ ρ).r.nodes
    · rw [RData.extend_str_old_new hr1 hhξ hξh₁]
      simp
    · rw [RData.extend_str_new hr1 rfl hξh₁]
      simp
  · rw [hqo _ (ne_of_lt hγρ)]
    exact hne

/-! ### The freedom (5) -/

/-- Auxiliary for `exists_injective_mem`: the values chosen before the step `m`. -/
noncomputable def sdrAcc {β : Type} [Nonempty β] (T : ℕ → Set β) : ℕ → Finset β
  | 0 => ∅
  | m + 1 => insert (Classical.epsilon fun b => b ∈ T m ∧ b ∉ sdrAcc T m) (sdrAcc T m)

theorem sdrAcc_mem {β : Type} [Nonempty β] (T : ℕ → Set β) {k m : ℕ} (h : k < m) :
    Classical.epsilon (fun b => b ∈ T k ∧ b ∉ sdrAcc T k) ∈ sdrAcc T m := by
  induction m with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ m IH =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · exact Finset.mem_insert_of_mem (IH h')
    · exact Finset.mem_insert_self _ _

/-- Countably many uncountable sets have pairwise distinct representatives outside any countable
set. -/
theorem exists_injective_mem {ι β : Type} [Countable ι] (K : ι → Set β) (A : Set β)
    (hA : A.Countable) (hK : ∀ n, ¬ (K n).Countable) :
    ∃ g : ι → β, Function.Injective g ∧ ∀ n, g n ∈ K n ∧ g n ∉ A := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact ⟨isEmptyElim, fun a => isEmptyElim a, fun n => isEmptyElim n⟩
  have hK' : ∀ n, ¬ (K n \ A).Countable := fun n h =>
    hK n ((h.union hA).mono fun b hb => by
      by_cases hbA : b ∈ A
      · exact Or.inr hbA
      · exact Or.inl ⟨hb, hbA⟩)
  haveI : Nonempty β := by
    obtain ⟨b, hb⟩ := (Set.nonempty_iff_ne_empty (s := K n₀)).2 fun h =>
      hK n₀ (by rw [h]; exact Set.countable_empty)
    exact ⟨b⟩
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
  let T : ℕ → Set β := fun m => if h : ∃ n, enc n = m then K (Classical.choose h) \ A else Set.univ
  have hT : ∀ n, T (enc n) = K n \ A := by
    intro n
    have h : ∃ n', enc n' = enc n := ⟨n, rfl⟩
    simp only [T, dif_pos h]
    rw [henc (Classical.choose_spec h)]
  let v : ℕ → β := fun m => Classical.epsilon fun b => b ∈ T m ∧ b ∉ sdrAcc T m
  have hv : ∀ n, v (enc n) ∈ K n \ A ∧ v (enc n) ∉ sdrAcc T (enc n) := by
    intro n
    have hex : ∃ b, b ∈ T (enc n) ∧ b ∉ sdrAcc T (enc n) := by
      by_contra hno
      push_neg at hno
      apply hK' n
      rw [← hT n]
      exact (sdrAcc T (enc n)).countable_toSet.mono fun b hb => hno b hb
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    have h1' : v (enc n) ∈ T (enc n) := h1
    rw [hT n] at h1'
    exact ⟨h1', h2⟩
  refine ⟨fun n => v (enc n), fun a b hab => ?_, fun n => (hv n).1⟩
  have hab' : v (enc a) = v (enc b) := hab
  by_contra hne
  have hne' : enc a ≠ enc b := fun h => hne (henc h)
  rcases lt_or_gt_of_ne hne' with h | h
  · have hm : v (enc a) ∈ sdrAcc T (enc b) := sdrAcc_mem T h
    rw [hab'] at hm
    exact (hv b).2 hm
  · have hm : v (enc b) ∈ sdrAcc T (enc a) := sdrAcc_mem T h
    rw [← hab'] at hm
    exact (hv a).2 hm

/-- §2.4, the freedom (5), in the form used in §5.5 ("由 (5) 可同时选出所要求的不同节点，保留全部低位串";
"给定可数初段替换串和一块，在任一条件下先列出 r 并升高至超过此初段，再加入该块一个新节点，先写替换串，其后
抄 r 到当前高度。此后两者保持一致").  Given countably many requirements `n`, each with a node `r₀ n`
of the layer (the reference), an uncountable set `K n` of nodes of the same fibre (for instance the
fibre minus a set of size `< δ`, or a block of a fixed partition of the fibre into `δ` blocks of size
`δ`), a height `η n` and a string `s n`, there are `q ≤ p` and pairwise distinct new nodes
`r' n ∈ K n`, not listed in `p` and different from all `r₀ m`, such that `q` lists all of them, its
height is at least every `η n`, the string of `r' n` is `s n` below `η n` and copies that of `r₀ n`
from `η n` to the height of `q`.  By `R.agree_after` they keep agreeing in every stronger condition,
so `A_{r' n} = (s n ∩ η n) ∪ (A_{r₀ n} \ η n)` in the generic.  Only the layer `ρ` changes. -/
theorem five (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {ι : Type} [Countable ι] (r₀ : ι → Node) (hr₀ : ∀ n, r₀ n ∈ D ρ) (η : ι → Om1)
    (s : ι → Om1 → Bool) (K : ι → Set Node) (hK : ∀ n, K n ⊆ {r | r ∈ D ρ ∧ r.par = (r₀ n).par})
    (hKc : ∀ n, ¬ (K n).Countable) :
    ∃ q ∈ Cs α, Cle α q p ∧ (∀ ξ, ξ ≠ ρ → q ξ = p ξ) ∧
      ∃ r' : ι → Node, Function.Injective r' ∧ ∀ n, r' n ∈ K n ∧ r' n ∉ (p ρ).r.nodes ∧
        (∀ m, r' n ≠ r₀ m) ∧ r₀ n ∈ (q ρ).r.nodes ∧ r' n ∈ (q ρ).r.nodes ∧
        η n ≤ (q ρ).r.height ∧ (∀ ξ < η n, (q ρ).r.str (r' n) ξ = s n ξ) ∧
        ∀ ξ, η n ≤ ξ → ξ < (q ρ).r.height → (q ρ).r.str (r' n) ξ = (q ρ).r.str (r₀ n) ξ := by
  have hl := hp.2.2 ρ hρα
  rw [spec_legal_R hρ] at hl
  obtain ⟨-, -, hsm, -⟩ := hl
  -- the new nodes
  obtain ⟨r', hinj, hr'⟩ := exists_injective_mem K ((p ρ).r.nodes ∪ Set.range r₀)
    (hsm.1.union (Set.countable_range r₀)) hKc
  -- the new height
  obtain ⟨h₁, hh₁⟩ := Om1.exists_gt
    ((Set.countable_range η).insert (p ρ).r.height)
  have hph : (p ρ).r.height < h₁ := hh₁ _ (Set.mem_insert _ _)
  have hηh : ∀ n, η n < h₁ := fun n => hh₁ _ (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  -- step A: list the references and raise the height
  obtain ⟨qA, hqA, hqAp, hqAρ, hqAo⟩ := extend hρ hρα hp (Set.countable_range r₀)
    (Set.range_subset_iff.2 hr₀) hph.le (fun _ _ => false) (fun _ _ => false)
  have hqAh : (qA ρ).r.height = h₁ := by rw [hqAρ]; rfl
  have hqAn : (qA ρ).r.nodes = (p ρ).r.nodes ∪ Set.range r₀ := by rw [hqAρ]; rfl
  -- step B: add the new nodes with the replacement strings followed by a copy of the reference
  let fB : Node → Om1 → Bool := fun r ξ =>
    if h : ∃ n, r' n = r then
      (if ξ < η (Classical.choose h) then s (Classical.choose h) ξ
        else (qA ρ).r.str (r₀ (Classical.choose h)) ξ)
    else false
  have hfB : ∀ n ξ, fB (r' n) ξ = if ξ < η n then s n ξ else (qA ρ).r.str (r₀ n) ξ := by
    intro n ξ
    have h : ∃ m, r' m = r' n := ⟨n, rfl⟩
    have hc : Classical.choose h = n := hinj (Classical.choose_spec h)
    simp only [fB, dif_pos h, hc]
  have hND : Set.range r' ⊆ D ρ := Set.range_subset_iff.2 fun n => ((hK n) (hr' n).1).1
  obtain ⟨q, hq, hqqA, hqρ, hqo⟩ := extend hρ hρα hqA (Set.countable_range r') hND le_rfl fB
    (fun _ _ => false)
  have hnotA : ∀ n, r' n ∉ (qA ρ).r.nodes := by
    intro n hn
    rw [hqAn] at hn
    exact (hr' n).2 hn
  refine ⟨q, hq, Cle.trans hqqA hqAp, fun ξ hξ => by rw [hqo ξ hξ, hqAo ξ hξ], r', hinj,
    fun n => ⟨(hr' n).1, fun h => (hr' n).2 (Set.mem_union_left _ h),
      fun m h => (hr' n).2 (Set.mem_union_right _ (Set.mem_range.2 ⟨m, h.symm⟩)),
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hqρ]
    refine Set.mem_union_left _ ?_
    rw [hqAn]
    exact Set.mem_union_right _ (Set.mem_range_self n)
  · rw [hqρ]
    exact Set.mem_union_right _ (Set.mem_range_self n)
  · rw [hqρ]
    exact (hηh n).le.trans (le_of_eq hqAh.symm)
  · intro ξ hξ
    have hξh : ξ < (qA ρ).r.height := by rw [hqAh]; exact lt_trans hξ (hηh n)
    rw [hqρ, RData.extend_str_new (hnotA n) (Set.mem_range_self n) hξh, hfB, if_pos hξ]
  · intro ξ h1 h2
    have hξh : ξ < (qA ρ).r.height := by
      rw [hqρ] at h2
      exact h2
    have hr₀A : r₀ n ∈ (qA ρ).r.nodes := by
      rw [hqAn]; exact Set.mem_union_right _ (Set.mem_range_self n)
    rw [hqρ, RData.extend_str_new (hnotA n) (Set.mem_range_self n) hξh, hfB, if_neg (not_lt.2 h1),
      RData.extend_str_old hr₀A hξh]

end R

/-! ## The generic cliques cover the finite cliques (§2.4, after (6))

`[a is a finite clique of K_r]` and the generic cliques are Boolean values in the final forcing
`ℙ = PP`.  The proof adds `a` to an unused factor `(r, n)`.  The legality of the new word is a
clique statement in `C_{ρ+1} * S_ρ` (`cliqueVal`), and we transfer the clique statement from `ℙ` to
`C_{ρ+1} * S_ρ` along the projection `projQ` (restriction of both components), which has the lifting
property `lift_projQ` (a stronger pair of `C_{ρ+1} * S_ρ` is the projection of a stronger condition
of `ℙ`).  The transfer is proved for all countable Boolean formulas whose atoms are downward closed
(`transfer`). -/

section Words

theorem Word.ext' {v w : Word} (h1 : v.str = w.str) (h2 : v.fin = w.fin) : v = w := by
  cases v; cases w; cases h1; cases h2; rfl

theorem Word.restrict_restrict (w : Word) (J J' : Set Node) :
    (w.restrict J).restrict J' = w.restrict (J ∩ J') := by
  apply Word.ext'
  · funext i
    simp only [Word.restrict, Set.mem_inter_iff]
    by_cases h1 : Node.cohen i ∈ J <;> by_cases h2 : Node.cohen i ∈ J' <;> simp [h1, h2]
  · funext r n
    simp only [Word.restrict, Set.mem_inter_iff]
    by_cases h1 : r ∈ J <;> by_cases h2 : r ∈ J' <;> simp [h1, h2]

theorem Word.below_below (w : Word) {ρ' ρ'' : Th} (h : ρ'' ≤ ρ') :
    (w.below ρ').below ρ'' = w.below ρ'' := by
  unfold Word.below
  rw [Word.restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨lt_of_lt_of_le h' h, h'⟩⟩

theorem Word.atLayer_below (w : Word) {ρ' ρ'' : Th} (h : ρ'' < ρ') :
    (w.below ρ').atLayer ρ'' = w.atLayer ρ'' := by
  unfold Word.below Word.atLayer
  rw [Word.restrict_restrict]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩

theorem Word.below_fin_lt (w : Word) {ρ : Th} {r : Node} (h : r.layer < ρ) (n : ℕ) :
    (w.below ρ).fin r n = w.fin r n := by
  simp only [Word.below, Word.restrict, Set.mem_setOf_eq, if_pos h]

theorem Word.below_fin_ge (w : Word) {ρ : Th} {r : Node} (h : ¬ r.layer < ρ) (n : ℕ) :
    (w.below ρ).fin r n = ∅ := by
  simp only [Word.below, Word.restrict, Set.mem_setOf_eq, if_neg h]

theorem Word.below_str_lt (w : Word) {ρ : Th} {i : Dl} (h : (Node.cohen i).layer < ρ) :
    (w.below ρ).str i = w.str i := by
  simp only [Word.below, Word.restrict, Set.mem_setOf_eq, if_pos h]

theorem Word.below_str_ge (w : Word) {ρ : Th} {i : Dl} (h : ¬ (Node.cohen i).layer < ρ) :
    (w.below ρ).str i = [] := by
  simp only [Word.below, Word.restrict, Set.mem_setOf_eq, if_neg h]

theorem Word.atLayer_fin_eq (w : Word) {ρ : Th} {r : Node} (h : r.layer = ρ) (n : ℕ) :
    (w.atLayer ρ).fin r n = w.fin r n := by
  simp only [Word.atLayer, Word.restrict, Set.mem_setOf_eq, if_pos h]

theorem Word.atLayer_fin_ne (w : Word) {ρ : Th} {r : Node} (h : ¬ r.layer = ρ) (n : ℕ) :
    (w.atLayer ρ).fin r n = ∅ := by
  simp only [Word.atLayer, Word.restrict, Set.mem_setOf_eq, if_neg h]

theorem Word.atLayer_str_eq (w : Word) {ρ : Th} {i : Dl} (h : (Node.cohen i).layer = ρ) :
    (w.atLayer ρ).str i = w.str i := by
  simp only [Word.atLayer, Word.restrict, Set.mem_setOf_eq, if_pos h]

theorem Word.atLayer_str_ne (w : Word) {ρ : Th} {i : Dl} (h : ¬ (Node.cohen i).layer = ρ) :
    (w.atLayer ρ).str i = [] := by
  simp only [Word.atLayer, Word.restrict, Set.mem_setOf_eq, if_neg h]

/-- Two words with the same factors and strings at the layer `ρ` have the same part there. -/
theorem Word.atLayer_congr {v w : Word} {ρ : Th}
    (hs : ∀ i, (Node.cohen i).layer = ρ → v.str i = w.str i)
    (hf : ∀ r n, r.layer = ρ → v.fin r n = w.fin r n) : v.atLayer ρ = w.atLayer ρ := by
  apply Word.ext'
  · funext i
    by_cases h : (Node.cohen i).layer = ρ
    · rw [Word.atLayer_str_eq _ h, Word.atLayer_str_eq _ h, hs i h]
    · rw [Word.atLayer_str_ne _ h, Word.atLayer_str_ne _ h]
  · funext r n
    by_cases h : r.layer = ρ
    · rw [Word.atLayer_fin_eq _ h, Word.atLayer_fin_eq _ h, hf r n h]
    · rw [Word.atLayer_fin_ne _ h, Word.atLayer_fin_ne _ h]

theorem Word.restrict_le {v w : Word} (h : v ≤ w) (J : Set Node) : v.restrict J ≤ w.restrict J := by
  refine ⟨fun i => ?_, fun r n => ?_⟩
  · simp only [Word.restrict]
    split_ifs
    · exact h.1 i
    · exact List.prefix_refl _
  · simp only [Word.restrict]
    split_ifs
    · exact h.2 r n
    · exact subset_rfl

theorem Word.restrict_fin {w : Word} (hw : w.Fin) (J : Set Node) : (w.restrict J).Fin := by
  refine ⟨hw.1.subset fun i hi => ?_, hw.2.subset fun rn hrn => ?_⟩
  · simp only [Word.restrict, Set.mem_setOf_eq] at hi ⊢
    split_ifs at hi
    · exact hi
    · exact absurd rfl hi
  · simp only [Word.restrict, Set.mem_setOf_eq] at hrn ⊢
    split_ifs at hrn
    · exact hrn
    · exact absurd rfl hrn

theorem Word.supp_restrict (w : Word) (J : Set Node) : (w.restrict J).supp ⊆ w.supp ∩ J := by
  rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
  · simp only [Word.restrict] at hi
    split_ifs at hi with h
    · exact ⟨Or.inl ⟨i, rfl, hi⟩, h⟩
    · exact absurd rfl hi
  · simp only [Word.restrict] at hk
    split_ifs at hk with h
    · exact ⟨Or.inr ⟨k, hk⟩, h⟩
    · exact absurd rfl hk

theorem Word.restrict_isR {w : Word} (hw : ∀ r n, w.fin r n ≠ ∅ → r.IsRNode) (J : Set Node) :
    ∀ r n, (w.restrict J).fin r n ≠ ∅ → r.IsRNode := by
  intro r n h
  simp only [Word.restrict] at h
  split_ifs at h
  · exact hw r n h
  · exact absurd rfl h

/-- If the support of `w` lies below `ρ`, then `v ≤ w` only depends on the part of `v` below `ρ`. -/
theorem Word.le_below_iff {v w : Word} {ρ : Th} (hw : ∀ n ∈ w.supp, n.layer < ρ) :
    v.below ρ ≤ w ↔ v ≤ w := by
  have hs : ∀ i, ¬ (Node.cohen i).layer < ρ → w.str i = [] := fun i hi => by
    by_contra h
    exact hi (hw _ (Or.inl ⟨i, rfl, h⟩))
  have hf : ∀ r n, ¬ r.layer < ρ → w.fin r n = ∅ := fun r n hi => by
    by_contra h
    exact hi (hw _ (Or.inr ⟨n, h⟩))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun r n => ?_⟩
    · have := h1 i
      simp only [Word.below, Word.restrict, Set.mem_setOf_eq] at this
      split_ifs at this with h
      · exact this
      · rw [hs i h]; exact List.nil_prefix
    · have := h2 r n
      simp only [Word.below, Word.restrict, Set.mem_setOf_eq] at this
      split_ifs at this with h
      · exact this
      · rw [hf r n h]; exact Finset.empty_subset _
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun r n => ?_⟩
    · simp only [Word.below, Word.restrict, Set.mem_setOf_eq]
      split_ifs with h
      · exact h1 i
      · rw [hs i h]
    · simp only [Word.below, Word.restrict, Set.mem_setOf_eq]
      split_ifs with h
      · exact h2 r n
      · rw [hf r n h]

theorem Word.below_eq_self {w : Word} {ρ : Th} (hw : ∀ n ∈ w.supp, n.layer < ρ) :
    w.below ρ = w := by
  apply Word.ext'
  · funext i
    simp only [Word.below, Word.restrict, Set.mem_setOf_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hw _ (Or.inl ⟨i, rfl, Ne.symm hne⟩))
  · funext r n
    simp only [Word.below, Word.restrict, Set.mem_setOf_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hw _ (Or.inr ⟨n, Ne.symm hne⟩))

end Words

theorem PT.ext_val {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}
    {x y : PT H cv α β} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem CT.ext_val {H : Th → LayerSpec} {α : WithTop Th} {a b : CT H α} (h : a.val = b.val) :
    a = b := by
  cases a; cases b; cases h; rfl

/-- The prefix of a condition of `C_α` below `ξ ≤ α` is a condition of `C_ξ`. -/
theorem restrict_mem_spec {α : WithTop Th} {c : Cond} (hc : c ∈ Cs α) {ξ : Th}
    (hξ : (ξ : WithTop Th) ≤ α) : c.restrict ξ ∈ Cs ξ := by
  refine ⟨Cond.restrict_small hc.1 ξ, fun η hη => restrict_not_lt fun h => hη (ThL.coe_lt_coe.2 h),
    fun η hη => ?_⟩
  have h := ThL.coe_lt_coe.1 hη
  rw [restrict_restrict h.le, restrict_lt h]
  exact hc.2.2 η (lt_of_lt_of_le hη hξ)

/-- Restriction of the order of `C_α` to `C_ξ`. -/
theorem cle_restrict {α : WithTop Th} {a b : Cond} (h : Cle α a b) {ξ : Th}
    (hξ : (ξ : WithTop Th) ≤ α) : Cle ξ (a.restrict ξ) (b.restrict ξ) := by
  obtain ⟨ha, hb, hab⟩ := h
  refine ⟨restrict_mem_spec ha hξ, restrict_mem_spec hb hξ, ?_⟩
  refine T.rtg_map (fun x : CT spec α => (⟨x.val.restrict ξ, restrict_mem_spec x.mem hξ⟩ : CT spec ξ))
    (fun x y hxy => ?_) hab
  intro η hη
  have h := ThL.coe_lt_coe.1 hη
  show (x.val.restrict ξ).restrict η ∈ (spec η).le (x.val.restrict ξ η) (y.val.restrict ξ η)
  rw [restrict_restrict h.le, restrict_lt h, restrict_lt h]
  exact hxy η (lt_of_lt_of_le hη hξ)

theorem layer_lt_of_mem_Dlt {n : Node} {β : WithTop Th} (hn : n ∈ Dlt β) :
    (n.layer : WithTop Th) < β := by
  obtain ⟨η, hη, hn⟩ := hn
  rw [layer_of_mem_spec_nodes hn]
  exact hη

theorem mem_Dlt_of {n : Node} {α : WithTop Th} (hn : n ∈ Dlt α) {β : WithTop Th}
    (hl : (n.layer : WithTop Th) < β) : n ∈ Dlt β := by
  obtain ⟨η, -, hn'⟩ := hn
  exact ⟨η, by rw [← layer_of_mem_spec_nodes hn']; exact hl, hn'⟩

/-! ### Clique statements -/

theorem cliqueRO_congr {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {ρ : Th}
    {v w : Word} (h : ∀ r n, r.layer = ρ → v.fin r n = w.fin r n) :
    cliqueRO H cv ρ v = cliqueRO H cv ρ w := by
  unfold cliqueRO
  refine iInf_congr fun r => iInf_congr fun n => iInf_congr fun hr => ?_
  rw [h r n hr]

/-- The clique valuation at `ρ` only reads the factors of the layer `ρ`. -/
theorem cliqueVal_congr_word {ρ : Th} {v w : Word} (h : ∀ r n, r.layer = ρ → v.fin r n = w.fin r n) :
    cliqueVal spec ρ v = cliqueVal spec ρ w := by
  rw [cliqueVal_spec, cliqueVal_spec, cliqueRO_congr h]

/-- `[S is a clique of K_r]` for a finite set `S` of slot numbers: the factor statement of
`cliqueRO`. -/
def cliqueFac {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {α β : WithTop Th}
    (ρ : Th) (r : Node) (S : Finset Om1) : RO (PT H cv α β) :=
  (⨅ ξ ∈ S, (BForm.meets (inAAtom ρ r ξ)).val ⊓ (BForm.meets (filledAtom ρ.pred r.par ξ)).val) ⊓
    (⨅ ξ ∈ S, ⨅ ξ' ∈ S, ⨅ (_ : ξ ≠ ξ'),
      (adjF (slotBits ρ.pred r.par ξ) (slotBits ρ.pred r.par ξ')).val)

theorem cliqueRO_eq {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} (ρ : Th) (w : Word) :
    cliqueRO H cv ρ w = ⨅ (r : Node) (n : ℕ) (_ : r.layer = ρ), cliqueFac ρ r (w.fin r n) := rfl

theorem cliqueFac_empty {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)}
    {α β : WithTop Th} (ρ : Th) (r : Node) : (cliqueFac ρ r ∅ : RO (PT H cv α β)) = ⊤ := by
  simp [cliqueFac]

/-! ### Legality of words of `ℙ`, layer by layer -/

/-- A pair of `C_{ρ'+1} * S_{ρ'}` from a condition of `ℙ`'s first component and a word all of whose
clique statements below `ρ'` hold. -/
theorem pair_mem_Q {c : Cond} (hc : c ∈ Cs ⊤) {w : Word} (hwF : w.Fin) (hwS : w.supp ⊆ Dlt ⊤)
    (hwR : ∀ r n, w.fin r n ≠ ∅ → r.IsRNode) (ρ' : Th)
    (IH : ∀ ρ'' < ρ', ρ''.IsR → w.atLayer ρ'' ≠ Word.empty →
      (c.restrict ρ''.succ, w.below ρ'') ∈ cliqueVal spec ρ'' w) :
    (c.restrict ρ'.succ, w.below ρ') ∈
      PSet spec (cliqueVal spec) (ρ'.succ : WithTop Th) (ρ' : WithTop Th) := by
  refine ⟨restrict_mem_spec hc le_top, Word.restrict_fin hwF _, fun n hn => ?_,
    Word.restrict_isR hwR _, fun ρ'' hR hρ'' hne => ?_⟩
  · obtain ⟨hn1, hn2⟩ := Word.supp_restrict w _ hn
    exact mem_Dlt_of (hwS hn1) (ThL.coe_lt_coe.2 hn2)
  · have h := ThL.coe_lt_coe.1 hρ''
    have hle : ρ''.succ ≤ ρ'.succ := (ThL.succ_le_succ_iff).2 h.le
    rw [restrict_restrict hle, Word.below_below w h.le]
    rw [Word.atLayer_below w h] at hne
    rw [cliqueVal_congr_word (v := w.below ρ') (w := w) (fun r n hr =>
      Word.below_fin_lt w (hr ▸ h) n)]
    exact IH ρ'' h hR hne

/-- A pair `(c, w)` is a condition of `ℙ` as soon as, layer by layer, the clique statement of each
`R` layer holds given those of the earlier layers. -/
theorem mem_PP_of {c : Cond} (hc : c ∈ Cs ⊤) {w : Word} (hwF : w.Fin) (hwS : w.supp ⊆ Dlt ⊤)
    (hwR : ∀ r n, w.fin r n ≠ ∅ → r.IsRNode)
    (h : ∀ ρ', ρ'.IsR → w.atLayer ρ' ≠ Word.empty →
      (∀ ρ'' < ρ', ρ''.IsR → w.atLayer ρ'' ≠ Word.empty →
        (c.restrict ρ''.succ, w.below ρ'') ∈ cliqueVal spec ρ'' w) →
      (c.restrict ρ'.succ, w.below ρ') ∈ cliqueVal spec ρ' w) :
    (c, w) ∈ PSet spec (cliqueVal spec) ⊤ ⊤ := by
  have key : ∀ ρ', ρ'.IsR → w.atLayer ρ' ≠ Word.empty →
      (c.restrict ρ'.succ, w.below ρ') ∈ cliqueVal spec ρ' w := by
    intro ρ'
    induction ρ' using WellFoundedLT.induction with
    | _ ρ' IH => exact fun hR hne => h ρ' hR hne fun ρ'' hlt => IH ρ'' hlt
  exact ⟨hc, hwF, hwS, hwR, fun ρ' hR _ hne => key ρ' hR hne⟩

/-- Going down from a condition of `ℙ`: a stronger first component and a stronger word with the
same factors at the layer `ρ'` keep the clique statement of `ρ'`. -/
theorem clique_down {c c' : Cond} {w w' : Word} (hc : c ∈ Cs ⊤)
    (hc' : (c', w') ∈ PSet spec (cliqueVal spec) ⊤ ⊤) (hcc : Cle ⊤ c c') (hww : w ≤ w')
    (hwF : w.Fin) (hwS : w.supp ⊆ Dlt ⊤) (hwR : ∀ r n, w.fin r n ≠ ∅ → r.IsRNode) {ρ' : Th}
    (hR : ρ'.IsR) (hne : w'.atLayer ρ' ≠ Word.empty)
    (hfin : ∀ r n, r.layer = ρ' → w.fin r n = w'.fin r n)
    (IH : ∀ ρ'' < ρ', ρ''.IsR → w.atLayer ρ'' ≠ Word.empty →
      (c.restrict ρ''.succ, w.below ρ'') ∈ cliqueVal spec ρ'' w) :
    (c.restrict ρ'.succ, w.below ρ') ∈ cliqueVal spec ρ' w := by
  have hY := hc'.2.2.2.2 ρ' hR (WithTop.coe_lt_top _) hne
  rw [cliqueVal_spec, if_pos hR] at hY ⊢
  obtain ⟨Y, hY, hYv⟩ := hY
  let Z : Pt (ρ'.succ : WithTop Th) (ρ' : WithTop Th) :=
    ⟨(c.restrict ρ'.succ, w.below ρ'), pair_mem_Q hc hwF hwS hwR ρ' IH⟩
  have hZY : Z ≤ Y := by
    have hY1 : (⟨Y.val.1, Y.mem.1⟩ : CT spec (ρ'.succ : WithTop Th)) =
        ⟨c'.restrict ρ'.succ, restrict_mem_spec hc'.1 le_top⟩ := CT.ext_val (by
          show Y.val.1 = c'.restrict ρ'.succ
          rw [hYv])
    refine ⟨?_, ?_⟩
    · show (⟨c.restrict ρ'.succ, _⟩ : CT spec (ρ'.succ : WithTop Th)) ≤ ⟨Y.val.1, Y.mem.1⟩
      rw [hY1]
      exact (cle_restrict hcc le_top).2.2
    · show w.below ρ' ≤ Y.val.2
      rw [hYv]
      exact Word.restrict_le hww _
  refine ⟨Z, ?_, rfl⟩
  rw [cliqueRO_congr hfin]
  exact (cliqueRO spec (cliqueVal spec) ρ' w').isRegular.down hY hZY

/-! ### Transfer of Boolean values along a projection -/

section Pull

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Pull back a Boolean formula along a map (atoms are replaced by their preimages). -/
def _root_.OCA.BForm.pull (π : P → Q) : BForm Q → BForm P
  | .meets A => .meets (π ⁻¹' A)
  | .not φ => .not (BForm.pull π φ)
  | .iInf φ => .iInf fun n => BForm.pull π (φ n)
  | .iSup φ => .iSup fun n => BForm.pull π (φ n)

/-- All atoms of a formula are downward closed. -/
def _root_.OCA.BForm.AtomsDown : BForm Q → Prop
  | .meets A => ∀ ⦃a b : Q⦄, a ∈ A → b ≤ a → b ∈ A
  | .not φ => BForm.AtomsDown φ
  | .iInf φ => ∀ n, BForm.AtomsDown (φ n)
  | .iSup φ => ∀ n, BForm.AtomsDown (φ n)

theorem forces_meets_down {R : Type} [Preorder R] {A : Set R}
    (hA : ∀ ⦃a b : R⦄, a ∈ A → b ≤ a → b ∈ A) {q : R} :
    q ⊩ (BForm.meets A).val ↔ ∀ q' ≤ q, ∃ r ≤ q', r ∈ A := by
  rw [BForm.val_meets, forces_iSup_ι]
  constructor
  · intro h q' hq'
    obtain ⟨r, hr, a, ha, hra⟩ := h q' hq'
    exact ⟨r, hr, hA ha hra⟩
  · intro h q' hq'
    obtain ⟨r, hr, hrA⟩ := h q' hq'
    exact ⟨r, hr, r, hrA, le_rfl⟩

/-- Boolean values transfer along a monotone map with the lifting property, for formulas with
downward closed atoms. -/
theorem transfer (π : P → Q) (hmono : ∀ a b : P, a ≤ b → π a ≤ π b)
    (hlift : ∀ (y : P) (s : Q), s ≤ π y → ∃ z ≤ y, π z ≤ s) :
    ∀ φ : BForm Q, φ.AtomsDown → ∀ y : P, y ⊩ (BForm.pull π φ).val ↔ π y ⊩ φ.val := by
  intro φ
  induction φ with
  | meets A =>
    intro hA y
    have hA' : ∀ ⦃a b : P⦄, a ∈ π ⁻¹' A → b ≤ a → b ∈ π ⁻¹' A :=
      fun a b ha hba => hA ha (hmono b a hba)
    show y ⊩ (BForm.meets (π ⁻¹' A)).val ↔ _
    rw [forces_meets_down hA', forces_meets_down hA]
    constructor
    · intro h s hs
      obtain ⟨z, hzy, hzs⟩ := hlift y s hs
      obtain ⟨z', hz'z, hz'A⟩ := h z hzy
      exact ⟨π z', (hmono z' z hz'z).trans hzs, hz'A⟩
    · intro h y' hy'
      obtain ⟨s, hs, hsA⟩ := h (π y') (hmono y' y hy')
      obtain ⟨z, hzy', hzs⟩ := hlift y' s hs
      exact ⟨z, hzy', hA hsA hzs⟩
  | not φ IH =>
    intro hφ y
    show y ⊩ (BForm.pull π φ).valᶜ ↔ π y ⊩ φ.valᶜ
    rw [forces_compl, forces_compl]
    constructor
    · intro h s hs hsφ
      obtain ⟨z, hzy, hzs⟩ := hlift y s hs
      exact h z hzy ((IH hφ z).2 (hsφ.mono hzs))
    · intro h y' hy' hy'φ
      exact h (π y') (hmono y' y hy') ((IH hφ y').1 hy'φ)
  | iInf φ IH =>
    intro hφ y
    show y ⊩ ⨅ n, (BForm.pull π (φ n)).val ↔ π y ⊩ ⨅ n, (φ n).val
    rw [forces_iInf, forces_iInf]
    exact forall_congr' fun n => IH n (hφ n) y
  | iSup φ IH =>
    intro hφ y
    show y ⊩ ⨆ n, (BForm.pull π (φ n)).val ↔ π y ⊩ ⨆ n, (φ n).val
    rw [forces_iSup, forces_iSup]
    constructor
    · intro h s hs
      obtain ⟨z, hzy, hzs⟩ := hlift y s hs
      obtain ⟨z', hz'z, n, hz'⟩ := h z hzy
      exact ⟨π z', (hmono z' z hz'z).trans hzs, n, (IH n (hφ n) z').1 hz'⟩
    · intro h y' hy'
      obtain ⟨s, hs, n, hsn⟩ := h (π y') (hmono y' y hy')
      obtain ⟨z, hzy', hzs⟩ := hlift y' s hs
      exact ⟨z, hzy', n, (IH n (hφ n) z).2 (hsn.mono hzs)⟩

/-- Preimages of name bits. -/
def pullBits (π : P → Q) (x : Bits Q) : Bits P := fun n b => π ⁻¹' x n b

theorem pull_and (π : P → Q) (φ ψ : BForm Q) :
    BForm.pull π (BF.and φ ψ) = BF.and (BForm.pull π φ) (BForm.pull π ψ) := by
  show BForm.iInf _ = BForm.iInf _
  congr 1
  funext n
  by_cases h : n = 0 <;> simp [h]

theorem pull_or (π : P → Q) (φ ψ : BForm Q) :
    BForm.pull π (BF.or φ ψ) = BF.or (BForm.pull π φ) (BForm.pull π ψ) := by
  show BForm.iSup _ = BForm.iSup _
  congr 1
  funext n
  by_cases h : n = 0 <;> simp [h]

theorem pull_bitF (π : P → Q) (x : Bits Q) (n : ℕ) (v : Fin 3) :
    BForm.pull π (bitF x n v) = bitF (pullBits π x) n v := by
  unfold bitF
  split_ifs
  · rfl
  · rw [pull_and]; rfl
  · rw [pull_and]; rfl

theorem pull_adjF (π : P → Q) (x x' : Bits Q) :
    BForm.pull π (adjF x x') = adjF (pullBits π x) (pullBits π x') := by
  show BForm.iSup _ = BForm.iSup _
  congr 1
  funext n
  rw [pull_or, pull_and, pull_and, pull_bitF, pull_bitF, pull_bitF, pull_bitF]

theorem atomsDown_and {φ ψ : BForm Q} (hφ : φ.AtomsDown) (hψ : ψ.AtomsDown) :
    (BF.and φ ψ).AtomsDown := by
  intro n
  by_cases h : n = 0
  · simp only [h, if_pos rfl]; exact hφ
  · simp only [h, if_false]; exact hψ

theorem atomsDown_or {φ ψ : BForm Q} (hφ : φ.AtomsDown) (hψ : ψ.AtomsDown) :
    (BF.or φ ψ).AtomsDown := by
  intro n
  by_cases h : n = 0
  · simp only [h, if_pos rfl]; exact hφ
  · simp only [h, if_false]; exact hψ

theorem atomsDown_bitF {x : Bits Q} (hx : ∀ n b, ∀ ⦃a c : Q⦄, a ∈ x n b → c ≤ a → c ∈ x n b)
    (n : ℕ) (v : Fin 3) : (bitF x n v).AtomsDown := by
  unfold bitF
  split_ifs
  · exact hx n false
  · exact atomsDown_and (hx n false) (hx n true)
  · exact atomsDown_and (hx n false) (hx n true)

theorem atomsDown_adjF {x x' : Bits Q}
    (hx : ∀ n b, ∀ ⦃a c : Q⦄, a ∈ x n b → c ≤ a → c ∈ x n b)
    (hx' : ∀ n b, ∀ ⦃a c : Q⦄, a ∈ x' n b → c ≤ a → c ∈ x' n b) : (adjF x x').AtomsDown :=
  fun n => atomsDown_or (atomsDown_and (atomsDown_bitF hx n 0) (atomsDown_bitF hx' n 1))
    (atomsDown_and (atomsDown_bitF hx n 1) (atomsDown_bitF hx' n 0))

end Pull

/-! ### The projection `ℙ → C_{ρ+1} * S_ρ` -/

/-- `C_{ρ+1} * S_ρ`. -/
abbrev Qρ (ρ : Th) : Type := Pt (ρ.succ : WithTop Th) (ρ : WithTop Th)

/-- The projection of a condition of `ℙ`: both components restricted. -/
def projQ (ρ : Th) (y : PP) : Qρ ρ :=
  ⟨(y.val.1.restrict ρ.succ, y.val.2.below ρ),
    pair_mem_Q y.mem.1 y.mem.2.1 y.mem.2.2.1 y.mem.2.2.2.1 ρ
      fun ρ'' _ hR hne => y.mem.2.2.2.2 ρ'' hR (WithTop.coe_lt_top _) hne⟩

theorem projQ_mono (ρ : Th) (a b : PP) (h : a ≤ b) : projQ ρ a ≤ projQ ρ b :=
  ⟨(cle_restrict ⟨a.mem.1, b.mem.1, h.1⟩ le_top).2.2, Word.restrict_le h.2 _⟩

theorem PP.cle {a b : PP} (h : a ≤ b) : Cle ⊤ a.val.1 b.val.1 := ⟨a.mem.1, b.mem.1, h.1⟩

theorem Qρ.cle {ρ : Th} {a b : Qρ ρ} (h : a ≤ b) : Cle (ρ.succ : WithTop Th) a.val.1 b.val.1 :=
  ⟨a.mem.1, b.mem.1, h.1⟩

/-- Lifting: every pair of `C_{ρ+1} * S_ρ` below the projection of `y` is the projection of a
condition of `ℙ` below `y` (the first component is spliced, the word glued). -/
theorem lift_projQ {ρ : Th} (y : PP) (s : Qρ ρ) (hs : s ≤ projQ ρ y) :
    ∃ z ≤ y, projQ ρ z ≤ s := by
  obtain ⟨⟨s1, s2⟩, hsm⟩ := s
  obtain ⟨⟨y1, y2⟩, hym⟩ := y
  obtain ⟨hs1, hs2⟩ := hs
  simp only at hs1 hs2
  -- the first component
  have hs1H : s1 ∈ Cset (Hs ρ.succ) ρ.succ := by rw [Cset_Hs_eq]; exact hsm.1
  have hcp : (⟨s1, hs1H⟩ : CT (Hs ρ.succ) ρ.succ) ≤
      ⟨y1.restrict ρ.succ, restrict_mem hym.1 (WithTop.coe_lt_top _)⟩ :=
    (T.cle_Hs_iff.2 ⟨hsm.1, restrict_mem_spec hym.1 le_top, hs1⟩).2.2
  obtain ⟨hz1, hz1y⟩ := splice_mem_le (WithTop.coe_lt_top _) hym.1 hs1H hcp
  set z1 := s1.splice y1 ρ.succ with hz1_def
  -- the word: `s2` below `ρ`, `y2` from `ρ` on
  have hs2' : s2 ≤ y2.below ρ := hs2
  have hs2supp : ∀ n ∈ s2.supp, n.layer < ρ := fun n hn =>
    ThL.coe_lt_coe.1 (layer_lt_of_mem_Dlt (hsm.2.2.1 hn))
  let z2 : Word := ⟨fun i => if (Node.cohen i).layer < ρ then s2.str i else y2.str i,
    fun r n => if r.layer < ρ then s2.fin r n else y2.fin r n⟩
  have hz2str : ∀ i, z2.str i = if (Node.cohen i).layer < ρ then s2.str i else y2.str i :=
    fun i => rfl
  have hz2fin : ∀ r n, z2.fin r n = if r.layer < ρ then s2.fin r n else y2.fin r n :=
    fun r n => rfl
  have hz2fin_lt : ∀ r n, r.layer < ρ → z2.fin r n = s2.fin r n := fun r n h => by
    rw [hz2fin, if_pos h]
  have hz2fin_ge : ∀ r n, ¬ r.layer < ρ → z2.fin r n = y2.fin r n := fun r n h => by
    rw [hz2fin, if_neg h]
  have hz2str_lt : ∀ i, (Node.cohen i).layer < ρ → z2.str i = s2.str i := fun i h => by
    rw [hz2str, if_pos h]
  have hz2str_ge : ∀ i, ¬ (Node.cohen i).layer < ρ → z2.str i = y2.str i := fun i h => by
    rw [hz2str, if_neg h]
  have hs2str : ∀ i, ¬ (Node.cohen i).layer < ρ → s2.str i = [] := fun i h => by
    by_contra hne
    exact h (hs2supp _ (Or.inl ⟨i, rfl, hne⟩))
  have hs2fin : ∀ r n, ¬ r.layer < ρ → s2.fin r n = ∅ := fun r n h => by
    by_contra hne
    exact h (hs2supp _ (Or.inr ⟨n, hne⟩))
  have hz2y : z2 ≤ y2 := by
    refine ⟨fun i => ?_, fun r n => ?_⟩
    · by_cases h : (Node.cohen i).layer < ρ
      · rw [hz2str_lt i h]
        have := hs2'.1 i
        rwa [Word.below_str_lt _ h] at this
      · rw [hz2str_ge i h]
    · by_cases h : r.layer < ρ
      · rw [hz2fin_lt r n h]
        have := hs2'.2 r n
        rwa [Word.below_fin_lt _ h] at this
      · rw [hz2fin_ge r n h]
  have hz2below : z2.below ρ = s2 := by
    apply Word.ext'
    · funext i
      by_cases h : (Node.cohen i).layer < ρ
      · rw [Word.below_str_lt _ h, hz2str_lt i h]
      · rw [Word.below_str_ge _ h, hs2str i h]
    · funext r n
      by_cases h : r.layer < ρ
      · rw [Word.below_fin_lt _ h, hz2fin_lt r n h]
      · rw [Word.below_fin_ge _ h, hs2fin r n h]
  have hz2F : z2.Fin := by
    refine ⟨(hsm.2.1.1.union hym.2.1.1).subset fun i hi => ?_,
      (hsm.2.1.2.union hym.2.1.2).subset fun rn hrn => ?_⟩
    · have hi' : z2.str i ≠ [] := hi
      by_cases h : (Node.cohen i).layer < ρ
      · rw [hz2str_lt i h] at hi'; exact Or.inl hi'
      · rw [hz2str_ge i h] at hi'; exact Or.inr hi'
    · have hrn' : z2.fin rn.1 rn.2 ≠ ∅ := hrn
      by_cases h : rn.1.layer < ρ
      · rw [hz2fin_lt _ _ h] at hrn'; exact Or.inl hrn'
      · rw [hz2fin_ge _ _ h] at hrn'; exact Or.inr hrn'
  have hz2S : z2.supp ⊆ Dlt ⊤ := by
    rintro n (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
    · by_cases h : (Node.cohen i).layer < ρ
      · rw [hz2str_lt i h] at hi
        exact mem_Dlt_of (hsm.2.2.1 (Or.inl ⟨i, rfl, hi⟩)) (WithTop.coe_lt_top _)
      · rw [hz2str_ge i h] at hi
        exact hym.2.2.1 (Or.inl ⟨i, rfl, hi⟩)
    · by_cases h : n.layer < ρ
      · rw [hz2fin_lt _ _ h] at hk
        exact mem_Dlt_of (hsm.2.2.1 (Or.inr ⟨k, hk⟩)) (WithTop.coe_lt_top _)
      · rw [hz2fin_ge _ _ h] at hk
        exact hym.2.2.1 (Or.inr ⟨k, hk⟩)
  have hz2R : ∀ r n, z2.fin r n ≠ ∅ → r.IsRNode := by
    intro r n h
    by_cases hl : r.layer < ρ
    · rw [hz2fin_lt _ _ hl] at h; exact hsm.2.2.2.1 r n h
    · rw [hz2fin_ge _ _ hl] at h; exact hym.2.2.2.1 r n h
  have hz : (z1, z2) ∈ PSet spec (cliqueVal spec) ⊤ ⊤ := by
    refine mem_PP_of hz1 hz2F hz2S hz2R fun ρ' hR hne IH => ?_
    rcases lt_or_ge ρ' ρ with hlt | hge
    · -- below `ρ`: the clique statements of `s`
      have hle : ρ'.succ ≤ ρ.succ := (ThL.succ_le_succ_iff).2 hlt.le
      have hfin : ∀ r n, r.layer = ρ' → z2.fin r n = s2.fin r n := fun r n hr =>
        hz2fin_lt r n (hr ▸ hlt)
      have hb : z2.below ρ' = s2.below ρ' := by
        rw [← hz2below, Word.below_below _ hlt.le]
      have ha : z2.atLayer ρ' = s2.atLayer ρ' := by
        rw [← hz2below, Word.atLayer_below _ hlt]
      rw [hz1_def, splice_restrict_of_le hle, hb, cliqueVal_congr_word hfin]
      exact hsm.2.2.2.2 ρ' hR (ThL.coe_lt_coe.2 hlt) (by rw [← ha]; exact hne)
    · -- from `ρ` on: the clique statements of `y`
      have hfin : ∀ r n, r.layer = ρ' → z2.fin r n = y2.fin r n := fun r n hr =>
        hz2fin_ge r n (by rw [hr]; exact not_lt.2 hge)
      have hne' : y2.atLayer ρ' ≠ Word.empty := by
        rw [← Word.atLayer_congr (v := z2) (fun i hi => hz2str_ge i (by rw [hi]; exact not_lt.2 hge))
          hfin]
        exact hne
      exact clique_down hz1 hym hz1y hz2y hz2F hz2S hz2R hR hne' hfin IH
  refine ⟨⟨(z1, z2), hz⟩, ⟨hz1y.2.2, hz2y⟩, ?_⟩
  have hval : (projQ ρ ⟨(z1, z2), hz⟩).val = (s1, s2) := by
    show (z1.restrict ρ.succ, z2.below ρ) = (s1, s2)
    rw [hz1_def, splice_restrict_of_le le_rfl, Cset_restrict_self hsm.1, hz2below]
  rw [PT.ext_val (y := (⟨(s1, s2), hsm⟩ : Qρ ρ)) hval]

/-! ### The atoms of the clique statement under the projection -/

section Atoms

variable {ρ : Th}

theorem inAAtom_projQ (r : Node) (ξ : Om1) :
    (inAAtom ρ r ξ : Set PP) = projQ ρ ⁻¹' (inAAtom ρ r ξ : Set (Qρ ρ)) := by
  ext y
  show _ ↔ r ∈ ((y.val.1.restrict ρ.succ) ρ).r.nodes ∧ ξ < ((y.val.1.restrict ρ.succ) ρ).r.height ∧
    ((y.val.1.restrict ρ.succ) ρ).r.str r ξ = true
  rw [restrict_lt (ThL.lt_succ ρ)]
  rfl

theorem filledAtom_projQ (hρ : ρ.IsR) (t : Node) (ξ : Om1) :
    (filledAtom (Th.pred ρ) t ξ : Set PP) =
      projQ ρ ⁻¹' (filledAtom (Th.pred ρ) t ξ : Set (Qρ ρ)) := by
  ext y
  show _ ↔ ((y.val.1.restrict ρ.succ) (Th.pred ρ)).t.stem t ξ ≠ none
  rw [restrict_lt ((ThL.pred_lt hρ).trans (ThL.lt_succ ρ))]
  rfl

/-- The words of the point codes in the stems of a condition of `ℙ` at the `T` layer `ρ - 1` live
below `ρ`. -/
theorem stem_words_below (hρ : ρ.IsR) {c : Cond} (hc : c ∈ Cs ⊤) {t : Node} {ξ : Om1}
    {y : PCode} (hy : (c (Th.pred ρ)).t.stem t ξ = some y) {w : Word} (hw : w ∈ y.words) :
    ∀ n ∈ w.supp, n.layer < ρ := by
  have hγT := ThL.isT_pred hρ
  have hF := tLegalFacts hγT (hc.2.2 (Th.pred ρ) (WithTop.coe_lt_top _))
  have ht : t ∈ D (Th.pred ρ) := hF.parents (hF.small.2.2.1 t ξ (by rw [hy]; simp)).1
  intro n hn
  have hn' : n ∈ y.nodes := Set.mem_biUnion hw hn
  have hnD := (nodesBelow_Hs (Th.pred ρ)) ▸ (imageOf_subset hγT ht) (hF.stemNodes t ξ y hy hn')
  exact lt_trans (ThL.coe_lt_coe.1 (layer_lt_of_mem_Dlt hnD)) (ThL.pred_lt hρ)

theorem slotBits_projQ (hρ : ρ.IsR) (t : Node) (ξ : Om1) :
    (slotBits (Th.pred ρ) t ξ : Bits PP) =
      pullBits (projQ ρ) (slotBits (Th.pred ρ) t ξ : Bits (Qρ ρ)) := by
  funext n b
  ext y
  have hres : (y.val.1.restrict ρ.succ) (Th.pred ρ) = y.val.1 (Th.pred ρ) :=
    restrict_lt ((ThL.pred_lt hρ).trans (ThL.lt_succ ρ))
  show (∃ z : PCode, (y.val.1 (Th.pred ρ)).t.stem t ξ = some z ∧ ∃ w, (n, b, w) ∈ z.entries ∧
      y.val.2 ≤ w) ↔
    ∃ z : PCode, ((y.val.1.restrict ρ.succ) (Th.pred ρ)).t.stem t ξ = some z ∧
      ∃ w, (n, b, w) ∈ z.entries ∧ y.val.2.below ρ ≤ w
  rw [hres]
  constructor
  · rintro ⟨z, hz, w, hw, hle⟩
    exact ⟨z, hz, w, hw, (Word.le_below_iff
      (stem_words_below hρ y.mem.1 hz ⟨n, b, hw⟩)).2 hle⟩
  · rintro ⟨z, hz, w, hw, hle⟩
    exact ⟨z, hz, w, hw, (Word.le_below_iff
      (stem_words_below hρ y.mem.1 hz ⟨n, b, hw⟩)).1 hle⟩

theorem inAAtom_down (hρ : ρ.IsR) (r : Node) (ξ : Om1) :
    ∀ ⦃a b : Qρ ρ⦄, a ∈ (inAAtom ρ r ξ : Set (Qρ ρ)) → b ≤ a → b ∈ (inAAtom ρ r ξ : Set (Qρ ρ)) := by
  intro a b ha hba
  have he := R.ext_of_cle hρ (ThL.coe_lt_coe.2 (ThL.lt_succ ρ)) (Qρ.cle hba)
  obtain ⟨h1, h2, h3⟩ := ha
  exact ⟨he.nodes h1, lt_of_lt_of_le h2 he.height, by rw [he.str r h1 ξ h2]; exact h3⟩

theorem stem_eq_of_le (hρ : ρ.IsR) {a b : Qρ ρ} (hba : b ≤ a) {t : Node} {ξ : Om1}
    (h : (a.val.1 (Th.pred ρ)).t.stem t ξ ≠ none) :
    (b.val.1 (Th.pred ρ)).t.stem t ξ = (a.val.1 (Th.pred ρ)).t.stem t ξ := by
  have he := T.ext_of_cle (ThL.isT_pred hρ)
    (ThL.coe_lt_coe.2 ((ThL.pred_lt hρ).trans (ThL.lt_succ ρ))) (Qρ.cle hba)
  have hs := (a.mem.1.1.2 (Th.pred ρ)).1.2.2.1 t ξ h
  exact he.stem t hs.1 ξ hs.2

theorem filledAtom_down (hρ : ρ.IsR) (t : Node) (ξ : Om1) :
    ∀ ⦃a b : Qρ ρ⦄, a ∈ (filledAtom (Th.pred ρ) t ξ : Set (Qρ ρ)) → b ≤ a →
      b ∈ (filledAtom (Th.pred ρ) t ξ : Set (Qρ ρ)) := by
  intro a b ha hba
  show (b.val.1 (Th.pred ρ)).t.stem t ξ ≠ none
  rw [stem_eq_of_le hρ hba ha]
  exact ha

theorem slotBits_down (hρ : ρ.IsR) (t : Node) (ξ : Om1) (n : ℕ) (bb : Bool) :
    ∀ ⦃a b : Qρ ρ⦄, a ∈ (slotBits (Th.pred ρ) t ξ : Bits (Qρ ρ)) n bb → b ≤ a →
      b ∈ (slotBits (Th.pred ρ) t ξ : Bits (Qρ ρ)) n bb := by
  rintro a b ⟨z, hz, w, hw, hle⟩ hba
  refine ⟨z, ?_, w, hw, le_trans hba.2 hle⟩
  rw [stem_eq_of_le hρ hba (by rw [hz]; simp)]
  exact hz

/-- The clique statement of a factor transfers from `ℙ` to `C_{ρ+1} * S_ρ`. -/
theorem cliqueFac_projQ (hρ : ρ.IsR) (r : Node) (S : Finset Om1) (y : PP)
    (h : y ⊩ (cliqueFac ρ r S : RO PP)) : projQ ρ y ⊩ (cliqueFac ρ r S : RO (Qρ ρ)) := by
  have htr := transfer (projQ ρ) (projQ_mono ρ) lift_projQ
  obtain ⟨h1, h2⟩ := forces_inf.1 h
  refine forces_inf.2 ⟨forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => ?_,
    forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => forces_iInf.2 fun ξ' => forces_iInf.2 fun hξ' =>
      forces_iInf.2 fun hne => ?_⟩
  · obtain ⟨hA, hB⟩ := forces_inf.1 (forces_iInf.1 (forces_iInf.1 h1 ξ) hξ)
    refine forces_inf.2 ⟨?_, ?_⟩
    · have := (htr (BForm.meets (inAAtom ρ r ξ)) (inAAtom_down hρ r ξ) y).1
      exact this (by show y ⊩ (BForm.meets (projQ ρ ⁻¹' inAAtom ρ r ξ)).val
                     rw [← inAAtom_projQ]; exact hA)
    · have := (htr (BForm.meets (filledAtom (Th.pred ρ) r.par ξ))
        (filledAtom_down hρ r.par ξ) y).1
      exact this (by show y ⊩ (BForm.meets (projQ ρ ⁻¹' filledAtom (Th.pred ρ) r.par ξ)).val
                     rw [← filledAtom_projQ hρ]; exact hB)
  · have hC := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 (forces_iInf.1
      (forces_iInf.1 h2 ξ) hξ) ξ') hξ') hne
    have hdown := atomsDown_adjF (slotBits_down hρ r.par ξ) (slotBits_down hρ r.par ξ')
    refine (htr _ hdown y).1 ?_
    rw [pull_adjF, ← slotBits_projQ hρ, ← slotBits_projQ hρ]
    exact hC

end Atoms

/-! ### The covering property -/

namespace R

variable {ρ : Th}

/-- §2.4: "一份 r 的可数多个团泛型覆盖 K_r 的每个有限团，意即每个有限团包含在某个泛型团中。给定有限团，
只需在一个未用的副本上写入它". In the final forcing `ℙ`: if `a` is a finite clique of `K_r` (every slot
of `a` lies in `A_r` and is nonempty, and the points in distinct slots are `G`-adjacent:
`cliqueFac ρ r a`, the factor statement of `cliqueRO`), then `a` is contained in the generic clique
of some factor `(r, n)` (`genClique r n ξ` of `OCA/Lemma2.lean` is
`(BForm.meets {x : PP | ξ ∈ x.val.2.fin r n}).val`). -/
theorem cover (hρ : ρ.IsR) {r : Node} (hr : r ∈ D ρ) (a : Finset Om1) :
    (cliqueFac ρ r a : RO PP) ≤
      ⨆ n : ℕ, ⨅ ξ ∈ a, (BForm.meets {x : PP | ξ ∈ x.val.2.fin r n}).val := by
  rw [le_iff_forall_forces]
  intro x hx
  rw [forces_iSup]
  intro y hy
  have hyf : y ⊩ (cliqueFac ρ r a : RO PP) := hx.mono hy
  have hQ := cliqueFac_projQ hρ r a y hyf
  have hrl : r.layer = ρ := layer_of_mem_spec_nodes hr
  have hrR : r.IsRNode := by
    obtain ⟨γ, j, i, k, rfl, -⟩ := mem_D_R hρ hr
    trivial
  -- an unused factor
  obtain ⟨n, hn⟩ : ∃ n, y.val.2.fin r n = ∅ := by
    have hfin : {k : ℕ | y.val.2.fin r k ≠ ∅}.Finite :=
      y.mem.2.1.2.preimage (f := fun k : ℕ => (r, k)) (fun k₁ _ k₂ _ h => by
        simpa using h)
    obtain ⟨n, hn⟩ := hfin.infinite_compl.nonempty
    exact ⟨n, not_not.1 hn⟩
  set y1 := y.val.1 with hy1
  set y2 := y.val.2 with hy2
  let w' : Word := ⟨y2.str, fun r' n' => if r' = r ∧ n' = n then a else y2.fin r' n'⟩
  have hw'fin : ∀ r' n', w'.fin r' n' = if r' = r ∧ n' = n then a else y2.fin r' n' :=
    fun _ _ => rfl
  have hw'other : ∀ r' n', ¬ (r' = r ∧ n' = n) → w'.fin r' n' = y2.fin r' n' := fun r' n' h => by
    rw [hw'fin, if_neg h]
  have hw'y : w' ≤ y2 := by
    refine ⟨fun i => List.prefix_refl _, fun r' n' => ?_⟩
    rw [hw'fin]
    split_ifs with h
    · rw [h.1, h.2, hn]; exact Finset.empty_subset _
    · exact subset_rfl
  have hw'F : w'.Fin := by
    refine ⟨y.mem.2.1.1, ((y.mem.2.1.2.union (Set.finite_singleton (r, n)))).subset fun rn hrn => ?_⟩
    have hrn' : w'.fin rn.1 rn.2 ≠ ∅ := hrn
    by_cases h : rn.1 = r ∧ rn.2 = n
    · right; exact Prod.ext h.1 h.2
    · left; rw [hw'other _ _ h] at hrn'; exact hrn'
  have hw'S : w'.supp ⊆ Dlt ⊤ := by
    rintro m (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
    · exact y.mem.2.2.1 (Or.inl ⟨i, rfl, hi⟩)
    · by_cases h : m = r ∧ k = n
      · rw [h.1]; exact ⟨ρ, WithTop.coe_lt_top _, hr⟩
      · rw [hw'other _ _ h] at hk
        exact y.mem.2.2.1 (Or.inr ⟨k, hk⟩)
  have hw'R : ∀ r' n', w'.fin r' n' ≠ ∅ → r'.IsRNode := by
    intro r' n' h
    by_cases h' : r' = r ∧ n' = n
    · rw [h'.1]; exact hrR
    · rw [hw'other _ _ h'] at h; exact y.mem.2.2.2.1 r' n' h
  have hz : (y1, w') ∈ PSet spec (cliqueVal spec) ⊤ ⊤ := by
    refine mem_PP_of y.mem.1 hw'F hw'S hw'R fun ρ' hR hne IH => ?_
    by_cases hρρ : ρ' = ρ
    · subst hρρ
      -- the layer of `r`: the clique statement of `projQ y`, with the new factor
      have hb : w'.below ρ' = y2.below ρ' := by
        apply Word.ext'
        · rfl
        · funext r' n'
          by_cases h : r'.layer < ρ'
          · rw [Word.below_fin_lt _ h, Word.below_fin_lt _ h]
            exact hw'other r' n' fun h' => absurd (h'.1 ▸ h) (by rw [hrl]; exact lt_irrefl _)
          · rw [Word.below_fin_ge _ h, Word.below_fin_ge _ h]
      rw [hb, cliqueVal_spec, if_pos hR]
      refine ⟨projQ ρ' y, ?_, rfl⟩
      show projQ ρ' y ⊩ cliqueRO spec (cliqueVal spec) ρ' w'
      rw [cliqueRO_eq]
      refine forces_iInf.2 fun r'' => forces_iInf.2 fun n'' => forces_iInf.2 fun hl => ?_
      by_cases h : r'' = r ∧ n'' = n
      · rw [hw'fin, if_pos h, h.1]
        exact hQ
      · rw [hw'other _ _ h]
        by_cases he : y2.fin r'' n'' = ∅
        · rw [he, cliqueFac_empty]; exact forces_top _
        · have hne' : y2.atLayer ρ' ≠ Word.empty := by
            intro h0
            apply he
            have h1 : (y2.atLayer ρ').fin r'' n'' = Word.empty.fin r'' n'' := by rw [h0]
            rw [Word.atLayer_fin_eq _ hl] at h1
            exact h1
          have hy' := y.mem.2.2.2.2 ρ' hR (WithTop.coe_lt_top _) hne'
          rw [cliqueVal_spec, if_pos hR] at hy'
          obtain ⟨P, hP, hPv⟩ := hy'
          have hPeq : P = projQ ρ' y := PT.ext_val hPv
          rw [hPeq] at hP
          have hP' : projQ ρ' y ⊩ cliqueRO spec (cliqueVal spec) ρ' y2 := hP
          rw [cliqueRO_eq] at hP'
          exact forces_iInf.1 (forces_iInf.1 (forces_iInf.1 hP' r'') n'') hl
    · -- the other layers: the clique statements of `y`
      have hfin : ∀ r' n', r'.layer = ρ' → w'.fin r' n' = y2.fin r' n' := fun r' n' hl =>
        hw'other r' n' fun h => hρρ (by rw [← hl, h.1, hrl])
      have hEq : w'.atLayer ρ' = y2.atLayer ρ' := Word.atLayer_congr (fun _ _ => rfl) hfin
      have hne' : y2.atLayer ρ' ≠ Word.empty := by
        rw [← hEq]
        exact hne
      exact clique_down y.mem.1 y.mem (Cle.refl y.mem.1) hw'y hw'F hw'S hw'R hR hne' hfin IH
  refine ⟨⟨(y1, w'), hz⟩, ⟨le_rfl, hw'y⟩, n, forces_iInf.2 fun ξ => forces_iInf.2 fun hξ => ?_⟩
  refine Forces.of_le (forces_ι _) (le_iSup₂_of_le (f := fun (b : PP) (_ : b ∈ {x : PP | ξ ∈ x.val.2.fin r n}) => ι b) _ ?_ le_rfl)
  show ξ ∈ w'.fin r n
  rw [hw'fin, if_pos ⟨rfl, rfl⟩]
  exact hξ

end R

/-! ## §2.3, first corollary along the whole order

With the transitivity of the order (`Rle_of_CLe`, `OCA/Construction/Order.lean`) the rules of a side
item apply to every stronger condition. -/

namespace T

variable {α : WithTop Th} {γ : Th}

/-- §2.3, first corollary (rule 1 along the order): if `s` lies in the side set of `q` and
`q' ≤ q`, every tuple of pairwise distinct nonempty slots of `q'` from the height of `q` on is forced
by `1_{S_γ}` (over the prefix of `q'`) to avoid `s.F`. -/
theorem avoid_of_cle (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {q q' : Cond} (hle : Cle α q' q)
    {s : SideItem} (hs : s ∈ (q γ).t.side) {ξs : ℕ → Om1}
    (hN : NewSlots (q' γ).t (q γ).t s.d s.par ξs) :
    (⟨q'.restrict γ, restrict_mem hle.1 hγα⟩ : CT (Hs γ) γ) ⊩
      forcedOneRO (Hs γ) γ
        (memF wordAtom s.F (fun i => codeBits (tupleCodes (q' γ).t s.par ξs i))).valᶜ :=
  avoid hγ hγα hle.1 (Rle_of_CLe hle) hs hN

/-- Rule 2 along the order. -/
theorem section_of_cle (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {q q' : Cond} (hle : Cle α q' q)
    {s : SideItem} (hs : s ∈ (q γ).t.side) {e : Finset ℕ} (he : e.Nonempty) (hes : e ⊂ s.d)
    {ξs : ℕ → Om1} (hN : NewSlots (q' γ).t (q γ).t e s.par ξs) :
    (⟨q'.restrict γ, restrict_mem hle.1 hγα⟩ : CT (Hs γ) γ) ⊩
      ⨆ s' ∈ (q' γ).t.side, ⨆ (_ : s'.d = s.d \ e ∧ ∀ i ∈ s.d \ e, s'.par i = s.par i),
        forcedOneRO (Hs γ) γ
          (eqColorF wordAtom s'.F (.sec s.F e (tupleCodes (q' γ).t s.par ξs))).val :=
  section_ hγ hγα hle.1 (Rle_of_CLe hle) hs he hes hN

/-- §2.3, first corollary: "对每个有限父节点列和每个 V[H_γ] 中的 S_γ 颜色码，存在 τ<ω₁，使所有槽号 ≥ τ
的两两不同的非空槽元组都被 1_{S_γ} 迫使避开它。把该项放入侧集即得。对可数多项可取共同的界".  For a
countable set `S` of fit side items (parent lists with color codes of `S_γ`) there is `q ≤ p` such that,
with `τ` the height of `q` at `γ`, for every `q' ≤ q` and every item of `S`, every tuple of pairwise
distinct nonempty slots of `q'` with slot numbers `≥ τ` is forced by `1_{S_γ}` to avoid the color. -/
theorem cor1 (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {p : Cond} (hp : p ∈ Cs α)
    {S : Set SideItem} (hS : S.Countable) (hSok : ∀ s ∈ S, SideOK γ (D γ) s) :
    ∃ q ∈ Cs α, Cle α q p ∧ (q γ).t.height = (p γ).t.height ∧
      ∀ s ∈ S, ∀ q', ∀ hle : Cle α q' q, ∀ ξs, NewSlots (q' γ).t (q γ).t s.d s.par ξs →
        (⟨q'.restrict γ, restrict_mem hle.1 hγα⟩ : CT (Hs γ) γ) ⊩
          forcedOneRO (Hs γ) γ
            (memF wordAtom s.F (fun i => codeBits (tupleCodes (q' γ).t s.par ξs i))).valᶜ := by
  obtain ⟨q, hq, hqp, hSq, hh, -⟩ := cor1_add hγ hγα hp hS hSok
  exact ⟨q, hq, hqp, hh, fun s hs q' hle ξs hN => avoid_of_cle hγ hγα hle (hSq hs) hN⟩

end T

/-! ## The `R`-layer generic criterion, unbounded slots in the form used by Lemma 2 -/

namespace R

variable {α : WithTop Th} {ρ : Th}

/-- §2.4: "一个条件属于本层泛型恰当其串吻合，且它所列的同父节点从其高度起取值一致", as a ground
criterion: if `c` lives on the layers `≤ ρ`, the prefix of `q` below `ρ` is stronger than that of `c`,
and at `ρ` the datum of `q` extends that of `c` (same strings below the height of `c`, the nodes of
`c` with the same parent agree from the height of `c` on), then `q ≤ c`. -/
theorem criterion (hρ : ρ.IsR) (hρα : (ρ : WithTop Th) < α) {q c : Cond} (hq : q ∈ Cs α)
    (hc : c ∈ Cs α) (hcz : ∀ ξ, ρ < ξ → c ξ = LDatum.empty)
    (hpre : Cle ρ (q.restrict ρ) (c.restrict ρ)) (he : RExt (q ρ).r (c ρ).r) : Cle α q c := by
  obtain ⟨hr₁, hr₁c⟩ := splice_mem_le hρα hc (restrict_mem hq hρα) (T.cle_Hs_iff.2 hpre).2.2
  have hstep : Rle spec α q ((q.restrict ρ).splice c ρ) := by
    intro η hη
    rcases lt_trichotomy η ρ with hlt | heq | hgt
    · rw [splice_lt hlt, restrict_lt hlt]
      exact le_refl_of_legal (restrict_mem hq hη) (hq.2.2 η hη)
    · subst heq
      rw [splice_not_lt (lt_irrefl _), spec_le_R hρ]
      exact ⟨restrict_mem hq hη, he.nodes, he.height, he.str, he.same⟩
    · rw [splice_not_lt (not_lt.2 hgt.le), hcz η hgt]
      exact le_empty (restrict_mem hq hη)
  exact Cle.trans (cle_of_rle hq hr₁ hstep) hr₁c

/-- §2.4 "每一份 A_r 都保留了无界多个非空槽", in the form used for Lemma 2 (`C_θ`, strict bound). -/
theorem filled_unbounded {γ : Th} (hγ : γ.IsT) {r : Node} (hr : r ∈ D γ.succ) (p : C ⊤)
    (β : Om1) :
    ∃ p' ≤ p, ∃ ξ : Om1, β < ξ ∧ r ∈ (p'.val γ.succ).r.nodes ∧ ξ < (p'.val γ.succ).r.height ∧
      (p'.val γ.succ).r.str r ξ = true ∧ (p'.val γ).t.stem r.par ξ ≠ none := by
  obtain ⟨ζ, hζ⟩ := Om1.exists_gt (Set.countable_singleton β)
  have hρ : γ.succ.IsR := ThL.isR_succ hγ
  obtain ⟨q, hq, hqp, ξ, hζξ, h1, h2, h3, h4⟩ :=
    unboundedA hρ (WithTop.coe_lt_top _) p.mem hr ζ
  rw [ThL.pred_succ hγ] at h4
  exact ⟨⟨q, hq⟩, hqp.2.2, ξ, lt_of_lt_of_le (hζ β rfl) hζξ, h1, h2, h3, h4⟩

end R

/-! ## Pulling the code statements back along a map -/

section PullCodes

variable {P Q : Type} [Preorder P] [Preorder Q] (π : P → Q)

@[simp] theorem pull_meets (A : Set Q) : BForm.pull π (.meets A) = .meets (π ⁻¹' A) := rfl
@[simp] theorem pull_not (φ : BForm Q) : BForm.pull π (.not φ) = .not (BForm.pull π φ) := rfl
@[simp] theorem pull_iInf (φ : ℕ → BForm Q) :
    BForm.pull π (.iInf φ) = .iInf fun n => BForm.pull π (φ n) := rfl
@[simp] theorem pull_iSup (φ : ℕ → BForm Q) :
    BForm.pull π (.iSup φ) = .iSup fun n => BForm.pull π (φ n) := rfl

theorem pull_top : BForm.pull π (BF.top : BForm Q) = BF.top := by
  show BForm.not (BForm.meets (π ⁻¹' ∅)) = BForm.not (BForm.meets ∅)
  rw [Set.preimage_empty]

theorem pull_bot : BForm.pull π (BF.bot : BForm Q) = BF.bot := by
  show BForm.meets (π ⁻¹' ∅) = BForm.meets ∅
  rw [Set.preimage_empty]

theorem pull_imp (φ ψ : BForm Q) :
    BForm.pull π (BF.imp φ ψ) = BF.imp (BForm.pull π φ) (BForm.pull π ψ) := by
  unfold BF.imp
  rw [pull_or]
  rfl

theorem pull_iff (φ ψ : BForm Q) :
    BForm.pull π (BF.iff φ ψ) = BF.iff (BForm.pull π φ) (BForm.pull π ψ) := by
  unfold BF.iff
  rw [pull_and, pull_imp, pull_imp]

theorem pull_ofProp (h : Prop) : BForm.pull π (BF.ofProp h : BForm Q) = BF.ofProp h := by
  unfold BF.ofProp
  split_ifs
  · exact pull_top π
  · exact pull_bot π

theorem pull_bigAnd {ι : Type} [Countable ι] (g : ι → BForm Q) :
    BForm.pull π (BF.bigAnd g) = BF.bigAnd fun i => BForm.pull π (g i) := by
  unfold BF.bigAnd
  rw [pull_iInf]
  congr 1
  funext n
  split
  · rfl
  · exact pull_top π

theorem pull_bigOr {ι : Type} [Countable ι] (g : ι → BForm Q) :
    BForm.pull π (BF.bigOr g) = BF.bigOr fun i => BForm.pull π (g i) := by
  unfold BF.bigOr
  rw [pull_iSup]
  congr 1
  funext n
  split
  · rfl
  · exact pull_bot π

theorem pull_tupleStemF (x : ℕ → Bits Q) (d : Finset ℕ) (m : ℕ) (ρ : LevelStem d m) :
    BForm.pull π (tupleStemF x d m ρ) = tupleStemF (fun i => pullBits π (x i)) d m ρ := by
  simp only [tupleStemF, pull_bigAnd, pull_bitF]

variable {W : Type} (atom : W → Set Q)

theorem pullBits_bits (y : PtCode W) :
    pullBits π (y.bits atom) = y.bits (fun w => π ⁻¹' atom w) := by
  funext n b
  simp only [pullBits, PtCode.bits, Set.preimage_iUnion₂]

theorem pull_anyIn (S : Set W) :
    BForm.pull π (anyIn atom S) = anyIn (fun w => π ⁻¹' atom w) S := by
  simp only [anyIn, pull_meets, Set.preimage_iUnion₂]

theorem pull_indepOf (d : Finset ℕ) (M : Stem → BForm Q) :
    BForm.pull π (indepOf d M) = indepOf d fun σ => BForm.pull π (M σ) := by
  unfold indepOf
  rw [pull_bigAnd]
  congr 1
  funext στ
  split_ifs
  · simp only [pull_not, pull_and]
  · exact pull_top π

theorem pull_rawTreeMeetsF (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) :
    BForm.pull π (rawTreeMeetsF atom d T σ) = rawTreeMeetsF (fun w => π ⁻¹' atom w) d T σ := by
  simp only [rawTreeMeetsF, pull_bigAnd, pull_bigOr, pull_and, pull_ofProp, pull_anyIn]

theorem pull_meetsF (F : ColorCode W) (σ : Stem) :
    BForm.pull π (meetsF atom F σ) = meetsF (fun w => π ⁻¹' atom w) F σ := by
  induction F generalizing σ with
  | tree d T =>
    simp only [meetsF, pull_and, pull_rawTreeMeetsF, pull_indepOf]
  | dop F e σ' τ' ih =>
    simp only [meetsF, pull_bigAnd, pull_bigOr, pull_and, pull_ofProp, ih, pull_indepOf]
  | sec F e y ih =>
    simp only [meetsF, pull_and, pull_bigAnd, pull_bigOr, pull_tupleStemF, pullBits_bits, ih,
      pull_indepOf]

theorem pull_memF (F : ColorCode W) (x : ℕ → Bits Q) :
    BForm.pull π (memF atom F x) = memF (fun w => π ⁻¹' atom w) F (fun i => pullBits π (x i)) := by
  simp only [memF, pull_bigAnd, pull_bigOr, pull_and, pull_tupleStemF, pull_meetsF]

end PullCodes

/-! ## Downward closed atoms of the code statements -/

section DownCodes

variable {Q : Type} [Preorder Q]

/-- A downward closed set of conditions. -/
def DownSet (A : Set Q) : Prop := ∀ ⦃a b : Q⦄, a ∈ A → b ≤ a → b ∈ A

theorem atomsDown_top : (BF.top : BForm Q).AtomsDown := by
  show BForm.AtomsDown (BForm.not (BForm.meets ∅))
  exact fun a _ ha _ => absurd ha (Set.notMem_empty a)

theorem atomsDown_bot : (BF.bot : BForm Q).AtomsDown := by
  show BForm.AtomsDown (BForm.meets ∅)
  exact fun a _ ha _ => absurd ha (Set.notMem_empty a)

theorem atomsDown_not {φ : BForm Q} (h : φ.AtomsDown) : (BForm.not φ).AtomsDown := h

theorem atomsDown_imp {φ ψ : BForm Q} (hφ : φ.AtomsDown) (hψ : ψ.AtomsDown) :
    (BF.imp φ ψ).AtomsDown :=
  atomsDown_or (atomsDown_not hφ) hψ

theorem atomsDown_iff {φ ψ : BForm Q} (hφ : φ.AtomsDown) (hψ : ψ.AtomsDown) :
    (BF.iff φ ψ).AtomsDown :=
  atomsDown_and (atomsDown_imp hφ hψ) (atomsDown_imp hψ hφ)

theorem atomsDown_ofProp (h : Prop) : (BF.ofProp h : BForm Q).AtomsDown := by
  unfold BF.ofProp
  split_ifs
  · exact atomsDown_top
  · exact atomsDown_bot

theorem atomsDown_bigAnd {ι : Type} [Countable ι] {g : ι → BForm Q} (h : ∀ i, (g i).AtomsDown) :
    (BF.bigAnd g).AtomsDown := by
  unfold BF.bigAnd
  intro n
  dsimp only
  split
  · exact h _
  · exact atomsDown_top

theorem atomsDown_bigOr {ι : Type} [Countable ι] {g : ι → BForm Q} (h : ∀ i, (g i).AtomsDown) :
    (BF.bigOr g).AtomsDown := by
  unfold BF.bigOr
  intro n
  dsimp only
  split
  · exact h _
  · exact atomsDown_bot

theorem atomsDown_tupleStemF {x : ℕ → Bits Q} (hx : ∀ i n b, DownSet (x i n b)) (d : Finset ℕ)
    (m : ℕ) (ρ : LevelStem d m) : (tupleStemF x d m ρ).AtomsDown :=
  atomsDown_bigAnd fun ik => atomsDown_bitF (hx ik.1) _ _

variable {W : Type} {atom : W → Set Q} (hatom : ∀ w, DownSet (atom w))
include hatom

theorem downSet_biUnion (S : Set W) : DownSet (⋃ w ∈ S, atom w) := by
  intro a b ha hba
  obtain ⟨w, hw, haw⟩ := Set.mem_iUnion₂.1 ha
  exact Set.mem_iUnion₂.2 ⟨w, hw, hatom w haw hba⟩

theorem downSet_bits (y : PtCode W) (n : ℕ) (b : Bool) : DownSet (y.bits atom n b) :=
  downSet_biUnion hatom _

theorem atomsDown_anyIn (S : Set W) : (anyIn atom S).AtomsDown := downSet_biUnion hatom S

theorem atomsDown_indepOf {d : Finset ℕ} {M : Stem → BForm Q} (hM : ∀ σ, (M σ).AtomsDown) :
    (indepOf d M).AtomsDown := by
  unfold indepOf
  refine atomsDown_bigAnd fun στ => ?_
  split_ifs
  · exact atomsDown_not (atomsDown_and (hM _) (hM _))
  · exact atomsDown_top

theorem atomsDown_rawTreeMeetsF (d : Finset ℕ) (T : Set (Stem × W)) (σ : Stem) :
    (rawTreeMeetsF atom d T σ).AtomsDown :=
  atomsDown_bigAnd fun _ => atomsDown_bigOr fun _ => atomsDown_and (atomsDown_ofProp _)
    (atomsDown_bigAnd fun _ => atomsDown_anyIn hatom _)

theorem atomsDown_meetsF (F : ColorCode W) (σ : Stem) : (meetsF atom F σ).AtomsDown := by
  induction F generalizing σ with
  | tree d T =>
    exact atomsDown_and (atomsDown_rawTreeMeetsF hatom d T σ)
      (atomsDown_indepOf hatom fun σ' => atomsDown_rawTreeMeetsF hatom d T σ')
  | dop F e σ' τ' ih =>
    exact atomsDown_and
      (atomsDown_bigAnd fun _ => atomsDown_bigOr fun _ => atomsDown_and (atomsDown_ofProp _)
        (atomsDown_and (ih _) (ih _)))
      (atomsDown_indepOf hatom fun _ => atomsDown_bigAnd fun _ => atomsDown_bigOr fun _ =>
        atomsDown_and (atomsDown_ofProp _) (atomsDown_and (ih _) (ih _)))
  | sec F e y ih =>
    exact atomsDown_and
      (atomsDown_bigAnd fun _ => atomsDown_bigOr fun _ =>
        atomsDown_and (atomsDown_tupleStemF (fun i => downSet_bits hatom (y i)) _ _ _) (ih _))
      (atomsDown_indepOf hatom fun _ => atomsDown_bigAnd fun _ => atomsDown_bigOr fun _ =>
        atomsDown_and (atomsDown_tupleStemF (fun i => downSet_bits hatom (y i)) _ _ _) (ih _))

theorem atomsDown_memF (F : ColorCode W) {x : ℕ → Bits Q} (hx : ∀ i n b, DownSet (x i n b)) :
    (memF atom F x).AtomsDown :=
  atomsDown_bigAnd fun _ => atomsDown_bigOr fun _ =>
    atomsDown_and (atomsDown_tupleStemF hx _ _ _) (atomsDown_meetsF hatom F _)

end DownCodes

/-! ## Atoms of `C_α * S_β` are downward closed -/

section PtAtoms

variable {α β : WithTop Th}

theorem wordAtom_down (w : Word) : DownSet (wordAtom w : Set (Pt α β)) :=
  fun _ _ ha hba => le_trans hba.2 ha

theorem codeBits_down (y : PCode) (n : ℕ) (b : Bool) : DownSet ((codeBits y : Bits (Pt α β)) n b) :=
  downSet_bits (fun w => wordAtom_down w) y n b

theorem Pt.cle {a b : Pt α β} (h : a ≤ b) : Cle α a.val.1 b.val.1 := ⟨a.mem.1, b.mem.1, h.1⟩

theorem Pt.stem_eq_of_le {γ : Th} (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) {a b : Pt α β}
    (hba : b ≤ a) {t : Node} {ξ : Om1} (h : (a.val.1 γ).t.stem t ξ ≠ none) :
    (b.val.1 γ).t.stem t ξ = (a.val.1 γ).t.stem t ξ := by
  have he := T.ext_of_cle hγ hγα (Pt.cle hba)
  have hs := (a.mem.1.1.2 γ).1.2.2.1 t ξ h
  exact he.stem t hs.1 ξ hs.2

theorem filledAtom_down' {γ : Th} (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) (t : Node) (ξ : Om1) :
    DownSet (filledAtom γ t ξ : Set (Pt α β)) := by
  intro a b ha hba
  show (b.val.1 γ).t.stem t ξ ≠ none
  rw [Pt.stem_eq_of_le hγ hγα hba ha]
  exact ha

theorem slotBits_down' {γ : Th} (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) (t : Node) (ξ : Om1)
    (n : ℕ) (bb : Bool) : DownSet ((slotBits γ t ξ : Bits (Pt α β)) n bb) := by
  rintro a b ⟨z, hz, w, hw, hle⟩ hba
  refine ⟨z, ?_, w, hw, le_trans hba.2 hle⟩
  rw [Pt.stem_eq_of_le hγ hγα hba (by rw [hz]; simp)]
  exact hz

end PtAtoms

/-- Below a condition forcing finitely many downward closed atoms there is a condition lying in
all of them. -/
theorem exists_le_mem_all {R ι : Type} [Preorder R] (d : Finset ι) (A : ι → Set R)
    (hA : ∀ i, DownSet (A i)) {y : R} (h : y ⊩ ⨅ i ∈ d, (BForm.meets (A i)).val) :
    ∃ z ≤ y, ∀ i ∈ d, z ∈ A i := by
  induction d using Finset.induction_on generalizing y with
  | empty => exact ⟨y, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha IH =>
    have h1 := forces_iInf.1 (forces_iInf.1 h a) (Finset.mem_insert_self a s)
    obtain ⟨z₁, hz₁, hz₁A⟩ := (forces_meets_down (hA a)).1 h1 y le_rfl
    have h2 : z₁ ⊩ ⨅ i ∈ s, (BForm.meets (A i)).val :=
      forces_iInf.2 fun i => forces_iInf.2 fun hi =>
        (forces_iInf.1 (forces_iInf.1 h i) (Finset.mem_insert_of_mem hi)).mono hz₁
    obtain ⟨z, hz, hzA⟩ := IH h2
    refine ⟨z, hz.trans hz₁, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hA i hz₁A hz
    · exact hzA i hi

/-! ## From `C_α * S_γ` to `C_γ * S_γ` -/

section ProjGamma

variable {α : WithTop Th} {γ : Th}

theorem inS_restrict {p : Cond} {w : Word} (hp : p ∈ inS spec γ w) :
    p.restrict γ ∈ inS spec γ w := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨h1, h2, h3, fun ρ hR hρ hne => ?_⟩
  rw [restrict_restrict (ThL.succ_le_of_lt (ThL.coe_lt_coe.1 hρ))]
  exact h4 ρ hR hρ hne

theorem inS_splice {s y : Cond} {w : Word} (hs : s ∈ inS spec γ w) :
    s.splice y γ ∈ inS spec γ w := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨h1, h2, h3, fun ρ hR hρ hne => ?_⟩
  rw [splice_restrict_of_le (ThL.succ_le_of_lt (ThL.coe_lt_coe.1 hρ))]
  exact h4 ρ hR hρ hne

/-- The projection `C_α * S_γ → C_γ * S_γ`. -/
def projγ (hγα : (γ : WithTop Th) < α) (x : Pt α γ) : Pt γ γ :=
  ⟨(x.val.1.restrict γ, x.val.2), restrict_mem_spec x.mem.1 hγα.le, inS_restrict x.mem.2⟩

theorem projγ_mono (hγα : (γ : WithTop Th) < α) (a b : Pt α γ) (h : a ≤ b) :
    projγ hγα a ≤ projγ hγα b :=
  ⟨(cle_restrict (Pt.cle h) hγα.le).2.2, h.2⟩

theorem lift_projγ (hγα : (γ : WithTop Th) < α) (y : Pt α γ) (s : Pt γ γ)
    (hs : s ≤ projγ hγα y) : ∃ z ≤ y, projγ hγα z ≤ s := by
  have hs1H : s.val.1 ∈ Cset (Hs γ) γ := by rw [Cset_Hs_eq]; exact s.mem.1
  have hcp : (⟨s.val.1, hs1H⟩ : CT (Hs γ) γ) ≤
      ⟨y.val.1.restrict γ, restrict_mem y.mem.1 hγα⟩ :=
    (T.cle_Hs_iff.2 ⟨s.mem.1, restrict_mem_spec y.mem.1 hγα.le, hs.1⟩).2.2
  obtain ⟨hz1, hz1y⟩ := splice_mem_le hγα y.mem.1 hs1H hcp
  let z : Pt α γ := ⟨(s.val.1.splice y.val.1 γ, s.val.2), hz1, inS_splice s.mem.2⟩
  refine ⟨z, ⟨hz1y.2.2, hs.2⟩, le_of_eq (PT.ext_val ?_)⟩
  show ((s.val.1.splice y.val.1 γ).restrict γ, s.val.2) = s.val
  rw [splice_restrict_of_le le_rfl, Cset_restrict_self s.mem.1]

/-- If `1_{S_γ}` forces (over the prefix of `x₀`) that the tuple of the point codes `ys` avoids
`F`, and `x₀` fills the slots `(par i, ζ i)` with these codes, then in `C_α * S_γ` the tuple of the
generic slot points avoids `F` below `x₀`. -/
theorem avoid_two_step (hγ : γ.IsT) (hγα : (γ : WithTop Th) < α) (x₀ : Pt α γ) {d : Finset ℕ}
    {par : ℕ → Node} {ζ : ℕ → Om1} {F : CCode} (hdim : F.dim = d) {ys : ℕ → PCode}
    (hstem : ∀ i ∈ d, (x₀.val.1 γ).t.stem (par i) (ζ i) = some (ys i))
    (havoid : x₀.val.1.restrict γ ∈
      forcedOne spec γ (memF wordAtom F (fun i => codeBits (ys i))).valᶜ) :
    x₀ ⊩ (memF wordAtom F (fun i => (slotBits γ (par i) (ζ i) : Bits (Pt α γ)))).valᶜ := by
  let K : Type := {z : Pt α γ // z ≤ x₀}
  let ι' : K → Pt α γ := fun z => z.val
  let π' : K → Pt γ γ := fun z => projγ hγα z.val
  have htrι := transfer ι' (fun a b h => h) (fun y s hs => ⟨⟨s, le_trans hs y.2⟩, hs, le_rfl⟩)
  have htrπ := transfer π' (fun a b h => projγ_mono hγα a.val b.val h) (fun y s hs => by
    obtain ⟨z, hzy, hzs⟩ := lift_projγ hγα y.val s hs
    exact ⟨⟨z, le_trans hzy y.2⟩, hzy, hzs⟩)
  let φP : BForm (Pt α γ) :=
    .not (memF wordAtom F (fun i => (slotBits γ (par i) (ζ i) : Bits (Pt α γ))))
  let φQ : BForm (Pt γ γ) := .not (memF wordAtom F (fun i => codeBits (ys i)))
  have hφP : φP.AtomsDown := atomsDown_not (atomsDown_memF (fun w => wordAtom_down w) F
    fun i n b => slotBits_down' hγ hγα _ _ n b)
  have hφQ : φQ.AtomsDown := atomsDown_not (atomsDown_memF (fun w => wordAtom_down w) F
    fun i n b => codeBits_down (ys i) n b)
  have hpull : BForm.pull ι' φP = BForm.pull π' φQ := by
    simp only [φP, φQ, pull_not, pull_memF]
    have hatom : (fun w => ι' ⁻¹' (wordAtom w : Set (Pt α γ))) =
        (fun w => π' ⁻¹' (wordAtom w : Set (Pt γ γ))) := rfl
    rw [hatom]
    congr 1
    apply memF_congr
    intro i hi
    rw [hdim] at hi
    funext n b
    ext z
    have hzst : (z.val.val.1 γ).t.stem (par i) (ζ i) = some (ys i) := by
      rw [Pt.stem_eq_of_le hγ hγα z.2 (by rw [hstem i hi]; simp), hstem i hi]
    show (∃ y : PCode, (z.val.val.1 γ).t.stem (par i) (ζ i) = some y ∧ ∃ w, (n, b, w) ∈ y.entries ∧
      z.val.val.2 ≤ w) ↔ π' z ∈ ⋃ w ∈ {w | (n, b, w) ∈ (ys i).entries}, (wordAtom w : Set (Pt γ γ))
    rw [hzst, Set.mem_iUnion₂]
    constructor
    · rintro ⟨y, hy, w, hw, hle⟩
      cases hy
      exact ⟨w, hw, hle⟩
    · rintro ⟨w, hw, hle⟩
      exact ⟨ys i, rfl, w, hw, hle⟩
  have hx₀ : π' ⟨x₀, le_rfl⟩ ⊩ φQ.val := by
    obtain ⟨hmem, hf⟩ := havoid
    refine hf.mono ⟨le_rfl, ?_⟩
    exact ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩
  have h1 := (htrπ φQ hφQ ⟨x₀, le_rfl⟩).2 hx₀
  rw [← hpull] at h1
  exact (htrι φP hφP ⟨x₀, le_rfl⟩).1 h1

end ProjGamma

namespace T

variable {α : WithTop Th} {γ : Th}

/-- §2.3, first corollary, in the two-step forcing `C_α * S_γ` (the form used in Lemma 2): after
putting the parent list `(par i)_{i ∈ d}` with the color code `F` into the side set at `γ` (with its
(1)-closure), with `τ` the height there, every stronger condition forces that if the pairwise distinct
slots `(par i, ζ i)`, `ζ i ≥ τ`, are nonempty, then the tuple of their points avoids `F`. -/
theorem side_item (hγ : γ.IsT) (hα : (γ : WithTop Th) < α) (d : Finset ℕ) (hd : d.Nonempty)
    (par : ℕ → Node) (hpar : ∀ i ∈ d, par i ∈ D γ) (F : CCode)
    (hF : F.dim = d ∧ F.Ctbl ∧ (∀ w ∈ F.words, w.Fin) ∧ F.nodes ⊆ Dlt γ) (p : C α) :
    ∃ p' ≤ p, ∃ τ : Om1, ∀ ζ : ℕ → Om1, (∀ i ∈ d, τ ≤ ζ i) →
      (∀ i ∈ d, ∀ j ∈ d, i ≠ j → (par i, ζ i) ≠ (par j, ζ j)) →
      ∀ x : Pt α γ, Cle α x.val.1 p'.val →
        x ⊩ (⨅ i ∈ d, (BForm.meets (filledAtom γ (par i) (ζ i) : Set (Pt α γ))).val) ⇨
          (memF wordAtom F (fun i => slotBits γ (par i) (ζ i))).valᶜ := by
  obtain ⟨i₀, hi₀⟩ := hd
  let par' : ℕ → Node := fun i => if i ∈ d then par i else par i₀
  have hpar' : ∀ i ∈ d, par' i = par i := fun i hi => if_pos hi
  let s : SideItem := ⟨d, par', F⟩
  have hsok : SideOK γ (D γ) s := by
    refine ⟨⟨i₀, hi₀⟩, fun i => ?_, hF.1, hF.2.2.2, hF.2.1, hF.2.2.1⟩
    show (if i ∈ d then par i else par i₀) ∈ D γ
    split_ifs with h
    · exact hpar i h
    · exact hpar i₀ hi₀
  obtain ⟨q, hq, hqp, hSq, -, -⟩ := cor1_add hγ hα p.mem (Set.countable_singleton s)
    (fun s' hs' => by rw [Set.mem_singleton_iff.1 hs']; exact hsok)
  have hs : s ∈ (q γ).t.side := hSq rfl
  refine ⟨⟨q, hq⟩, hqp.2.2, (q γ).t.height, fun ζ hζ hdist x hx => ?_⟩
  rw [forces_himp]
  intro x' hx' hfill
  refine forces_of_dense fun x'' hx'' => ?_
  obtain ⟨x₁, hx₁, hx₁A⟩ := exists_le_mem_all d (fun i => filledAtom γ (par i) (ζ i))
    (fun i => filledAtom_down' hγ hα _ _) (hfill.mono hx'')
  have hcle : Cle α x₁.val.1 q :=
    Cle.trans (Pt.cle (le_trans hx₁ (le_trans hx'' hx'))) hx
  set q₁ := x₁.val.1 with hq₁
  have hsm := (x₁.mem.1.1.2 γ).1
  have hN : NewSlots (q₁ γ).t (q γ).t s.d s.par ζ := by
    refine ⟨fun i hi => ⟨hζ i hi, ?_, ?_⟩, fun i hi j hj hij => ?_⟩
    · have := hx₁A i hi
      exact (hsm.2.2.1 (s.par i) (ζ i) (by rw [show s.par i = par i from hpar' i hi]; exact this)).2
    · rw [show s.par i = par i from hpar' i hi]
      exact hx₁A i hi
    · show (par' i, ζ i) ≠ (par' j, ζ j)
      rw [hpar' i hi, hpar' j hj]
      exact hdist i hi j hj hij
  have hle := Rle_of_CLe hcle γ hα
  rw [OCA.spec_le_T hγ] at hle
  obtain ⟨hpc, -, -, -, -, hr⟩ := hle
  have hav := ((OCA.forces_tRules_iff _).1 hr s hs).1 ζ hN
  refine ⟨x₁, hx₁, avoid_two_step hγ hα x₁ (d := d) (par := par) (ζ := ζ) hF.1
    (ys := fun i => tupleCodes (q₁ γ).t s.par ζ i) (fun i hi => ?_) hav⟩
  have hne := hx₁A i hi
  show (q₁ γ).t.stem (par i) (ζ i) = some (((q₁ γ).t.stem (s.par i) (ζ i)).getD ⟨∅⟩)
  rw [show s.par i = par i from hpar' i hi]
  cases h : (q₁ γ).t.stem (par i) (ζ i) with
  | none => exact absurd h hne
  | some y => rfl

end T

end Layers

end

end OCA
