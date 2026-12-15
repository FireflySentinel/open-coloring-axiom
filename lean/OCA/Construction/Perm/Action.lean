import OCA.Construction.Stage
import OCA.Construction.Perm.CodeNat

/-!
# PROOF.md §3 (置换): relabelings of nodes and their action on the syntax

A `NodeEquiv` is a bijection of nodes sending Cohen nodes to Cohen nodes (through a bijection of
the Cohen indices); it acts on words, point codes, color codes, side items, layer data, conditions
and types by renaming every node written in them.  A `Relab` additionally preserves the kind of
a node, its layer number, and commutes with taking the parent of an `R` node.
-/

namespace OCA

open Classical

/-! ## Bijections of nodes -/

/-- A bijection of nodes mapping Cohen nodes to Cohen nodes. -/
structure NodeEquiv where
  toEquiv : Node ≃ Node
  coh : Dl ≃ Dl
  map_cohen : ∀ i, toEquiv (.cohen i) = .cohen (coh i)

namespace NodeEquiv

instance : CoeFun NodeEquiv (fun _ => Node → Node) := ⟨fun π => π.toEquiv⟩

variable (π σ : NodeEquiv)

/-- The inverse bijection. -/
def symm : NodeEquiv where
  toEquiv := π.toEquiv.symm
  coh := π.coh.symm
  map_cohen i := by
    rw [Equiv.symm_apply_eq, π.map_cohen, Equiv.apply_symm_apply]

/-- The identity. -/
def refl : NodeEquiv := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

/-- `π` followed by `σ`. -/
def trans : NodeEquiv where
  toEquiv := π.toEquiv.trans σ.toEquiv
  coh := π.coh.trans σ.coh
  map_cohen i := by simp [π.map_cohen, σ.map_cohen]

@[simp] theorem symm_toEquiv : π.symm.toEquiv = π.toEquiv.symm := rfl
@[simp] theorem symm_coh : π.symm.coh = π.coh.symm := rfl
@[simp] theorem trans_toEquiv : (π.trans σ).toEquiv = π.toEquiv.trans σ.toEquiv := rfl
@[simp] theorem trans_coh : (π.trans σ).coh = π.coh.trans σ.coh := rfl
@[simp] theorem refl_toEquiv : refl.toEquiv = Equiv.refl _ := rfl
@[simp] theorem refl_coh : refl.coh = Equiv.refl _ := rfl

theorem symm_symm : π.symm.symm = π := by cases π; rfl

theorem ext' {π σ : NodeEquiv} (h1 : ∀ n, π.toEquiv n = σ.toEquiv n) (h2 : ∀ i, π.coh i = σ.coh i) :
    π = σ := by
  cases π; cases σ
  simp only [mk.injEq]
  exact ⟨Equiv.ext h1, Equiv.ext h2⟩

@[simp] theorem trans_symm : π.trans π.symm = refl := ext' (by simp) (by simp)
@[simp] theorem symm_trans : π.symm.trans π = refl := ext' (by simp) (by simp)

theorem symm_map_cohen (i : Dl) : π.toEquiv.symm (.cohen i) = .cohen (π.coh.symm i) :=
  π.symm.map_cohen i

theorem coh_eq_of_apply {i i' : Dl} (h : π.toEquiv (.cohen i) = .cohen i') : π.coh i = i' := by
  rw [π.map_cohen] at h
  exact Node.cohen.inj h

end NodeEquiv

/-- If `e₁, e₂` agree wherever `f` is not the default value, then `f ∘ e₁.symm = f ∘ e₂.symm`. -/
theorem Perm.comp_symm_congr {α β γ : Type*} (e₁ e₂ : α ≃ β) (f : α → γ) (d : γ)
    (h : ∀ a, f a ≠ d → e₁ a = e₂ a) (b : β) : f (e₁.symm b) = f (e₂.symm b) := by
  by_cases h1 : f (e₁.symm b) = d
  · by_cases h2 : f (e₂.symm b) = d
    · rw [h1, h2]
    · have := h _ h2
      rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at this
      rw [this]
  · have := h _ h1
    rw [Equiv.apply_symm_apply, eq_comm, ← Equiv.eq_symm_apply] at this
    rw [this]

/-! ## Words -/

namespace Word

theorem ext' {w v : Word} (h1 : ∀ i, w.str i = v.str i) (h2 : ∀ r n, w.fin r n = v.fin r n) :
    w = v := by
  cases w; cases v
  simp only [mk.injEq]
  exact ⟨funext h1, funext fun r => funext (h2 r)⟩

variable (π σ : NodeEquiv)

/-- Renaming the nodes of a word. -/
def map (w : Word) : Word := ⟨fun i => w.str (π.coh.symm i), fun r n => w.fin (π.toEquiv.symm r) n⟩

@[simp] theorem map_str (w : Word) (i : Dl) : (w.map π).str i = w.str (π.coh.symm i) := rfl
@[simp] theorem map_fin (w : Word) (r : Node) (n : ℕ) :
    (w.map π).fin r n = w.fin (π.toEquiv.symm r) n := rfl

theorem map_map (w : Word) : (w.map π).map σ = w.map (π.trans σ) := rfl

@[simp] theorem map_refl (w : Word) : w.map NodeEquiv.refl = w := rfl

@[simp] theorem map_symm_map (w : Word) : (w.map π).map π.symm = w :=
  ext' (fun _ => by simp) (fun _ _ => by simp)

@[simp] theorem map_map_symm (w : Word) : (w.map π.symm).map π = w :=
  ext' (fun _ => by simp) (fun _ _ => by simp)

theorem map_injective : Function.Injective (Word.map π) := fun w v h => by
  rw [← map_symm_map π w, h, map_symm_map]

@[simp] theorem map_inj {w v : Word} : w.map π = v.map π ↔ w = v := (map_injective π).eq_iff

theorem map_le_map_of_le {w v : Word} (h : w ≤ v) : w.map π ≤ v.map π :=
  ⟨fun i => h.1 _, fun r n => h.2 _ _⟩

@[simp] theorem map_le_map {w v : Word} : w.map π ≤ v.map π ↔ w ≤ v :=
  ⟨fun h => by simpa using map_le_map_of_le π.symm h, map_le_map_of_le π⟩

theorem Fin.map {w : Word} (h : w.Fin) : (w.map π).Fin := by
  refine ⟨?_, ?_⟩
  · have : {i | (w.map π).str i ≠ []} = π.coh.symm ⁻¹' {i | w.str i ≠ []} := rfl
    rw [this]
    exact h.1.preimage (π.coh.symm.injective.injOn)
  · have : {rn : Node × ℕ | (w.map π).fin rn.1 rn.2 ≠ ∅} =
        (Prod.map π.toEquiv.symm id) ⁻¹' {rn : Node × ℕ | w.fin rn.1 rn.2 ≠ ∅} := rfl
    rw [this]
    refine h.2.preimage fun a _ b _ hab => ?_
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.map_fst, Prod.map_snd, id] at h1 h2
    exact Prod.ext (π.toEquiv.symm.injective h1) h2

@[simp] theorem fin_map {w : Word} : (w.map π).Fin ↔ w.Fin :=
  ⟨fun h => by simpa using h.map π.symm, fun h => h.map π⟩

@[simp] theorem empty_map : Word.empty.map π = Word.empty := rfl

@[simp] theorem map_eq_empty {w : Word} : w.map π = Word.empty ↔ w = Word.empty := by
  constructor
  · intro h
    rw [← map_symm_map π w, h]
    rfl
  · rintro rfl
    rfl

theorem mem_supp_map {w : Word} {n : Node} : n ∈ (w.map π).supp ↔ π.toEquiv.symm n ∈ w.supp := by
  simp only [supp, Set.mem_union, Set.mem_setOf_eq, map_str, map_fin]
  constructor
  · rintro (⟨i, rfl, hi⟩ | ⟨k, hk⟩)
    · exact Or.inl ⟨_, π.symm_map_cohen i, hi⟩
    · exact Or.inr ⟨k, hk⟩
  · rintro (⟨i, hi, hs⟩ | ⟨k, hk⟩)
    · refine Or.inl ⟨π.coh i, ?_, by simpa using hs⟩
      rw [Equiv.symm_apply_eq] at hi
      rw [hi, π.map_cohen]
    · exact Or.inr ⟨k, hk⟩

theorem supp_map (w : Word) : (w.map π).supp = π.toEquiv '' w.supp := by
  ext n
  rw [mem_supp_map, Equiv.image_eq_preimage_symm, Set.mem_preimage]

theorem restrict_map (w : Word) (J : Set Node) :
    (w.restrict J).map π = (w.map π).restrict (π.toEquiv '' J) := by
  refine ext' (fun i => ?_) (fun r n => ?_)
  · simp only [restrict, map_str, Equiv.image_eq_preimage_symm, Set.mem_preimage,
      π.symm_map_cohen]
  · simp only [restrict, map_fin, Equiv.image_eq_preimage_symm, Set.mem_preimage]

/-- A word is fixed by `π` if `π` agrees with `σ` on its nodes. -/
theorem map_congr {w : Word} (h : ∀ n ∈ w.supp, π.toEquiv n = σ.toEquiv n) : w.map π = w.map σ := by
  refine ext' (fun i => ?_) (fun r k => ?_)
  · refine Perm.comp_symm_congr π.coh σ.coh w.str [] (fun a ha => ?_) i
    have := h (.cohen a) (Or.inl ⟨a, rfl, ha⟩)
    rw [π.map_cohen, σ.map_cohen] at this
    exact Node.cohen.inj this
  · exact Perm.comp_symm_congr π.toEquiv σ.toEquiv (fun r => w.fin r k) ∅
      (fun a ha => h a (Or.inr ⟨k, ha⟩)) r

theorem merge_map (w v : Word) : (w.merge v).map π = (w.map π).merge (v.map π) :=
  ext' (fun _ => rfl) (fun _ _ => rfl)

theorem map_eq_self {w : Word} (h : ∀ n ∈ w.supp, π.toEquiv n = n) : w.map π = w :=
  (map_congr π NodeEquiv.refl h).trans (map_refl w)

end Word

/-! ## Point codes and color codes -/

namespace PtCode

variable {W W' W'' : Type}

theorem map_map (f : W → W') (g : W' → W'') (y : PtCode W) :
    (y.map f).map g = y.map (g ∘ f) := by
  simp only [map, Set.image_image]
  rfl

theorem map_id' (y : PtCode W) : y.map id = y := by
  cases y
  simp [map]

theorem map_congr {f g : W → W'} {y : PtCode W} (h : ∀ w ∈ y.words, f w = g w) :
    y.map f = y.map g := by
  simp only [map, mk.injEq]
  refine Set.image_congr fun e he => ?_
  rw [h e.2.2 ⟨e.1, e.2.1, he⟩]

theorem words_map (f : W → W') (y : PtCode W) : (y.map f).words = f '' y.words := by
  ext w
  simp only [words, map, Set.mem_image, Set.mem_setOf_eq, Prod.exists]
  constructor
  · rintro ⟨n, b, n', b', w', h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨w', ⟨n', b', h⟩, rfl⟩
  · rintro ⟨w', ⟨n, b, h⟩, rfl⟩
    exact ⟨n, b, n, b, w', h, rfl⟩

theorem Ctbl.map {y : PtCode W} (h : y.Ctbl) (f : W → W') : (y.map f).Ctbl := h.image _

end PtCode

namespace ColorCode

variable {W W' W'' : Type}

theorem map_map (f : W → W') (g : W' → W'') :
    ∀ F : ColorCode W, (F.map f).map g = F.map (g ∘ f)
  | tree d T => by
    simp only [map, Set.image_image]
    rfl
  | dop F e σ τ => by simp only [map, map_map f g F]
  | sec F e y => by simp only [map, map_map f g F, PtCode.map_map]

theorem map_id' : ∀ F : ColorCode W, F.map id = F
  | tree d T => by simp [map]
  | dop F e σ τ => by simp only [map, map_id' F]
  | sec F e y => by simp only [map, map_id' F, PtCode.map_id']

theorem words_map (f : W → W') : ∀ F : ColorCode W, (F.map f).words = f '' F.words
  | tree d T => by
    ext w
    simp only [map, words, Set.mem_image, Set.mem_setOf_eq, Prod.exists]
    constructor
    · rintro ⟨σ, σ', w', h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨w', ⟨σ', h⟩, rfl⟩
    · rintro ⟨w', ⟨σ, h⟩, rfl⟩
      exact ⟨σ, σ, w', h, rfl⟩
  | dop F e σ τ => words_map f F
  | sec F e y => by
    simp only [map, words, words_map f F, PtCode.words_map, Set.image_union, Set.image_iUnion]

theorem Ctbl.map (f : W → W') : ∀ {F : ColorCode W}, F.Ctbl → (F.map f).Ctbl
  | tree d T, h => Set.Countable.image h _
  | dop F e σ τ, h => Ctbl.map f (F := F) h
  | sec F e y, h => ⟨Ctbl.map f (F := F) h.1, fun i => (h.2 i).map f⟩

theorem map_congr {f g : W → W'} : ∀ {F : ColorCode W}, (∀ w ∈ F.words, f w = g w) →
    F.map f = F.map g
  | tree d T, h => by
    simp only [map, tree.injEq, true_and]
    refine Set.image_congr fun e he => ?_
    rw [h e.2 ⟨e.1, he⟩]
  | dop F e σ τ, h => by
    simp only [map, map_congr (F := F) h]
  | sec F e y, h => by
    simp only [map, sec.injEq, true_and]
    refine ⟨map_congr (F := F) fun w hw => h w (Or.inl hw), ?_⟩
    funext i
    exact PtCode.map_congr fun w hw => h w (Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))

end ColorCode

/-! ## The action on codes, side items, layer data, conditions and types -/

namespace PCode
variable (π σ : NodeEquiv)

/-- Renaming the nodes of a point code. -/
def map (y : PCode) : PCode := PtCode.map (Word.map π) y

theorem map_map (y : PCode) : (y.map π).map σ = y.map (π.trans σ) := by
  simp only [map, PtCode.map_map]
  rfl

@[simp] theorem map_refl (y : PCode) : y.map NodeEquiv.refl = y := PtCode.map_id' y

@[simp] theorem map_symm_map (y : PCode) : (y.map π).map π.symm = y := by
  rw [map_map, NodeEquiv.trans_symm, map_refl]

@[simp] theorem map_map_symm (y : PCode) : (y.map π.symm).map π = y := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm y

theorem map_injective : Function.Injective (PCode.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : PCode} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

theorem words_map (y : PCode) : (y.map π).words = Word.map π '' y.words := PtCode.words_map _ y

theorem nodes_map (y : PCode) : (y.map π).nodes = π.toEquiv '' y.nodes := by
  simp only [nodes, words_map, Set.biUnion_image, Word.supp_map, Set.image_iUnion₂]

@[simp] theorem ctbl_map {y : PCode} : (y.map π).Ctbl ↔ y.Ctbl := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have := PtCode.Ctbl.map h (Word.map π.symm)
  change (PCode.map π.symm (PCode.map π y)).Ctbl at this
  rwa [map_symm_map] at this

theorem words_fin_map {y : PCode} : (∀ w ∈ (y.map π).words, w.Fin) ↔ ∀ w ∈ y.words, w.Fin := by
  simp [words_map]

theorem map_congr {y : PCode} (h : ∀ n ∈ y.nodes, π.toEquiv n = σ.toEquiv n) :
    y.map π = y.map σ :=
  PtCode.map_congr fun w hw => Word.map_congr π σ fun n hn => h n (Set.mem_biUnion hw hn)

@[simp] theorem empty_map : PCode.map π ⟨∅⟩ = ⟨∅⟩ := by
  simp [map, PtCode.map]

end PCode

namespace CCode
variable (π σ : NodeEquiv)

/-- Renaming the nodes of a color code. -/
def map (F : CCode) : CCode := ColorCode.map (Word.map π) F

theorem map_map (F : CCode) : (F.map π).map σ = F.map (π.trans σ) := by
  simp only [map, ColorCode.map_map]
  rfl

@[simp] theorem map_refl (F : CCode) : F.map NodeEquiv.refl = F := ColorCode.map_id' F

@[simp] theorem map_symm_map (F : CCode) : (F.map π).map π.symm = F := by
  rw [map_map, NodeEquiv.trans_symm, map_refl]

@[simp] theorem map_map_symm (F : CCode) : (F.map π.symm).map π = F := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm F

theorem map_injective : Function.Injective (CCode.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : CCode} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

@[simp] theorem dim_map (F : CCode) : (F.map π).dim = F.dim := ColorCode.map_dim _ F

theorem words_map (F : CCode) : (F.map π).words = Word.map π '' F.words :=
  ColorCode.words_map _ F

theorem nodes_map (F : CCode) : (F.map π).nodes = π.toEquiv '' F.nodes := by
  simp only [nodes, words_map, Set.biUnion_image, Word.supp_map, Set.image_iUnion₂]

@[simp] theorem ctbl_map {F : CCode} : (F.map π).Ctbl ↔ F.Ctbl := by
  refine ⟨fun h => ?_, fun h => ColorCode.Ctbl.map _ h⟩
  have := ColorCode.Ctbl.map (Word.map π.symm) h
  change (CCode.map π.symm (CCode.map π F)).Ctbl at this
  rwa [map_symm_map] at this

theorem words_fin_map {F : CCode} : (∀ w ∈ (F.map π).words, w.Fin) ↔ ∀ w ∈ F.words, w.Fin := by
  simp [words_map]

theorem map_congr {F : CCode} (h : ∀ n ∈ F.nodes, π.toEquiv n = σ.toEquiv n) :
    F.map π = F.map σ :=
  ColorCode.map_congr fun w hw => Word.map_congr π σ fun n hn => h n (Set.mem_biUnion hw hn)

@[simp] theorem map_dop (F : CCode) (e : Finset ℕ) (a b : Stem) :
    CCode.map π (.dop F e a b) = .dop (CCode.map π F) e a b := rfl

@[simp] theorem map_sec (F : CCode) (e : Finset ℕ) (y : ℕ → PCode) :
    CCode.map π (.sec F e y) = .sec (CCode.map π F) e (fun i => PCode.map π (y i)) := rfl

end CCode

namespace SideItem
variable (π σ : NodeEquiv)

/-- Renaming the nodes of a side item. -/
def map (s : SideItem) : SideItem := ⟨s.d, π.toEquiv ∘ s.par, s.F.map π⟩

@[simp] theorem map_d (s : SideItem) : (s.map π).d = s.d := rfl
@[simp] theorem map_par (s : SideItem) (i : ℕ) : (s.map π).par i = π.toEquiv (s.par i) := rfl
@[simp] theorem map_F (s : SideItem) : (s.map π).F = s.F.map π := rfl

theorem ext' {s t : SideItem} (h1 : s.d = t.d) (h2 : s.par = t.par) (h3 : s.F = t.F) : s = t := by
  cases s; cases t; simp_all

theorem map_map (s : SideItem) : (s.map π).map σ = s.map (π.trans σ) :=
  ext' rfl rfl (CCode.map_map π σ s.F)

@[simp] theorem map_refl (s : SideItem) : s.map NodeEquiv.refl = s :=
  ext' rfl rfl (CCode.map_refl s.F)

@[simp] theorem map_symm_map (s : SideItem) : (s.map π).map π.symm = s :=
  ext' rfl (funext fun i => by simp) (CCode.map_symm_map π s.F)

@[simp] theorem map_map_symm (s : SideItem) : (s.map π.symm).map π = s := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm s

theorem map_injective : Function.Injective (SideItem.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : SideItem} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

@[simp] theorem mk_map (d : Finset ℕ) (par : ℕ → Node) (F : CCode) :
    (SideItem.mk d par F).map π = ⟨d, π.toEquiv ∘ par, F.map π⟩ := rfl

end SideItem

namespace TData
variable (π σ : NodeEquiv)

theorem ext' {x y : TData} (h1 : x.parents = y.parents) (h2 : x.height = y.height)
    (h3 : ∀ t ξ, x.stem t ξ = y.stem t ξ) (h4 : x.side = y.side) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact ⟨h1, h2, funext fun t => funext (h3 t), h4⟩

/-- Renaming the nodes of a `T` datum. -/
def map (x : TData) : TData :=
  ⟨π.toEquiv '' x.parents, x.height, fun t ξ => (x.stem (π.toEquiv.symm t) ξ).map (PCode.map π),
    SideItem.map π '' x.side⟩

@[simp] theorem map_parents (x : TData) : (x.map π).parents = π.toEquiv '' x.parents := rfl
@[simp] theorem map_height (x : TData) : (x.map π).height = x.height := rfl
@[simp] theorem map_stem (x : TData) (t : Node) (ξ : Om1) :
    (x.map π).stem t ξ = (x.stem (π.toEquiv.symm t) ξ).map (PCode.map π) := rfl
@[simp] theorem map_side (x : TData) : (x.map π).side = SideItem.map π '' x.side := rfl

theorem map_stem_apply (x : TData) (t : Node) (ξ : Om1) :
    (x.map π).stem (π.toEquiv t) ξ = (x.stem t ξ).map (PCode.map π) := by simp

theorem map_map (x : TData) : (x.map π).map σ = x.map (π.trans σ) := by
  refine ext' ?_ rfl (fun t ξ => ?_) ?_
  · simp [Set.image_image]
  · simp only [map_stem, Option.map_map]
    congr 1
    funext y
    exact PCode.map_map π σ y
  · simp only [map_side, Set.image_image, SideItem.map_map]

@[simp] theorem map_refl (x : TData) : x.map NodeEquiv.refl = x :=
  ext' (by simp) rfl
    (fun t ξ => by
      simp only [map_stem, NodeEquiv.refl_toEquiv, Equiv.refl_symm, Equiv.refl_apply]
      rcases x.stem t ξ with _ | y <;> simp)
    (by simp)

@[simp] theorem map_symm_map (x : TData) : (x.map π).map π.symm = x :=
  ext' (by simp [Set.image_image]) rfl
    (fun t ξ => by
      simp only [map_stem, NodeEquiv.symm_toEquiv, Equiv.symm_symm, Equiv.symm_apply_apply,
        Option.map_map]
      rcases x.stem t ξ with _ | y <;> simp)
    (by simp [Set.image_image])

@[simp] theorem map_map_symm (x : TData) : (x.map π.symm).map π = x := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm x

theorem map_injective : Function.Injective (TData.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : TData} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

@[simp] theorem empty_map : TData.empty.map π = TData.empty := by
  refine ext' (by simp [TData.empty]) rfl (fun t ξ => rfl) (by simp [TData.empty])

theorem Small.map {x : TData} (h : x.Small) : (x.map π).Small := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.image _, h2.image _, fun t ξ ht => ?_, fun t ξ y hy => ?_, ?_⟩
  · simp only [map_stem, ne_eq, Option.map_eq_none_iff] at ht
    obtain ⟨h31, h32⟩ := h3 _ ξ ht
    exact ⟨⟨_, h31, by simp⟩, h32⟩
  · simp only [map_stem, Option.map_eq_some_iff] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨hc, hf⟩ := h4 _ ξ y' hy'
    exact ⟨(PCode.ctbl_map π).2 hc, (PCode.words_fin_map π).2 hf⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hc, hf⟩ := h5 s hs
    exact ⟨(CCode.ctbl_map π).2 hc, (CCode.words_fin_map π).2 hf⟩

@[simp] theorem small_map {x : TData} : (x.map π).Small ↔ x.Small :=
  ⟨fun h => by simpa using h.map π.symm, fun h => h.map π⟩

end TData

namespace RData
variable (π σ : NodeEquiv)

theorem ext' {x y : RData} (h1 : x.nodes = y.nodes) (h2 : x.height = y.height)
    (h3 : ∀ r ξ, x.str r ξ = y.str r ξ) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact ⟨h1, h2, funext fun r => funext (h3 r)⟩

/-- Renaming the nodes of an `R` datum. -/
def map (x : RData) : RData := ⟨π.toEquiv '' x.nodes, x.height, fun r ξ => x.str (π.toEquiv.symm r) ξ⟩

@[simp] theorem map_nodes (x : RData) : (x.map π).nodes = π.toEquiv '' x.nodes := rfl
@[simp] theorem map_height (x : RData) : (x.map π).height = x.height := rfl
@[simp] theorem map_str (x : RData) (r : Node) (ξ : Om1) :
    (x.map π).str r ξ = x.str (π.toEquiv.symm r) ξ := rfl

theorem map_map (x : RData) : (x.map π).map σ = x.map (π.trans σ) :=
  ext' (by simp [Set.image_image]) rfl (fun r ξ => rfl)

@[simp] theorem map_refl (x : RData) : x.map NodeEquiv.refl = x := ext' (by simp) rfl (fun _ _ => rfl)

@[simp] theorem map_symm_map (x : RData) : (x.map π).map π.symm = x :=
  ext' (by simp [Set.image_image]) rfl (fun r ξ => by simp)

@[simp] theorem map_map_symm (x : RData) : (x.map π.symm).map π = x := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm x

theorem map_injective : Function.Injective (RData.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : RData} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

@[simp] theorem empty_map : RData.empty.map π = RData.empty :=
  ext' (by simp [RData.empty]) rfl (fun _ _ => rfl)

theorem Small.map {x : RData} (h : x.Small) : (x.map π).Small := by
  refine ⟨h.1.image _, fun r ξ hr => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 _ ξ hr
  exact ⟨⟨_, h1, by simp⟩, h2⟩

@[simp] theorem small_map {x : RData} : (x.map π).Small ↔ x.Small :=
  ⟨fun h => by simpa using h.map π.symm, fun h => h.map π⟩

end RData

namespace LDatum
variable (π σ : NodeEquiv)

/-- Renaming the nodes of a layer datum. -/
def map (x : LDatum) : LDatum := ⟨x.t.map π, x.r.map π⟩

@[simp] theorem map_t (x : LDatum) : (x.map π).t = x.t.map π := rfl
@[simp] theorem map_r (x : LDatum) : (x.map π).r = x.r.map π := rfl

theorem map_map (x : LDatum) : (x.map π).map σ = x.map (π.trans σ) := by
  simp only [map, TData.map_map, RData.map_map]

@[simp] theorem map_refl (x : LDatum) : x.map NodeEquiv.refl = x := by simp [map]

@[simp] theorem map_symm_map (x : LDatum) : (x.map π).map π.symm = x := by simp [map]

@[simp] theorem map_map_symm (x : LDatum) : (x.map π.symm).map π = x := by simp [map]

theorem map_injective : Function.Injective (LDatum.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : LDatum} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

@[simp] theorem empty_map : LDatum.empty.map π = LDatum.empty := by
  simp [map, LDatum.empty]

@[simp] theorem map_eq_empty {x : LDatum} : x.map π = LDatum.empty ↔ x = LDatum.empty := by
  constructor
  · intro h
    rw [← map_symm_map π x, h, empty_map]
  · rintro rfl
    exact empty_map π

end LDatum

namespace Cond
variable (π σ : NodeEquiv)

/-- Renaming the nodes of a condition. -/
def map (p : Cond) : Cond := fun ξ => (p ξ).map π

@[simp] theorem map_apply (p : Cond) (ξ : Th) : p.map π ξ = (p ξ).map π := rfl

theorem map_map (p : Cond) : (p.map π).map σ = p.map (π.trans σ) := by
  funext ξ
  simp [LDatum.map_map]

@[simp] theorem map_refl (p : Cond) : p.map NodeEquiv.refl = p := by
  funext ξ
  simp

@[simp] theorem map_symm_map (p : Cond) : (p.map π).map π.symm = p := by
  funext ξ
  simp

@[simp] theorem map_map_symm (p : Cond) : (p.map π.symm).map π = p := by
  funext ξ
  simp

theorem map_injective : Function.Injective (Cond.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : Cond} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

theorem restrict_map (p : Cond) (α : Th) : (p.restrict α).map π = (p.map π).restrict α := by
  funext ξ
  simp only [map_apply, restrict]
  split_ifs <;> simp

theorem splice_map (q p : Cond) (α : Th) :
    (Cond.splice q p α).map π = Cond.splice (q.map π) (p.map π) α := by
  funext ξ
  simp only [map_apply, splice]
  split_ifs <;> rfl

@[simp] theorem one_map : Cond.one.map π = Cond.one := by
  funext ξ
  simp [Cond.one]

@[simp] theorem supp_map (p : Cond) : (p.map π).supp = p.supp := by
  ext ξ
  simp [supp]

@[simp] theorem small_map {p : Cond} : (p.map π).Small ↔ p.Small := by
  simp [Small]

theorem image_map_symm (S : Set Cond) : Cond.map π '' S = Cond.map π.symm ⁻¹' S := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨_, hp, by simp⟩

end Cond

namespace TypeData
variable (π σ : NodeEquiv)

theorem ext' {τ τ' : TypeData} (h1 : τ.e = τ'.e) (h2 : τ.tab = τ'.tab) : τ = τ' := by
  cases τ; cases τ'
  simp_all

/-- The map on table entries. -/
def entryMap (x : Cond × Word × PCode) : Cond × Word × PCode := (x.1.map π, x.2.1.map π, x.2.2.map π)

@[simp] theorem entryMap_apply (x : Cond × Word × PCode) :
    entryMap π x = (x.1.map π, x.2.1.map π, x.2.2.map π) := rfl

theorem entryMap_map (x : Cond × Word × PCode) :
    entryMap σ (entryMap π x) = entryMap (π.trans σ) x := by
  simp [Cond.map_map, Word.map_map, PCode.map_map]

@[simp] theorem entryMap_symm (x : Cond × Word × PCode) : entryMap π.symm (entryMap π x) = x := by
  simp

@[simp] theorem entryMap_symm' (x : Cond × Word × PCode) : entryMap π (entryMap π.symm x) = x := by
  simp

theorem entryMap_injective : Function.Injective (entryMap π) := fun a b h => by
  rw [← entryMap_symm π a, h, entryMap_symm]

/-- Renaming the nodes of a type. -/
def map (τ : TypeData) : TypeData := ⟨π.toEquiv ∘ τ.e, entryMap π '' τ.tab⟩

@[simp] theorem map_e (τ : TypeData) : (τ.map π).e = π.toEquiv ∘ τ.e := rfl
@[simp] theorem map_tab (τ : TypeData) : (τ.map π).tab = entryMap π '' τ.tab := rfl

theorem range_map (τ : TypeData) : Set.range (τ.map π).e = π.toEquiv '' Set.range τ.e := by
  simp [Set.range_comp]

theorem map_map (τ : TypeData) : (τ.map π).map σ = τ.map (π.trans σ) :=
  ext' rfl (by simp only [map_tab, Set.image_image, entryMap_map])

@[simp] theorem map_symm_map (τ : TypeData) : (τ.map π).map π.symm = τ :=
  ext' (by funext m; simp) (by simp only [map_tab, Set.image_image, entryMap_symm, Set.image_id'])

@[simp] theorem map_map_symm (τ : TypeData) : (τ.map π.symm).map π = τ := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm τ

theorem map_injective : Function.Injective (TypeData.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

theorem Small.map {τ : TypeData} (h : τ.Small) : (τ.map π).Small := by
  refine ⟨(Cardinal.mk_image_le).trans h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2 x hx
  exact ⟨(Cond.small_map π).2 h1, (Word.fin_map π).2 h2, (PCode.ctbl_map π).2 h3,
    (PCode.words_fin_map π).2 h4⟩

/-- The induced map on small types. -/
def mapS (τ : {τ : TypeData // τ.Small}) : {τ : TypeData // τ.Small} := ⟨τ.1.map π, τ.2.map π⟩

end TypeData

end OCA
