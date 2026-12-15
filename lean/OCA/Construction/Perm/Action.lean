import OCA.Construction.Stage
import OCA.Construction.Perm.CodeNat

/-!
# §4 (permutations): bijections of nodes and their action on the syntax

A `NodeEquiv` is a bijection of nodes sending Cohen nodes to Cohen nodes (through a bijection of
the Cohen indices); it acts on words, point codes, color codes, preparation entries and conditions
by renaming every node written in them.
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

@[simp] theorem refl_symm : refl.symm = refl := ext' (fun _ => rfl) (fun _ => rfl)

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

theorem ext' {w v : Word} (h1 : ∀ i, w.str i = v.str i) (h2 : ∀ r, w.fin r = v.fin r) :
    w = v := by
  cases w; cases v
  simp only [mk.injEq]
  exact ⟨funext h1, funext h2⟩

variable (π σ : NodeEquiv)

/-- Renaming the nodes of a word. -/
def map (w : Word) : Word := ⟨fun i => w.str (π.coh.symm i), fun r => w.fin (π.toEquiv.symm r)⟩

@[simp] theorem map_str (w : Word) (i : Dl) : (w.map π).str i = w.str (π.coh.symm i) := rfl
@[simp] theorem map_fin (w : Word) (r : Node) : (w.map π).fin r = w.fin (π.toEquiv.symm r) := rfl

theorem map_map (w : Word) : (w.map π).map σ = w.map (π.trans σ) := rfl

@[simp] theorem map_refl (w : Word) : w.map NodeEquiv.refl = w := rfl

@[simp] theorem map_symm_map (w : Word) : (w.map π).map π.symm = w :=
  ext' (fun _ => by simp) (fun _ => by simp)

@[simp] theorem map_map_symm (w : Word) : (w.map π.symm).map π = w :=
  ext' (fun _ => by simp) (fun _ => by simp)

theorem map_injective : Function.Injective (Word.map π) := fun w v h => by
  rw [← map_symm_map π w, h, map_symm_map]

@[simp] theorem map_inj {w v : Word} : w.map π = v.map π ↔ w = v := (map_injective π).eq_iff

theorem map_le_map_of_le {w v : Word} (h : w ≤ v) : w.map π ≤ v.map π :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

@[simp] theorem map_le_map {w v : Word} : w.map π ≤ v.map π ↔ w ≤ v :=
  ⟨fun h => by simpa using map_le_map_of_le π.symm h, map_le_map_of_le π⟩

theorem Fin.map {w : Word} (h : w.Fin) : (w.map π).Fin := by
  refine ⟨?_, ?_⟩
  · have : {i | (w.map π).str i ≠ []} = π.coh.symm ⁻¹' {i | w.str i ≠ []} := rfl
    rw [this]
    exact h.1.preimage (π.coh.symm.injective.injOn)
  · have : {r : Node | (w.map π).fin r ≠ ∅} = π.toEquiv.symm ⁻¹' {r : Node | w.fin r ≠ ∅} := rfl
    rw [this]
    exact h.2.preimage (π.toEquiv.symm.injective.injOn)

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
  simp only [supp, Set.mem_union, Set.mem_ofPred_eq, map_str, map_fin]
  constructor
  · rintro (⟨i, rfl, hi⟩ | hk)
    · exact Or.inl ⟨_, π.symm_map_cohen i, hi⟩
    · exact Or.inr hk
  · rintro (⟨i, hi, hs⟩ | hk)
    · refine Or.inl ⟨π.coh i, ?_, by simpa using hs⟩
      rw [Equiv.symm_apply_eq] at hi
      rw [hi, π.map_cohen]
    · exact Or.inr hk

theorem supp_map (w : Word) : (w.map π).supp = π.toEquiv '' w.supp := by
  ext n
  rw [mem_supp_map, Equiv.image_eq_preimage_symm, Set.mem_preimage]

theorem restrict_map (w : Word) (J : Set Node) :
    (w.restrict J).map π = (w.map π).restrict (π.toEquiv '' J) := by
  refine ext' (fun i => ?_) (fun r => ?_)
  · simp only [restrict, map_str, Equiv.image_eq_preimage_symm, Set.mem_preimage,
      π.symm_map_cohen]
  · simp only [restrict, map_fin, Equiv.image_eq_preimage_symm, Set.mem_preimage]

/-- A word is fixed by `π` if `π` agrees with `σ` on its nodes. -/
theorem map_congr {w : Word} (h : ∀ n ∈ w.supp, π.toEquiv n = σ.toEquiv n) : w.map π = w.map σ := by
  refine ext' (fun i => ?_) (fun r => ?_)
  · refine Perm.comp_symm_congr π.coh σ.coh w.str [] (fun a ha => ?_) i
    have := h (.cohen a) (Or.inl ⟨a, rfl, ha⟩)
    rw [π.map_cohen, σ.map_cohen] at this
    exact Node.cohen.inj this
  · exact Perm.comp_symm_congr π.toEquiv σ.toEquiv w.fin ∅ (fun a ha => h a (Or.inr ha)) r

theorem merge_map (w v : Word) : (w.merge v).map π = (w.map π).merge (v.map π) :=
  ext' (fun _ => rfl) (fun _ => rfl)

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
  simp only [words, map, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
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
    simp only [map, words, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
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
  | tree _d _T, h => Set.Countable.image h _
  | dop F _e _σ _τ, h => Ctbl.map f (F := F) h
  | sec F _e _y, h => ⟨Ctbl.map f (F := F) h.1, fun i => (h.2 i).map f⟩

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
  PtCode.map_congr fun _w hw => Word.map_congr π σ fun n hn => h n (Set.mem_biUnion hw hn)

@[simp] theorem empty_map : PCode.map π ⟨∅⟩ = ⟨∅⟩ := by
  simp [map, PtCode.map]

theorem map_eq_self {y : PCode} (h : ∀ n ∈ y.nodes, π.toEquiv n = n) : y.map π = y :=
  (map_congr π NodeEquiv.refl h).trans (map_refl y)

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
  ColorCode.map_congr fun _w hw => Word.map_congr π σ fun n hn => h n (Set.mem_biUnion hw hn)

theorem map_eq_self {F : CCode} (h : ∀ n ∈ F.nodes, π.toEquiv n = n) : F.map π = F :=
  (map_congr π NodeEquiv.refl h).trans (map_refl F)

@[simp] theorem map_dop (F : CCode) (e : Finset ℕ) (a b : Stem) :
    CCode.map π (.dop F e a b) = .dop (CCode.map π F) e a b := rfl

@[simp] theorem map_sec (F : CCode) (e : Finset ℕ) (y : ℕ → PCode) :
    CCode.map π (.sec F e y) = .sec (CCode.map π F) e (fun i => PCode.map π (y i)) := rfl

end CCode

/-! ## Preparation entries -/

namespace Datum
variable (π σ : NodeEquiv)

theorem ext' {x y : Datum} (h1 : x.listed = y.listed) (h2 : x.height = y.height)
    (h3 : ∀ t ξ, x.seq t ξ = y.seq t ξ) (h4 : x.colors = y.colors) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact ⟨h1, h2, funext fun t => funext (h3 t), h4⟩

/-- Renaming the nodes of a preparation entry. -/
def map (x : Datum) : Datum :=
  ⟨π.toEquiv '' x.listed, x.height, fun t ξ => (x.seq (π.toEquiv.symm t) ξ).map (PCode.map π),
    CCode.map π '' x.colors⟩

@[simp] theorem map_listed (x : Datum) : (x.map π).listed = π.toEquiv '' x.listed := rfl
@[simp] theorem map_height (x : Datum) : (x.map π).height = x.height := rfl
@[simp] theorem map_seq (x : Datum) (t : Node) (ξ : Om1) :
    (x.map π).seq t ξ = (x.seq (π.toEquiv.symm t) ξ).map (PCode.map π) := rfl
@[simp] theorem map_colors (x : Datum) : (x.map π).colors = CCode.map π '' x.colors := rfl

theorem map_seq_apply (x : Datum) (t : Node) (ξ : Om1) :
    (x.map π).seq (π.toEquiv t) ξ = (x.seq t ξ).map (PCode.map π) := by simp

theorem map_map (x : Datum) : (x.map π).map σ = x.map (π.trans σ) := by
  refine ext' ?_ rfl (fun t ξ => ?_) ?_
  · simp [Set.image_image]
  · simp only [map_seq, Option.map_map]
    congr 1
    funext y
    exact PCode.map_map π σ y
  · simp only [map_colors, Set.image_image, CCode.map_map]

@[simp] theorem map_refl (x : Datum) : x.map NodeEquiv.refl = x :=
  ext' (by simp) rfl
    (fun t ξ => by
      simp only [map_seq, NodeEquiv.refl_toEquiv, Equiv.refl_symm, Equiv.refl_apply]
      rcases x.seq t ξ with _ | y <;> simp)
    (by simp)

@[simp] theorem map_symm_map (x : Datum) : (x.map π).map π.symm = x :=
  ext' (by simp [Set.image_image]) rfl
    (fun t ξ => by
      simp only [map_seq, NodeEquiv.symm_toEquiv, Equiv.symm_symm, Equiv.symm_apply_apply,
        Option.map_map]
      rcases x.seq t ξ with _ | y <;> simp)
    (by simp [Set.image_image])

@[simp] theorem map_map_symm (x : Datum) : (x.map π.symm).map π = x := by
  simpa [NodeEquiv.symm_symm] using map_symm_map π.symm x

theorem map_injective : Function.Injective (Datum.map π) := fun a b h => by
  rw [← map_symm_map π a, h, map_symm_map]

@[simp] theorem map_inj {a b : Datum} : a.map π = b.map π ↔ a = b := (map_injective π).eq_iff

@[simp] theorem empty_map : Datum.empty.map π = Datum.empty :=
  ext' (by simp [Datum.empty]) rfl (fun _ _ => rfl) (by simp [Datum.empty])

@[simp] theorem map_eq_empty {x : Datum} : x.map π = Datum.empty ↔ x = Datum.empty := by
  constructor
  · intro h
    rw [← map_symm_map π x, h, empty_map]
  · rintro rfl
    exact empty_map π

theorem Small.map {x : Datum} (h : x.Small) : (x.map π).Small := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.image _, h2.image _, fun t ξ ht => ?_, fun t ξ y hy => ?_, ?_⟩
  · simp only [map_seq, ne_eq, Option.map_eq_none_iff] at ht
    obtain ⟨h31, h32⟩ := h3 _ ξ ht
    exact ⟨⟨_, h31, by simp⟩, h32⟩
  · simp only [map_seq, Option.map_eq_some_iff] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨hc, hf⟩ := h4 _ ξ y' hy'
    exact ⟨(PCode.ctbl_map π).2 hc, (PCode.words_fin_map π).2 hf⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hc, hf⟩ := h5 F hF
    exact ⟨(CCode.ctbl_map π).2 hc, (CCode.words_fin_map π).2 hf⟩

@[simp] theorem small_map {x : Datum} : (x.map π).Small ↔ x.Small :=
  ⟨fun h => by simpa using h.map π.symm, fun h => h.map π⟩

theorem codes_map (x : Datum) : (x.map π).codes = PCode.map π '' x.codes := by
  ext y
  constructor
  · rintro ⟨t, ξ, h⟩
    rw [map_seq, Option.map_eq_some_iff] at h
    obtain ⟨y0, hy0, rfl⟩ := h
    exact ⟨y0, ⟨_, ξ, hy0⟩, rfl⟩
  · rintro ⟨y0, ⟨t, ξ, hy0⟩, rfl⟩
    exact ⟨π.toEquiv t, ξ, by rw [map_seq_apply, hy0]; rfl⟩

end Datum

/-! ## Conditions -/

namespace Cond
variable (π σ : NodeEquiv)

/-- Renaming the nodes of a condition. -/
def map (p : Cond) : Cond := fun ξ => (p ξ).map π

@[simp] theorem map_apply (p : Cond) (ξ : Th) : p.map π ξ = (p ξ).map π := rfl

theorem map_map (p : Cond) : (p.map π).map σ = p.map (π.trans σ) := by
  funext ξ
  simp [Datum.map_map]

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

/-! ## Node sets of the syntax -/

section NodesMap

variable {π σ : NodeEquiv}

theorem Datum.mem_nodes {x : Datum} {n : Node} :
    n ∈ x.nodes ↔ n ∈ x.listed ∨ (∃ y ∈ x.codes, n ∈ y.nodes) ∨ ∃ F ∈ x.colors, n ∈ F.nodes := by
  simp only [Datum.nodes, Set.mem_union, Set.mem_iUnion, exists_prop, or_assoc]

theorem Datum.nodes_map (x : Datum) : (x.map π).nodes = π.toEquiv '' x.nodes := by
  simp only [Datum.nodes, Datum.map_listed, Datum.codes_map, Datum.map_colors, Set.biUnion_image,
    PCode.nodes_map, CCode.nodes_map, Set.image_union, Set.image_iUnion₂]

theorem Cond.mem_nodes {p : Cond} {n : Node} : n ∈ p.nodes ↔ ∃ ξ, n ∈ (p ξ).nodes := by
  simp only [Cond.nodes, Set.mem_iUnion]

theorem Cond.nodes_map (p : Cond) : (p.map π).nodes = π.toEquiv '' p.nodes := by
  simp only [Cond.nodes, Cond.map_apply, Datum.nodes_map, Set.image_iUnion]

theorem Datum.map_congr {x : Datum} (hx : x.Small)
    (h : ∀ n ∈ x.nodes, π.toEquiv n = σ.toEquiv n) : x.map π = x.map σ := by
  refine Datum.ext' ?_ rfl (fun t ξ => ?_) ?_
  · exact Set.image_congr fun n hn => h n (Datum.mem_nodes.2 (Or.inl hn))
  · rw [Datum.map_seq, Datum.map_seq]
    have hst : x.seq (π.toEquiv.symm t) ξ = x.seq (σ.toEquiv.symm t) ξ :=
      Perm.comp_symm_congr π.toEquiv σ.toEquiv (fun u => x.seq u ξ) none
        (fun u hu => h u (Datum.mem_nodes.2 (Or.inl (hx.2.2.1 u ξ hu).1))) t
    rw [hst]
    rcases Option.eq_none_or_eq_some (x.seq (σ.toEquiv.symm t) ξ) with hy | ⟨y, hy⟩
    · rw [hy]; rfl
    · rw [hy]
      exact congrArg some (PCode.map_congr π σ fun n hn =>
        h n (Datum.mem_nodes.2 (Or.inr (Or.inl ⟨y, ⟨_, ξ, hy⟩, hn⟩))))
  · simp only [Datum.map_colors]
    exact Set.image_congr fun F hF => CCode.map_congr π σ fun n hn =>
      h n (Datum.mem_nodes.2 (Or.inr (Or.inr ⟨F, hF, hn⟩)))

theorem Datum.map_eq_self {x : Datum} (hx : x.Small) (h : ∀ n ∈ x.nodes, π.toEquiv n = n) :
    x.map π = x :=
  (Datum.map_congr hx h).trans (Datum.map_refl x)

theorem Cond.map_congr {p : Cond} (hp : p.Small)
    (h : ∀ n ∈ p.nodes, π.toEquiv n = σ.toEquiv n) : p.map π = p.map σ := by
  funext ξ
  rw [Cond.map_apply, Cond.map_apply]
  exact Datum.map_congr (hp.2 ξ) fun n hn => h n (Cond.mem_nodes.2 ⟨ξ, hn⟩)

theorem Cond.map_eq_self {p : Cond} (hp : p.Small) (h : ∀ n ∈ p.nodes, π.toEquiv n = n) :
    p.map π = p :=
  (Cond.map_congr hp h).trans (Cond.map_refl p)

end NodesMap

end OCA
