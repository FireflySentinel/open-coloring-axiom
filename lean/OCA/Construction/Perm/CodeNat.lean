import OCA.Codes.Forcing

/-!
# Naturality of the code statements in the words

For a map of words `f : W → W'` and atoms `atom : W' → Set P`, a statement about codes over `W`
read with the atoms `atom ∘ f` is the same statement about the transported codes over `W'` read
with `atom`.
-/

namespace OCA

noncomputable section

open BF

variable {P : Type} [Preorder P] {W W' : Type} (atom : W' → Set P) (f : W → W')

@[simp] theorem ColorCode.map_dim (f : W → W') : ∀ F : ColorCode W, (F.map f).dim = F.dim
  | .tree _ _ => rfl
  | .dop _ _ _ _ => rfl
  | .sec F e _ => by simp only [ColorCode.map, ColorCode.dim, ColorCode.map_dim f F]

theorem PtCode.bits_comp (y : PtCode W) : y.bits (atom ∘ f) = (y.map f).bits atom := by
  funext n b
  ext x
  simp only [PtCode.bits, PtCode.map, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_image,
    Function.comp, Prod.exists, Prod.mk.injEq, exists_prop]
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨f w, ⟨n, b, w, hw, rfl, rfl, rfl⟩, hx⟩
  · rintro ⟨w', ⟨n', b', w, hw, rfl, rfl, rfl⟩, hx⟩
    exact ⟨w, hw, hx⟩

theorem anyIn_comp (S : Set W) : anyIn (atom ∘ f) S = anyIn atom (f '' S) := by
  simp only [anyIn, Set.biUnion_image, Function.comp]

theorem image_slice (s : Stem) (T : Set (Stem × W)) :
    f '' {w | (s, w) ∈ T} = {w' | (s, w') ∈ (fun e : Stem × W => (e.1, f e.2)) '' T} := by
  ext w'
  simp only [Set.mem_image, Set.mem_setOf_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨s, w, hw, rfl, rfl⟩
  · rintro ⟨s', w, hw, rfl, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem rawTreeMeetsF_comp (d : Finset ℕ) (T : Set (Stem × W)) :
    rawTreeMeetsF (atom ∘ f) d T = rawTreeMeetsF atom d ((fun e : Stem × W => (e.1, f e.2)) '' T) := by
  funext σ
  simp only [rawTreeMeetsF, anyIn_comp, image_slice]

/-- The countable conjunction defining `memF`, with the coordinates as a parameter. -/
def memAux (d : Finset ℕ) (M : Stem → BForm P) (x : ℕ → Bits P) : BForm P :=
  bigAnd (fun m : ℕ => bigOr (fun ρ : LevelStem d m => and (tupleStemF x d m ρ) (M ρ.toStem)))

theorem memF_eq_memAux {W : Type} (atom : W → Set P) (F : ColorCode W) (x : ℕ → Bits P) :
    memF atom F x = memAux F.dim (meetsF atom F) x := rfl

/-- The conjunction defining `eqColorF`, with the coordinates as a parameter. -/
def eqAux (d : Finset ℕ) (M M' : Stem → BForm P) : BForm P :=
  bigAnd (fun σ : FStem d => iff (M σ.toStem) (M' σ.toStem))

theorem eqColorF_eq_eqAux {W : Type} (atom : W → Set P) (F F' : ColorCode W) :
    eqColorF atom F F' = eqAux F.dim (meetsF atom F) (meetsF atom F') := rfl

theorem meetsF_comp : ∀ F : ColorCode W, meetsF (atom ∘ f) F = meetsF atom (F.map f)
  | .tree d T => by
    funext σ
    simp only [meetsF, ColorCode.map, rawTreeMeetsF_comp]
  | .dop F e σ' τ' => by
    funext σ
    simp only [meetsF, ColorCode.map, meetsF_comp F, ColorCode.map_dim]
  | .sec F e y => by
    funext σ
    simp only [meetsF, ColorCode.map, meetsF_comp F, ColorCode.map_dim, PtCode.bits_comp]

theorem memF_comp (F : ColorCode W) (x : ℕ → Bits P) :
    memF (atom ∘ f) F x = memF atom (F.map f) x := by
  rw [memF_eq_memAux, memF_eq_memAux, meetsF_comp, ColorCode.map_dim]

theorem eqColorF_comp (F F' : ColorCode W) :
    eqColorF (atom ∘ f) F F' = eqColorF atom (F.map f) (F'.map f) := by
  rw [eqColorF_eq_eqAux, eqColorF_eq_eqAux, meetsF_comp, meetsF_comp, ColorCode.map_dim]

theorem memConstF_comp (F : ColorCode W) (z : Zω) :
    memConstF (atom ∘ f) F z = memConstF atom (F.map f) z := by
  simp only [memConstF, meetsF_comp, ColorCode.map_dim]

end

end OCA
