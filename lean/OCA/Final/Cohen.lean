import OCA.Final.CohenAux

/-!
# The Cohen reals of layer `0` are pairwise distinct (PROOF.md §7, last paragraph)

The `S` generic adds at every Cohen node `cohen i` (`i : Dl`, there are `δ` of them) a generic
binary string; `cohenBit i n = [n ∈ c_i]` is the Boolean value in `RO ℙ` that this string has a
`1` at position `n`.  Below any condition, extend the strings at `cohen i` and `cohen j` to a
common new position `n`, with the bits `1` and `0` there (`cohen_ne`); the extended pair is again a
condition of `ℙ` (`CohenAux.inS_ext`).  Hence `[c_i = c_j] = ⨅ n, ([n ∈ c_i] ⇔ [n ∈ c_j]) = ⊥`
for `i ≠ j` (`cohen_distinct`), and `i ↦ c_i` is injective (`cohenBit_injective`).
-/

namespace OCA

open Classical
open scoped symmDiff
open CohenAux

noncomputable section

/-- `[n ∈ c_i]`: the generic string at the Cohen node `cohen i` has a `1` at position `n`. -/
def cohenBit (i : Dl) (n : ℕ) : RO PP := ⨆ (x : PP) (_ : (x.val.2.str i)[n]? = some true), ι x

theorem forces_cohenBit {i : Dl} {n : ℕ} {q : PP} :
    q ⊩ cohenBit i n ↔ ∀ q' ≤ q, ∃ r ≤ q', (r.val.2.str i)[n]? = some true := by
  unfold cohenBit
  rw [forces_iSup]
  constructor
  · intro h q' hq'
    obtain ⟨r, hr, z, hz⟩ := h q' hq'
    obtain ⟨r', hr', hzb, hι⟩ := forces_iSup.1 hz r le_rfl
    obtain ⟨s, hs, hsz⟩ := forces_ι_iff.1 hι r' le_rfl
    exact ⟨s, hs.trans (hr'.trans hr), getElem?_of_prefix ((Word.le_def.1 hsz.2).1 i) hzb⟩
  · intro h q' hq'
    obtain ⟨r, hr, hb⟩ := h q' hq'
    exact ⟨r, hr, r, (forces_ι r).of_le
      (le_iSup (fun _ : (r.val.2.str i)[n]? = some true => ι r) hb)⟩

/-- Extend the strings at `i` and `j` to length `n + 1`, with the bits `1` at `i` and `0` at `j`
in position `n`. -/
def cohenExt (w : Word) (i j : Dl) (n : ℕ) : Word :=
  ⟨fun k => if k = i then pad (w.str i) n true else if k = j then pad (w.str j) n false
    else w.str k, w.fin⟩

theorem cohenExt_str (w : Word) (i j : Dl) (n : ℕ) (k : Dl) :
    (cohenExt w i j n).str k =
      if k = i then pad (w.str i) n true else if k = j then pad (w.str j) n false else w.str k :=
  rfl

theorem cohenExt_str_left (w : Word) (i j : Dl) (n : ℕ) :
    (cohenExt w i j n).str i = pad (w.str i) n true := by
  rw [cohenExt_str, ite_eq_left rfl]

theorem cohenExt_str_right (w : Word) {i j : Dl} (hij : i ≠ j) (n : ℕ) :
    (cohenExt w i j n).str j = pad (w.str j) n false := by
  rw [cohenExt_str, ite_eq_right (Ne.symm hij), ite_eq_left rfl]

theorem cohExt_cohenExt {w : Word} (hw : {k | w.str k ≠ []}.Finite) (i j : Dl) (n : ℕ) :
    CohExt w (cohenExt w i j n) := by
  refine ⟨rfl, fun k => ?_, ((hw.insert j).insert i).subset fun k hk => ?_⟩
  · rw [cohenExt_str]
    split_ifs with hi hj
    · subst hi
      exact prefix_pad _ _ _
    · subst hj
      exact prefix_pad _ _ _
    · exact List.prefix_refl _
  · have hk' : (cohenExt w i j n).str k ≠ [] := hk
    rw [cohenExt_str] at hk'
    split_ifs at hk' with hi hj
    · exact Or.inl hi
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hk')

/-- PROOF.md §7: below any condition, the generic strings at two distinct Cohen nodes are forced
to differ at some position. -/
theorem cohen_ne {i j : Dl} (hij : i ≠ j) (x : PP) :
    ∃ y ≤ x, ∃ n, y ⊩ cohenBit i n ∧ y ⊩ (cohenBit j n)ᶜ := by
  obtain ⟨⟨p, w⟩, hx⟩ := x
  obtain ⟨n, hni, hnj⟩ : ∃ n, (w.str i).length ≤ n ∧ (w.str j).length ≤ n :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hext : CohExt w (cohenExt w i j n) := cohExt_cohenExt hx.2.1.1 i j n
  have hmem : (p, cohenExt w i j n) ∈ PSet spec (cliqueVal spec) ⊤ ⊤ :=
    ⟨hx.1, inS_ext ⊤ p w _ hext (WithTop.coe_lt_top _) hx.2⟩
  refine ⟨⟨(p, cohenExt w i j n), hmem⟩, ⟨le_rfl, hext.le⟩, n, ?_, ?_⟩
  · refine forces_cohenBit.2 fun q hq => ⟨q, le_rfl, getElem?_of_prefix ((Word.le_def.1 hq.2).1 i) ?_⟩
    show ((cohenExt w i j n).str i)[n]? = some true
    rw [cohenExt_str_left]
    exact getElem?_pad hni true
  · refine forces_compl.2 fun q hq hqF => ?_
    obtain ⟨r, hr, hrb⟩ := forces_cohenBit.1 hqF q le_rfl
    have hj : ((cohenExt w i j n).str j)[n]? = some false := by
      rw [cohenExt_str_right w hij]
      exact getElem?_pad hnj false
    have h2 := getElem?_of_prefix ((Word.le_def.1 (hr.trans hq).2).1 j) hj
    rw [h2] at hrb
    cases hrb

/-- PROOF.md §7: the `δ` Cohen reals of layer `0` are pairwise distinct:
`[c_i = c_j] = ⊥` for `i ≠ j`. -/
theorem cohen_distinct {i j : Dl} (hij : i ≠ j) : ⨅ n, (cohenBit i n ⇔ cohenBit j n) = ⊥ := by
  refine eq_bot_iff_forall_not_forces.2 fun x hx => ?_
  obtain ⟨y, hyx, n, h1, h2⟩ := cohen_ne hij x
  have h := forces_iInf.1 (hx.mono hyx) n
  rw [bihimp_eq] at h
  obtain ⟨-, h3⟩ := forces_inf.1 h
  obtain ⟨r, hr, hor⟩ := forces_sup.1 h3 y le_rfl
  rcases hor with hb | hb
  · exact forces_compl.1 h2 r hr hb
  · exact forces_compl.1 hb r le_rfl (h1.mono hr)

/-- The map `i ↦ c_i` is injective. -/
theorem cohenBit_injective : Function.Injective cohenBit := by
  intro i j h
  by_contra hij
  obtain ⟨y, -, n, h1, h2⟩ := cohen_ne hij ppOne
  rw [h] at h1
  exact forces_compl.1 h2 y le_rfl h1

end

end OCA
