import OCA.Sec7.Transfer
import OCA.Sec7.Defs

/-!
# PROOF.md §7: `κ`, `I`, `𝒴` and Lemma 8

Let `𝒳` be a table of entries `((p, s), y)` with `ℙ` forcing that `X(𝒳)` cannot be covered by
countably many unary colors (`hX`).  With `W` the closure of `OCA.Sec7.Closure`:

* `κ = W ∩ θ` is a nonzero limit layer (`exists_kappa`);
* `I = W ∩ D_{<θ}` is downward closed, `I ⊆ D_{<κ}`, `|I| = μ`;
* `𝒴 = 𝒳 ∩ W` (as triples `(p, s, y)`) is a table of at most `μ` entries supported by `I` whose
  conditions lie in `C_κ`;
* Lemma 8: `κ, I, 𝒴` satisfy (14).
-/

namespace OCA

open Cardinal BF

noncomputable section

namespace Sec7

/-- `I = W ∩ D_{<θ}`. -/
def Iset (𝒳 : Set (PP × PCode)) : Set Node := atN (Wset 𝒳) ∩ Dlt ⊤

/-- Dead words (using a node that is not a node of the construction) never lie in the generic
filter, so deleting them does not change a point code. -/
theorem codeBits_normCode {α β : WithTop Th} (y : PCode) :
    (codeBits (normCode y) : Bits (Pt α β)) = codeBits y := by
  funext n b
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, hx⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨w, hw.1, hx⟩
  · intro hx
    obtain ⟨w, hw, hx⟩ := Set.mem_iUnion₂.1 hx
    refine Set.mem_iUnion₂.2 ⟨w, ⟨hw, ?_⟩, hx⟩
    exact (supp_sub_of_le hx).trans (x.mem.2.2.1.trans (Dlt_mono' le_top))

theorem normCode_words (y : PCode) : (normCode y).words ⊆ y.words :=
  fun _ ⟨n, b, h⟩ => ⟨n, b, h.1⟩

theorem normCode_supp {y : PCode} {w : Word} (hw : w ∈ (normCode y).words) : w.supp ⊆ Dlt ⊤ := by
  obtain ⟨n, b, h⟩ := hw
  exact h.2

theorem avoidP_normCode (y : PCode) (E : ℕ → CCode) : avoidP (normCode y) E = avoidP y E := by
  unfold avoidP
  rw [codeBits_normCode]

section Props

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut) {𝒳 : Set (PP × PCode)}
  (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) {κ : Th}
  (hκ : atL (Wset 𝒳) = Set.Iio κ)

include H hκ

theorem Iset_sub : Iset 𝒳 ⊆ Dlt κ := by
  rintro n ⟨hnW, η, -, hnη⟩
  have hl : n.layer = η := H.mem_D_layer hnη
  have hL := (Wset_node hnW).2
  rw [hκ, hl] at hL
  exact ⟨η, WithTop.coe_lt_coe.2 hL, hnη⟩

omit hκ in
theorem Iset_down : DownClosed (Iset 𝒳) := by
  rintro n ⟨hnW, η, -, hnη⟩
  exact Set.subset_inter (Wset_node hnW).1 (H.pred_D hnη)

omit hκ in
theorem mk_Iset (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) : #(Iset 𝒳) = μc := by
  refine le_antisymm ((mk_le_mk_of_subset Set.inter_subset_left).trans (mk_atN_Wset_le h𝒳)) ?_
  refine (mk_le_of_injective (f := fun x : Mu => (⟨Node.cohen (cohIdx x), Wset_cohen x,
    Th.zero, WithTop.coe_lt_top _, H.D_cohen _⟩ : Iset 𝒳)) ?_)
  intro x x' h
  exact cohIdx.injective (Node.cohen.inj (congrArg Subtype.val h))

end Props

/-! ## The table `𝒴` -/

section Table

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut) {𝒳 : Set (PP × PCode)} {κ : Th}
  (hκ : atL (Wset 𝒳) = Set.Iio κ)

include H hκ

theorem tabW_cond {e : PP × PCode} (he : e ∈ tabW 𝒳) : e.1.val.1 ∈ Cs κ := by
  refine Cs_of_top e.1.mem.1 fun ξ hξ => ?_
  by_contra h
  have := (entryAtoms_nodes he.2).2.1 h
  rw [hκ] at this
  exact hξ this

omit hκ in
theorem tabW_nodes {e : PP × PCode} (he : e ∈ tabW 𝒳) : e.1.val.1.nodes ⊆ Iset 𝒳 :=
  Set.subset_inter (entryAtoms_nodes he.2).1 (H.nodes_actual e.1.mem.1)

omit H hκ in
theorem tabW_word {e : PP × PCode} (he : e ∈ tabW 𝒳) : e.1.val.2.supp ⊆ Iset 𝒳 :=
  Set.subset_inter (entryAtoms_nodes he.2).2.2.1 (e.1.mem.2.2.1.trans (Dlt_mono' le_top))

omit H hκ in
theorem tabW_code {e : PP × PCode} (he : e ∈ tabW 𝒳) :
    ∀ w ∈ (normCode e.2).words, w.supp ⊆ Iset 𝒳 := fun w hw =>
  Set.subset_inter
    (fun n hn => (entryAtoms_nodes he.2).2.2.2 (Set.mem_iUnion₂.2 ⟨w, normCode_words _ hw, hn⟩))
    (normCode_supp hw)

theorem tableOn (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin) :
    TableOn κ (Iset 𝒳) (tabY 𝒳) := by
  rintro _ ⟨e, he, rfl⟩
  refine ⟨tabW_cond H hκ he, e.1.mem.1.1, tabW_nodes H he, e.1.mem.2.1, tabW_word he,
    (h𝒳 e he.1).1.mono fun _ h => h.1, fun w hw => (h𝒳 e he.1).2 w (normCode_words _ hw), ?_⟩
  intro n hn
  obtain ⟨w, hw, hn⟩ := Set.mem_iUnion₂.1 hn
  exact tabW_code he w hw hn

end Table

/-! ## Lemma 8 -/

section Lemma8

variable {Aut : NodeEquiv → Prop} (H : Inputs Aut)

include H in
theorem aut_pset {π : NodeEquiv} (hπ : Aut π) {α : Th} {p : Cond} {s : Word}
    (h : (p, s) ∈ PSet spec (cliqueVal spec) α α) :
    (p.map π, s.map π) ∈ PSet spec (cliqueVal spec) α α := by
  obtain ⟨f, hf⟩ := H.aut_PG hπ α
  have := (f ⟨(p, s), h⟩).mem
  rwa [hf] at this

include H in
theorem aut_cle {π : NodeEquiv} (hπ : Aut π) {α : Th} {q p : Cond} (h : Cle α q p) :
    Cle α (q.map π) (p.map π) := by
  obtain ⟨f, hf⟩ := H.aut_PG hπ α
  let x : PG spec α := ⟨(q, Word.empty), h.1, Sok_empty _ _⟩
  let y : PG spec α := ⟨(p, Word.empty), h.2.1, Sok_empty _ _⟩
  have hxy : x ≤ y := le_of_cle h le_rfl
  have := cle_of_le (f.monotone hxy)
  rwa [hf, hf] at this

variable {𝒳 : Set (PP × PCode)} (h𝒳 : ∀ e ∈ 𝒳, e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin)
  (hX : ∀ c₀ : PP, ∀ E : ℕ → CCode, (∀ j, UnaryColor (E j)) →
      ∃ c ≤ c₀, ∃ e ∈ 𝒳, c ≤ e.1 ∧
        c ⊩ ⨅ j, (memF wordAtom (E j) (fun _ => codeBits e.2)).valᶜ)
  {κ : Th} (hκ : atL (Wset 𝒳) = Set.Iio κ)

include H h𝒳 hX hκ

/-- Lemma 8: `κ, I, 𝒴` satisfy (14). -/
theorem lemma8 : Cond14 κ (Iset 𝒳) (tabY 𝒳) := by
  intro p hp s hsI hps E hE
  have hIκ := Iset_sub H hκ
  have hId := Iset_down H (𝒳 := 𝒳)
  have hIc : #(Iset 𝒳) ≤ μc := (mk_Iset H h𝒳).le
  have hIW : Iset 𝒳 ⊆ atN (Wset 𝒳) := Set.inter_subset_left
  have hEw : ∀ j, ∀ w ∈ (E j).words, w.supp ⊆ Iset 𝒳 := fun j w hw n hn =>
    (hE j).2.2.2 (Set.mem_iUnion₂.2 ⟨w, hw, hn⟩)
  -- Lemma 6: the condition `h^0`, supported by `I`
  obtain ⟨h0, hh0, hh0I, hdense⟩ := H.lemma6 hIκ hId hIc hp
  -- a condition below `h^0` and below an image of `p`, forcing `s` legal
  obtain ⟨π, hπ, hπI, r, hrh, hrp⟩ := hdense h0 (cle_refl hh0)
  have hsπ : s.map π = s := Word.map_eq_self π fun n hn => hπI n (hsI hn)
  have hpπ : p.map π ∈ Sok κ s := by
    have := (aut_pset H hπ (⟨hp, hps⟩ : (p, s) ∈ PSet spec (cliqueVal spec) κ κ)).2
    rwa [hsπ] at this
  have hrs : r ∈ Sok κ s := H.Sok_mono hrp hpπ
  let c₀ : PP := ⟨(r, s), H.Cs_top hrh.1, Sok_top H hrs⟩
  have hUn : ∀ j, UnaryColor (E j) := fun j => ⟨(hE j).1, (hE j).2.1, (hE j).2.2.1⟩
  obtain ⟨c, hc, e, he𝒳, hce, hcav⟩ := hX c₀ E hUn
  -- the parameter `(h^0, s, E)` lies in `W`
  have hpar : ((h0, s, E) : Cond × Word × (ℕ → CCode)) ∈ Params (atN (Wset 𝒳)) (atL (Wset 𝒳)) := by
    refine ⟨⟨hh0.1, hh0I.trans hIW, ?_⟩, ⟨hps.1, hsI.trans hIW⟩, fun j => ⟨(hE j).2.1,
      (hE j).2.2.1, (hE j).2.2.2.trans hIW⟩⟩
    rw [hκ]
    exact Cs_supp hh0
  have hgood : SkGood 𝒳 (h0, s, E) e :=
    ⟨he𝒳, c, cle_trans (cle_of_le hc) (H.Cle_top hrh), hc.2, hce, hcav⟩
  -- the Skolem function gives a witness in `W`
  obtain ⟨e', ⟨he'𝒳, c', hc'h, hc's, hc'e, hc'av⟩, he'W⟩ := Wset_skolem hpar ⟨e, hgood⟩
  have he' : e' ∈ tabW 𝒳 := ⟨he'𝒳, he'W⟩
  have hxY : toTriple e' ∈ tabY 𝒳 := ⟨e', he', rfl⟩
  have hx1 : e'.1.val.1 ∈ Cs κ := tabW_cond H hκ he'
  have hx2 : e'.1.val.2.supp ⊆ Iset 𝒳 := tabW_word he'
  have hyw : ∀ w ∈ (normCode e'.2).words, w.supp ⊆ Iset 𝒳 := tabW_code he'
  -- move down to `C_κ * S[I]`
  rw [← avoidP_normCode] at hc'av
  obtain ⟨q, hq, hqav⟩ := transfer_down H hIκ hId hyw hEw c' hc'av
  have hq1 : Cle κ q.val.val.1 (c'.val.1.restrict κ) := cle_of_le (x := q.val) (y := (red2 H hIκ hId c').val) hq
  have hq2 : q.val.val.2 ≤ c'.val.2.restrict (Iset 𝒳) := hq.2
  have hqh : Cle κ q.val.val.1 h0 := by
    have := H.restrict_mono (κ := κ) hc'h
    rw [crestrict_self hh0] at this
    exact cle_trans hq1 this
  have hqx : Cle κ q.val.val.1 e'.1.val.1 := by
    have := H.restrict_mono (κ := κ) (cle_of_le hc'e)
    rw [crestrict_self hx1] at this
    exact cle_trans hq1 this
  have hqs : q.val.val.2 ≤ s := le_trans hq2 (restrict_le_of_supp' hc's hsI)
  have hqx2 : q.val.val.2 ≤ e'.1.val.2 := le_trans hq2 (restrict_le_of_supp' hc'e.2 hx2)
  -- Lemma 6 again: below `q` some condition lies below an image of `p`
  obtain ⟨π, hπ, hπI, p₂, hp₂q, hp₂p⟩ := hdense _ hqh
  let z : PG spec κ := ⟨(p₂, q.val.val.2), hp₂q.1, H.Sok_mono hp₂q q.val.mem.2⟩
  have hzq : z ≤ emb1 q := le_of_cle hp₂q le_rfl
  have hzav := hqav.mono hzq
  -- pull back along `π⁻¹`, which fixes everything supported by `I`
  have hσ : Aut π.symm := H.aut_symm hπ
  have hσI : ∀ n ∈ Iset 𝒳, π.symm.toEquiv n = n := fun n hn => by
    rw [NodeEquiv.symm_toEquiv, Equiv.symm_apply_eq]
    exact (hπI n hn).symm
  have hfix : ∀ j, ∀ w ∈ (E j).words ∪ (normCode e'.2).words, w.map π.symm = w := fun j w hw =>
    Word.map_eq_self π.symm fun n hn => hσI n (hw.elim (hEw j w) (hyw w) hn)
  obtain ⟨f, hf, hmap⟩ := forces_avoid_map H hσ hfix
  have hfz := hmap z hzav
  have hfz1 : (f z).val.1 = p₂.map π.symm := by rw [hf]
  have hfz2 : (f z).val.2 = q.val.val.2 := by
    rw [hf]
    exact Word.map_eq_self π.symm fun n hn => hσI n (q.prop hn)
  refine ⟨(f z).val.1, (f z).val.2, toTriple e', (f z).mem, ?_, ?_, ?_, hxY, ?_, ?_, hfz⟩
  · rw [hfz1]
    have := aut_cle H hσ hp₂p
    rwa [Cond.map_symm_map] at this
  · rw [hfz2]
    exact hqs
  · rw [hfz2]
    exact q.prop
  · show Cle κ _ e'.1.val.1
    rw [hfz1]
    have := aut_cle H hσ (cle_trans hp₂q hqx)
    rwa [H.cond_map_eq_self hx1.1 fun n hn => hσI n (tabW_nodes H he' hn)] at this
  · show _ ≤ e'.1.val.2
    rw [hfz2]
    exact hqx2

end Lemma8

end Sec7

end

end OCA
