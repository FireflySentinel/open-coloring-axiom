import OCA.Sec6.Induction

/-!
# PROOF.md §6, Lemma 7: the assembly

Given `p ∈ C_γ` and a sequence `(F_j)` of unary color codes, we produce `q ≤ p` and a point code
`x` supported by `I` with `q ⊩_{C_γ} (1_{S_γ} ⊩ x ∈ X(𝒴) ∖ ⋃ F_j)`, i.e. (4):

1. take the countable model `M` of §5 containing `γ, I, p` and the `F_j`, and a good sequence
   starting at `g_0 = p`;
2. below `h^0` pick, from (14) (hypothesis `Start`), a point code `x` supported by `I`, forced into
   `X(𝒴)` and out of every unary color of `M` supported by `I`;
3. complete `h^0` (Lemma 6) and carry (15) along all cuts (`fwd15_all`) up to `γ`;
4. the final permutation `σ` fixes `I`, hence the table and `x`; `σ h` lies below `σ p`; pulling
   back along `σ` gives the condition below `p`.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace Sec6

open Sec5

/-- Invariance of `[y ∈ X(𝒳)]` under admissible permutations. -/
def InXInvar (γ : Th) : Prop :=
  ∀ π : NodeEquiv, Relab π → ∀ (τ : TypeData) (y : PCode) (q : Cond),
    q ∈ forcedOne spec γ (inXRO spec γ τ (codeBits y)) →
    q.map π ∈ forcedOne spec γ (inXRO spec γ (τ.map π) (codeBits (y.map π)))

/-- The beginning of the proof of Lemma 7 (from (14)): below any condition and for countably many
unary colors supported by `I` there is a point code supported by `I` forced into `X(τ)` and out of
the colors. -/
def Start (γ : Th) (I : Set Node) (τ : TypeData) : Prop :=
  ∀ q ∈ Cs γ, ∀ E : ℕ → CCode, (∀ j, Unary (E j) ∧ (E j).nodes ⊆ I) →
    ∃ q', Cle γ q' q ∧ ∃ y : PCode, y.Ctbl ∧ (∀ w ∈ y.words, w.Fin) ∧ y.nodes ⊆ I ∧
      q' ∈ forcedOne spec γ (inXRO spec γ τ (codeBits y)) ∧ ∀ j, AvoidC γ y q' (E j)

theorem forcedOne_inf {H : Th → LayerSpec} {γ : Th} {φ ψ : RO (PG H γ)} {q : Cond}
    (h1 : q ∈ forcedOne H γ φ) (h2 : q ∈ forcedOne H γ ψ) : q ∈ forcedOne H γ (φ ⊓ ψ) := by
  obtain ⟨h, hf1⟩ := h1
  obtain ⟨_, hf2⟩ := h2
  exact ⟨h, forces_inf.2 ⟨hf1, hf2⟩⟩

theorem forcedOne_iInf {H : Th → LayerSpec} {γ : Th} {φ : ℕ → RO (PG H γ)} {q : Cond}
    (hq : q ∈ Cset H γ) (h : ∀ j, q ∈ forcedOne H γ (φ j)) : q ∈ forcedOne H γ (⨅ j, φ j) :=
  ⟨Layers.mem_PSet_empty hq, forces_iInf.2 fun j => (h j).2⟩

theorem forcedOne_mono' {H : Th → LayerSpec} {γ : Th} {φ : RO (PG H γ)} {q q' : Cond}
    (h : q ∈ forcedOne H γ φ) (hq : CLe H γ q' q) : q' ∈ forcedOne H γ φ := by
  obtain ⟨hq', hq0, hle⟩ := hq
  exact Layers.forcedOne_mono hq' hq0 hle h

theorem cut_zero {𝒬 : Set QFam} (S : Sec5.Setting 𝒬) : S.IsCut (Th.zero : WithTop Th) := by
  refine ⟨?_, ?_⟩
  · cases h : S.α with
    | top => exact le_top
    | coe a => exact WithTop.coe_le_coe.2 (Th.zero_le a)
  · refine S.M.mem_of_sk (f := skConst) (mem_allSk_basic (by simp [basicSk])) (xs := [])
      (by simp) ?_ ?_
    · exact ((Set.countable_singleton _).insert _).insert _
    · simp [skConst]

theorem Dlt_zero : Dlt (Th.zero : WithTop Th) = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨η, hη, -⟩
  exact absurd (Th.zero_le η) (not_le.2 (WithTop.coe_lt_coe.1 hη))

theorem J_zero {𝒬 : Set QFam} (S : Sec5.Setting 𝒬) : S.J (Th.zero : WithTop Th) = S.I := by
  simp [Sec5.Setting.J, Dlt_zero]

/-- The type is fixed by permutations fixing `I`. -/
theorem typeData_map_eq_self {τ : TypeData} {I : Set Node} (hτe : Set.range τ.e = I)
    (hτtab : ∀ x ∈ τ.tab, x.1.Small ∧ x.1.nodes ⊆ I ∧ x.2.1.supp ⊆ I ∧ x.2.2.nodes ⊆ I)
    {π : NodeEquiv} (hπ : Fixes π I) : τ.map π = τ := by
  rw [TypeData.map_congr (π := π) (σ := NodeEquiv.refl) (fun x hx => (hτtab x hx).1) ?_,
    TypeData.map_refl]
  rintro n (hn | hn)
  · exact hπ n (hτe ▸ hn)
  · obtain ⟨x, hx, hn⟩ := Set.mem_iUnion₂.1 hn
    obtain ⟨-, h1, h2, h3⟩ := hτtab x hx
    rcases hn with (hn | hn) | hn
    · exact hπ n (h1 hn)
    · exact hπ n (h2 hn)
    · exact hπ n (h3 hn)

/-- Lemma 7, from the steps of §6: (4) holds for `γ` and the type `τ` (whose enumeration has
image `I` and whose table is supported by `I`). -/
theorem cond4_of_steps {γ : Th} {I : Set Node} {τ : TypeData} {𝒬 : Set QFam}
    (h𝒬 : 𝒬.Countable) (h5 : kinds5 ⊆ 𝒬)
    (hI : I ⊆ Dlt γ) (hId : DownClosed I) (hIc : #I ≤ μc) (hτe : Set.range τ.e = I)
    (hτtab : ∀ x ∈ τ.tab, x.1.Small ∧ x.1.nodes ⊆ I ∧ x.2.1.supp ⊆ I ∧ x.2.2.nodes ⊆ I)
    (hstart : Start γ I τ)
    (hsucc : ∀ S : Sec5.Setting 𝒬, S.α = γ → S.I = I → ∀ x : PCode, x.nodes ⊆ I →
      ∀ β : Th, S.IsCut β → (β : WithTop Th) < S.α → Setting.Succ15At S γ x β)
    (hlim : ∀ S : Sec5.Setting 𝒬, S.α = γ → S.I = I → ∀ x : PCode, x.nodes ⊆ I →
      ∀ ℓ, S.IsCut ℓ → S.IsLimCut ℓ → Setting.Lim15At S γ x ℓ) :
    Cond4 spec γ τ := by
  intro F hF p hp
  -- 1. the countable model and the good sequence
  let P : Set Obj := insert (Obj.lay (γ : WithTop Th)) (insert (Obj.nset I) (insert (Obj.cond p)
    (Set.range fun j => Obj.ccode (F j))))
  have hP : P.Countable :=
    (((Set.countable_range _).insert _).insert _).insert _
  obtain ⟨M, hPM⟩ := CModel.exists h𝒬 hP
  have hγM : Obj.lay (γ : WithTop Th) ∈ M.carrier := hPM (Set.mem_insert _ _)
  have hIM : Obj.nset I ∈ M.carrier := hPM (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hpM : p ∈ M.conds :=
    hPM (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hFM : ∀ j, F j ∈ M.codes := fun j =>
    hPM (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
  obtain ⟨g, hg, hg0⟩ := GoodSeq.exists M h𝒬 hγM hp hpM
  let S : Sec5.Setting 𝒬 := ⟨γ, I, hI, hId, hIc, M, hγM, hIM, g, hg, h5⟩
  have hSα : S.α = γ := rfl
  have hSI : S.I = I := rfl
  -- 2. the point code `x` below `h^0`
  have hc0 := cut_zero S
  have hh0 : S.hc (Th.zero : WithTop Th) ∈ Cs γ := S.lemma6_cond hc0
  let Ecodes : Set CCode := cleanR '' {E | E ∈ M.codes ∧ Unary E ∧ (cleanR E).nodes ⊆ I}
  let E₀ : CCode := ColorCode.tree {0} ∅
  have hE₀ : Unary E₀ ∧ E₀.nodes ⊆ I := by
    refine ⟨⟨⟨0, rfl⟩, Set.countable_empty, ?_⟩, ?_⟩
    · rintro w ⟨σ, hσ⟩
      exact absurd hσ (Set.notMem_empty _)
    · rintro n hn
      obtain ⟨w, ⟨σ, hσ⟩, -⟩ := Set.mem_iUnion₂.1 hn
      exact absurd hσ (Set.notMem_empty _)
  have hEc : (insert E₀ Ecodes).Countable := by
    refine Set.Countable.insert _ (Set.Countable.image ?_ _)
    refine (M.countable.preimage fun _ _ h => Obj.ccode.inj h).mono ?_
    intro E hE
    exact hE.1
  obtain ⟨E, hE⟩ := hEc.exists_eq_range (Set.insert_nonempty _ _)
  have hEprop : ∀ j, Unary (E j) ∧ (E j).nodes ⊆ I := by
    intro j
    have hj : E j ∈ insert E₀ Ecodes := by rw [hE]; exact ⟨j, rfl⟩
    rcases hj with hj | ⟨F', ⟨-, hu, hJ⟩, hj⟩
    · rw [hj]; exact hE₀
    · rw [← hj]
      exact ⟨⟨by rw [cleanR_dim]; exact hu.1, cleanR_ctbl hu.2.1, cleanR_words_fin hu.2.2⟩, hJ⟩
  obtain ⟨q₁, hq₁, x, hxc, hxw, hxI, hq₁X, hq₁E⟩ := hstart _ hh0 E hEprop
  -- 3. complete `h^0` and carry (15) to `γ`
  have hq₁' : Cle S.α q₁ ((S.hc (Th.zero : WithTop Th)).map NodeEquiv.refl) := by
    rw [Cond.map_refl]; exact hq₁
  obtain ⟨π₀, hπ₀, hπ₀I, hπ₀ag, r₀, hr₀q, hr₀⟩ :=
    S.lemma6_keep hc0 PRelab.refl (fun _ _ => rfl) hq₁'
  have hinv0 : Setting.Inv S γ x (Th.zero : WithTop Th) π₀ r₀ := by
    refine ⟨hπ₀, hπ₀I, hr₀, fun F' hF' hu hJ => ?_⟩
    rw [J_zero S] at hJ
    have hmem : cleanR F' ∈ insert E₀ Ecodes := Or.inr ⟨F', ⟨hF', hu, hJ⟩, rfl⟩
    rw [hE] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [ccode_map_eq_self hπ₀I hJ, ← hj]
    exact (hq₁E j).mono hr₀q
  have hαcut : S.IsCut S.α := ⟨le_rfl, S.α_mem⟩
  obtain ⟨σ, r, hr, hrr₀, -⟩ := Setting.fwd15_all hSα (avoidInvar γ) (hSI ▸ hxI)
    (hsucc S hSα hSI x hxI) (hlim S hSα hSI x hxI) S.α hαcut (Th.zero : WithTop Th) hc0
    hc0.1 π₀ r₀ hinv0
  -- 4. pull back along `σ`
  have hσ : Relab σ := hr.relab
  have hσI : Fixes σ I := hr.fixI
  have hrp : Cle γ r (p.map σ) := by
    have h1 : Cle S.α (S.h.map σ) ((S.g 0).map σ) := (relab_cle hσ).2 (S.h_le 0)
    have h2 : S.g 0 = p := hg0
    rw [h2] at h1
    exact CLe.trans hr.le h1
  refine ⟨r.map σ.symm, ?_, x, hxc, hxw, by rw [hτe]; exact hxI, ?_⟩
  · have := (relab_cle hσ.symm).2 hrp
    rwa [Cond.map_symm_map] at this
  · have hxσ : x.map σ.symm = x := pcode_map_eq_self (fixes_symm hσI) hxI
    have hτσ : τ.map σ.symm = τ := typeData_map_eq_self hτe hτtab (fixes_symm hσI)
    have hrmem : r.map σ.symm ∈ Cs γ := ((relab_mem hσ.symm).2 hr.le.1)
    refine forcedOne_inf ?_ (forcedOne_iInf hrmem fun j => ?_)
    · have h1 : r ∈ forcedOne spec γ (inXRO spec γ τ (codeBits x)) :=
        forcedOne_mono' hq₁X (CLe.trans hrr₀ hr₀q)
      have := forcedOne_inXRO_map hσ.symm τ x r h1
      rwa [hxσ, hτσ] at this
    · have hFj : AvoidC γ x r ((cleanR (F j)).map σ) :=
        hr.avoid (F j) (hFM j) ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1⟩
          ((cleanR_nodes _).trans ((hF j).2.2.2.trans Set.subset_union_right))
      have := avoidInvar γ σ.symm hσ.symm x r ((cleanR (F j)).map σ) hFj
      rw [hxσ, CCode.map_symm_map] at this
      exact avoidC_cleanR.1 this

end Sec6

end

end OCA
