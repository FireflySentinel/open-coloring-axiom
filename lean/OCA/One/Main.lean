import OCA.One.Prop
import OCA.One.Uncolorable

/-!
# §7: the main theorem in ground form

With `κ` and `t_n` of Proposition 7.1, put `Q_n(ξ) = [ξ ∈ U_{t_n}] ∧ [w_{t_n,ξ} ∈ X(𝒳)]`.  By
Proposition 7.1, (5) and the preservation of `ω₁`, below every condition some `Q_n` is forced to be
unbounded: otherwise countably many countable bounds `β_n` would have a common bound `β`, and
Proposition 7.1 gives `η > β` written at all `t_n`, of which one is put into `U_{t_n}` by (5).
The values at indices in `U_{t_n}` are pairwise adjacent (the generic sets `U_t` are cliques).

The same copies work for every table in a prescribed family of size at most `μ`. On conditions
where a table cannot become uncountably chromatic, we enlarge it to all of `Z`. This choice
depends on the table alone. It leaves membership unchanged wherever the table is forced to have
uncountable chromatic number.
-/

namespace OCA

open Classical Cardinal

noncomputable section

namespace One

theorem forces_meets_of_mem {P : Type} [Preorder P] {A : Set P} {z : P} (h : z ∈ A) :
    z ⊩ (BForm.meets A).val := by
  rw [BForm.val_meets, forces_iSup_ι]
  exact fun q hq => ⟨q, le_rfl, z, h, hq⟩

/-- `[ξ ∈ U_t]`. -/
def inU (t : Node) (ξ : Om1) : RO PP := (BForm.meets {x : PP | ξ ∈ x.val.2.fin t}).val

theorem exists_mem_of_forces_inU {t : Node} {ξ : Om1} {x : PP} (h : x ⊩ inU t ξ) :
    ∀ q ≤ x, ∃ r ≤ q, ξ ∈ r.val.2.fin t := by
  intro q hq
  unfold inU at h
  rw [BForm.val_meets, forces_iSup_ι] at h
  obtain ⟨r, hr, a, ha, hra⟩ := h q hq
  exact ⟨r, hr, hra.2.2 t ha⟩

/-- All points at distinct indices in the generic clique are adjacent. -/
theorem inU_adj {κ : Th} (hκ : ¬ κ.IsZero) {t : Node} (ht : t ∈ D κ) {ξ ξ' : Om1}
    (hne : ξ ≠ ξ') : inU t ξ ⊓ inU t ξ' ≤ (adjF (slotBits κ t ξ) (slotBits κ t ξ')).val := by
  rw [le_iff_forall_forces]
  intro x hx
  obtain ⟨h1, h2⟩ := forces_inf.1 hx
  refine forces_of_dense fun x1 hx1 => ?_
  obtain ⟨r1, hr1, hξ⟩ := exists_mem_of_forces_inU h1 x1 hx1
  obtain ⟨r2, hr2, hξ'⟩ := exists_mem_of_forces_inU h2 r1 (hr1.trans hx1)
  exact ⟨r2, hr2.trans hr1, L2.clique_U hκ ht hne r2 (hr2.2.2 t hξ) hξ'⟩

/-! ## Localization, uniformly in the condition -/

/-- Enlarge the table to all of `Z` on the part of the forcing on which no extension
can force the original table to have uncountable chromatic number. -/
def locTab (𝒳 : Table) : Table :=
  𝒳 ∪ {e | (∀ p ≤ e.1, ¬ UncolorableBelow 𝒳 p) ∧ e.2.Ctbl ∧ ∀ w ∈ e.2.words, w.Fin}

/-- Every localized table is forced to be uncountably chromatic. -/
theorem locTab_X (𝒳 : Table) :
    Uncolorable (locTab 𝒳) := by
  intro c₀ E hE
  by_cases h : ∃ p ≤ c₀, UncolorableBelow 𝒳 p
  · obtain ⟨p, hp, hX⟩ := h
    obtain ⟨c, hc, e, he, hce, hav⟩ := hX p le_rfl E hE
    exact ⟨c, hc.trans hp, e, Or.inl he, hce, hav⟩
  · obtain ⟨c, hc, y, hy, hf, hav⟩ := OF.hZ_proof c₀ E hE
    exact ⟨c, hc, (c, y), Or.inr ⟨fun p hp hX => h ⟨p, hp.trans hc, hX⟩, hy, hf⟩, le_rfl, hav⟩

/-- Under a condition forcing uncountable chromatic number no new point is added. -/
theorem locTab_le {𝒳 : Table} {c : PP} (hX : UncolorableBelow 𝒳 c) (x : Bits PP) :
    tableMem (locTab 𝒳) x ⊓ ι c ≤ tableMem 𝒳 x := by
  unfold tableMem
  rw [iSup_inf_eq]
  refine iSup_le fun e => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun he => ?_
  rcases he with he | ⟨h, -, -⟩
  · exact inf_le_left.trans (le_iSup₂_of_le e he le_rfl)
  · have hbot : ι e.1 ⊓ ι c = ⊥ := by
      apply ι_inf_eq_bot_iff.2
      rintro ⟨p, hpe, hpc⟩
      exact h p hpe fun q hq => hX q (hq.trans hpc)
    exact (inf_le_inf_right _ inf_le_left).trans (hbot.le.trans bot_le)

/-- The indices of the clique at `t` whose values belong to `X(𝒳)`. -/
def hits (κ : Th) (t : Node) (𝒳 : Table) : SName Om1 PP :=
  fun ξ => inU t ξ ⊓ tableMem 𝒳 (slotBits κ t ξ)

/-- The countable family of cliques in the proof of Theorem 1.2. The nodes are fixed
simultaneously for all the tables, including names whose chromatic number is undecided. -/
theorem cliques_for_family (𝒜 : Set Table) (h𝒜 : #𝒜 ≤ μc) :
    ∃ (κ : Th) (t : ℕ → Node), ¬ κ.IsZero ∧ Function.Injective t ∧ (∀ n, t n ∈ D κ) ∧
      (∃ I, ∀ n, (t n).pred = I) ∧
      (∀ n ξ ξ', ξ ≠ ξ' → inU (t n) ξ ⊓ inU (t n) ξ' ≤
        (adjF (slotBits κ (t n) ξ) (slotBits κ (t n) ξ')).val) ∧
      ∀ 𝒳 ∈ 𝒜, ∀ c₀, UncolorableBelow 𝒳 c₀ → ∃ c ≤ c₀, ∃ n,
        c ⊩ ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), hits κ (t n) 𝒳 ξ := by
  obtain ⟨κ, t, hκz, htinj, ht, hI, hP⟩ := prop_one (locTab '' 𝒜) (mk_image_le.trans h𝒜)
  refine ⟨κ, t, hκz, htinj, ht, hI, fun n _ _ h => inU_adj hκz (ht n) h, ?_⟩
  intro 𝒳 h𝒳 c₀ hX
  let Q : ℕ → SName Om1 PP := fun n => hits κ (t n) 𝒳
  change ∃ c ≤ c₀, ∃ n, c ⊩ ⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q n ξ
  by_contra hne
  have hall : ∀ n, c₀ ⊩ ⨆ β : Om1, ⨅ (ξ : Om1) (_ : β < ξ), (Q n ξ)ᶜ := by
    intro n
    have h1 : c₀ ⊩ (⨅ β : Om1, ⨆ (ξ : Om1) (_ : β < ξ), Q n ξ)ᶜ :=
      forces_compl_of_not_exists fun ⟨c, hc, hcU⟩ => hne ⟨c, hc, n, hcU⟩
    simpa only [compl_iInf, compl_iSup] using h1
  obtain ⟨c', hc', β, hβ⟩ := bound_PP _ c₀ hall
  obtain ⟨c₁, hc₁, η, hβη, y, hseq, hmem⟩ := hP (locTab 𝒳) (Set.mem_image_of_mem locTab h𝒳) (locTab_X 𝒳)
      c'.val.1 c'.mem.1 β
  let z₁ : PP := ⟨(c₁, c'.val.2), hc₁.1, inS_mono le_rfl hc₁ c'.mem.2⟩
  have hz₁ : z₁ ≤ c' := ⟨hc₁.2.2, le_rfl⟩
  obtain ⟨z₂, hz₂, n, hn⟩ := cover_five hκz htinj ht z₁ fun n => by
    show (c₁ κ).seq (t n) η ≠ none
    rw [hseq n]
    exact Option.some_ne_none y
  have hz₂c : Cle ⊤ z₂.val.1 c₁ := ⟨z₂.mem.1, hc₁.1, hz₂.1⟩
  have hQ : z₂ ⊩ Q n η := by
    refine forces_inf.2 ⟨forces_meets_of_mem hn, ?_⟩
    have hz₂₀ : z₂ ≤ c₀ := hz₂.trans (hz₁.trans hc')
    have hmem' : z₂ ⊩ tableMem 𝒳 (codeBits y) :=
      (forces_inf.2 ⟨hmem z₂ hz₂c, (forces_ι c₀).mono hz₂₀⟩).of_le (locTab_le hX _)
    exact (forces_inf.2 ⟨hmem', Layers.forces_eqF_slot (Layers.seq_mono hz₂c (hseq n))⟩).of_le
      (tableMem_congr 𝒳 _ _)
  obtain ⟨z₃, hz₃, β', hβ'⟩ := ((hβ n).mono (hz₂.trans hz₁)).iSup_elim
  obtain ⟨z₄, hz₄, hβ'β, hψ⟩ := hβ'.iSup_elim
  have hc := forces_iInf.1 (forces_iInf.1 hψ η) (hβ'β.trans hβη)
  exact Forces.not_compl ((hQ.mono hz₃).mono hz₄) hc

end One

end

end OCA
