import OCA.Sec6.RBox
import OCA.Construction.Perm.Spec

/-!
# PROOF.md §5 「证明的准备」, second kind of witness: hitting antichains given by concrete pairs

For a color code `G` supported by `J' = J ∪ L` and a box `σ`, a set `𝒬` of words with truth values
is *valid below `q`* (`V2`) if every `(q, w)`, `(w, t) ∈ 𝒬`, is a condition of `C_γ * S[J']` (below
`q` densely) deciding `⟦G meets σ⟧` with value `t`, and these conditions are predense below `q`.
The statement is about `C_γ * S_γ` only, so it is carried by admissible permutations (`V2.map`), and
it gives the deciding families of Lemma 5 for the concrete clique products of (7)
(`decides_of_V2`); the families given by `𝒬` and by its image `π 𝒬` coincide (`fam_mapQ`).
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

/-- `(w, t) ↦ (π w, t)`. -/
def mapQ (π : NodeEquiv) (𝒬 : Set (Word × Bool)) : Set (Word × Bool) :=
  (fun wt => (wt.1.map π, wt.2)) '' 𝒬

/-- The words of `𝒬` (with truth values) decide `⟦G meets σ⟧` below `q` and are predense there, in
`C_γ * S[J']`. -/
structure V2 (γ : Th) (J' : Set Node) (G : CCode) (σ : Stem) (𝒬 : Set (Word × Bool)) (q : Cond) :
    Prop where
  supp : ∀ wt ∈ 𝒬, wt.1.supp ⊆ J'
  leg : ∀ wt ∈ 𝒬, ∀ q₁, Cle (γ : WithTop Th) q₁ q →
    ∃ q₂, Cle (γ : WithTop Th) q₂ q₁ ∧ q₂ ∈ Sok (γ : WithTop Th) wt.1
  dec : ∀ wt ∈ 𝒬, ∀ z : PG spec γ, Cle (γ : WithTop Th) z.val.1 q → z.val.2 ≤ wt.1 →
    z ⊩ cond wt.2 (meetsF wordAtom G σ).val (meetsF wordAtom G σ).valᶜ
  pre : ∀ z : PG spec γ, Cle (γ : WithTop Th) z.val.1 q → z.val.2.supp ⊆ J' →
    ∃ wt ∈ 𝒬, ∃ z' ≤ z, z'.val.2 ≤ wt.1

variable {γ : Th} {J' : Set Node} {G : CCode} {σ : Stem} {𝒬 : Set (Word × Bool)}

theorem V2.mono {q q' : Cond} (h : V2 γ J' G σ 𝒬 q) (hq : Cle (γ : WithTop Th) q' q) :
    V2 γ J' G σ 𝒬 q' :=
  ⟨h.supp, fun wt hwt q₁ hq₁ => h.leg wt hwt q₁ (CLe.trans hq₁ hq),
    fun wt hwt z hz => h.dec wt hwt z (CLe.trans hz hq),
    fun z hz => h.pre z (CLe.trans hz hq)⟩

theorem roMap_meetsF_ctx {π : NodeEquiv}
    (c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th)) (F : CCode) (σ : Stem) :
    roMap c.ptMap (meetsF (wordAtom : Word → Set (PG spec γ)) F σ).val =
      (meetsF wordAtom (F.map π) σ).val := by
  rw [← val_bmap, bmap_meetsF]
  have : (fun w => c.ptMap '' (wordAtom w : Set (PG spec γ))) = wordAtom ∘ Word.map π :=
    funext fun w => c.wordAtom_image w
  rw [this, meetsF_comp]
  rfl

theorem roMap_cond {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P') (t : Bool)
    (a : RO P) : roMap e (cond t a aᶜ) = cond t (roMap e a) (roMap e a)ᶜ := by
  cases t
  · exact roMap_compl e a
  · rfl

/-- Admissible permutations carry valid witnesses. -/
theorem V2.map {π : NodeEquiv} (hπ : Relab π) {q : Cond} (h : V2 γ J' G σ 𝒬 q) :
    V2 γ (π.toEquiv '' J') (G.map π) σ (mapQ π 𝒬) (q.map π) := by
  have c : Ctx spec (cliqueVal spec) π (γ : WithTop Th) (γ : WithTop Th) := hπ.ctx le_top le_top
  have hπs : Relab π.symm := hπ.symm
  have hback : ∀ q₁ : Cond, Cle (γ : WithTop Th) q₁ (q.map π) →
      Cle (γ : WithTop Th) (q₁.map π.symm) q := fun q₁ hq₁ => by
    have := (hπs.Cle_iff le_top q₁ (q.map π)).2 hq₁
    rwa [Cond.map_symm_map] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨wt, hwt, rfl⟩
    show (wt.1.map π).supp ⊆ _
    rw [Word.supp_map]
    exact Set.image_mono (h.supp wt hwt)
  · rintro _ ⟨wt, hwt, rfl⟩ q₁ hq₁
    obtain ⟨q₂, hq₂, hs⟩ := h.leg wt hwt (q₁.map π.symm) (hback q₁ hq₁)
    refine ⟨q₂.map π, ?_, (hπ.Sok_iff le_top wt.1 q₂).2 hs⟩
    have := (hπ.Cle_iff le_top q₂ (q₁.map π.symm)).2 hq₂
    rwa [Cond.map_map_symm] at this
  · rintro _ ⟨wt, hwt, rfl⟩ z hz hzw
    set z₀ := c.ptMap.symm z with hz₀
    have hz₀v : z₀.val = (z.val.1.map π.symm, z.val.2.map π.symm) := c.ptMap_symm_val z
    have h1 : Cle (γ : WithTop Th) z₀.val.1 q := by rw [hz₀v]; exact hback _ hz
    have h2 : z₀.val.2 ≤ wt.1 := by
      rw [hz₀v]
      have : z.val.2.map π.symm ≤ (wt.1.map π).map π.symm := Word.map_le_map_of_le π.symm hzw
      rwa [Word.map_symm_map] at this
    have h3 := h.dec wt hwt z₀ h1 h2
    have h4 := (forces_roMap_apply c.ptMap _ z₀).2 h3
    rw [hz₀, OrderIso.apply_symm_apply, roMap_cond, roMap_meetsF_ctx] at h4
    exact h4
  · intro z hz hzs
    set z₀ := c.ptMap.symm z with hz₀
    have hz₀v : z₀.val = (z.val.1.map π.symm, z.val.2.map π.symm) := c.ptMap_symm_val z
    have h1 : Cle (γ : WithTop Th) z₀.val.1 q := by rw [hz₀v]; exact hback _ hz
    have h2 : z₀.val.2.supp ⊆ J' := by
      rw [hz₀v]
      show (z.val.2.map π.symm).supp ⊆ J'
      rw [Word.supp_map]
      rintro _ ⟨n, hn, rfl⟩
      obtain ⟨m, hm, rfl⟩ := hzs hn
      show π.symm.toEquiv (π.toEquiv m) ∈ J'
      rw [NodeEquiv.symm_toEquiv, Equiv.symm_apply_apply]
      exact hm
    obtain ⟨wt, hwt, z', hz', hz'w⟩ := h.pre z₀ h1 h2
    refine ⟨(wt.1.map π, wt.2), ⟨wt, hwt, rfl⟩, c.ptMap z', ?_, ?_⟩
    · have := c.ptMap.monotone hz'
      rwa [hz₀, OrderIso.apply_symm_apply] at this
    · rw [c.ptMap_val]
      exact Word.map_le_map_of_le π hz'w

/-! ## The deciding families of Lemma 5 -/

section Decides

variable {β : Th} {hβγ : β < γ} {J L : Set Node} {ν : Node → Node}

theorem roMap_meetsF_kAtom (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L)
    (hpar : ∀ r ∈ L, (ν r).par = r.par) (hLD : ν '' L ⊆ D β) (hJd : DownClosed J)
    (hdisj : Disjoint J (ν '' L)) (F : CCode) (σ : Stem) :
    roMap (Sec4.bkcIso (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj)
        (meetsF (Sec4.kAtom (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj) F σ).val =
      (meetsF Sec4.pjAtom F σ).val := by
  rw [← val_bmap, bmap_meetsF]
  simp only [Sec4.image_kAtom]

/-- The family of Lemma 5 given by a set of words with truth values (as in
`Sec4.decidesUnder_of_words`). -/
def fam (γ : Th) (J L : Set Node) (ν : Node → Node) (q : C γ) (𝒬 : Set (Word × Bool)) :
    Sec4.KC × Bool → RO (Sec4.PB γ J) :=
  fun at' => ⨆ (w : Word) (_ : (w, at'.2) ∈ 𝒬 ∧ Sec4.KC.unrelab L ν w = at'.1),
    (BForm.meets {z : Sec4.PB γ J | (Sec4.repB γ J).c z ≤ q ∧
      z.val.val.2 ≤ w.restrict J}).val

/-- A valid witness gives a deciding family of `⟦G meets σ⟧` in the clique product `Kc` below
`⟦q ∈ H⟧`. -/
theorem decides_of_V2 (hβR : β.IsR) (hDJ : Dlt β ⊆ J) (hν : Set.InjOn ν L)
    (hpar : ∀ r ∈ L, (ν r).par = r.par) (hLD : ν '' L ⊆ D β) (hJd : DownClosed J)
    (hdisj : Disjoint J (ν '' L)) (hJLd : DownClosed (J ∪ ν '' L))
    (hG : G.nodes ⊆ J ∪ ν '' L) (σ : Stem) {q : Cond} (hq : q ∈ Cs γ)
    (h : V2 γ (J ∪ ν '' L) G σ 𝒬 q) :
    Sec4.DecidesUnder (Sec4.Kc (J := J) hβγ L ν)
      (BForm.meets {z : Sec4.PB γ J | (Sec4.repB γ J).c z ≤ ⟨q, hq⟩}).val
      (fam γ J L ν ⟨q, hq⟩ 𝒬)
      (meetsF (Sec4.kAtom (hβγ := hβγ) hβR hDJ hν hpar hLD hJd hdisj) G σ).val := by
  refine Sec4.decidesUnder_of_words hβR hDJ hν hpar hLD hJd hdisj ⟨q, hq⟩ 𝒬 _ ?_ ?_ ?_
  · intro w t hwt
    refine RO.mem_reg.2 fun q₁ hq₁ => ?_
    obtain ⟨q₂, hq₂, hs⟩ := h.leg (w, t) hwt q₁.val ⟨q₁.mem, hq, hq₁⟩
    obtain ⟨hm₂, _, hle₂⟩ := hq₂
    exact ⟨⟨q₂, hm₂⟩, hle₂, ⟨q₂, hm₂⟩, ⟨hs, h.supp (w, t) hwt⟩, le_rfl⟩
  · intro w t hwt z hz hzw
    rw [roMap_meetsF_kAtom]
    have hz' : Cle (γ : WithTop Th) z.val.val.1 q := ⟨z.val.mem.1, hq, hz⟩
    have h1 := h.dec (w, t) hwt z.val hz' hzw
    cases t
    · have h2 := (forces_meetsF_compl_iff_B hJLd hG σ z.val).1 h1
      rw [piB_of_mem] at h2
      exact h2
    · have h2 := (forces_meetsF_iff_B hJLd hG σ z.val).1 h1
      rw [piB_of_mem] at h2
      exact h2
  · intro z hz
    obtain ⟨wt, hwt, z'', hz'', hw''⟩ := h.pre z.val ⟨z.val.mem.1, hq, hz⟩ z.prop
    refine ⟨wt.1, wt.2, hwt, piB hJLd z'', ?_, ?_, ?_⟩
    · have := (piB_isProj hJLd).mono hz''
      rwa [piB_of_mem] at this
    · exact le_trans hz''.1 hz
    · show z''.val.2.restrict (J ∪ ν '' L) ≤ wt.1
      have := L1.restrict_mono (J := J ∪ ν '' L) hw''
      rwa [L1.restrict_eq_self (h.supp wt hwt)] at this

/-- The family given by `π 𝒬` with the numbering `π` is the family given by `𝒬` with the identity
numbering, when `π` fixes `J`. -/
theorem fam_mapQ {π : NodeEquiv} (hπJ : ∀ n ∈ J, π.toEquiv n = n) (q : C γ) :
    fam γ J L π.toEquiv q (mapQ π 𝒬) = fam γ J L id q 𝒬 := by
  have hres : ∀ w : Word, (w.map π).restrict J = w.restrict J := by
    intro w
    have himg : π.toEquiv '' J = J := by
      ext n
      constructor
      · rintro ⟨m, hm, rfl⟩
        rw [hπJ m hm]
        exact hm
      · intro hn
        exact ⟨n, hn, hπJ n hn⟩
    rw [← himg, ← Word.restrict_map, himg]
    exact Word.map_eq_self π fun n hn => hπJ n (L1.supp_restrict_subset _ _ hn)
  have hun : ∀ w : Word, Sec4.KC.unrelab L π.toEquiv (w.map π) = Sec4.KC.unrelab L id w := by
    intro w
    refine Sec4.KC.ext (funext fun r => funext fun n => ?_)
    show (if r ∈ L then (w.map π).fin (π.toEquiv r) n else ∅) = (if r ∈ L then w.fin (id r) n else ∅)
    rw [Word.map_fin, Equiv.symm_apply_apply]
    rfl
  funext at'
  apply le_antisymm
  · refine iSup₂_le fun w hw => ?_
    obtain ⟨⟨wt, hwt, he⟩, hu⟩ := hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, ht⟩ := he
    refine le_iSup₂_of_le (f := fun (w : Word)
      (_ : (w, at'.2) ∈ 𝒬 ∧ Sec4.KC.unrelab L id w = at'.1) =>
        (BForm.meets {z : Sec4.PB γ J | (Sec4.repB γ J).c z ≤ q ∧
          z.val.val.2 ≤ w.restrict J}).val) wt.1 ⟨?_, ?_⟩ ?_
    · rw [← ht]
      exact hwt
    · rw [← hun]
      exact hu
    · rw [hres]
  · refine iSup₂_le fun w hw => ?_
    obtain ⟨hwt, hu⟩ := hw
    refine le_iSup₂_of_le (f := fun (w : Word)
      (_ : (w, at'.2) ∈ mapQ π 𝒬 ∧ Sec4.KC.unrelab L π.toEquiv w = at'.1) =>
        (BForm.meets {z : Sec4.PB γ J | (Sec4.repB γ J).c z ≤ q ∧
          z.val.val.2 ≤ w.restrict J}).val) (w.map π) ⟨⟨(w, at'.2), hwt, rfl⟩, ?_⟩ ?_
    · rw [hun]
      exact hu
    · rw [hres]

end Decides

end Sec6

end

end OCA
