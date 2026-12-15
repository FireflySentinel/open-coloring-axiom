import OCA.Pair.Basic
import OCA.Factor
import OCA.Construction.Order

/-!
# §5 in the construction: the clique product `K` over `B = S[J]`

Let `0 < β < γ`, `J ⊆ D_{<γ}` downward closed with `D_{<β} ⊆ J`, and `L ⊆ D(β)` disjoint from `J`
(after renaming).  `B = S[J]` over `C_γ` is represented by the concrete pairs `PB γ J = PJ γ γ J`
(`repB`, legality `LJ γ J`).

* `projR`: `(p, b) ↦ (p|β+1, b|<β)`, from `C_γ * S[J]` to `C_{β+1} * S_β` (`Fac.PR β`), where the
  clique statements of the stage `β` live; it is a projection (`projR_isProj`).
* `Kc hβγ L ν`: the clique product `K = ∏^{fs}_{t ∈ L} K_{ν t}` of (4) in the `B`-extension, its
  factors labeled by `L` and placed at the nodes `ν t` (§6.4: "use the labels of `L` to write `K^v`
  for the product over `v(L)`"); its atoms are pulled back from `C_{β+1} * S_β` along `projR`.
* `forces_Kc_inK`: `z ⊩ a ∈ K` iff `a` is finite on `L` and `projR z` forces the clique statement
  of the renamed word `a.relab L ν` at the stage `β`.
* `LS γ`: `S_γ` over `C_γ`; `LJ_iccc`: `S[J]` is ccc in `V[H_γ]` when `S_γ` is.
-/

namespace OCA

noncomputable section

namespace Pair

open Classical

/-- `Word.empty` is the largest word. -/
@[reducible] def wordTop : OrderTop Word where
  top := Word.empty
  le_top w := Word.le_empty w

attribute [local instance] wordTop

/-! ## `C_γ * S[J]` -/

section Base

/-- `⟦w ∈ S[J]⟧` in `C_γ`: `w` is legal and supported by `J`. -/
def legJ (γ : Th) (J : Set Node) (w : Word) : RO (C γ) :=
  RO.reg {p : C γ | p.val ∈ Sok γ w ∧ w.supp ⊆ J}

theorem legJ_top (γ : Th) (J : Set Node) : legJ γ J Word.empty = ⊤ :=
  eq_top_iff.2 fun p _ => RO.subset_reg ⟨mem_inS_empty p.val, by
    rw [Word.supp_empty]; exact Set.empty_subset _⟩

/-- `S[J]` over `C_γ`. -/
def LJ (γ : Th) (J : Set Node) : TwoStep.LegalData (C γ) Word := ⟨legJ γ J, legJ_top γ J⟩

/-- `C_γ * S[J]` as concrete pairs. -/
abbrev PB (γ : Th) (J : Set Node) : Type := PJ (γ : WithTop Th) γ J

variable {γ : Th} {J : Set Node}

theorem cle_of_le {α : WithTop Th} {a b : C α} (h : a ≤ b) : Cle α a.val b.val := ⟨a.mem, b.mem, h⟩

theorem supp_of_forces_legJ {p : C γ} {w : Word} (h : p ⊩ legJ γ J w) : w.supp ⊆ J := by
  obtain ⟨_, -, t, ht, -⟩ := forces_reg.1 h p le_rfl
  exact ht.2

/-- The pairs `PB γ J` represent `C_γ * S[J]`. -/
def repB (γ : Th) (J : Set Node) : TwoStep.PairRep (LJ γ J) (PB γ J) where
  c z := ⟨z.val.val.1, z.val.mem.1⟩
  w z := z.val.val.2
  ok z := RO.subset_reg ⟨z.val.mem.2, z.prop⟩
  le_iff _ _ := Iff.rfl
  exists_rep p s h := by
    obtain ⟨r, hr, t, ht, hrt⟩ := forces_reg.1 h p le_rfl
    have hsok : r.val ∈ Sok γ s := inS_mono le_rfl (cle_of_le hrt) ht.1
    exact ⟨⟨⟨(r.val, s), r.mem, hsok⟩, ht.2⟩, hr, rfl⟩

@[simp] theorem repB_c_val (z : PB γ J) : ((repB γ J).c z).val = z.val.val.1 := rfl

@[simp] theorem repB_w (z : PB γ J) : (repB γ J).w z = z.val.val.2 := rfl

/-- `⟦w ∈ S_γ⟧` in `C_γ`. -/
def legS (γ : Th) (w : Word) : RO (C γ) := RO.reg {p : C γ | p.val ∈ Sok γ w}

theorem legS_top (γ : Th) : legS γ Word.empty = ⊤ :=
  eq_top_iff.2 fun p _ => RO.subset_reg (mem_inS_empty p.val)

/-- `S_γ` over `C_γ`. -/
def LS (γ : Th) : TwoStep.LegalData (C γ) Word := ⟨legS γ, legS_top γ⟩

/-- `S[J]` is ccc in `V[H_γ]`, from the ccc of `S_γ` there and Lemma 4.1 (ii). -/
theorem LJ_iccc (hS : (LS γ).ICCC) (hJd : DownClosed J) : (LJ γ J).ICCC := by
  intro A
  refine le_trans ?_ (hS A)
  rw [le_iff_forall_forces]
  intro q hq
  obtain ⟨hs, ha⟩ := forces_inf.1 hq
  have hsub : ∀ w, ∀ r ≤ q, r ⊩ A w → r ⊩ legJ γ J w := SName.forces_subset.1 hs
  refine forces_inf.2 ⟨SName.forces_subset.2 fun w r hr hA => ?_, ?_⟩
  · have h1 := hsub w r hr hA
    refine forces_reg.2 fun r' hr' => ?_
    obtain ⟨r'', hr'', t, ht, hrt⟩ := forces_reg.1 h1 r' hr'
    exact ⟨r'', hr'', t, ht.1, hrt⟩
  · refine forces_iInf.2 fun v => forces_iInf.2 fun w => forces_iInf.2 fun hvw =>
      forces_himp.2 fun r hr hAvw => forces_compl.2 fun r' hr' hc => ?_
    obtain ⟨hAv, hAw⟩ := forces_inf.1 hAvw
    have hvJ := supp_of_forces_legJ (hsub v r hr hAv)
    have hwJ := supp_of_forces_legJ (hsub w r hr hAw)
    have hcJ : r' ⊩ (LJ γ J).compat v w := by
      refine forces_of_dense fun r1 hr1 => ?_
      obtain ⟨r2, hr2, u, hu⟩ := forces_iSup.1 (hc.mono hr1) r1 le_rfl
      obtain ⟨r3, hr3, huv, hu'⟩ := forces_iSup.1 hu r2 le_rfl
      obtain ⟨r4, hr4, huw, hleg⟩ := forces_iSup.1 hu' r3 le_rfl
      obtain ⟨r5, hr5, t, ht, hrt⟩ := forces_reg.1 hleg r4 le_rfl
      have hr5u : r5.val ∈ Sok γ u := inS_mono le_rfl (cle_of_le hrt) ht
      refine ⟨r5, hr5.trans (hr4.trans (hr3.trans hr2)), ?_⟩
      refine forces_iSup_of (u.restrict J) (forces_iSup_of (Fac.restrict_le_of_supp huv hvJ)
        (forces_iSup_of (Fac.restrict_le_of_supp huw hwJ) ?_))
      exact RO.subset_reg ⟨factor_restrict hJd hr5u, Fac.supp_restrict_subset u J⟩
    have hanti := forces_iInf.1 (forces_iInf.1 (forces_iInf.1 ha v) w) hvw
    exact hcJ.not_compl (forces_himp.1 hanti r' (hr'.trans hr) (hAvw.mono hr'))

end Base

/-! ## The projection to `C_{β+1} * S_β` -/

section Proj

variable {γ β : Th} {J : Set Node}

/-- `(p, b) ↦ (p|β+1, b|<β)`: from `C_γ * S[J]` to `C_{β+1} * S_β`. -/
def projR (hβγ : β < γ) (z : PB γ J) : Fac.PR β :=
  ⟨(z.val.val.1.restrict β.succ, z.val.val.2.below β),
    restrict_mem_Cset z.val.mem.1 (Th.succ_le_of_coe_lt (Th.coe_lt_coe.2 hβγ)),
    Fac.sok_below z.val.mem.2 (Th.coe_lt_coe.2 hβγ) (Th.lt_succ β).le⟩

theorem projR_val (hβγ : β < γ) (z : PB γ J) :
    (projR hβγ z).val = (z.val.val.1.restrict β.succ, z.val.val.2.below β) := rfl

/-- On words supported by `D_{<γ}`, restriction to `D_{<β}` is restriction to the stages `< β`. -/
theorem restrict_Dlt_eq_below {w : Word} (hw : w.supp ⊆ Dlt γ) :
    w.restrict (Dlt β) = w.below β := by
  rw [Fac.below_def]
  refine Fac.restrict_congr fun n hn => ?_
  have hnγ := mem_nodesBelow_spec.1 (hw hn)
  constructor
  · intro h
    exact Th.coe_lt_coe.1 (mem_nodesBelow_spec.1 h).1
  · intro h
    exact mem_nodesBelow_spec.2 ⟨Th.coe_lt_coe.2 h, hnγ.2⟩

theorem below_eq_self_of_Dlt {v : Word} (hv : v.supp ⊆ Dlt β) : v.below β = v := by
  rw [Fac.below_def]
  exact Fac.restrict_eq_self fun n hn => Th.coe_lt_coe.1 (mem_nodesBelow_spec.1 (hv hn)).1

/-- `(p, b) ↦ (p|β+1, b|<β)` is a projection: a strengthening `(q, v)` of the image lifts to
`(q ⌢ p, v ∪ b)` (splice the prefix; Lemma 4.1 (ii) for `D_{<β}` merges the words). -/
theorem projR_isProj (hβγ : β < γ) (hDJ : Dlt β ⊆ J) : L2.IsProj (projR (J := J) hβγ) where
  mono x y h := by
    have hc : Cle γ x.val.val.1 y.val.val.1 := ⟨x.val.mem.1, y.val.mem.1, h.1⟩
    exact ⟨(hc.restrict (Th.succ_le_of_coe_lt (Th.coe_lt_coe.2 hβγ))).2.2,
      Fac.restrict_mono h.2⟩
  lift z y hy := by
    have hβγ' : ((β.succ : Th) : WithTop Th) ≤ (γ : WithTop Th) :=
      Th.succ_le_of_coe_lt (Th.coe_lt_coe.2 hβγ)
    have hqle : Cle β.succ y.val.1 (z.val.val.1.restrict β.succ) :=
      ⟨y.mem.1, (projR hβγ z).mem.1, hy.1⟩
    have hvle : y.val.2 ≤ z.val.val.2.below β := hy.2
    obtain ⟨hp'C, hp'z⟩ := splice_mem hβγ' z.val.mem.1 hqle
    have hp'y : Cle γ (y.val.1.splice z.val.val.1 β.succ) y.val.1 :=
      splice_le_left hβγ' z.val.mem.1 hqle
    have hp'b : y.val.1.splice z.val.val.1 β.succ ∈ Sok γ z.val.val.2 :=
      inS_mono le_rfl hp'z z.val.mem.2
    have hvD : y.val.2.supp ⊆ Dlt β := y.mem.2.2.1
    have hp'v : y.val.1.splice z.val.val.1 β.succ ∈ Sok γ y.val.2 :=
      inS_mono_level (Th.coe_le_coe.2 hβγ.le)
        (inS_mono (Th.coe_le_coe.2 hβγ.le) hp'y y.mem.2)
    have hvw : y.val.2 ≤ z.val.val.2.restrict (Dlt β) := by
      rw [restrict_Dlt_eq_below z.val.mem.2.2.1]
      exact hvle
    obtain ⟨hmerge, -, hm2⟩ := factor_reduction (downClosed_nodesBelow_spec β) hp'b hp'v hvD hvw
    have hsuppJ : (y.val.2.merge z.val.val.2).supp ⊆ J :=
      (Fac.supp_merge _ _).trans (Set.union_subset (hvD.trans hDJ) z.prop)
    refine ⟨⟨⟨(y.val.1.splice z.val.val.1 β.succ, y.val.2.merge z.val.val.2), hp'C, hmerge⟩,
      hsuppJ⟩, ⟨hp'z.2.2, hm2⟩, ⟨?_, ?_⟩⟩
    · have e : (y.val.1.splice z.val.val.1 β.succ).restrict β.succ = y.val.1 :=
        splice_restrict_eq y.mem.1
      show (⟨_, (projR hβγ _).mem.1⟩ : C β.succ) ≤ ⟨y.val.1, y.mem.1⟩
      have : (⟨_, (projR hβγ (⟨⟨(y.val.1.splice z.val.val.1 β.succ, y.val.2.merge z.val.val.2),
          hp'C, hmerge⟩, hsuppJ⟩ : PB γ J)).mem.1⟩ : C β.succ) = ⟨y.val.1, y.mem.1⟩ :=
        CT.ext' e
      rw [this]
    · show (y.val.2.merge z.val.val.2).below β ≤ y.val.2
      rw [Fac.below_merge, below_eq_self_of_Dlt hvD]
      have hvJ : y.val.2.supp ⊆ {n : Node | n.layer < β} := fun n hn =>
        Th.coe_lt_coe.1 (mem_nodesBelow_spec.1 (hvD hn)).1
      refine Fac.merge_le_left hvJ ?_
      rw [← Fac.below_def, Fac.below_below _ le_rfl]
      exact hvle

end Proj

/-! ## The concrete clique product -/

section Clique

/-- The word of a condition `a` of the clique product, with the factor `t ∈ L` placed at the node
`ν t`. -/
def KC.relab (L : Set Node) (ν : Node → Node) (a : KC) : Word :=
  ⟨fun _ => [], fun r' => if h : ∃ t ∈ L, ν t = r' then a.fin (Classical.choose h) else ∅⟩

/-- The clique part of a word at the nodes `ν t`, `t ∈ L`, labeled by `L`. -/
def KC.unrelab (L : Set Node) (ν : Node → Node) (w : Word) : KC :=
  ⟨fun t => if t ∈ L then w.fin (ν t) else ∅⟩

variable {L : Set Node} {ν : Node → Node}

theorem KC.relab_str (a : KC) (i : Dl) : (a.relab L ν).str i = [] := rfl

theorem KC.relab_fin_of_mem (hν : Set.InjOn ν L) (a : KC) {t : Node} (ht : t ∈ L) :
    (a.relab L ν).fin (ν t) = a.fin t := by
  have h : ∃ t' ∈ L, ν t' = ν t := ⟨t, ht, rfl⟩
  show (if h : ∃ t' ∈ L, ν t' = ν t then a.fin (Classical.choose h) else ∅) = a.fin t
  rw [dite_eq_left h]
  have hs := Classical.choose_spec h
  rw [hν hs.1 ht hs.2]

theorem KC.relab_fin_of_not (a : KC) {r' : Node} (h : ¬ ∃ t ∈ L, ν t = r') :
    (a.relab L ν).fin r' = ∅ := by
  show (if h : ∃ t ∈ L, ν t = r' then a.fin (Classical.choose h) else ∅) = ∅
  rw [dite_eq_right h]

theorem KC.relab_supp (L : Set Node) (ν : Node → Node) (a : KC) :
    (a.relab L ν).supp ⊆ ν '' L := by
  rintro r' (⟨i, -, hi⟩ | hn)
  · exact absurd rfl hi
  · by_contra h
    exact hn (KC.relab_fin_of_not a fun ⟨t, ht, htt⟩ => h ⟨t, ht, htt⟩)

theorem KC.relab_Fin (hν : Set.InjOn ν L) {a : KC} (ha : a.Fin) (_haL : a.supp ⊆ L) :
    (a.relab L ν).Fin := by
  refine ⟨by simp [KC.relab], ?_⟩
  refine (ha.image ν).subset fun r' h => ?_
  by_cases hr : ∃ t ∈ L, ν t = r'
  · obtain ⟨t, ht, rfl⟩ := hr
    refine ⟨t, ?_, rfl⟩
    show a.fin t ≠ ∅
    have h' : (a.relab L ν).fin (ν t) ≠ ∅ := h
    rwa [KC.relab_fin_of_mem hν a ht] at h'
  · exact (h (KC.relab_fin_of_not a hr)).elim

theorem KC.relab_mono {a a' : KC} (h : a ≤ a') : a.relab L ν ≤ a'.relab L ν := by
  refine ⟨fun i => List.prefix_refl _, fun r' => ?_⟩
  show (if h : ∃ t ∈ L, ν t = r' then a'.fin (Classical.choose h) else ∅) ⊆
    (if h : ∃ t ∈ L, ν t = r' then a.fin (Classical.choose h) else ∅)
  split_ifs
  · exact h _
  · exact subset_rfl

theorem KC.unrelab_relab (hν : Set.InjOn ν L) {a : KC} (ha : a.supp ⊆ L) :
    KC.unrelab L ν (a.relab L ν) = a := by
  refine KC.ext (funext fun t => ?_)
  show (if t ∈ L then (a.relab L ν).fin (ν t) else ∅) = a.fin t
  by_cases ht : t ∈ L
  · rw [ite_eq_left ht, KC.relab_fin_of_mem hν a ht]
  · rw [ite_eq_right ht]
    by_contra hne
    exact ht (ha (Ne.symm hne))

theorem KC.unrelab_Fin (hν : Set.InjOn ν L) {w : Word} (hw : w.Fin) :
    (KC.unrelab L ν w).Fin := by
  refine Set.Finite.of_finite_image (f := ν) (hw.2.subset ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : (if t ∈ L then w.fin (ν t) else ∅) ≠ ∅ := ht
    by_cases htL : t ∈ L
    · rw [ite_eq_left htL] at ht'
      exact ht'
    · exact (ht' (ite_eq_right htL)).elim
  · intro t₁ h₁ t₂ h₂ he
    have h₁' : (if t₁ ∈ L then w.fin (ν t₁) else ∅) ≠ ∅ := h₁
    have h₂' : (if t₂ ∈ L then w.fin (ν t₂) else ∅) ≠ ∅ := h₂
    have m₁ : t₁ ∈ L := by by_contra h; exact h₁' (ite_eq_right h)
    have m₂ : t₂ ∈ L := by by_contra h; exact h₂' (ite_eq_right h)
    exact hν m₁ m₂ he

theorem KC.unrelab_supp {w : Word} : (KC.unrelab L ν w).supp ⊆ L := fun t ht => by
  by_contra h
  exact ht (ite_eq_right h)

theorem KC.unrelab_mono {w w' : Word} (h : w ≤ w') : KC.unrelab L ν w ≤ KC.unrelab L ν w' :=
  fun t => by
    show (if t ∈ L then w'.fin (ν t) else ∅) ⊆ (if t ∈ L then w.fin (ν t) else ∅)
    split_ifs
    · exact h.2 _
    · exact subset_rfl

theorem KC.unrelab_le_of_fin {w₁ w₂ : Word} (h : ∀ t ∈ L, w₂.fin (ν t) ⊆ w₁.fin (ν t)) :
    KC.unrelab L ν w₁ ≤ KC.unrelab L ν w₂ := fun t => by
  show (if t ∈ L then w₂.fin (ν t) else ∅) ⊆ (if t ∈ L then w₁.fin (ν t) else ∅)
  split_ifs with ht
  · exact h t ht
  · exact subset_rfl

theorem KC.unrelab_restrict (w : Word) :
    KC.unrelab L ν (w.restrict (ν '' L)) = KC.unrelab L ν w := by
  refine KC.ext (funext fun t => ?_)
  show (if t ∈ L then (w.restrict (ν '' L)).fin (ν t) else ∅) = (if t ∈ L then w.fin (ν t) else ∅)
  split_ifs with ht
  · rw [Fac.restrict_fin, ite_eq_left ⟨t, ht, rfl⟩]
  · rfl

/-- Words supported by the positive stage `β` have no strings. -/
theorem str_nil_of_supp_D {β : Th} (hβ0 : ¬ β.IsZero) {w : Word} {L' : Set Node}
    (hL' : L' ⊆ D β) (hw : w.supp ⊆ L') (i : Dl) : w.str i = [] := by
  by_contra hne
  have h := hL' (hw (Fac.mem_supp_of_str hne))
  exact Fac.isNode_of_mem hβ0 h

theorem KC.relab_unrelab {β : Th} (hβ0 : ¬ β.IsZero) (hLD : ν '' L ⊆ D β) {w : Word}
    (hw : w.supp ⊆ ν '' L) : (KC.unrelab L ν w).relab L ν = w := by
  refine Fac.word_ext (fun i => (str_nil_of_supp_D hβ0 hLD hw i).symm) fun r' => ?_
  show (if h : ∃ t ∈ L, ν t = r' then (KC.unrelab L ν w).fin (Classical.choose h) else ∅) =
    w.fin r'
  by_cases h : ∃ t ∈ L, ν t = r'
  · rw [dite_eq_left h]
    have hs := Classical.choose_spec h
    show (if Classical.choose h ∈ L then w.fin (ν (Classical.choose h)) else ∅) = _
    rw [ite_eq_left hs.1, hs.2]
  · rw [dite_eq_right h]
    exact (Fac.fin_empty_of_not_mem fun hm => h (hw hm)).symm

theorem KC.relab_unrelab_restrict {β : Th} (hβ0 : ¬ β.IsZero) (hLD : ν '' L ⊆ D β) (w : Word) :
    (KC.unrelab L ν w).relab L ν = w.restrict (ν '' L) := by
  rw [← KC.unrelab_restrict (L := L) (ν := ν) w,
    KC.relab_unrelab hβ0 hLD (Fac.supp_restrict_subset _ _)]

theorem KC.relab_isNode {β : Th} (hβ0 : ¬ β.IsZero) (hLD : ν '' L ⊆ D β) (a : KC) :
    ∀ r, (a.relab L ν).fin r ≠ ∅ → r.IsNode := fun _r h =>
  Fac.isNode_of_mem hβ0 (hLD (KC.relab_supp L ν a (Fac.mem_supp_of_fin h)))

variable {γ β : Th} {J : Set Node}

/-- The clique product of (4) at the stage `β` over `C_γ * S[J]`: the factor `t ∈ L` is `K_{ν t}`
(nonblank places `E_{ν t}` and values `w_{ν t, ξ}`); all atoms are pulled back from
`C_{β+1} * S_β` along `projR`. -/
def Kc (hβγ : β < γ) (L : Set Node) (ν : Node → Node) : KData (PB γ J) where
  L := L
  inE t ξ := (BForm.meets (L2.pre (projR hβγ) (filledAtom β (ν t) ξ : Set (Fac.PR β)))).val
  pt t ξ := L2.preBits (projR hβγ) (slotBits β (ν t) ξ : Bits (Fac.PR β))

variable {hβγ : β < γ}

theorem Kc_L : (Kc (J := J) hβγ L ν).L = L := rfl

theorem forces_Kc_inE (hπ : L2.IsProj (projR (J := J) hβγ)) {z : PB γ J} {t : Node} {ξ : Om1} :
    z ⊩ (Kc hβγ L ν).inE t ξ ↔
      projR hβγ z ⊩ (BForm.meets (filledAtom β (ν t) ξ : Set (Fac.PR β))).val := by
  show z ⊩ (BForm.meets _).val ↔ _
  rw [← L2.pull_meets hπ]
  rfl

theorem forces_Kc_adj (hπ : L2.IsProj (projR (J := J) hβγ)) {z : PB γ J} {t : Node}
    {ξ ξ' : Om1} :
    z ⊩ (adjF ((Kc hβγ L ν).pt t ξ) ((Kc hβγ L ν).pt t ξ')).val ↔
      projR hβγ z ⊩ (adjF (slotBits β (ν t) ξ : Bits (Fac.PR β)) (slotBits β (ν t) ξ')).val := by
  show z ⊩ (adjF (L2.preBits _ _) (L2.preBits _ _)).val ↔ _
  rw [← L2.preF_adjF, L2.val_preF hπ]
  rfl

/-- The clique requirements of `Kc` are the clique statements at the stage `β`. -/
theorem forces_Kc_cliq (hπ : L2.IsProj (projR (J := J) hβγ)) {z : PB γ J} {a : KC}
    (ha : a.supp ⊆ L) :
    z ⊩ (Kc hβγ L ν).cliq a ↔ ∀ t ∈ L, Fac.CliqueAt β (projR hβγ z) (ν t) (a.fin t) := by
  rw [KData.forces_cliq]
  constructor
  · intro h t _
    exact ⟨fun ξ hξ => (forces_Kc_inE hπ).1 (h t ξ hξ).1,
      fun ξ hξ ξ' hξ' hne => (forces_Kc_adj hπ).1 ((h t ξ hξ).2 ξ' hξ' hne)⟩
  · intro h t ξ hξ
    have ht : t ∈ L := ha (Finset.ne_empty_of_mem hξ)
    have hc := h t ht
    exact ⟨(forces_Kc_inE hπ).2 (hc.1 ξ hξ),
      fun ξ' hξ' hne => (forces_Kc_adj hπ).2 (hc.2 ξ hξ ξ' hξ' hne)⟩

/-- `z ⊩ a ∈ Kc` iff `a` is finite on `L` and `projR z` forces the clique statement of the renamed
word at the stage `β`. -/
theorem forces_Kc_inK (hπ : L2.IsProj (projR (J := J) hβγ)) (hν : Set.InjOn ν L)
    (hLD : ν '' L ⊆ D β) {z : PB γ J} {a : KC} :
    z ⊩ (Kc hβγ L ν).inK a ↔ (Kc (J := J) hβγ L ν).Ok a ∧
      projR hβγ z ⊩ cliqueRO spec (cliqueVal spec) β (a.relab L ν) := by
  constructor
  · intro h
    have hok := KData.ok_of_forces h
    rw [KData.inK_of_ok hok, forces_Kc_cliq (L := L) hπ hok.2] at h
    refine ⟨hok, Fac.forces_cliqueRO.2 fun r' _ => ?_⟩
    by_cases hr' : ∃ t ∈ L, ν t = r'
    · obtain ⟨t, ht, rfl⟩ := hr'
      rw [KC.relab_fin_of_mem hν a ht]
      exact h t ht
    · rw [KC.relab_fin_of_not a hr']
      exact Fac.CliqueAt.empty
  · rintro ⟨hok, h⟩
    rw [KData.inK_of_ok hok, forces_Kc_cliq (L := L) hπ hok.2]
    intro t ht
    have hl : (ν t).layer = β := layer_of_mem_spec_nodes (hLD ⟨t, ht, rfl⟩)
    have := Fac.forces_cliqueRO.1 h (ν t) hl
    rwa [KC.relab_fin_of_mem hν a ht] at this

/-- The clique statement of a word with no finite sets at the stage `β` holds. -/
theorem forces_cliqueRO_of_empty {x : Fac.PR β} {w : Word} (hw : ∀ r, w.fin r = ∅) :
    x ⊩ cliqueRO spec (cliqueVal spec) β w :=
  Fac.forces_cliqueRO.2 fun r _ => by rw [hw r]; exact Fac.CliqueAt.empty

end Clique

/-! ## `K` is ccc in the `B`-extension -/

section CCC

instance : Nonempty Word := ⟨Word.empty⟩

variable {γ β : Th} {J : Set Node} {hβγ : β < γ} {L : Set Node} {ν : Node → Node}

/-- `b ∪ ν a`, `b` supported by `J` and `a` on `L`: restriction to `J` gives `b`. -/
theorem merge_relab_restrict_left {b : Word} (hb : b.supp ⊆ J) (hdisj : Disjoint J (ν '' L))
    (a : KC) : (b.merge (a.relab L ν)).restrict J = b :=
  Fac.merge_restrict_left hb (KC.relab_supp L ν a) hdisj

/-- `b ∪ ν a`, `b` supported by `J` and `a` on `L`: restriction to `ν L` gives `ν a`. -/
theorem merge_relab_restrict_right {b : Word} (hb : b.supp ⊆ J) (hdisj : Disjoint J (ν '' L))
    (a : KC) : (b.merge (a.relab L ν)).restrict (ν '' L) = a.relab L ν :=
  Fac.merge_restrict_right hb (KC.relab_supp L ν a) hdisj

/-- A pair `(p, b)` of `C_γ * S[J]` forcing `a ∈ Kc` makes `b ∪ ν a` legal (Lemma 4.1 (iii)). -/
theorem sok_merge_relab (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
    (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β) (hdisj : Disjoint J (ν '' L)) {z : PB γ J} {a : KC}
    (hz : z ⊩ (Kc hβγ L ν).inK a) :
    z.val.val.1 ∈ Sok γ (z.val.val.2.merge (a.relab L ν)) ∧
      (z.val.val.2.merge (a.relab L ν)).supp ⊆ J ∪ ν '' L := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  obtain ⟨hok, hcl⟩ := (forces_Kc_inK hπ hν hLD).1 hz
  have hw : (z.val.val.2.merge (a.relab L ν)).supp ⊆ J ∪ ν '' L :=
    (Fac.supp_merge _ _).trans (Set.union_subset_union z.prop (KC.relab_supp L ν a))
  refine ⟨?_, hw⟩
  have hF : (z.val.val.2.merge (a.relab L ν)).Fin :=
    Fac.fin_merge z.val.mem.2.1 (KC.relab_Fin hν hok.1 hok.2)
  rw [factor_decomp_pos hβ0 hJd hLD z.val.mem.1 hF hw, merge_relab_restrict_left z.prop hdisj,
    merge_relab_restrict_right z.prop hdisj]
  exact ⟨z.val.mem.2, fun _ => ⟨Th.coe_lt_coe.2 hβγ, Fac.mem_cliqueVal_of hβ0 (projR hβγ z).mem hcl⟩⟩

/-- A word `t` of `S[J ∪ ν L]` legal under `p`: the pair `(p, t|J)` forces that the finite sets of
`t` at `ν L` (labeled by `L`) form a condition of `Kc`; the same for `(p, b)` with `b ≤ t|J`. -/
theorem forces_Kc_inK_of_sok (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
    (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β) {t : Word} (z : PB γ J)
    (hsok : z.val.val.1 ∈ Sok γ t) (htL : t.supp ⊆ J ∪ ν '' L) (hzt : z.val.val.2 ≤ t.restrict J) :
    z ⊩ (Kc hβγ L ν).inK (KC.unrelab L ν t) := by
  have hπ := projR_isProj (J := J) hβγ hDJ
  have hdec := (factor_decomp_pos hβ0 hJd hLD z.val.mem.1 hsok.1 htL).1 hsok
  refine (forces_Kc_inK hπ hν hLD).2 ⟨⟨KC.unrelab_Fin hν hsok.1, KC.unrelab_supp⟩, ?_⟩
  rw [KC.relab_unrelab_restrict hβ0 hLD]
  by_cases hne : t.restrict (ν '' L) = Word.empty
  · rw [hne]
    exact forces_cliqueRO_of_empty fun _ => rfl
  · obtain ⟨-, hcv⟩ := hdec.2 hne
    obtain ⟨hm, hf⟩ := Fac.exists_of_mem_cliqueVal hβ0 hcv
    exact hf.mono ⟨le_rfl, Fac.restrict_mono hzt⟩

/-- **`Kc` is ccc in the `B`-extension**, because `B * K ≅ S[J ∪ ν L]` is ccc over `C_γ`. -/
theorem Kc_iccc (hS : (LS γ).ICCC) (hβ0 : ¬ β.IsZero) (hJd : DownClosed J) (hDJ : Dlt β ⊆ J)
    (hν : Set.InjOn ν L) (hLD : ν '' L ⊆ D β) (hdisj : Disjoint J (ν '' L))
    (hJLd : DownClosed (J ∪ ν '' L)) :
    (Kc (J := J) hβγ L ν).toData.ICCC := by
  refine iccc_of_ccc₂ (repB γ J) (legJ γ (J ∪ ν '' L)) (LJ_iccc hS hJLd)
    (fun b a => b.merge (a.relab L ν)) (fun u => KC.unrelab L ν u) ?_ ?_ ?_
  · -- the labeled clique part of `b ∪ ν a` is `a`
    intro z a hz
    have hok := KData.ok_of_forces hz
    show KC.unrelab L ν (z.val.val.2.merge (a.relab L ν)) = a
    rw [← KC.unrelab_restrict, merge_relab_restrict_right z.prop hdisj,
      KC.unrelab_relab hν hok.2]
  · -- a pair forcing `a ∈ K` makes the joined word legal
    intro z a hz
    obtain ⟨h1, h2⟩ := sok_merge_relab hβ0 hJd hDJ hν hLD hdisj hz
    exact RO.subset_reg ⟨h1, h2⟩
  · -- compatibility of joined words gives compatibility in `K`
    intro c y y' a a' hya hya' hc
    have hoka := KData.ok_of_forces hya
    have hoka' := KData.ok_of_forces hya'
    obtain ⟨c₁, hc₁, t, h1⟩ := forces_iSup.1 hc c le_rfl
    obtain ⟨c₂, hc₂, htu, h2⟩ := forces_iSup.1 h1 c₁ le_rfl
    obtain ⟨c₃, hc₃, htv, h3⟩ := forces_iSup.1 h2 c₂ le_rfl
    obtain ⟨c₄, hc₄, t', ht', hc₄t'⟩ := forces_reg.1 h3 c₃ le_rfl
    have hsok : c₄.val ∈ Sok γ t := inS_mono le_rfl (cle_of_le hc₄t') ht'.1
    have htsupp : t.supp ⊆ J ∪ ν '' L := ht'.2
    let z : PB γ J := ⟨⟨(c₄.val, t.restrict J), c₄.mem, factor_restrict hJd hsok⟩,
      Fac.supp_restrict_subset t J⟩
    refine ⟨z, hc₄.trans (hc₃.trans (hc₂.trans hc₁)), ?_, ?_, ?_⟩
    · show t.restrict J ≤ y.val.val.2
      have := Fac.restrict_mono (J := J) (show t ≤ y.val.val.2.merge (a.relab L ν) from htu)
      rwa [merge_relab_restrict_left y.prop hdisj] at this
    · show t.restrict J ≤ y'.val.val.2
      have := Fac.restrict_mono (J := J) (show t ≤ y'.val.val.2.merge (a'.relab L ν) from htv)
      rwa [merge_relab_restrict_left y'.prop hdisj] at this
    · have hK := forces_Kc_inK_of_sok (hβγ := hβγ) hβ0 hJd hDJ hν hLD z hsok htsupp le_rfl
      refine KData.inK_anti (fun s => ?_) hK
      show (a ∪ a').fin s ⊆ (if s ∈ L then t.fin (ν s) else ∅)
      intro ξ hξ
      have hsL : s ∈ L := (hoka.union hoka').2 (Finset.ne_empty_of_mem hξ)
      rw [ite_eq_left hsL]
      rw [KC.union_fin, Finset.mem_union] at hξ
      rcases hξ with hξ | hξ
      · have h' : ξ ∈ (y.val.val.2.merge (a.relab L ν)).fin (ν s) := by
          rw [Fac.merge_fin, KC.relab_fin_of_mem hν a hsL]
          exact Finset.mem_union_right _ hξ
        exact htu.2 _ h'
      · have h' : ξ ∈ (y'.val.val.2.merge (a'.relab L ν)).fin (ν s) := by
          rw [Fac.merge_fin, KC.relab_fin_of_mem hν a' hsL]
          exact Finset.mem_union_right _ hξ
        exact htv.2 _ h'

end CCC


/-! ## `⟦q ∈ H_γ⟧` -/

section CondIn

variable {γ : Th} {J : Set Node} {q : Cond}

/-- `⟦q ∈ H_γ⟧` in `C_γ * S[J]`. -/
def condIn (γ : Th) (J : Set Node) (q : Cond) : RO (PB γ J) :=
  (BForm.meets {z : PB γ J | Cle γ z.val.val.1 q}).val

theorem forces_condIn {z : PB γ J} :
    z ⊩ condIn γ J q ↔ ∀ z₁ ≤ z, ∃ z₂ ≤ z₁, Cle γ z₂.val.val.1 q := by
  rw [condIn, BForm.val_meets, forces_iSup_ι]
  constructor
  · intro h z₁ hz₁
    obtain ⟨z₂, hz₂, a, ha, hz₂a⟩ := h z₁ hz₁
    exact ⟨z₂, hz₂, (cle_of_le hz₂a.1).trans ha⟩
  · intro h z₁ hz₁
    obtain ⟨z₂, hz₂, hq⟩ := h z₁ hz₁
    exact ⟨z₂, hz₂, z₂, hq, le_rfl⟩

theorem forces_condIn_of {z : PB γ J} (h : Cle γ z.val.val.1 q) : z ⊩ condIn γ J q :=
  forces_condIn.2 fun z₁ hz₁ => ⟨z₁, le_rfl, (cle_of_le hz₁.1).trans h⟩

end CondIn

end Pair

end

end OCA
