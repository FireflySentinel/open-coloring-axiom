import OCA.One.Transfer
import OCA.One.Witness
import OCA.Completion

/-!
# §7: Proposition 7.1

`W` is the set of atoms of `OCA/One/Closure.lean` (size at most `μ`, closed under countable sequences and
under the Skolem functions of (19) for a family of at most `μ` tables); `κ = W ∩ θ`, `I = W ∩ D_{<θ}` and `t_n = (κ, I, n)`.

Proposition 7.1 (`prop_one`). We choose the same copies for all tables in the family.
For each table forced to be uncountably chromatic, below every condition `p` of `C_θ` and above every
countable ordinal `ξ₀` there are a condition `c ≤ p`, an index `η > ξ₀` and a point code `y` such
that `c` writes `y` at `(t_n, η)` for all `n` and `c ⊩_{C_θ} 1_{S_θ} ⊩ y ∈ X(𝒳)`.

Proof: the construction of §6 at length `κ + 1` with `I* = I ∪ {(κ, I, i) : i < ω₁}` starting at
`p|(κ+1)` gives `h ≤ p|(κ+1)`, `h^0` (on `I*`) listing the `t_n` at `κ` with height `η > ξ₀`.  The
prefix `b = h^0|κ` and the sequence `E` of the unary colors of `h^0` at `κ` belong to `W`, so (19)
has a witness `(r, y)` in `W`: `r ≤ b` is a condition of `C_κ` on `I`, `y` is supported by `I`.
The avoidance part of (19) applies to the prefix (`transfer`).  Substituting `r` for the prefix of
`h^0` and writing `y` at index `η` at every listed copy over `I` (`Layers.writeAll_mem_le`; only the
unary tests) gives `k ≤ h^0`.  Lemma 6.1 gives `q' ≤ k` and `π` fixing `I*` with `q' ≤ π h`; pulled
back by `π`, `q'` lies below `h ≤ p|(κ+1)` and still below `r` and writes `y` at every `(t_n, η)`.
Extending it by `p` above `κ + 1` gives `c`.
-/

namespace OCA

open Cardinal Classical

noncomputable section

namespace One

/-! ## `I` -/

section Iset

variable {𝒜 : Set Table}

/-- `I = W ∩ D_{<θ}`. -/
def Iset (𝒜 : Set Table) : Set Node := atN (Wset 𝒜) ∩ Dlt ⊤

theorem Iset_sub {κ : Th} (hκ : atL (Wset 𝒜) = Set.Iio κ) : Iset 𝒜 ⊆ Dlt κ := by
  rintro n ⟨hnW, hnD⟩
  have hL := (Wset_node hnW).2.2
  rw [hκ] at hL
  exact ⟨n.layer, WithTop.coe_lt_coe.2 hL, mem_D_of_Dlt hnD⟩

theorem Iset_down : DownClosed (Iset 𝒜) := by
  rintro n ⟨hnW, hnD⟩ m hm
  exact ⟨(Wset_node hnW).1 hm, Dlt_mono' le_top (mem_D_pred (mem_D_of_Dlt hnD) hm)⟩

theorem Iset_copy : CopyClosed (Iset 𝒜) := by
  intro γ j i i' ⟨hnW, hnD⟩
  refine ⟨(Wset_node hnW).2.1 (mem_copiesOf γ j i i'), ?_⟩
  obtain ⟨η, hη, hn⟩ := hnD
  exact ⟨η, hη, mem_D_copy hn⟩

theorem mk_Iset_le (h𝒜 : #𝒜 ≤ μc) : #(Iset 𝒜) ≤ μc :=
  (mk_le_mk_of_subset Set.inter_subset_left).trans (mk_atN_Wset_le h𝒜)

end Iset

/-! ## Facts about conditions -/

theorem restrict_nodes_sub (p : Cond) (κ : Th) : (p.restrict κ).nodes ⊆ p.nodes := by
  intro n hn
  obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.1 hn
  by_cases h : ξ < κ
  · rw [restrict_of_lt' h] at hξ
    exact Set.mem_iUnion.2 ⟨ξ, hξ⟩
  · rw [restrict_of_not_lt' h, datum_nodes_empty] at hξ
    exact hξ.elim

/-- The unary color with no points. -/
def emptyColor : CCode := ColorCode.tree {0} ∅

theorem unary_emptyColor : UnaryColor emptyColor := by
  refine ⟨⟨0, rfl⟩, Set.countable_empty, ?_⟩
  rintro w ⟨σ, hσ⟩
  exact hσ.elim

theorem nodes_emptyColor : emptyColor.nodes = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  obtain ⟨w, ⟨σ, hσ⟩, -⟩ := Set.mem_iUnion₂.1 hn
  exact hσ

/-! ## Proposition 7.1 -/

/-- Proposition 7.1, equation (18). The copies are chosen before the table, the preparation
condition and the lower bound for the new index. -/
theorem prop_one (𝒜 : Set Table) (h𝒜 : #𝒜 ≤ μc) :
    ∃ (κ : Th) (t : ℕ → Node), ¬ κ.IsZero ∧ Function.Injective t ∧ (∀ n, t n ∈ D κ) ∧
      (∃ I, ∀ n, (t n).pred = I) ∧
      ∀ 𝒳 ∈ 𝒜, Uncolorable 𝒳 →
      ∀ p ∈ Cs ⊤, ∀ ξ₀ : Om1, ∃ c, Cle ⊤ c p ∧ ∃ η, ξ₀ < η ∧ ∃ y : PCode,
        (∀ n, (c κ).seq (t n) η = some y) ∧
        ∀ z : PP, Cle ⊤ z.val.1 c → z ⊩ tableMem 𝒳 (codeBits y) := by
  obtain ⟨κ, hκ, hκ0⟩ := exists_kappa h𝒜
  have hκz : ¬ κ.IsZero := hκ0.ne'
  have hκα : κ < κ.succ := Th.lt_succ κ
  have hκα' : (κ : WithTop Th) < (κ.succ : WithTop Th) := Th.coe_lt_coe.2 hκα
  have hIκ : Iset 𝒜 ⊆ Dlt κ := Iset_sub hκ
  have hId : DownClosed (Iset 𝒜) := Iset_down
  have hIc : #(Iset 𝒜) ≤ μc := mk_Iset_le h𝒜
  -- the nodes `(κ, I, i)` and `t_n = (κ, I, n)`
  let tt : Om1 → Node := fun i => Node.node κ (predEnc ⟨Iset 𝒜, hIc⟩) i
  have htt : ∀ i, tt i ∈ D κ := fun i => mem_D_node hκz hIκ hId hIc i
  have http : ∀ i, (tt i).pred = Iset 𝒜 := fun i => pred_node_enc hIc i
  have hNO : #ℕ ≤ #Om1 := by
    rw [mk_nat, Om1.mk_eq]
    exact aleph0_lt_aleph_one.le
  obtain ⟨f⟩ := (Cardinal.le_def ℕ Om1).1 hNO
  let t : ℕ → Node := fun n => tt (f n)
  have ht : ∀ n, t n ∈ D κ := fun n => htt (f n)
  have htinj : Function.Injective t := by
    intro a b hab
    exact f.injective (Node.node.inj hab).2.2
  refine ⟨κ, t, hκz, htinj, ht, ⟨Iset 𝒜, fun n => http (f n)⟩, fun 𝒳 h𝒳 hX p hp ξ₀ => ?_⟩
  -- `I* = I ∪ {(κ, I, i)}`
  let J : Set Node := Iset 𝒜 ∪ Set.range tt
  have hJα : J ⊆ Dlt κ.succ := by
    rintro n (hn | ⟨i, rfl⟩)
    · exact Dlt_mono' hκα'.le (hIκ hn)
    · exact ⟨κ, hκα', htt i⟩
  have hJd : DownClosed J := by
    rintro n (hn | ⟨i, rfl⟩)
    · exact (hId n hn).trans Set.subset_union_left
    · rw [http i]
      exact Set.subset_union_left
  have hJc : CopyClosed J := by
    intro γ j i i' hn
    rcases hn with hn | ⟨i'', hi''⟩
    · exact Or.inl (Iset_copy γ j i i' hn)
    · obtain ⟨rfl, rfl, -⟩ := Node.node.inj hi''
      exact Or.inr ⟨i', rfl⟩
  have hJI : ∀ n ∈ J, n ∈ Dlt κ → n ∈ Iset 𝒜 := by
    rintro n (hn | ⟨i, rfl⟩) hnκ
    · exact hn
    · have := Dlt_layer hnκ
      exact absurd this (lt_irrefl _)
  have htJ : ∀ n, t n ∈ J := fun n => Or.inr ⟨f n, rfl⟩
  -- the construction of §6 at length `κ + 1`
  have hp₀ : p.restrict κ.succ ∈ Cs κ.succ := restrict_mem_Cset hp le_top
  obtain ⟨h, h0, η, hξη, hhp, hhh0, hh0J, hlist, hdense⟩ :=
    Comp.completion hJα hJd hJc hp₀ ξ₀ (Set.countable_range t)
      (Set.range_subset_iff.2 htJ)
  have hlist' : ∀ n, t n ∈ (h0 κ).listed ∧ (h0 κ).height = η :=
    fun n => hlist (t n) ⟨n, rfl⟩ κ hκz (ht n)
  have hh0 : h0 ∈ Cs κ.succ := hhh0.2.1
  -- `b = h^0|κ` and the unary colors of `h^0` at `κ`
  have hb : h0.restrict κ ∈ Cs κ := restrict_mem_Cset hh0 hκα'.le
  have hbT : h0.restrict κ ∈ Cs ⊤ := mem_Cset_mono le_top hb
  obtain ⟨-, hcolκ⟩ := (Cset.nodes_pos hh0 hκα' hκz).2
  have hsm := hh0.1.2 κ
  have hcolI : ∀ F ∈ (h0 κ).colors, F.nodes ⊆ Iset 𝒜 := fun F hF n hn =>
    hJI n (hh0J (cond_datum_sub κ (datum_color_sub hF hn))) ((hcolκ F hF).2 hn)
  let U : Set CCode := {F | F ∈ (h0 κ).colors ∧ ∃ i, F.dim = {i}}
  have hUc : (U ∪ {emptyColor}).Countable :=
    (Set.Countable.mono (fun F (hF : F ∈ U) => hF.1) hsm.2.1).union (Set.countable_singleton _)
  obtain ⟨E, hE⟩ := hUc.exists_eq_range ⟨emptyColor, Or.inr rfl⟩
  have hEm : ∀ j, E j ∈ U ∪ {emptyColor} := fun j => by rw [hE]; exact ⟨j, rfl⟩
  have hEu : ∀ j, UnaryColor (E j) := by
    intro j
    rcases hEm j with ⟨hF, i, hi⟩ | he
    · exact ⟨⟨i, hi⟩, (hsm.2.2.2.2 _ hF).1, (hsm.2.2.2.2 _ hF).2⟩
    · rw [he]
      exact unary_emptyColor
  have hEI : ∀ j, (E j).nodes ⊆ Iset 𝒜 := by
    intro j
    rcases hEm j with ⟨hF, -⟩ | he
    · exact hcolI _ hF
    · rw [he, nodes_emptyColor]
      exact Set.empty_subset _
  -- the parameter `(b, E)` lies in `W`
  have hIW : Iset 𝒜 ⊆ atN (Wset 𝒜) := Set.inter_subset_left
  have hbI : (h0.restrict κ).nodes ⊆ Iset 𝒜 := fun n hn =>
    hJI n (hh0J (restrict_nodes_sub h0 κ hn)) (cond_nodes_sub hb hn)
  have hpar : ((h0.restrict κ, E) : Cond × (ℕ → CCode)) ∈
      Params (atN (Wset 𝒜)) (atL (Wset 𝒜)) := by
    refine ⟨⟨hb.1, hbI.trans hIW, ?_⟩, fun j => ⟨(hEu j).2.1, (hEu j).2.2,
      (hEI j).trans hIW⟩⟩
    rw [hκ]
    exact cond_supp_sub hb
  -- the witness `(r, y)` of (19) in `W`
  obtain ⟨w₀, hw₀⟩ := exists_witness hX hEu hbT
  obtain ⟨⟨r, y⟩, hw, hwW⟩ := Wset_skolem h𝒳 hpar ⟨w₀, hw₀⟩
  obtain ⟨hrT, hrbT, hyc, hyf, hyD, hrz⟩ := hw
  obtain ⟨hrN, hyN, hrL⟩ := witAtoms_sub hwW
  have hrκ : r ∈ Cs κ := mem_Cs_of_supp hrT (by rw [← hκ]; exact hrL)
  have hrI : r.nodes ⊆ Iset 𝒜 := fun n hn => ⟨hrN hn, cond_nodes_sub hrT hn⟩
  have hyI : y.nodes ⊆ Iset 𝒜 := fun n hn => ⟨hyN hn, hyD hn⟩
  have hrb : Cle κ r (h0.restrict κ) := by
    have := CLe.restrict (β := κ) le_top hrbT
    rwa [restrict_eq_self_of_mem hrκ le_rfl, restrict_eq_self_of_mem hb le_rfl] at this
  -- the unary tests at `κ` hold already over `r` (transfer)
  have hu : ∀ F ∈ (h0 κ).colors, ∀ i, F.dim = {i} →
      r ∈ forcedOne spec κ (memF wordAtom F (fun _ => codeBits y)).valᶜ := by
    intro F hF i hi
    have hFU : F ∈ Set.range E := by rw [← hE]; exact Or.inl ⟨hF, i, hi⟩
    obtain ⟨j, rfl⟩ := hFU
    refine transfer hrκ ((hcolκ _ hF).2) (hyI.trans hIκ) fun z hz => ?_
    exact forces_iInf.1 (forces_inf.1 (hrz z hz)).2 j
  -- substitute `r` and write `y` at index `η` at every listed copy over `I`
  obtain ⟨ζ, hζ⟩ := Om1.exists_gt (Set.countable_singleton η)
  have hζ' : (h0 κ).height < ζ := by
    rw [(hlist' 0).2]
    exact hζ η rfl
  obtain ⟨hk, hkh0, hkκ⟩ := Layers.writeAll_mem_le hκz hκα' hh0 hrb hζ' ⟨hyc, hyf, hyI⟩ hu
  set k := Layers.put r h0 κ ((h0 κ).writeAll ζ (Iset 𝒜) y) with hkdef
  have hkseq : ∀ n, (k κ).seq (t n) η = some y := by
    intro n
    rw [hkκ, ← (hlist' n).2]
    exact Layers.writeAll_seq_eq hζ' (hlist' n).1 (http (f n))
  have hkr : Cle κ.succ k r := by
    have h1 := CLe_restrict_self (β := κ) hκα'.le hk
    have h2 : k.restrict κ = r := by
      rw [hkdef, Layers.put_restrict_of_le le_rfl]
      exact restrict_eq_self_of_mem hrκ le_rfl
    rwa [h2] at h1
  -- Lemma 6.1 and pulling back
  obtain ⟨π, hπ, hπJ, q', hq'k, hq'h⟩ := hdense k hkh0
  have hσ : Relab π.symm := Relab.symm hπ
  have hσJ : ∀ n ∈ J, π.symm.toEquiv n = n := fun n hn =>
    (Equiv.symm_apply_eq _).2 (hπJ n hn).symm
  have hq''h : Cle κ.succ (q'.map π.symm) h := by
    have := (PRelab.Cle_iff hσ le_top q' (h.map π)).2 hq'h
    rwa [Cond.map_symm_map] at this
  have hq''r : Cle κ.succ (q'.map π.symm) r := by
    have := (PRelab.Cle_iff hσ le_top q' r).2 (cle_trans hq'k hkr)
    rwa [Cond.map_eq_self (π := π.symm) hrT.1 fun n hn => hσJ n (Or.inl (hrI hn))] at this
  have hq''seq : ∀ n, ((q'.map π.symm) κ).seq (t n) η = some y := by
    intro n
    have e1 := Datum.map_seq_apply π.symm (q' κ) (t n) η
    rw [hσJ (t n) (htJ n), Layers.seq_mono hq'k (hkseq n), Option.map_some,
      PCode.map_eq_self (π := π.symm) fun m hm => hσJ m (Or.inl (hyI hm))] at e1
    exact e1
  -- extend by `p` above `κ + 1`
  have hq''p : Cle κ.succ (q'.map π.symm) (p.restrict κ.succ) := cle_trans hq''h hhp
  obtain ⟨-, hcp⟩ := splice_mem (β := κ.succ) le_top hp hq''p
  have hcq := splice_le_left (β := κ.succ) le_top hp hq''p
  have hcr : Cle ⊤ ((q'.map π.symm).splice p κ.succ) r :=
    cle_trans hcq (CLe_mono le_top hq''r)
  refine ⟨(q'.map π.symm).splice p κ.succ, hcp, η, hξη, y, fun n => ?_, fun z hz =>
    (forces_inf.1 (hrz z (cle_trans hz hcr))).1⟩
  rw [Cond.splice_of_lt _ _ hκα]
  exact hq''seq n

end One

end

end OCA
