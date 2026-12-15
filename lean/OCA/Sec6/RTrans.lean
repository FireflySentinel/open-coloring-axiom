import OCA.Sec6.RQuest

/-!
# PROOF.md §5.5 for one point: the new clique product forces the point out of the moved color

At an `R` layer `β`, with the base `B = S[J]`, a color code `G` with new nodes `L = nw J G`, the
reference clique product `K` (retention sets `A_r`, identity numbering) and the clique product `K'`
of a permutation `π` fixing `J` (retention sets `A_{π r}`), below a condition `r₀` of `C_γ`:

* `SubUnder`: `A_{π r} ⊆ A_r` below `r₀` (Lemma 5's `K' ⊆ K`, below a condition);
* `lemma5_sub`: Lemma 5 (10) below a condition;
* `forces_meets_inA_iff`: the factor atoms of the concrete clique products are the names `A_r`;
* `transferR`: if `x` avoids, in `B * K`, `P_a^K(G)` for all `a` avoiding the forbidden positions
  `E` (Lemma 4), the free retention sets `A_{π r}` avoid `E`, and the hitting antichains of `G` and
  `π G` are given by the same concrete pairs (`V2`, moved by `π`), then `r₀` forces
  `1_{S_γ} ⊩ x ∉ π G`.
-/

namespace OCA

open Classical Transport

noncomputable section

namespace Sec6

attribute [local instance] wordOrderTop

/-! ## Lemma 5 below a condition -/

section SubUnder

variable {Q : Type} [Preorder Q]

/-- `K'` keeps, below `c`, smaller retention sets than `K` (same numbering and points). -/
structure SubUnder (c : RO Q) (K' K : Sec4.KData Q) : Prop where
  L_eq : K'.L = K.L
  pt_eq : K'.pt = K.pt
  inA_le : ∀ r ∈ K.L, ∀ ξ, c ⊓ K'.inA r ξ ≤ K.inA r ξ

variable {c : RO Q} {K' K : Sec4.KData Q}

theorem SubUnder.forces_inK (h : SubUnder c K' K) {q : Q} (hc : q ⊩ c) {a : Sec4.KC}
    (ha : q ⊩ K'.inK a) : q ⊩ K.inK a := by
  obtain ⟨hok, ha'⟩ := Sec4.KData.forces_inK.1 ha
  have hok' : K.Ok a := ⟨hok.1, by rw [← h.L_eq]; exact hok.2⟩
  refine Sec4.KData.forces_inK.2 ⟨hok', fun r n ξ hξ => ?_⟩
  obtain ⟨h1, h2⟩ := ha' r n ξ hξ
  have hr : r ∈ K.L := hok'.2 ⟨n, Finset.ne_empty_of_mem hξ⟩
  refine ⟨h.inA_le r hr ξ (forces_inf.2 ⟨hc, h1⟩), fun ξ' hξ' hne => ?_⟩
  rw [← h.pt_eq]
  exact h2 ξ' hξ' hne

theorem SubUnder.forces_inK_union (h : SubUnder c K' K) {q : Q} {a b : Sec4.KC}
    (ha : q ⊩ K'.inK a) (hb : q ⊩ K'.inK b) (hab : q ⊩ K.inK (a ∪ b)) :
    q ⊩ K'.inK (a ∪ b) := by
  obtain ⟨hoka, ha'⟩ := Sec4.KData.forces_inK.1 ha
  obtain ⟨hokb, hb'⟩ := Sec4.KData.forces_inK.1 hb
  obtain ⟨_, hab'⟩ := Sec4.KData.forces_inK.1 hab
  refine Sec4.KData.forces_inK.2 ⟨hoka.union hokb, fun r n ξ hξ => ?_⟩
  refine ⟨?_, fun ξ' hξ' hne => ?_⟩
  · rw [Sec4.KC.union_fin, Finset.mem_union] at hξ
    exact hξ.elim (fun h => (ha' r n ξ h).1) (fun h => (hb' r n ξ h).1)
  · rw [h.pt_eq]
    exact (hab' r n ξ hξ).2 ξ' hξ' hne

/-- **Lemma 5 below a condition**: `K'` keeps, below `c`, smaller retention sets than `K`, and for
every box the same family decides `⟦F' meets σ⟧` in `K'` and `⟦F meets σ⟧` in `K` below `c`. -/
theorem lemma5_sub (hs : SubUnder c K' K) {d : Finset ℕ} {M' : Stem → RO (Sec4.BK K')}
    {M : Stem → RO (Sec4.BK K)} (𝒜 : Stem → Sec4.KC × Bool → RO Q)
    (h' : ∀ σ, Sec4.DecidesUnder K' c (𝒜 σ) (M' σ)) (h : ∀ σ, Sec4.DecidesUnder K c (𝒜 σ) (M σ))
    (a : Sec4.KC) (x : ℕ → Bits Q) :
    c ⊓ K'.inK a ⊓ Sec4.inPa K' d M' a x = c ⊓ K'.inK a ⊓ Sec4.inPa K d M a x := by
  refine Sec4.memB_congr_inf (fun σ => RO.ext_forces fun q => ?_) x
  simp only [forces_inf]
  refine and_congr_right fun hq => ?_
  have hqK : q ⊩ K.inK a := hs.forces_inK hq.1 hq.2
  rw [(h' σ).forces_kForces_iff hq.1 hq.2, (h σ).forces_kForces_iff hq.1 hqK]
  refine forall_congr' fun b => forall_congr' fun q' => forall_congr' fun hq' =>
    forall_congr' fun hA => forall_congr' fun q'' => forall_congr' fun hq'' => ?_
  refine not_congr ⟨fun h1 => hs.forces_inK (hq.1.mono (hq''.trans hq')) h1, fun h1 => ?_⟩
  have hb : q'' ⊩ K'.inK b :=
    ((h' σ).mem b false) (forces_inf.2 ⟨hq.1.mono (hq''.trans hq'), hA.mono hq''⟩)
  exact hs.forces_inK_union (hq.2.mono (hq''.trans hq')) hb h1

end SubUnder

/-! ## The factor atoms are the names `A_r` -/

section Atoms

variable {γ β : Th} {J : Set Node}

theorem forces_meets_inA_iff (hβR : β.IsR) (hβγ : β < γ) {n : Node} (hn : n.layer = β)
    (ξ : Om1) (z : Sec4.PB γ J) :
    z ⊩ (BForm.meets (L2.pre (Sec4.projR (J := J) hβγ) (inAAtom β n ξ))).val ↔
      Sec4.pjC z ⊩ Sec5.AName (γ : WithTop Th) n ξ := by
  have hβs : (β : WithTop Th) < (β.succ : WithTop Th) := Th.coe_lt_coe.2 (Th.lt_succ β)
  have hpre : L2.pre (Sec4.projR (J := J) hβγ) (inAAtom β n ξ : Set (L1.PR β)) =
      {z : Sec4.PB γ J | n ∈ (z.val.val.1 β).r.nodes ∧ ξ < (z.val.val.1 β).r.height ∧
        (z.val.val.1 β).r.str n ξ = true} := by
    rw [L2.pre_eq_preimage (L2.inAAtom_down hβR hβs n ξ)]
    ext z
    show (n ∈ ((z.val.val.1.restrict β.succ) β).r.nodes ∧
      ξ < ((z.val.val.1.restrict β.succ) β).r.height ∧
      ((z.val.val.1.restrict β.succ) β).r.str n ξ = true) ↔ _
    rw [L2.Cond.restrict_lt' _ (Th.lt_succ β)]
    exact Iff.rfl
  have hdown : ∀ p q : Cond, Cle (γ : WithTop Th) p q →
      (n ∈ (q β).r.nodes ∧ ξ < (q β).r.height ∧ (q β).r.str n ξ = true) →
      (n ∈ (p β).r.nodes ∧ ξ < (p β).r.height ∧ (p β).r.str n ξ = true) := by
    intro p q hpq hq
    obtain ⟨h1, h2, h3⟩ := hq
    obtain ⟨i1, i2, i3⟩ := L2.Cle_R_layer hβR (Th.coe_lt_coe.2 hβγ) hpq
    exact ⟨i1 h1, lt_of_lt_of_le h2 i2, by rw [i3 n h1 ξ h2]; exact h3⟩
  rw [hpre]
  unfold Sec5.AName
  rw [hn]
  constructor
  · intro hz
    refine RO.mem_reg.2 fun q₁ hq₁ => ?_
    let z₁ : Sec4.PB γ J := ⟨⟨(q₁.val, z.val.val.2), q₁.mem,
      L2.Sok_mono le_rfl ⟨q₁.mem, z.val.mem.1, hq₁⟩ z.val.mem.2⟩, z.prop⟩
    have hz₁ : z₁ ≤ z := ⟨hq₁, le_rfl⟩
    rw [BForm.val_meets] at hz
    obtain ⟨z₂, hz₂, a, ha, hz₂a⟩ := forces_iSup_ι.1 hz z₁ hz₁
    exact ⟨Sec4.pjC z₂, hz₂.1, Sec4.pjC z₂,
      hdown _ _ ⟨z₂.val.mem.1, a.val.mem.1, hz₂a.1⟩ ha, le_rfl⟩
  · intro hz
    rw [BForm.val_meets, forces_iSup_ι]
    intro z₁ hz₁
    obtain ⟨r, hr, t, ht, hrt⟩ := RO.mem_reg.1 hz (Sec4.pjC z₁) hz₁.1
    have hr' := hdown r.val t.val ⟨r.mem, t.mem, hrt⟩ ht
    let z₂ : Sec4.PB γ J := ⟨⟨(r.val, z₁.val.val.2), r.mem,
      L2.Sok_mono le_rfl ⟨r.mem, z₁.val.mem.1, hr⟩ z₁.val.mem.2⟩, z₁.prop⟩
    exact ⟨z₂, ⟨hr, le_rfl⟩, z₂, hr', le_rfl⟩

/-- `⟦q ∈ H⟧` in `C_γ * S[J]`. -/
def inH (γ : Th) (J : Set Node) (q : C γ) : RO (Sec4.PB γ J) :=
  (BForm.meets {z : Sec4.PB γ J | (Sec4.repB γ J).c z ≤ q}).val

theorem forces_inH_elim {q : C γ} {z : Sec4.PB γ J} (hz : z ⊩ inH γ J q) :
    ∃ z' ≤ z, Sec4.pjC z' ≤ q := by
  obtain ⟨z', hz', a, ha, hz'a⟩ := forces_meets_elim hz
  exact ⟨z', hz', le_trans hz'a.1 ha⟩

/-- Below `⟦r₀ ∈ H⟧`, `A_{ν r} ⊆ A_r` gives `Kc ν ⊆ Kc id`. -/
theorem subUnder_Kc (hβR : β.IsR) (hβγ : β < γ) {L : Set Node} {ν : Node → Node}
    (hL : ∀ r ∈ L, r.layer = β ∧ (ν r).layer = β) {r₀ : C γ}
    (hsub : ∀ r ∈ L, ∀ ξ, r₀ ⊩ (Sec5.AName (γ : WithTop Th) (ν r) ξ ⇨
      Sec5.AName (γ : WithTop Th) r ξ)) :
    SubUnder (inH γ J r₀) (Sec4.Kc (J := J) hβγ L ν) (Sec4.Kc (J := J) hβγ L id) := by
  refine ⟨rfl, rfl, fun r hr ξ => ?_⟩
  rw [le_iff_forall_forces]
  intro z hz
  obtain ⟨hc, hA⟩ := forces_inf.1 hz
  obtain ⟨hA1, hA2⟩ := forces_inf.1 hA
  refine forces_inf.2 ⟨?_, hA2⟩
  refine forces_of_dense fun z₁ hz₁ => ?_
  obtain ⟨z₂, hz₂, hz₂r⟩ := forces_inH_elim (hc.mono hz₁)
  refine ⟨z₂, hz₂, ?_⟩
  have h1 := (forces_meets_inA_iff hβR hβγ (hL r hr).2 ξ z₂).1 (hA1.mono (hz₂.trans hz₁))
  have h2 := forces_himp.1 ((hsub r hr ξ).mono hz₂r) (Sec4.pjC z₂) le_rfl h1
  exact (forces_meets_inA_iff hβR hβγ (hL r hr).1 ξ z₂).2 h2

end Atoms

/-! ## Order isomorphisms and implication -/

theorem roMap_himp {P P' : Type} [Preorder P] [Preorder P'] (e : P ≃o P') (a b : RO P) :
    roMap e (a ⇨ b) = roMap e a ⇨ roMap e b :=
  RO.ext_forces fun q => by
    rw [forces_roMap, forces_himp, forces_himp, forall_le_iff e q]
    simp only [forces_roMap, OrderIso.symm_apply_apply]

section PermA

variable {α : WithTop Th} {σ : NodeEquiv}

theorem roMap_AName (hσ : Relab σ) (n : Node) (ζ : Om1) :
    roMap (hσ.cmap (le_top : α ≤ ⊤)) (Sec5.AName α n ζ) = Sec5.AName α (σ.toEquiv n) ζ := by
  unfold Sec5.AName
  rw [roMap_reg]
  congr 1
  rw [OrderIso.image_eq_preimage_symm]
  ext x
  show (n ∈ (((hσ.cmap le_top).symm x).val n.layer).r.nodes ∧
      ζ < (((hσ.cmap le_top).symm x).val n.layer).r.height ∧
      (((hσ.cmap le_top).symm x).val n.layer).r.str n ζ = true) ↔
    (σ.toEquiv n ∈ (x.val (σ.toEquiv n).layer).r.nodes ∧
      ζ < (x.val (σ.toEquiv n).layer).r.height ∧
      (x.val (σ.toEquiv n).layer).r.str (σ.toEquiv n) ζ = true)
  rw [PRelab.cmap_symm_val, hσ.shape.layer]
  rw [Cond.map_apply, LDatum.map_r, RData.map_nodes, RData.map_height, RData.map_str,
    NodeEquiv.symm_toEquiv, Equiv.symm_symm, Equiv.image_eq_preimage_symm, Equiv.symm_symm]
  rfl

end PermA

/-! ## The transfer -/

section Transfer

variable {γ β : Th} {J I : Set Node} {G : CCode}

theorem par_mem_J (h : RK.Good γ β J I G) {r : Node} (hr : r ∈ D β) : r.par ∈ J :=
  h.hDJ ⟨Th.pred β, Th.coe_lt_coe.2 (Layers.ThL.pred_lt h.hβR), Layers.par_mem_D h.hβR hr⟩

/-- **§5.5 for one point.** -/
theorem transferR (h : RK.Good γ β J I G) {x : ℕ → PCode} (hx : ∀ i, (x i).nodes ⊆ J)
    {π : NodeEquiv}
    (hπ : Relab π) (hπJ : ∀ n ∈ J, π.toEquiv n = n) {r₀ : Cond} (hr₀ : r₀ ∈ Cs γ)
    {𝒜 : Stem → Set (Word × Bool)}
    (hV : ∀ σ, V2 γ (J ∪ RK.nw J G) G σ (𝒜 σ) r₀)
    (hV' : ∀ σ, V2 γ (π.toEquiv '' (J ∪ RK.nw J G)) (G.map π) σ (mapQ π (𝒜 σ)) r₀)
    {E : Set (Node × Om1)}
    (hE4 : ∀ a : Sec4.KC, (∀ τ ∈ (a.restrict (RK.freeN I J G)).trip, (τ.1.par, τ.2.2) ∉ E) →
      ∀ y : Sec4.PB γ J, (Sec4.repB γ J).c y ≤ ⟨r₀, hr₀⟩ →
        y ⊩ ((RK.K h).inK a ⊓ Sec4.inPa (RK.K h) G.dim (RK.Mbox h) a (RK.xB γ J x))ᶜ)
    (hsub : ∀ r ∈ RK.nw J G, ∀ ξ, (⟨r₀, hr₀⟩ : C γ) ⊩
      (Sec5.AName (γ : WithTop Th) (π.toEquiv r) ξ ⇨ Sec5.AName (γ : WithTop Th) r ξ))
    (hfreeE : ∀ r ∈ RK.freeN I J G, ∀ ξ, (r.par, ξ) ∈ E →
      (⟨r₀, hr₀⟩ : C γ) ⊩ (Sec5.AName (γ : WithTop Th) (π.toEquiv r) ξ)ᶜ) :
    r₀ ∈ forcedOne spec γ (memF wordAtom (G.map π) (fun i => codeBits (x i))).valᶜ := by
  set L := RK.nw J G with hLdef
  -- side conditions for the numbering `π`
  have hLD0 : ∀ r ∈ L, r ∈ D β := fun r hr => RK.nw_D h hr
  have hβtop : (β : WithTop Th) < ⊤ := WithTop.coe_lt_top β
  have hπD : ∀ r ∈ L, π.toEquiv r ∈ D β := fun r hr => (hπ.mem_D_iff hβtop r).2 (hLD0 r hr)
  have hν : Set.InjOn π.toEquiv L := π.toEquiv.injective.injOn
  have hparπ : ∀ r ∈ L, (π.toEquiv r).par = r.par := fun r hr => by
    rw [hπ.shape.par r, hπJ _ (par_mem_J h (hLD0 r hr))]
  have hLDπ : π.toEquiv '' L ⊆ D β := by
    rintro _ ⟨r, hr, rfl⟩
    exact hπD r hr
  have hdisjπ : Disjoint J (π.toEquiv '' L) := by
    refine Set.disjoint_left.2 fun n hnJ ⟨r, hr, hrn⟩ => ?_
    have h1 : π.toEquiv n = n := hπJ n hnJ
    rw [← hrn] at h1
    have h2 : π.toEquiv r = r := π.toEquiv.injective h1
    rw [h2] at hrn
    exact hr.2 (hrn ▸ hnJ)
  have hJLdπ : DownClosed (J ∪ π.toEquiv '' L) := by
    rintro n (hn | ⟨r, hr, rfl⟩)
    · exact (h.hJd n hn).trans Set.subset_union_left
    · exact (Sec4.pred_subset_Dlt' (hπD r hr)).trans (h.hDJ.trans Set.subset_union_left)
  have himg : π.toEquiv '' (J ∪ L) = J ∪ π.toEquiv '' L := by
    rw [Set.image_union]
    congr 1
    ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [hπJ m hm]
      exact hm
    · intro hn
      exact ⟨n, hn, hπJ n hn⟩
  have hGπ : (G.map π).nodes ⊆ J ∪ π.toEquiv '' L := by
    rw [CCode.nodes_map, ← himg]
    exact Set.image_mono (nodes_sub_Jnw J G)
  have hGid : G.nodes ⊆ J ∪ (id : Node → Node) '' L := by
    rw [Set.image_id]
    exact nodes_sub_Jnw J G
  -- the two clique products
  set c := inH γ J ⟨r₀, hr₀⟩ with hcdef
  have hsubU : SubUnder c (Sec4.Kc (J := J) h.hβγ L π.toEquiv) (RK.K h) :=
    subUnder_Kc h.hβR h.hβγ (fun r hr => ⟨layer_of_mem_D (hLD0 r hr),
      layer_of_mem_D (hπD r hr)⟩) hsub
  set M' : Stem → RO (Sec4.BK (Sec4.Kc (J := J) h.hβγ L π.toEquiv)) := fun σ =>
    (meetsF (Sec4.kAtom (hβγ := h.hβγ) h.hβR h.hDJ hν hparπ hLDπ h.hJd hdisjπ) (G.map π) σ).val
    with hM'
  have hdec : ∀ σ, Sec4.DecidesUnder (RK.K h) c (fam γ J L id ⟨r₀, hr₀⟩ (𝒜 σ)) (RK.Mbox h σ) :=
    fun σ => decides_of_V2 h.hβR h.hDJ (Set.injOn_id _) (fun _ _ => rfl) (RK.hLD h) h.hJd
      (RK.hdisj h) (RK.hJLd h) hGid σ hr₀ (by rw [Set.image_id]; exact hV σ)
  have hdec' : ∀ σ, Sec4.DecidesUnder (Sec4.Kc (J := J) h.hβγ L π.toEquiv) c
      (fam γ J L id ⟨r₀, hr₀⟩ (𝒜 σ)) (M' σ) := fun σ => by
    rw [← fam_mapQ hπJ]
    exact decides_of_V2 h.hβR h.hDJ hν hparπ hLDπ h.hJd hdisjπ hJLdπ hGπ σ hr₀
      (by rw [← himg]; exact hV' σ)
  -- no condition of `K'` forces the point into its section
  have key : ∀ a, (Sec4.repB γ J).ForcesAt ⟨r₀, hr₀⟩ Word.empty
      ((Sec4.Kc (J := J) h.hβγ L π.toEquiv).inK a ⊓
        Sec4.inPa (Sec4.Kc (J := J) h.hβγ L π.toEquiv) G.dim M' a (RK.xB γ J x))ᶜ := by
    intro a y hyc _
    refine forces_compl.2 fun y' hy' hm => ?_
    obtain ⟨hK', hP'⟩ := forces_inf.1 hm
    have hc : y' ⊩ c := forces_meets_of_mem (show (Sec4.repB γ J).c y' ≤ ⟨r₀, hr₀⟩ from
      le_trans hy'.1 hyc)
    have heq := lemma5_sub hsubU (fun σ => fam γ J L id ⟨r₀, hr₀⟩ (𝒜 σ)) hdec' hdec a
      (RK.xB γ J x) (d := G.dim)
    have h1 : y' ⊩ c ⊓ (Sec4.Kc (J := J) h.hβγ L π.toEquiv).inK a ⊓
        Sec4.inPa (Sec4.Kc (J := J) h.hβγ L π.toEquiv) G.dim M' a (RK.xB γ J x) :=
      forces_inf.2 ⟨forces_inf.2 ⟨hc, hK'⟩, hP'⟩
    rw [heq] at h1
    have hP : y' ⊩ Sec4.inPa (RK.K h) G.dim (RK.Mbox h) a (RK.xB γ J x) := (forces_inf.1 h1).2
    have hK : y' ⊩ (RK.K h).inK a := hsubU.forces_inK hc hK'
    by_cases hEa : ∀ τ ∈ (a.restrict (RK.freeN I J G)).trip, (τ.1.par, τ.2.2) ∉ E
    · exact (forces_inf.2 ⟨hK, hP⟩).not_compl (hE4 a hEa y' (le_trans hy'.1 hyc))
    · push Not at hEa
      obtain ⟨τ, hτ, hτE⟩ := hEa
      rw [Sec4.KC.trip_restrict] at hτ
      obtain ⟨hτa, hτf⟩ := hτ
      obtain ⟨hok, hin⟩ := Sec4.KData.forces_inK.1 hK'
      have hA := (forces_inf.1 (hin τ.1 τ.2.1 τ.2.2 hτa).1).1
      obtain ⟨y₂, hy₂, hy₂r⟩ := forces_inH_elim hc
      have h3 := (forces_meets_inA_iff h.hβR h.hβγ (layer_of_mem_D (hπD τ.1 hτf.1)) τ.2.2 y₂).1
        (hA.mono hy₂)
      exact h3.not_compl ((hfreeE τ.1 hτf τ.2.2 hτE).mono hy₂r)
  have hnot := Sec4.forces_not_memB_of_forall (Sec4.repB γ J) key
  -- read in `C_γ * S[J ∪ π L]`
  set Eiso := Sec4.bkcIso (hβγ := h.hβγ) h.hβR h.hDJ hν hparπ hLDπ h.hJd hdisjπ with hEiso
  have hPJ : ∀ z : PJ (γ : WithTop Th) γ (J ∪ π.toEquiv '' L), Sec4.pjC z ≤ ⟨r₀, hr₀⟩ →
      z ⊩ (memF Sec4.pjAtom (G.map π) (fun i => (x i).bits Sec4.pjAtom)).valᶜ := by
    intro z hz
    set y := Eiso.symm z with hy
    have hyc : (Sec4.repB γ J).c y.c ≤ ⟨r₀, hr₀⟩ := hz
    have hyw : (Sec4.repB γ J).w y.c ≤ Word.empty :=
      Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ _ => Finset.empty_subset _⟩
    have h1 := hnot y hyc hyw
    have h2 : y ⊩ (memF (Sec4.kAtom (hβγ := h.hβγ) h.hβR h.hDJ hν hparπ hLDπ h.hJd hdisjπ)
        (G.map π) (fun i => Sec4.liftBits (RK.xB γ J x i))).valᶜ := by
      refine h1.of_le (compl_le_compl ?_)
      have := memF_le_memB (Sec4.kAtom (hβγ := h.hβγ) h.hβR h.hDJ hν hparπ hLDπ h.hJd hdisjπ)
        (G.map π) (fun i => Sec4.liftBits (RK.xB γ J x i))
      rw [CCode.dim_map] at this
      exact this
    have h3 := (forces_roMap_apply Eiso _ y).2 h2
    rw [hy, OrderIso.apply_symm_apply, roMap_compl, Sec4.roMap_memF_kAtom] at h3
    have hb : (fun i => mapBits Eiso (Sec4.liftBits (K := Sec4.Kc (J := J) h.hβγ L π.toEquiv)
        (RK.xB γ J x i))) = fun i => (x i).bits Sec4.pjAtom := by
      funext i n b
      exact Sec4.mapBits_liftBits h.hβR h.hDJ hν hparπ hLDπ h.hJd hdisjπ (x i)
        (fun w hw m hm => hx i (Set.mem_iUnion₂.2 ⟨w, hw, hm⟩)) n b
    rw [hb] at h3
    exact h3
  have hxL : ∀ i : ℕ, (x i).nodes ⊆ J ∪ π.toEquiv '' L :=
    fun i => (hx i).trans Set.subset_union_left
  have hall : ∀ z₀ : PG spec γ, Cle (γ : WithTop Th) z₀.val.1 r₀ →
      z₀ ⊩ (memF wordAtom (G.map π) (fun i => codeBits (x i))).valᶜ := by
    intro z₀ hz₀
    have := (forces_memF_compl_iff_B hJLdπ hGπ (x := x) hxL z₀).2
    refine this (hPJ _ ?_)
    obtain ⟨_, _, hle⟩ := hz₀
    exact hle
  have hps : (r₀, Word.empty) ∈ PSet spec (cliqueVal spec) γ γ := ⟨hr₀, L2.Sok_empty _ _⟩
  exact ⟨hps, hall _ (Sec5.cle_refl hr₀)⟩

end Transfer

end Sec6

end

end OCA
