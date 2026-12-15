import OCA.Sec6.CodeCount
import OCA.Sec6.Induction

/-!
# PROOF.md §5 「证明的准备」 in the countable model: the witness question of the first kind

`qQuotS [l, K, F]` asks, at the level `l`, for `K`-codes of the colors `P_a(F)` of (2) over
`S[K]`, one for each finite Cohen word `a` on the Cohen nodes of `F` outside `K` (only the empty
word when `K` contains all Cohen nodes).  It is dense (`qQuotS_dense`), so a good sequence meets it
and the codes lie in `M` (`quot_witness`); they are valid below `h`.
-/

namespace OCA

open Classical

noncomputable section

namespace Sec6

open Sec5

/-- The Cohen nodes outside `K` of the legal-shaped words of `F`. -/
def cohOut (F : CCode) (K : Set Node) : Set Node :=
  {n | n ∈ (cleanR F).nodes ∧ n.IsCohen ∧ n ∉ K}

theorem cohOut_countable {F : CCode} (hFc : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin) (K : Set Node) :
    (cohOut F K).Countable :=
  (ccode_nodes_countable hFc hFw).mono fun _ hn => cleanR_nodes F hn.1

/-- The layers of the nodes of a code of `M` lie in `M`. -/
theorem layer_mem_of_code {𝒬 : Set QFam} (M : CModel 𝒬) {F : CCode} (hF : F ∈ M.codes)
    (hFc : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin) {n : Node} (hn : n ∈ F.nodes) :
    Obj.lay (n.layer : WithTop Th) ∈ M.carrier := by
  obtain ⟨w, hw, hnw⟩ := Set.mem_iUnion₂.1 hn
  have hco : (ccodeObjs F).Countable :=
    ((ccode_words_countable hFc).image _).union (by
      cases F with
      | tree => exact Set.countable_empty
      | dop => exact Set.countable_singleton _
      | sec F' e y => exact (Set.countable_range _).insert _)
  have hwM : Obj.word w ∈ M.carrier :=
    M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.ccode F])
      (M.mem1 hF) (by simp only [skSyntax]; exact ctblPart_countable _)
      (by simp only [skSyntax, ctblPart_eq hco]; exact Or.inl ⟨w, hw, rfl⟩)
  have hwc : (wordObjs w).Countable := by
    refine ((word_supp_finite (hFw w hw)).countable.image _).union ?_
    refine ((hFw w hw).2.countable.biUnion fun rn _ =>
      ((w.fin rn.1 rn.2 : Set Om1).toFinite.countable.image Obj.om)).mono ?_
    rintro o ⟨r, k, ζ, hζ, rfl⟩
    refine Set.mem_iUnion₂.2 ⟨(r, k), ?_, ζ, hζ, rfl⟩
    exact Finset.ne_empty_of_mem hζ
  have hnM : Obj.node n ∈ M.carrier :=
    M.mem_of_sk (f := skSyntax) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.word w])
      (M.mem1 hwM) (by simp only [skSyntax]; exact ctblPart_countable _)
      (by simp only [skSyntax, ctblPart_eq hwc]; exact Or.inl ⟨n, hnw, rfl⟩)
  exact M.mem_of_sk (f := skNode) (mem_allSk_basic (by simp [basicSk])) (xs := [Obj.node n])
    (M.mem1 hnM) (by simp only [skNode]; exact (Set.toFinite _).countable)
    (by simp [skNode])

/-! ## The question -/

/-- The witness question of the first kind: at the level `l`, `K`-codes of the colors `P_a(F)`
over `S[K]` for all finite Cohen words `a` on `cohOut F K`. -/
def qQuotS : QFam
  | [Obj.lay ℓ, Obj.nset K, Obj.ccode F] =>
      WithTop.recTopCoe (unitQ ⊤ ∅) (fun l : Th =>
        { lev := (l : WithTop Th)
          W := Word → CCode
          objs := fun W => Obj.ccode '' (W '' CohW (cohOut F K))
          good := fun W => {q' | ∀ a ∈ CohW (cohOut F K), WProp l K F a q' (W a)} }) ℓ
  | _ => unitQ ⊤ ∅

/-- The question `qQuotS` is dense. -/
theorem qQuotS_dense {l : Th} (hl : Th.zero < l) (h2 : CCCin (l : WithTop Th) (l : WithTop Th))
    {K : Set Node} (hK : K ⊆ Dlt l) (hKd : DownClosed K) {F : CCode} (hFc : F.Ctbl)
    (hFw : ∀ w ∈ F.words, w.Fin) :
    (qQuotS [Obj.lay (l : WithTop Th), Obj.nset K, Obj.ccode F]).Dense := by
  intro q hq
  have hCc : (CohW (cohOut F K)).Countable := CohW_countable (cohOut_countable hFc hFw K)
  obtain ⟨en, hen⟩ := hCc.exists_eq_range ⟨Word.empty, empty_mem_CohW _⟩
  have henC : ∀ n, en n ∈ CohW (cohOut F K) := fun n => by rw [hen]; exact ⟨n, rfl⟩
  have hcc : CountablyClosed (C l) := countablyClosed_C l
  obtain ⟨r, hr, hall⟩ := countably_closed_meet hcc ⟨q, hq⟩
    (fun n => {r : C l | ∃ W, WProp l K F (en n) r.val W})
    (fun n r hr' => by
      obtain ⟨q', hq', W, hW⟩ := exists_quot_witness h2 hK hKd F (en n)
        (cohen_free hl hKd (L := cohOut F K) (Set.disjoint_right.2 fun _ h => h.2.2)
          (fun _ h => h.2.1) (henC n)) r.val r.mem
      obtain ⟨hq'1, _, hle⟩ := hq'
      exact ⟨⟨q', hq'1⟩, hle, W, hW⟩)
    (fun n r r' hr' ⟨W, hW⟩ => ⟨W, hW.mono ⟨r'.mem, r.mem, hr'⟩⟩)
  have hall' : ∀ n, ∃ W, WProp l K F (en n) r.val W := hall
  choose Wn hWn using hall'
  let Wf : Word → CCode := fun a =>
    if h : ∃ n, en n = a then Wn (Nat.find h) else ColorCode.tree ∅ ∅
  refine ⟨r.val, Wf, ⟨r.mem, hq, hr⟩, fun a ha => ?_, ?_⟩
  · have h : ∃ n, en n = a := by rw [hen] at ha; exact ha
    have hWf : Wf a = Wn (Nat.find h) := dif_pos h
    rw [hWf]
    have := hWn (Nat.find h)
    rwa [Nat.find_spec h] at this
  · exact (hCc.image Wf).image _

/-- The witnesses of the first kind in the model of a setting, valid below `h`. -/
theorem quot_witness {𝒬 : Set QFam} (S : Sec5.Setting 𝒬) (hQ : qQuotS ∈ 𝒬) {γ : Th}
    (hα : S.α = γ) (hγ : Th.zero < γ) (h2 : CCCin (γ : WithTop Th) (γ : WithTop Th))
    {K : Set Node} (hKM : Obj.nset K ∈ S.M.carrier) (hK : K ⊆ Dlt γ) (hKd : DownClosed K)
    {F : CCode} (hFM : F ∈ S.M.codes) (hFc : F.Ctbl) (hFw : ∀ w ∈ F.words, w.Fin) :
    ∃ W : Word → CCode, ∀ a ∈ CohW (cohOut F K), W a ∈ S.M.codes ∧
      ∀ q, Cle S.α q S.h → WProp γ K F a q (W a) := by
  have hαM : Obj.lay (γ : WithTop Th) ∈ S.M.carrier := hα ▸ S.α_mem
  obtain ⟨i, W, hobj, hgood⟩ := S.good.meets qQuotS hQ
    [Obj.lay (γ : WithTop Th), Obj.nset K, Obj.ccode F] (S.M.mem3 hαM hKM hFM) (le_of_eq hα.symm)
    (qQuotS_dense hγ h2 hK hKd hFc hFw)
  have hres : Cond.res (S.g i) (γ : WithTop Th) = S.g i := by
    rw [← hα]
    exact res_eq_self (S.good.mem i)
  refine ⟨W, fun a ha => ⟨hobj ⟨W a, ⟨a, ha, rfl⟩, rfl⟩, fun q hq => ?_⟩⟩
  have hg : ∀ a ∈ CohW (cohOut F K), WProp γ K F a (Cond.res (S.g i) (γ : WithTop Th)) (W a) :=
    hgood
  rw [hres] at hg
  exact (hg a ha).mono (by rw [← hα]; exact CLe.trans hq (S.h_le i))

end Sec6

end

end OCA
