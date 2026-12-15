import OCA.Construction.API

/-!
# Auxiliary facts on the final forcing for the Cohen reals

* Unfolding of the recursions `spec` and `cliqueVal` (only what is used here: the Cohen nodes of
  stage `0`, legality of the empty entry, and that the clique statement of a word at a positive
  stage only reads the finite sets of the word).
* `inS_ext`: extending the Cohen strings of a legal word (finitely many nonempty strings, the
  finite sets at the positive stages unchanged) gives a legal word.  The clique statements of a
  word only read its finite sets, and are downward closed in the word, so the legality of the
  extended word follows by induction on the stages.
* `one_mem_PP`: the pair `(1, ∅)` is a condition of `ℙ = C_θ * S_θ`, hence `ℙ` is nonempty.
-/

namespace OCA

open Classical

noncomputable section

namespace CohenAux

/-! ### Stages -/

theorem th_zero_le (ξ : Th) : Th.zero ≤ ξ :=
  Ordinal.enum_zero_le' θc_ord_isSuccLimit.pos ξ

theorem zero_lt_of_not_isZero {ρ : Th} (hρ : ¬ ρ.IsZero) :
    (Th.zero : WithTop Th) < (ρ : WithTop Th) :=
  WithTop.coe_lt_coe.2 (lt_of_le_of_ne (th_zero_le ρ) (Ne.symm hρ))

theorem withTop_ind {Q : WithTop Th → Prop}
    (h : ∀ β, (∀ ρ : Th, (ρ : WithTop Th) < β → Q ρ) → Q β) (β : WithTop Th) : Q β := by
  have hTh : ∀ ξ : Th, Q ξ := fun ξ =>
    (wellFounded_lt (α := Th)).induction ξ fun ξ ih =>
      h ξ fun ρ hρ => ih ρ (WithTop.coe_lt_coe.1 hρ)
  exact h β fun ρ _ => hTh ρ

/-! ### Unfolding the recursions -/

/-- The history used to compute the stage `ξ`. -/
def Hs (ξ : Th) : Th → LayerSpec := fun η => if _h : η < ξ then spec η else default

theorem Hs_of_lt {ξ η : Th} (h : η < ξ) : Hs ξ η = spec η := dite_eq_left h

theorem spec_unfold (ξ : Th) : spec ξ = buildLayer (Hs ξ) ξ := by
  unfold spec
  exact WellFounded.fix_eq _ _ _

theorem spec_nodes_zero' : (spec Th.zero).nodes = {n | ∃ i, n = Node.cohen i} := by
  rw [spec_unfold]
  show layerNodes (Hs Th.zero) Th.zero = _
  unfold layerNodes
  rw [ite_eq_left (show Th.zero.IsZero from rfl)]

theorem spec_legal_unfold (ξ : Th) (x : Datum) :
    (spec ξ).legal x = if ξ.IsZero then {p | p ∈ Cset (Hs ξ) ξ ∧ x = Datum.empty}
      else posLegal (Hs ξ) ξ (layerNodes (Hs ξ) ξ) x := by
  rw [spec_unfold]
  rfl

/-- The truncated clique valuation used at the stage `ρ`. -/
def cvT (H : Th → LayerSpec) (ρ : Th) : Th → Word → Set (Cond × Word) :=
  fun ρ' => if _h : ρ' < ρ then cliqueVal H ρ' else fun _ => ∅

theorem cliqueVal_unfold (H : Th → LayerSpec) (ρ : Th) (w : Word) :
    cliqueVal H ρ w =
      if ρ.IsZero then Set.univ else PT.val '' (cliqueRO H (cvT H ρ) ρ w).carrier := by
  unfold cliqueVal
  rw [WellFounded.fix_eq]
  rfl


/-- Word legality below `β` only uses the valuation below `β`. -/
theorem inSWith_congr {H : Th → LayerSpec} {cv cv' : Th → Word → Set (Cond × Word)} {β : WithTop Th}
    (h : ∀ ρ : Th, (ρ : WithTop Th) < β → cv ρ = cv' ρ) (w : Word) :
    inSWith H cv β w = inSWith H cv' β w := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun ρ hz hρ hne => ?_⟩
    rw [← h ρ hρ]
    exact h4 ρ hz hρ hne
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun ρ hz hρ hne => ?_⟩
    rw [h ρ hρ]
    exact h4 ρ hz hρ hne

theorem inSWith_cvT (H : Th → LayerSpec) (ρ : Th) (w : Word) :
    inSWith H (cvT H ρ) (ρ : WithTop Th) w = inS H (ρ : WithTop Th) w :=
  inSWith_congr (fun _ hρ' => dite_eq_left (WithTop.coe_lt_coe.1 hρ')) w

/-! ### Strings -/

/-- Pad `l` with `0`s up to length `n` and put the bit `b` at position `n`. -/
def pad (l : List Bool) (n : ℕ) (b : Bool) : List Bool :=
  l ++ List.replicate (n - l.length) false ++ [b]

theorem prefix_pad (l : List Bool) (n : ℕ) (b : Bool) : l <+: pad l n b :=
  (List.prefix_append l _).trans (List.prefix_append _ _)

theorem getElem?_pad {l : List Bool} {n : ℕ} (h : l.length ≤ n) (b : Bool) :
    (pad l n b)[n]? = some b := by
  have hlen : (l ++ List.replicate (n - l.length) false).length = n := by
    rw [List.length_append, List.length_replicate]
    omega
  have e := List.getElem?_concat_length (l := l ++ List.replicate (n - l.length) false) (a := b)
  rw [hlen] at e
  exact e

theorem getElem?_of_prefix {l m : List Bool} (h : l <+: m) {n : ℕ} {b : Bool}
    (hl : l[n]? = some b) : m[n]? = some b := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hl
  rw [List.getElem?_append_left hn, hl]

/-! ### Words -/

theorem word_ext {a b : Word} (h1 : a.str = b.str) (h2 : a.fin = b.fin) : a = b := by
  cases a
  cases b
  simp only [Word.mk.injEq]
  exact ⟨h1, h2⟩

theorem word_le_empty (w : Word) : w ≤ Word.empty :=
  Word.le_def.2 ⟨fun _ => List.nil_prefix, fun _ => Finset.empty_subset _⟩

theorem word_empty_fin : Word.empty.Fin :=
  ⟨Set.finite_empty.subset fun _ hk => (hk rfl).elim,
    Set.finite_empty.subset fun _ hx => (hx rfl).elim⟩

theorem restrict_str (w : Word) (J : Set Node) (k : Dl) :
    (w.restrict J).str k = if Node.cohen k ∈ J then w.str k else [] := rfl

theorem restrict_fin (w : Word) (J : Set Node) (r : Node) :
    (w.restrict J).fin r = if r ∈ J then w.fin r else ∅ := rfl

theorem atLayer_def (w : Word) (ρ : Th) : w.atLayer ρ = w.restrict {n | n.layer = ρ} := rfl

theorem empty_atLayer (ρ : Th) : Word.empty.atLayer ρ = Word.empty := by
  apply word_ext
  · funext k
    rw [atLayer_def, restrict_str]
    split_ifs <;> rfl
  · funext r
    rw [atLayer_def, restrict_fin]
    split_ifs <;> rfl

/-- `v` extends the Cohen strings of `w`, has finitely many nonempty strings and the same finite
sets at the positive stages. -/
def CohExt (w v : Word) : Prop :=
  v.fin = w.fin ∧ (∀ k, w.str k <+: v.str k) ∧ {k | v.str k ≠ []}.Finite

theorem CohExt.le {w v : Word} (h : CohExt w v) : v ≤ w :=
  Word.le_def.2 ⟨h.2.1, fun r => by rw [h.1]⟩

theorem CohExt.restrict {w v : Word} (h : CohExt w v) (J : Set Node) :
    CohExt (w.restrict J) (v.restrict J) := by
  refine ⟨?_, fun k => ?_, h.2.2.subset fun k hk => ?_⟩
  · funext r
    rw [restrict_fin, restrict_fin, h.1]
  · rw [restrict_str, restrict_str]
    split_ifs
    · exact h.2.1 k
    · exact List.prefix_refl _
  · have hk' : (v.restrict J).str k ≠ [] := hk
    rw [restrict_str] at hk'
    split_ifs at hk' with hc
    · exact hk'
    · exact (hk' rfl).elim

theorem CohExt.below {w v : Word} (h : CohExt w v) (ρ : Th) : CohExt (w.below ρ) (v.below ρ) :=
  h.restrict _

/-- Above the Cohen stage, an extension of the Cohen strings does not change the word. -/
theorem CohExt.atLayer_eq {w v : Word} (h : CohExt w v) {ρ : Th} (hρ : ρ ≠ Th.zero) :
    v.atLayer ρ = w.atLayer ρ := by
  have e : ∀ k, Node.cohen k ∉ {n : Node | n.layer = ρ} := fun k hk => hρ (Eq.symm hk)
  apply word_ext
  · funext k
    rw [atLayer_def, atLayer_def, restrict_str, restrict_str, ite_eq_right (e k), ite_eq_right (e k)]
  · funext r
    rw [atLayer_def, atLayer_def, restrict_fin, restrict_fin, h.1]

/-- The clique statement only reads the finite sets of the word. -/
theorem cliqueRO_fin {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {ρ : Th}
    {v w : Word} (h : v.fin = w.fin) : cliqueRO H cv ρ v = cliqueRO H cv ρ w := by
  unfold cliqueRO
  rw [h]

/-! ### Legality of extended words -/

theorem inS_ext_step (β : WithTop Th)
    (IH : ∀ ρ : Th, (ρ : WithTop Th) < β → ∀ (p : Cond) (w v : Word), CohExt w v →
      (Th.zero : WithTop Th) < ρ → p ∈ inS spec ρ w → p ∈ inS spec ρ v)
    (p : Cond) (w v : Word) (hext : CohExt w v) (hz : (Th.zero : WithTop Th) < β)
    (hp : p ∈ inS spec β w) : p ∈ inS spec β v := by
  obtain ⟨hfin, hsupp, hR, hcl⟩ := hp
  refine ⟨⟨hext.2.2, ?_⟩, ?_, ?_, ?_⟩
  · rw [hext.1]
    exact hfin.2
  · rintro n (⟨k, rfl, -⟩ | hm)
    · exact ⟨Th.zero, hz, by rw [spec_nodes_zero']; exact ⟨k, rfl⟩⟩
    · have hm' : v.fin n ≠ ∅ := hm
      rw [hext.1] at hm'
      exact hsupp (show n ∈ w.supp from Or.inr hm')
  · intro r hr
    rw [hext.1] at hr
    exact hR r hr
  · intro ρ hρ hρβ hne
    have hat := hext.atLayer_eq hρ
    have h1 := hcl ρ hρ hρβ (fun h => hne (hat.trans h))
    rw [cliqueVal_unfold, ite_eq_right hρ] at h1 ⊢
    rw [cliqueRO_fin hext.1]
    obtain ⟨z, hz', hzv⟩ := h1
    have hz1 : z.val.1 = p.restrict ρ.succ := congrArg Prod.fst hzv
    have hz2 : z.val.2 = w.below ρ := congrArg Prod.snd hzv
    have hS : z.val.1 ∈ inS spec (ρ : WithTop Th) z.val.2 := by
      rw [← inSWith_cvT]
      exact z.mem.2
    rw [hz2] at hS
    have hS' := IH ρ hρβ z.val.1 (w.below ρ) (v.below ρ) (hext.below ρ) (zero_lt_of_not_isZero hρ) hS
    have hm : (z.val.1, v.below ρ) ∈
        PSet spec (cvT spec ρ) (ρ.succ : WithTop Th) (ρ : WithTop Th) := by
      refine ⟨z.mem.1, ?_⟩
      show z.val.1 ∈ inSWith spec (cvT spec ρ) (ρ : WithTop Th) (v.below ρ)
      rw [inSWith_cvT]
      exact hS'
    refine ⟨⟨(z.val.1, v.below ρ), hm⟩, ?_, ?_⟩
    · refine (cliqueRO spec (cvT spec ρ) ρ w).isRegular.down hz' ⟨le_rfl, ?_⟩
      show v.below ρ ≤ z.val.2
      rw [hz2]
      exact (hext.below ρ).le
    · show (z.val.1, v.below ρ) = (p.restrict ρ.succ, v.below ρ)
      rw [hz1]

/-- Extending the Cohen strings of a word legal in `S_β` (`β` above the Cohen stage) gives a word
legal in `S_β`, under the same condition. -/
theorem inS_ext : ∀ β : WithTop Th, ∀ (p : Cond) (w v : Word), CohExt w v →
    (Th.zero : WithTop Th) < β → p ∈ inS spec β w → p ∈ inS spec β v :=
  withTop_ind (Q := fun β => ∀ (p : Cond) (w v : Word), CohExt w v →
    (Th.zero : WithTop Th) < β → p ∈ inS spec β w → p ∈ inS spec β v)
    fun β IH => inS_ext_step β IH

/-! ### The largest condition -/

theorem empty_small : Datum.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => (h rfl).elim,
    fun _ _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ h => False.elim h⟩

theorem one_small : Cond.one.Small :=
  ⟨Set.Countable.mono (fun _ hξ => (hξ rfl).elim) Set.countable_empty, fun _ => empty_small⟩

theorem one_restrict (α : Th) : Cond.one.restrict α = Cond.one := by
  funext ξ
  simp only [Cond.restrict]
  split_ifs <;> rfl

/-- `1` is legal at every stage given that it is legal below. -/
theorem one_mem_Cset_of {H : Th → LayerSpec} {α : WithTop Th}
    (h : ∀ η : Th, (η : WithTop Th) < α → Cond.one ∈ (H η).legal Datum.empty) :
    Cond.one ∈ Cset H α :=
  ⟨one_small, fun _ _ => rfl, fun η hη => by rw [one_restrict]; exact h η hη⟩

theorem one_mem_legal : ∀ η : Th, Cond.one ∈ (spec η).legal Datum.empty := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    have hC : Cond.one ∈ Cset (Hs η) (η : WithTop Th) :=
      one_mem_Cset_of fun ζ hζ => by
        rw [Hs_of_lt (WithTop.coe_lt_coe.1 hζ)]
        exact ih ζ (WithTop.coe_lt_coe.1 hζ)
    rw [spec_legal_unfold]
    split_ifs with hz
    · exact ⟨hC, rfl⟩
    · exact ⟨hC, empty_small, Set.empty_subset _, fun _ _ _ h => (Option.some_ne_none _ h.symm).elim,
        fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h⟩

/-- `1 ∈ C_α`. -/
theorem one_mem_Cset (α : WithTop Th) : Cond.one ∈ Cset spec α :=
  one_mem_Cset_of fun η _ => one_mem_legal η

/-- `1 ⊩ ∅ ∈ S_β`. -/
theorem empty_mem_inS (β : WithTop Th) (p : Cond) : p ∈ inS spec β Word.empty := by
  refine ⟨word_empty_fin, ?_, fun _ h => (h rfl).elim,
    fun ρ _ _ hne => (hne (empty_atLayer ρ)).elim⟩
  rintro n (⟨k, -, hk⟩ | hm)
  · exact (hk rfl).elim
  · exact (hm rfl).elim

/-- `(1, ∅)` is a condition of `ℙ`. -/
theorem one_mem_PP : (Cond.one, Word.empty) ∈ PSet spec (cliqueVal spec) ⊤ ⊤ :=
  ⟨one_mem_Cset ⊤, empty_mem_inS ⊤ Cond.one⟩

/-- The largest condition `(1, ∅)` of `ℙ`. -/
def ppOne : PP := ⟨(Cond.one, Word.empty), one_mem_PP⟩

theorem pp_nonempty : Nonempty PP := ⟨ppOne⟩

end CohenAux

end

end OCA
