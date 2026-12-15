import OCA.Construction.API
import OCA.Construction.Unfold

/-!
# Auxiliary facts on the final forcing for the Cohen reals

* `inS_ext`: extending the Cohen strings of a legal word (finitely many nonempty strings, the
  finite sets at the `R` factors unchanged) gives a legal word.  The clique statements of a word
  only read its finite sets at the `R` layer, and are downward closed in the word, so the
  legality of the extended word follows by induction on the layers.
* `one_mem_PP`: the pair `(1, ∅)` is a condition of `ℙ = C_θ * S_θ`, hence `ℙ` is nonempty.
-/

namespace OCA

open Classical

noncomputable section

namespace CohenAux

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

theorem restrict_str (w : Word) (J : Set Node) (k : Dl) :
    (w.restrict J).str k = if Node.cohen k ∈ J then w.str k else [] := rfl

theorem restrict_fin (w : Word) (J : Set Node) (r : Node) (n : ℕ) :
    (w.restrict J).fin r n = if r ∈ J then w.fin r n else ∅ := rfl

theorem atLayer_def (w : Word) (ρ : Th) : w.atLayer ρ = w.restrict {n | n.layer = ρ} := rfl

theorem empty_atLayer (ρ : Th) : Word.empty.atLayer ρ = Word.empty := by
  apply word_ext
  · funext k
    rw [atLayer_def, restrict_str]
    split_ifs <;> rfl
  · funext r n
    rw [atLayer_def, restrict_fin]
    split_ifs <;> rfl

/-- `v` extends the Cohen strings of `w`, has finitely many nonempty strings and the same finite
sets at the `R` factors. -/
def CohExt (w v : Word) : Prop :=
  v.fin = w.fin ∧ (∀ k, w.str k <+: v.str k) ∧ {k | v.str k ≠ []}.Finite

theorem CohExt.le {w v : Word} (h : CohExt w v) : v ≤ w :=
  Word.le_def.2 ⟨h.2.1, fun r n => by rw [h.1]⟩

theorem CohExt.restrict {w v : Word} (h : CohExt w v) (J : Set Node) :
    CohExt (w.restrict J) (v.restrict J) := by
  refine ⟨?_, fun k => ?_, h.2.2.subset fun k hk => ?_⟩
  · funext r n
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

/-- Above the Cohen layer, an extension of the Cohen strings does not change the word. -/
theorem CohExt.atLayer_eq {w v : Word} (h : CohExt w v) {ρ : Th} (hρ : ρ ≠ Th.zero) :
    v.atLayer ρ = w.atLayer ρ := by
  have e : ∀ k, Node.cohen k ∉ {n : Node | n.layer = ρ} := fun k hk => hρ (Eq.symm hk)
  apply word_ext
  · funext k
    rw [atLayer_def, atLayer_def, restrict_str, restrict_str, ite_eq_right (e k), ite_eq_right (e k)]
  · funext r n
    rw [atLayer_def, atLayer_def, restrict_fin, restrict_fin, h.1]

/-- The clique statement only reads the finite sets of the word. -/
theorem cliqueRO_fin {H : Th → LayerSpec} {cv : Th → Word → Set (Cond × Word)} {ρ : Th}
    {v w : Word} (h : v.fin = w.fin) : cliqueRO H cv ρ v = cliqueRO H cv ρ w := by
  unfold cliqueRO
  rw [h]

/-! ### Legality of extended words -/

theorem withTop_ind {Q : WithTop Th → Prop}
    (h : ∀ β, (∀ ρ : Th, (ρ : WithTop Th) < β → Q ρ) → Q β) (β : WithTop Th) : Q β := by
  have hTh : ∀ ξ : Th, Q ξ := fun ξ =>
    (wellFounded_lt (α := Th)).induction ξ fun ξ ih =>
      h ξ fun ρ hρ => ih ρ (WithTop.coe_lt_coe.1 hρ)
  exact h β fun ρ _ => hTh ρ

theorem zero_lt_of_isR {ρ : Th} (hρ : ρ.IsR) : (Th.zero : WithTop Th) < (ρ : WithTop Th) :=
  WithTop.coe_lt_coe.2 (lt_of_le_of_ne (Th.zero_le ρ) (Th.ne_zero_of_isR hρ).symm)

theorem inS_ext_step (β : WithTop Th)
    (IH : ∀ ρ : Th, (ρ : WithTop Th) < β → ∀ (p : Cond) (w v : Word), CohExt w v →
      (Th.zero : WithTop Th) < ρ → p ∈ inS spec ρ w → p ∈ inS spec ρ v)
    (p : Cond) (w v : Word) (hext : CohExt w v) (hz : (Th.zero : WithTop Th) < β)
    (hp : p ∈ inS spec β w) : p ∈ inS spec β v := by
  obtain ⟨hfin, hsupp, hR, hcl⟩ := hp
  refine ⟨⟨hext.2.2, ?_⟩, ?_, ?_, ?_⟩
  · rw [hext.1]
    exact hfin.2
  · rintro n (⟨k, rfl, -⟩ | ⟨m, hm⟩)
    · exact ⟨Th.zero, hz, by rw [spec_nodes_zero]; exact ⟨k, rfl⟩⟩
    · rw [hext.1] at hm
      exact hsupp (show n ∈ w.supp from Or.inr ⟨m, hm⟩)
  · intro r m hm
    rw [hext.1] at hm
    exact hR r m hm
  · intro ρ hρR hρβ hne
    have hat := hext.atLayer_eq (Th.ne_zero_of_isR hρR)
    have h1 := hcl ρ hρR hρβ (fun h => hne (hat.trans h))
    rw [cliqueVal_spec, ite_eq_left hρR] at h1 ⊢
    rw [cliqueRO_fin hext.1]
    obtain ⟨z, hz', hzv⟩ := h1
    have hz1 : z.val.1 = p.restrict ρ.succ := congrArg Prod.fst hzv
    have hz2 : z.val.2 = w.below ρ := congrArg Prod.snd hzv
    have hS : z.val.1 ∈ inSWith spec (cliqueVal spec) (ρ : WithTop Th) z.val.2 := z.mem.2
    rw [hz2] at hS
    have hm : (z.val.1, v.below ρ) ∈
        PSet spec (cliqueVal spec) (ρ.succ : WithTop Th) (ρ : WithTop Th) :=
      ⟨z.mem.1, IH ρ hρβ z.val.1 (w.below ρ) (v.below ρ) (hext.below ρ) (zero_lt_of_isR hρR) hS⟩
    refine ⟨⟨(z.val.1, v.below ρ), hm⟩, ?_, ?_⟩
    · refine (cliqueRO spec (cliqueVal spec) ρ w).isRegular.down hz' ⟨le_rfl, ?_⟩
      show v.below ρ ≤ z.val.2
      rw [hz2]
      exact (hext.below ρ).le
    · show (z.val.1, v.below ρ) = (p.restrict ρ.succ, v.below ρ)
      rw [hz1]

/-- Extending the Cohen strings of a word legal in `S_β` (`β` above the Cohen layer) gives a word
legal in `S_β`, under the same condition. -/
theorem inS_ext : ∀ β : WithTop Th, ∀ (p : Cond) (w v : Word), CohExt w v →
    (Th.zero : WithTop Th) < β → p ∈ inS spec β w → p ∈ inS spec β v :=
  withTop_ind (Q := fun β => ∀ (p : Cond) (w v : Word), CohExt w v →
    (Th.zero : WithTop Th) < β → p ∈ inS spec β w → p ∈ inS spec β v)
    fun β IH => inS_ext_step β IH

/-! ### The largest condition -/

theorem tEmpty_small : TData.empty.Small :=
  ⟨Set.countable_empty, Set.countable_empty, fun _ _ h => (h rfl).elim,
    fun _ _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ h => False.elim h⟩

theorem rEmpty_small : RData.empty.Small :=
  ⟨Set.countable_empty, fun _ _ h => (Bool.false_ne_true h).elim⟩

theorem one_small : Cond.one.Small :=
  ⟨Set.Countable.mono (fun _ hξ => (hξ rfl).elim) Set.countable_empty,
    fun _ => ⟨tEmpty_small, rEmpty_small⟩⟩

theorem one_restrict (α : Th) : Cond.one.restrict α = Cond.one := by
  funext ξ
  simp only [Cond.restrict]
  split_ifs <;> rfl

/-- `1 ∈ C_α`. -/
theorem one_mem_Cset : ∀ α : WithTop Th, Cond.one ∈ Cset spec α :=
  withTop_ind (Q := fun α => Cond.one ∈ Cset spec α) fun α IH => by
    refine ⟨one_small, fun _ _ => rfl, fun η hη => ?_⟩
    rw [one_restrict]
    have hC : Cond.one ∈ Cset spec (η : WithTop Th) := IH η hη
    show Cond.one ∈ (spec η).legal LDatum.empty
    by_cases hT : η.IsT
    · rw [spec_legal_T hT]
      exact ⟨hC, rfl, tEmpty_small, Set.empty_subset _,
        fun _ _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ h => False.elim h⟩
    · by_cases hR : η.IsR
      · rw [spec_legal_R hR]
        exact ⟨hC, rfl, rEmpty_small, Set.empty_subset _⟩
      · rw [spec_legal_triv hT hR]
        exact ⟨hC, rfl⟩

/-- `1 ⊩ ∅ ∈ S_β`. -/
theorem empty_mem_inS (β : WithTop Th) (p : Cond) : p ∈ inS spec β Word.empty := by
  refine ⟨⟨Set.finite_empty.subset fun k hk => (hk rfl).elim,
    Set.finite_empty.subset fun x hx => (hx rfl).elim⟩, ?_, fun _ _ h => (h rfl).elim,
    fun ρ _ _ hne => (hne (empty_atLayer ρ)).elim⟩
  rintro n (⟨k, -, hk⟩ | ⟨m, hm⟩)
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
