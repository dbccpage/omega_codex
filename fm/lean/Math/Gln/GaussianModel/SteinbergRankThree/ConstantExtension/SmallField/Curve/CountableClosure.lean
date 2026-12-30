import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

namespace SteinbergRankThree.SmallField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z}

theorem eventually_near {𝔽 : ℕ → SmallField N} (m : Monotone 𝔽) {ι : Type} [Finite ι] {X : L.Sub ι} (x : (⨆ n, (𝔽 n).field) X) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Y, (𝔽 n).field Y ∧ dist X Y < ε := by
  obtain ⟨n, Y, y, d⟩ := (SubField.iSup_directed (Monotone.directed_le fun _ _ l => le_def.1 (m l))).1 x ε e
  exact (eventually_ge_atTop n).mono fun _ l => ⟨Y, m l y, d⟩

def ofChain {𝔽 : ℕ → SmallField N} (m : Monotone 𝔽) : SmallField N :=
  let F := ⨆ n, (𝔽 n).field
  have c n : (𝔽 n).field ⊓ constants L ≤ F ⊓ constants L := inf_le_inf_right _ (le_iSup (fun n => (𝔽 n).field) n)
  have act z : F ≤ into (N.act z) F := iSup_le fun n _ _ _ x => into_apply.2 ⟨(𝔽 n).le x, SubField.mem_iSup n ((𝔽 n).act_mem z x)⟩
  ⟨F, iSup_le fun n => (𝔽 n).le, fun z _ x => (act z x).2, (𝔽 0).packings.mono (c 0), fun g R r fix _ _ X x ε e => by
    have p : 0 < ε / 3 := by positivity
    obtain ⟨n, Y, y, d⟩ := (eventually_near m x p).exists
    obtain ⟨T, t, o, q, d'⟩ := (𝔽 n).swaps g R r fix y _ p
    refine ⟨T, c n t, o, q, ?_⟩
    have := dist_triangle4 (turn T X) (turn T Y) (perm g Y) (perm g X)
    rw [dist_turn q, Emb.dist_eq, dist_comm Y] at this
    linarith, isPart_iff.1 (.iSup fun n => (𝔽 n).isPart)⟩

theorem frequently_closed [HasCopies L] {q : SmallField N → Finset (L.Sub Unit) → Prop} (h : ∀ s, (∀ X ∈ s, N.field X) → ∀ᶠ 𝔽 in atTop, q 𝔽 s) :
    ∃ᶠ 𝔽 : SmallField N in atTop, ∀ t : Finset (L.Sub Unit), ∀ ε > 0, ∃ s, q 𝔽 s ∧ ∀ Y ∈ t, 𝔽.field Y → ∃ X ∈ s, ∃ g, dist Y (perm g X) < ε := by
  classical
  choose D count le _ dense using fun 𝔽 : SmallField N => 𝔽.isPart.exists_dense
  have step 𝔽 : ∀ᶠ 𝔼 in atTop, 𝔽 ≤ 𝔼 ∧ ∀ s : Finset {X : L.Sub Unit // D 𝔽 X}, q 𝔼 (s.image (↑)) := by
    have : Countable {X : L.Sub Unit // D 𝔽 X} := (count 𝔽 Unit).to_subtype
    exact (eventually_ge_atTop 𝔽).and (eventually_countable_forall.2 fun s => h _ (Finset.forall_mem_image.2 fun X _ => 𝔽.le (le 𝔽 X.2)))
  choose next spec using fun 𝔽 => eventually_atTop.1 (step 𝔽)
  refine frequently_atTop.2 fun 𝔼 => ?_
  let 𝔽 (n : ℕ) : SmallField N := n.rec 𝔼 fun _ => next
  have m : Monotone 𝔽 := monotone_nat_of_le_succ fun n => (spec _ _ le_rfl).1
  have up n : 𝔽 n ≤ ofChain m := le_iSup (fun n => (𝔽 n).field) n
  refine ⟨ofChain m, up 0, fun t ε e => ?_⟩
  obtain ⟨n, near⟩ := (t.eventually_all.2 fun Y _ => eventually_imp_distrib_left.2 fun y => eventually_near m (X := Y) y (half_pos e)).exists
  suffices ∀ᶠ s : Finset {X : L.Sub Unit // D (𝔽 n) X} in atTop, ∀ Y ∈ t, (ofChain m).field Y → ∃ X ∈ s.image (↑), ∃ g, dist Y (perm g X) < ε from
    this.exists.elim fun s h => ⟨_, (spec _ _ (up (n + 1))).2 s, h⟩
  refine t.eventually_all.2 fun Y i => eventually_imp_distrib_left.2 fun y => ?_
  obtain ⟨Y', y', d⟩ := near Y i y
  obtain ⟨g, X, x, d'⟩ := dense _ y' _ (half_pos e)
  filter_upwards [eventually_ge_atTop {⟨X, x⟩}] with s l
  exact ⟨X, Finset.mem_image_of_mem _ (Finset.singleton_subset_iff.1 l), g, by linarith [dist_triangle Y Y' (perm g X)]⟩

end SteinbergRankThree.SmallField
