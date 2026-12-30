import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls

variable {K : Lin} {P ι : Type} [Finite ι] (w : Weight P) {Λ t : ℝ} {R S : Set Site}

namespace Weight
section
variable [Ranked K] {N X : K.Sub ι} {A A' : P → K.Sub ι}

@[fun_prop] theorem continuous_hull_source (Λ : ℝ) (A : P → K.Sub ι) : Continuous (w.hull Λ · A) :=
  (LipschitzWith.of_le_add fun X Y => by grw [w.hull_le_add_excess Λ X Y A, excess_le_dist₂]).continuous

theorem hull_sub_le_of_kernel (i : X ≤ N) (a : ∀ z, A z ≤ A' z) (l : 0 ≤ Λ := by positivity) : w.hull Λ N A' - w.hull Λ X A' ≤ w.hull Λ N A - w.hull Λ X A := by
  have := w.hull_submodular N X A A' l
  simp only [sup_eq_left.2 i, inf_eq_right.2 i, sup_eq_right.2 (a _), inf_eq_left.2 (a _)] at this; linarith

end

variable [Tensor K] {N V F Y M : K.Sub Unit} {A A' : P → K.Sub Unit}

structure IsPetridis (R : Set Site) (Λ t : ℝ) (N V : K.Sub Unit) (A : P → K.Sub Unit) (F : K.Sub Unit) : Prop where
  countable : R.Countable
  on_factor : On R V
  le : F ≤ N
  off : On Rᶜ F
  min {Y : K.Sub Unit} : Y ≤ N → On Rᶜ Y → w.hull Λ (F ⊓ V) A - t * rk F ≤ w.hull Λ (Y ⊓ V) A - t * rk Y

variable [Complete K] [HasLim A]

theorem exists_isPetridis (t : ℝ) (c : R.Countable) (o : On R V) (n : On S N) (a : ∀ z, On (S ∪ R) (A z)) (l : 0 ≤ Λ := by positivity) :
    ∃ F, w.IsPetridis R Λ t N V A F ∧ On S F := by
  have s : Supermodular (fun X => X ≤ N ∧ On Rᶜ X) fun X => t * rk X - w.hull Λ (X ⊓ V) A :=
    { nonempty := ⟨⊥, bot_le, Class.bot _⟩
      sup x y := ⟨sup_le x.1 y.1, Class.sup _ x.2 y.2⟩
      inf x y := ⟨inf_le_left.trans x.1, Class.inf _ x.2 y.2⟩
      add_le {X Y} x y := by
        have := w.hull_submodular (X ⊓ V) (Y ⊓ V) A A l
        simp only [sup_idem, inf_idem] at this
        rw [← (On.indep_compl o x.2).symm.sup_inf (On.indep_compl o y.2).symm, ← inf_inf_distrib_right] at this
        linear_combination this - t * rk_sup_add_inf X Y
      closed _ := ((isClosed_le continuous_id continuous_const).inter (On.closed _ Unit)).inter
        (isClosed_le continuous_const ((continuous_rk.const_mul t).sub ((w.continuous_hull_source Λ A).comp (continuous_id.inf continuous_const))))
      bounded := (show Bdd fun X => t * rk X - w.hull Λ (X ⊓ V) A by fun_prop).imp fun _ h X _ => (le_abs_self _).trans (h X) }
  have g := s.greatest
  refine ⟨_, ⟨c, o, g.mem.1, g.mem.2, fun a b => by linarith [g.le ⟨a, b⟩]⟩, ?_⟩
  obtain ⟨T, u, d, n, a⟩ := exists_countable_sites (On.inl n) a
  refine On.mono (On.inter g.mem.2 (s.on_greatestMax (d.union c) fun g f X x => ⟨⟨?_, ?_⟩, ?_⟩)) (by sites)
  · rw [← On.fixed (On.inl n) f]; simp [x.1]
  · rw [← Site.image_of_fix (S := R) fun s m => f s (.inr m), ← g.image_compl]; exact On.image x.2 g
  · rw [← w.hull_perm g]; simp [On.fixed (On.inl (a _)) f, On.fixed (On.inr o) f]

variable {w} [IsRich K]

theorem IsPetridis.hull_le (p : w.IsPetridis R Λ t N V A F) (sub : R ⊆ S) (f : On S F) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (i : Y ≤ F ⊓ M) (y : On Rᶜ Y)
    (le : ∀ z, A z ≤ A' z) (l : 0 ≤ Λ := by positivity) : w.hull Λ (F ⊓ M ⊓ V) A' ≤ w.hull Λ (Y ⊓ V) A' + t * exc (F ⊓ M) Y := by
  obtain rfl | z := eq_bot_or_bot_lt M
  · simp [show Y = ⊥ by simpa using i]
  have o := p.on_factor
  have off := p.off
  obtain ⟨T, s, c, f', a'⟩ := exists_countable_sites f a
  obtain ⟨U, s', u, m'⟩ := On.exists_countable m
  obtain ⟨J, j⟩ : ∃ J, w.IsMinimiser Λ (Y ⊓ V) A J := ⟨_, w.isMinimiser Λ _ A⟩
  obtain ⟨W, c', y', j'⟩ := Sys.exists_sites Y J
  obtain ⟨e, d⟩ := exists_cancel z u (Class.bot _) m' ((c.union p.countable).union c')
  have r : 0 < rk M := by simpa [rk_bot] using e.pos
  have down {X Z : K.Sub Unit} (x : On e.newᶜ X) (z : On e.newᶜ Z) : exc (e.down X) (e.down Z) * rk M ≤ exc X Z := by
    simpa [rk_bot, le_div_iff₀ r] using e.excess_down_le x z
  have e₁ : rk (e.down Y) * rk M = rk Y := by rw [e.rk_down (by sites)]; simp [pow_unit, rk_bot, r.ne', i.trans inf_le_right]
  have e₂ := down (X := Y ⊓ V) (Z := J) (by sites) (by sites)
  rw [e.down_inf_off (by sites) (by simp [pow_unit])] at e₂
  have e₃ : w.share A (e.down J) * rk M ≤ w.share A J := (w.mul_const ..).ge.trans <| w.mono fun z => by
    have := a' z
    simpa only [e.down_off (Y := A z) (by sites)] using down (X := J) (Z := A z) (by sites) (by sites)
  have k := p.min (Y := e.down Y) (((e.down_mono (i.trans inf_le_left)).trans_eq (e.down_off (by sites))).trans p.le) (by sites)
  grw [w.hull_le Λ (e.down Y ⊓ V) A (e.down J)] at k
  have h := w.hull_sub_le_of_kernel (inf_le_inf_right V i) le l
  rw [inf_right_comm, w.hull_inf_const (Class.inf _ f (On.mono o sub)) a m, ← j.eq] at h
  rw [excess_of_ge₂ i, (On.indep_compl f m).rk_inf, inf_right_comm]
  linear_combination h + rk M * k + e₂ + Λ * e₃ - t * e₁

end Weight

variable [Tensor K] in
theorem Samp.IsSub.exists_off {Y : Samp K P} {N : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A] (h : Y.IsSub (sampledSystem₂ N A)) (c : R.Countable) (n : On Rᶜ N)
    (a : ∀ z, On Rᶜ (A z)) : ∃ J ≤ N, On Rᶜ J ∧ sampledSystem₂ J A = Y := by
  obtain ⟨J, i, rfl⟩ := Samp.isSub_iff.1 h
  obtain ⟨T, s, t, n, a⟩ := exists_countable_sites n a
  obtain ⟨g, U, f, -, -, d, o⟩ := exists_perm_fresh t c J
  exact ⟨perm g J, by rw [← On.fixed n f]; simpa, by sites, by simpa only [On.fixed (a _) f] using sampled_perm g J A⟩

variable [Tensor K] [Complete K] [IsRich K] in
theorem Samp.exists_petridis (X V : Samp K P) (t : ℝ) (l : 0 ≤ Λ := by positivity) : ∃ F : Samp K P, F.IsSub X ∧
    (∀ Y : Samp K P, Y.IsSub X → (F * V).hull w Λ - t * F.size ≤ (Y * V).hull w Λ - t * Y.size) ∧
    ∀ M Y : Samp K P, Y.IsSub (F * M) → (F * M * V).hull w Λ ≤ (Y * V).hull w Λ + t * ((F * M).size - Y.size) := by
  obtain ⟨N, A, S, s, -, n, a, -, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨V, B, R, c, d, v, b, -, rfl⟩ := V.exists_off s
  have := HasLim.of_on s a; have := HasLim.of_on c b
  have ab z : On (S ∪ R) (A z ⊔ B z) := Class.sup _ (On.inl (a z)) (On.inr (b z))
  have a' z := On.compl (a z) d.symm
  have mul {J A} [HasLim A] (j : On Rᶜ J) (a : ∀ z, On Rᶜ (A z)) := sampled_mul_of_disjoint (A := A) disjoint_compl_left j a v b
  obtain ⟨F, p, f⟩ := w.exists_isPetridis t c v n ab l
  refine ⟨sampledSystem₂ F A, isSub_sampled_of_le p.le, fun Y h => ?_, fun M Y => ?_⟩
  · obtain ⟨J, i, j, rfl⟩ := h.exists_off c (On.compl n d.symm) a'
    simpa only [mul j a', mul p.off a', hull_sampled _ _ w l, size_sampled] using p.min i j
  obtain ⟨M, C, U, u, e, m, o, -, rfl⟩ := M.exists_off (s.union c)
  have := HasLim.of_on u o
  rw [sampled_mul_of_disjoint e (On.inl f) (On.inl <| a ·) m o]
  intro h
  have fm : On Rᶜ (F ⊓ M) := by sites
  have ac z : On Rᶜ (A z ⊔ C z) := Class.sup _ (a' z) (On.compl (o z) (e.mono_left Set.subset_union_right))
  obtain ⟨J, i, j, rfl⟩ := h.exists_off c fm ac
  simpa only [mul j ac, mul fm ac, hull_sampled _ _ w l, size_sampled, excess_of_ge₂ i] using
    p.hull_le (A' := fun z => A z ⊔ C z ⊔ B z) Set.subset_union_right (On.inl f) ab (On.compl m e) i j (fun z => sup_le_sup_right le_sup_left _) l

end RankTwoForms
