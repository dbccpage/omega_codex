import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.StabilityCondition
import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.ImageConvergence

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Real ZeroObject

private theorem exists_flat {α : Type*} [Nonempty α] (R : α → α → Prop) (ρ : α → ℝ) (refl : ∀ x, R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) (mono : ∀ x y, R x y → ρ x ≤ ρ y) {c : ℝ} (bdd : ∀ x, ρ x ≤ c)
    (seq : ∀ x : ℕ → α, (∀ n, R (x n) (x (n + 1))) → ∃ y, ∀ n, R (x n) y) : ∃ x, ∀ y, R x y → ρ y ≤ ρ x := by
  have step (n : ℕ) x : ∃ x', R x x' ∧ ∀ y, R x y → ρ y ≤ ρ x' + 1 / (n + 1) := by
    obtain ⟨_, ⟨x', h, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := ρ '' {y | R x y}) ⟨_, x, refl x, rfl⟩ (sub_lt_self _ n.one_div_pos_of_nat)
    exact ⟨x', h, fun y k => by linarith [le_csSup (s := ρ '' {y | R x y}) ⟨c, Set.forall_mem_image.2 fun _ _ => bdd _⟩ ⟨y, k, rfl⟩]⟩
  choose next h k using step
  let x (n : ℕ) : α := n.rec (Classical.arbitrary α) next
  obtain ⟨y, hy⟩ := seq x fun _ => h ..
  refine ⟨y, fun z hz => le_of_forall_pos_le_add fun ε e => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt e
  exact (k n _ z (trans _ _ _ (hy n) hz)).trans (add_le_add (mono _ _ (hy (n + 1))) hn.le)

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [HasCoproducts.{0} D] [HasProductsOfShape ℕ D] [Sized D] {σ : Stability (FinPart D)}

theorem reflective (h : σ.Spacious) : Reflective σ := by
  intro θ Y H closed
  have cone {J J' : FinPart D} {j : J ⟶ Y} {j' : J' ⟶ Y} (i : σ.Into θ j) (i' : σ.Into θ j') (b : σ.below (θ + 5 / 2) J)
      (b' : σ.below (θ + 5 / 2) J') {f} (e : f ≫ j' = j) : ConeLE σ.mass f (5 * (σ.proj (θ + 5 / 4) J' - σ.proj (θ + 5 / 4) J)) ∧
        σ.proj (θ + 5 / 4) J ≤ σ.proj (θ + 5 / 4) J' := by
    obtain ⟨_, _, t, a⟩ := i
    obtain ⟨_, _, t', a'⟩ := i'
    obtain ⟨C, g, s⟩ := IsTri.cone f
    obtain ⟨_, _, o, -⟩ := s.exists_octahedron t' (e ▸ t)
    have := σ.mass_mul_cos_le (θ := θ + 5 / 4) (w := 5 / 4) ⟨(o.isExt.above₁ a a').mono, (s.isExt.below₃ b b').mono⟩ (by angles)
    grw [← one_sub_sq_div_two_le_cos] at this
    · refine ⟨⟨C, g, s, ?_⟩, ?_⟩ <;> linarith [σ.proj_additive (θ + 5 / 4) s.isExt, σ.mass_nonneg C]
    · simp
  let α := {x : Σ J, J ⟶ Y // Rel σ θ H x.2 ∧ σ.Into θ x.2 ∧ σ.below (θ + 5 / 2) x.1}
  have step (x y : α) {f} (e : f ≫ y.1.2 = x.1.2) := cone x.2.2.1 y.2.2.1 x.2.2.2 y.2.2.2 e
  have grow {A} {ρ : A ⟶ Y} (b : σ.below (θ + 5 / 2) A) (m : Rel σ θ H ρ) : ∃ (x : α) (u : _), u ≫ x.1.2 = ρ := by
    obtain ⟨C, g, c⟩ := IsTri.cone ρ
    obtain ⟨J, j, d⟩ := IsTri.cocone (g ≫ σ.hiπ θ C)
    obtain ⟨u, _, o, e, -⟩ := c.octahedral_cocone (σ.isTri θ C) d
    refine ⟨⟨⟨J, j⟩, fun Z φ z k => ?_, ⟨_, _, d, σ.above_hi ..⟩, o.isExt.below₂ b (σ.below_lo ..).mono⟩, u, e⟩
    obtain ⟨v, w⟩ := o.desc (j ≫ φ) (by rw [reassoc_of% e, m Z φ z k])
    rw [← w, (σ.below_lo ..).perp z le_rfl v, comp_zero]
  have : Nonempty α := ⟨(grow (ρ := 0) (.zero (isZero_zero _)) fun _ _ _ _ => zero_comp).choose⟩
  have bdd (x : α) := (cone x.2.2.1 ⟨_, _, σ.isTri .., (σ.above_hi (θ + 5 / 2) Y).mono⟩ x.2.2.2 (σ.below_lo ..) (x.2.2.2.lift_ι _)).2
  obtain ⟨x, max⟩ := exists_flat (fun x y : α => ∃ f, f ≫ y.1.2 = x.1.2) (fun x => σ.proj (θ + 5 / 4) x.1.1) (fun _ => ⟨𝟙 _, by simp⟩)
    (fun _ _ _ ⟨f, e⟩ ⟨g, e'⟩ => ⟨f ≫ g, by simp [e, e']⟩) (fun x y ⟨_, e⟩ => (step x y e).2) bdd fun x k => by
      choose f e using k
      obtain ⟨L, g, t⟩ := exists_isHocolim (A := fun n => (x n).1.1.obj) fun n => (f n).hom
      obtain ⟨y, hy⟩ := t.desc (fun n => (x n).1.2.hom) fun n => by simp [← e n]
      obtain ⟨a, ha⟩ := σ.exists_above Y
      have fin : isFin D L := by
        refine h.isFin_colimit (fun n => (x n).1.1) f ⟨min a θ, _, fun n => ⟨?_, (x n).2.2.2⟩⟩ (Summable.mul_left 5 ?_) (fun n => (step _ _ (e n)).1) t
        · obtain ⟨_, _, t, k⟩ := (x n).2.2.1
          exact t.isExt.above₁ (ha.mono (min_le_left ..)) (k.mono (min_le_right a θ))
        · refine summable_of_sum_range_le (c := σ.proj (θ + 5 / 4) (σ.lo (θ + 5 / 2) Y) - σ.proj (θ + 5 / 4) (x 0).1.1)
            (fun n => sub_nonneg.2 (step _ _ (e n)).2) fun n => ?_
          rw [Finset.sum_range_sub fun n => σ.proj _ (x n).1.1]; linarith [bdd (x n)]
      have low : σ.Lower (θ + 5 / 2) (∐ fun n => (x n).1.1.obj) := .sigma fun n => (x n).2.2.2.lower
      obtain ⟨z, u, w⟩ := grow (A := ⟨L, fin⟩) (ρ := ObjectProperty.homMk y) (Lower.below (.cone (IsTri.isExt t) low low)) fun Z φ z k =>
        ObjectProperty.hom_ext _ <| IsTri.cancel_right t ((low.shift_one (θ := θ)).perp z.upper) <| by
          ext n; simpa [reassoc_of% hy] using congr($((x n).2.1 Z φ z k).hom)
      exact ⟨z, fun n => ⟨ObjectProperty.homMk (Y := ⟨L, fin⟩) (g n) ≫ u, by rw [Category.assoc, w]; ext; simp [hy]⟩⟩
  obtain ⟨Q, p, t, q⟩ := x.2.2.1
  refine ⟨_, Q, _, p, t, x.2.2.2, q, closed Q p q fun A ρ b m => ?_, x.2.1⟩
  obtain ⟨z, u, e⟩ := grow (ρ := biprod.desc x.1.2 ρ) (x.2.2.2.biprod b) fun Z φ z k =>
    biprod.hom_ext' _ _ (by simpa using x.2.1 Z φ z k) (by simpa using m Z φ z k)
  have e₁ : (biprod.inl ≫ u) ≫ z.1.2 = x.1.2 := by simp [e]
  obtain ⟨C, _, c, m⟩ := (step x z e₁).1
  have := c.isIso_left.2 (σ.isZero_of_mass (by linarith [max z ⟨_, e₁⟩]))
  have : z.1.2 ≫ p = 0 := zero_of_epi_comp (biprod.inl ≫ u) (by rw [← Category.assoc, e₁, t.zero])
  simpa [this] using (biprod.inr ≫= e =≫ p).symm

end SteinbergForms.Lifting
