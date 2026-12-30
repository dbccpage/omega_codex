import Gln.GaussianModel.Varieties.Tate.ConjugateCycles
import Gln.GaussianModel.Varieties.PointCounts.IntegralModel

noncomputable section

namespace GaussianVarieties.Tate
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Statement
open MvPolynomial (eval mapEquiv map_eval)
open scoped Classical

theorem move_mul {S : Blocks} (σ τ : Qbar ≃+* Qbar) (m : S.Mark) : (m.move τ 1).move σ 1 = m.move (σ * τ : _ ≃+* _) 1 := funext fun i => by
  by_cases h : S.moving i <;> simp [Blocks.Mark.move, h, Set.image_image, MvPolynomial.map_map]
  exact fun _ _ _ => rfl

theorem move_one {S : Blocks} (m : S.Mark) : m.move (1 : Qbar ≃+* Qbar) 1 = m := funext fun i => by
  simp [Blocks.Mark.move, show ((1 : Qbar ≃+* Qbar) : Qbar →+* Qbar) = .id _ from rfl, MvPolynomial.map_id]

variable {X : Factor}

theorem move_vanishing (σ : Qbar ≃+* Qbar) (x : X.points Qbar) (c) :
    (vanishing {x} c).move σ 1 = fun _ => [({f | (∃ n, f.IsHomogeneous n) ∧ eval (σ ∘ x.1.rep) f = 0}, c)] := funext fun _ => by
  refine congr([($(Set.ext ((mapEquiv X.Var σ).surjective.forall.2 fun f => (mapEquiv X.Var σ).injective.mem_set_image.trans ?_)), $(one_mul c))])
  refine .and (exists_congr fun n => ⟨(·.map _), .of_map σ.injective⟩) ?_
  rw [show eval (σ ∘ x.1.rep) (mapEquiv _ σ f) = σ (eval x.1.rep f) from (map_eval (σ : Qbar →+* Qbar) ..).symm]; simp

theorem exists_move_vanishing (σ : Qbar ≃+* Qbar) (x : X.points Qbar) (c) : ∃ y, (vanishing {x} c).move σ 1 = vanishing {y} c := by
  have n : σ ∘ x.1.rep ≠ 0 := by simpa [funext_iff] using x.1.rep_nonzero
  refine ⟨⟨.mk Qbar _ n, Count.mem_points (σ : Qbar →+* Qbar) x.2 n⟩, ?_⟩
  rw [move_vanishing]
  refine funext fun _ => congrArg (fun s => [(s, c)]) (Set.ext fun f => and_congr_right fun h => ?_)
  simpa using (Count.aeval_rep h n).symm

variable {F R K G : Type} [OpField F] [OpField R] [OpField K] [Algebra Qbar R] [Algebra Qbar F] {γ : Germs F R} {T : OfCycles γ}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {φ : K →ₒ F} {ρ : OpAction G F} {σ : G →* Qbar ≃+* Qbar}

omit [OpField F] [Algebra Qbar F] [IsTopologicalGroup G] in
theorem exists_index {α : Type} {W : Problem X.blocks F α} (c : W.Countable) (lc : ∀ w ∈ W, IsLocallyConstant fun g => w.1.move (σ g) 1) :
    ∃ (J : Type) (_ : Countable J) (n m : J → X.blocks.Mark) (f : J → α → F) (mv : G → J → J), family n f = W ∧ (∀ h, (mv h).Surjective) ∧
      (∀ h j, n (mv h j) = n j ∧ f (mv h j) = f j ∧ m (mv h j) = (m j).move (σ h) 1) ∧ ∀ j, ∃ g, (n j).move (σ g) 1 = m j := by
  have := c.to_subtype
  have (w : W) := (lc _ w.2).range_finite.to_subtype
  exact ⟨Σ w : W, Set.range fun g => w.1.1.move (σ g) 1, inferInstance, (·.1.1.1), (·.2.1), (·.1.1.2),
    fun h j => ⟨j.1, j.2.1.move (σ h) 1, by obtain ⟨g, e⟩ := j.2.2; exact ⟨h * g, by simp only [← e, move_mul, map_mul]⟩⟩,
    (Set.range_subset_iff.2 (·.1.2)).antisymm fun w m => ⟨⟨⟨w, m⟩, _, 1, rfl⟩, rfl⟩,
    fun h ⟨w, _, g, e⟩ => ⟨⟨w, _, h⁻¹ * g, rfl⟩, Sigma.subtype_ext rfl (by simp only [← e, move_mul, ← map_mul, mul_inv_cancel_left])⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, (·.2.2)⟩

theorem CoordinatesAreTests.exists_fixed (test : CoordinatesAreTests T X) (o : ρ.Over φ) (faith : ρ.Faithful) (lc : ∀ x, IsLocallyConstant (σ · x)) (ℓ : Module.Dual ℂ (T.H X))
    (W : Cycle γ X) (pt : AtPoints W.problem) (dim : ∀ g (V : Problem X.blocks F W.α), ∀ a ≥ 1, γ.dim (V.move (σ g) 1 (ρ g)) a = γ.dim V a)
    (reg : ∀ V : Problem X.blocks F W.α, γ.IsCycle V → ∀ᶠ a in atTop, ∀ g, γ.defect (V.move (σ g) 1 (ρ g)) a = 0)
    (inv : ∀ g (V : Cycle γ X), ℓ (T.cl (V.problem.move (σ g) 1 (ρ g))) = ℓ (T.cl V.problem)) :
    ∃ V : Cycle γ X, AtPoints V.problem ∧ (∀ g, V.problem.move (σ g) 1 (ρ g) = V.problem) ∧ (ℓ (T.cl V.problem)).re = (ℓ (T.cl W.problem)).re := by
  have zero (g) : (Blocks.Mark.zero (S := X.blocks)).move (σ g) 1 = .zero := funext fun _ => by simp [Blocks.Mark.move, Blocks.Mark.zero]
  replace lc (w) (h : w ∈ W.problem) : IsLocallyConstant fun g => w.1.move (σ g) 1 := by
    obtain e | ⟨x, c, e⟩ := pt _ h <;> simp only [e, zero, move_vanishing]
    · exact .const _
    exact (IsLocallyConstant.iff_eventually_eq _).2 fun g => (eventually_all.2 fun j => (lc (x.1.rep j)).eventually_eq g).mono fun h e => by simp only [Function.comp_def, e]
  obtain ⟨J, _, n, m, f, mv, eW, onto, hm, orbit⟩ := exists_index W.countable lc
  obtain ⟨c, -, off⟩ := (Lies.of_fixed (x := (0 : F)) smul_zero).exists_copy (mixes T ℓ).choose_spec.1 (Nominal.lies f)
  obtain ⟨A, sub, count, off⟩ := off.exists_countable
  obtain ⟨θ, u, hθ⟩ : ∃ θ : F, IsUnit θ ∧ ∀ j a, θ * (c • f) j a = f j a * θ := by
    obtain ⟨s, h⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : J × W.α => c • f p.1 p.2)
    obtain ⟨θ, u, -, e⟩ := OpField.swaps c⁻¹ ∅ s (by simp) (by simp)
    exact ⟨θ, u, fun j a => have ⟨n, h⟩ := h ⟨(j, a), rfl⟩; by simpa [h] using e n⟩
  replace hm (h j) := (hm h j).imp_right (And.imp_left fun e => show (c • f) (mv h j) = (c • f) j from congrArg (c • ·) e)
  generalize c • f = f' at off hθ hm
  let x (g j a) : F := if (n j).move (σ g) 1 = m j then ρ g (f' j a) else 0
  have cancel (h) (m : X.blocks.Mark) : (m.move (σ h) 1).move (σ h⁻¹) 1 = m := by rw [move_mul, map_inv, inv_mul_cancel, move_one]
  have hx (h g j a) : ρ h (x g j a) = x (h * g) (mv h j) a := by
    simp only [x, hm, map_mul, ← move_mul, (Function.LeftInverse.injective (cancel h)).eq_iff, apply_ite (ρ h), ρ.mul_apply, map_zero]
  have x1 : x 1 = fun j a => if n j = m j then f' j a else 0 := by simp only [x, map_one, move_one, ρ.one_apply]
  have cont : Continuous x := continuous_pi fun j => continuous_pi fun a =>
    .if (by simp [((lc _ (eW.le ⟨j, rfl⟩)).isClopen_fiber _).frontier_eq]) (ρ.continuous _) continuous_const
  have lies (g j a) : Lies A (x g j a) := ((off.apply j).apply a).of fun k h => by simp only [x, smul_ite, smul_zero, ← map_smul (ρ g), h]
  clear_value x
  have move (h) {y z : J → W.α → F} (e : ∀ j a, ρ h (y j a) = z (mv h j) a) : (family m y).move (σ h) 1 (ρ h) = family m z := by
    rw [Problem.move, ← Set.range_comp, family, ← (onto h).range_comp fun j => (m j, z j)]
    simp only [Function.comp_def, Prod.map, hm, e]
  have le : family n f' ⊆ family m (x 1) := Set.range_subset_iff.2 fun j => by
    obtain ⟨g, e⟩ := orbit j
    exact ⟨mv g⁻¹ j, by simp only [x1, hm, ← e, cancel, ite_true]⟩
  have mul (y : J → W.α → F) (θ : F) (a) := dim_multiples γ (a := a) n (m' := m) y (θ := fun j => if n j = m j then θ else 0) fun j => (em _).symm.imp_left (ite_eq_right ·)
  have D (a) : γ.dim (family m (x 1)) a = γ.dim (family n f') a := by rw [← Set.union_eq_right.2 le, ← mul f' 1, x1]; simp only [mul_boole]
  have cyc (a) (h : γ.defect W.problem a = 0) : γ.defect (family m (x 1)) a = 0 := by
    simpa [D, ← (adds_defect n γ a).conj u hθ, eW, h] using γ.abs_defect_sub (a := a) le
  have val : (ℓ (T.cl W.problem)).re = (ℓ (T.cl (family m (x 1)))).re := by
    obtain ⟨a₀, r⟩ := eventually_atTop.1 W.isCycle
    obtain ⟨μ, grid, C, t, l, H⟩ := test ℓ a₀
    refine eq_of_abs_sub_nonpos ((test_sub t (H _ _ r) (H _ _ fun a l => cyc a (r a l)) (fun a k => ⟨r a (l a k), cyc a (r a (l a k))⟩) u).trans_eq
      (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)))
    rw [D, ← (adds_dim n γ a).conj u hθ, ← eW, show Problem.comap _ _ = family m fun j b => f j b * if n j = m j then θ else 0 by
      simp only [Problem.comap, ← Set.range_comp, Function.comp_def, Prod.map, funext (Matrix.mulVec_diagonal (fun _ : W.α => θ) _), x1, mul_ite, mul_zero, hθ, id_eq], mul]
    ring
  obtain ⟨a₀, r⟩ := eventually_atTop.1 ((reg _ (W.isCycle.mono cyc)).and (eventually_ge_atTop 1))
  have conj (g) := move g (hx g 1)
  simp only [mul_one] at conj
  obtain ⟨z, cy, v, e⟩ := test.exists_integral o faith ℓ m cont count (fun g j a => (lies g j a).mono (Set.subset_inter .rfl sub))
    (D := γ.dim (family m (x 1))) (b := (ℓ (T.cl W.problem)).re) (fun g a (l : a₀ ≤ a) => by rw [← conj g]; exact ⟨(r a l).1 g, dim g _ a (r a l).2⟩)
    fun g => by rw [← conj g, val, inv g ⟨_, Set.countable_range _, W.isCycle.mono cyc⟩]
  refine ⟨⟨_, Set.countable_range _, cy⟩, Set.forall_mem_range.2 fun j => ?_, fun h => move h fun j a => e _ _ _ _ (hx h · j a), v⟩
  obtain ⟨g, k⟩ := orbit j
  simp only [← k]
  exact (pt _ (eW.le ⟨j, rfl⟩)).imp (fun e => (congrArg _ e).trans (zero g)) fun ⟨x, c, e⟩ => (exists_move_vanishing (σ g) x c).imp fun y h => ⟨c, (congrArg _ e).trans h⟩

end GaussianVarieties.Tate
