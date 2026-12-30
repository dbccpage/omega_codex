import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal Topology
open Function Set Filter IsUltrametricDist

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {x y z : P} {r s : ℝ≥0} {R : ℕ}

@[simp] theorem mem_disc_self : z ∈ disc z r := by simp [disc]
theorem disc_mono (h : r ≤ s) : disc z r ⊆ disc z s := fun _ m i => (m i).trans h
theorem disc_symm (h : y ∈ disc z r) : z ∈ disc y r := fun i => by rw [← neg_sub, nnnorm_neg]; exact h i
theorem disc_trans (h : x ∈ disc y r) (k : y ∈ disc z r) : x ∈ disc z r := fun i => by simpa using nnnorm_add_le_of_le (h i) (k i)
theorem disc_eq (h : y ∈ disc z r) : disc y r = disc z r := ext fun _ => ⟨(disc_trans · h), (disc_trans · (disc_symm h))⟩

theorem IsWall.nnnorm_sub_le {σ : Type} [Fintype σ] {a : (σ → Cl) → Cl} (h : IsWall a) {x y : σ → Cl} (l : ∀ i, ‖x i - y i‖₊ ≤ r) :
    ‖a x - a y‖₊ ≤ r := by
  obtain ⟨c, n, e⟩ := h
  simp only [e, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
  exact nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul ..).trans_le
    (mul_le_of_le_one_of_le (show ‖c.2 i‖ ≤ 1 from (norm_le_pi_norm _ i).trans (n ▸ norm_snd_le c)) (l i))

theorem one_le_wall_mul_height {a} (k : a ∈ walls (P := P)) (z : P) : 1 ≤ ‖a (coord z)‖₊ * height z := by
  rw [← inv_le_iff_one_le_mul₀' (nnnorm_pos.2 (wall_ne_zero k z)), ← nnnorm_inv]
  exact le_height (g := fun z => (a (coord z))⁻¹) (.inr ⟨a, k, rfl⟩) z

theorem nnnorm_wall_eq' {x : Var P → Cl} (h : r * height z < 1) (m : ∀ i, ‖x i - coord z i‖₊ ≤ r) {a} (k : a ∈ walls (P := P)) :
    ‖a x‖₊ = ‖a (coord z)‖₊ :=
  nnnorm_eq_of_sub_lt (((Leaf.isWall a k).nnnorm_sub_le m).trans_lt (lt_of_mul_lt_mul_right' (h.trans_le (one_le_wall_mul_height k z))))

theorem exists_mem_disc (h : r * height z < 1) {x : Var P → Cl} (m : ∀ i, ‖x i‖₊ ≤ r) : ∃ y ∈ disc z r, ∀ i, coord y i - coord z i = x i := by
  obtain ⟨y, e⟩ := (exists_coord (coord z + x)).2 fun a k => by
    rw [← nnnorm_ne_zero_iff, nnnorm_wall_eq' h (by simpa) k]; simpa using wall_ne_zero k z
  exact ⟨y, by simpa [disc, e]⟩

theorem exists_coord_eq {x : Var P → Cl} (h : ∀ i, ‖x i - coord z i‖₊ * height z < 1) : ∃ y : P, coord y = x := by
  simp only [← lt_div_iff₀ (height_pos z)] at h
  obtain ⟨y, -, e⟩ := exists_mem_disc ((lt_div_iff₀ (height_pos z)).1 ((pi_nnnorm_lt_iff (by simp)).2 h)) (nnnorm_le_pi_nnnorm (x - coord z))
  exact ⟨y, funext (by simpa using e)⟩

theorem nnnorm_wall_eq (h : r * height z < 1) (m : y ∈ disc z r) {a} (k : a ∈ walls (P := P)) : ‖a (coord y)‖₊ = ‖a (coord z)‖₊ :=
  nnnorm_wall_eq' h m k

theorem radius_lt_one (h : r * height z < 1) : r < 1 := (le_mul_of_one_le_right' (one_le_height z)).trans_lt h

theorem height_eq_of_mem_disc (h : r * height z < 1) (m : y ∈ disc z r) : height y = height z := by
  have l {y z : P} (h : r * height z < 1) (m : y ∈ disc z r) : height y ≤ height z := by
    refine height_le.2 ⟨by simp, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨a, k, rfl⟩)
    · simpa using nnnorm_add_le_of_le ((m i).trans ((radius_lt_one h).le.trans (one_le_height z))) (coord_le_height z i)
    · simpa only [nnnorm_inv, nnnorm_wall_eq h m k] using le_height (.inr ⟨a, k, rfl⟩) z
  exact (l h m).antisymm (l ((mul_le_mul_right (l h m) _).trans_lt h) (disc_symm m))

theorem mul_height_lt (m : z ∈ region P R) (h : r * ℓ ^ R < 1) : r * height z < 1 := (mul_le_mul_right (mem_region_iff_height.1 m) _).trans_lt h

theorem disc_subset_region (m : z ∈ region P R) (h : r * height z < 1) : disc z r ⊆ region P R := fun y k => by
  rwa [mem_region_iff_height, height_eq_of_mem_disc h k, ← mem_region_iff_height]

theorem exists_radius (z : P) : ∃ r > 0, r * height z < 1 := by simpa only [mul_comm] using exists_pos_mul_lt one_pos (height z)

theorem poly_ext (z : P) (h : 0 < r) {p q : MvPolynomial (Var P) Cl} (e : ∀ y ∈ disc z r, p.eval (coord y) = q.eval (coord y)) : p = q := by
  obtain ⟨s, k, l⟩ := exists_radius z
  refine MvPolynomial.funext_set (fun i => Metric.closedBall (coord z i) ↑(r ⊓ s))
    (fun i => infinite_of_mem_nhds _ (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.2 (lt_min h k)))) fun x m => ?_
  have m (i) : ‖x i - coord z i‖₊ ≤ r ⊓ s := mem_closedBall_iff_norm.1 (m i trivial)
  obtain ⟨y, rfl⟩ := exists_coord_eq fun i => (mul_le_mul_left ((m i).trans inf_le_right) _).trans_lt l
  exact e y fun i => (m i).trans inf_le_left

theorem not_finite_cl : ¬ Module.Finite ℚ_[ℓ] Cl := fun _ => by
  have := FiniteDimensional.proper ℚ_[ℓ] Cl
  obtain ⟨t, m, h⟩ := (Metric.isCompact_of_isClosed_isBounded (isClosed_ball (0 : Cl) 1) Metric.isBounded_ball).exists_isMaxOn
    ⟨0, by simp⟩ continuous_nnnorm.continuousOn
  obtain ⟨u, a, b⟩ := exists_nnnorm_between (show ‖t‖₊ < 1 from mem_ball_zero_iff.1 m)
  exact a.not_ge (h (mem_ball_zero_iff.2 b))

theorem denseRange_coord : DenseRange (coord : P → _) := fun x => by
  obtain ⟨𝕜, m⟩ := Coef.exists_subset (finite_range x)
  let K : Submodule ℚ_[ℓ] Cl := 𝕜.field.toSubalgebra.toSubmodule
  have : Module.Finite ℚ_[ℓ] K := 𝕜.finite
  let b := Module.Basis.ofVectorSpace ℚ_[ℓ] (Cl ⧸ K)
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℚ_[ℓ] (Cl ⧸ K)) :=
    ⟨fun _ => have := Module.Finite.of_basis b; not_finite_cl (.of_submodule_quotient K)⟩
  obtain ⟨v, i⟩ : ∃ v : Var P → Cl ⧸ K, LinearIndependent ℚ_[ℓ] v :=
    ⟨_, b.linearIndependent.comp _ ((Infinite.natEmbedding _).injective.comp (exists_injective_nat (Var P)).choose_spec)⟩
  obtain ⟨u, rfl⟩ := K.mkQ_surjective.comp_left v
  have c : Continuous fun t : ℚ_[ℓ] => x + t • u := by fun_prop
  refine mem_closure_of_tendsto (b := 𝓝[≠] 0) ((c.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t (n : t ≠ 0) => (exists_coord _).2 fun a k z => ?_)
  have m : K.mkQ (a x) = 0 := (Submodule.Quotient.mk_eq_zero K).2 ((Leaf.isWall a k).mem (𝕜 := 𝕜) fun i => m ⟨i, rfl⟩)
  obtain ⟨c, o, e⟩ := Leaf.isWall a k
  have f : a (x + t • u) = a x + ∑ i, (c.2 i * t) • u i := by simp [e, Finset.sum_add_distrib, add_assoc, mul_smul]
  have g := congrArg K.mkQ (f.symm.trans z)
  simp only [map_add, m, zero_add, map_sum, map_smul, map_zero] at g
  have g : c.2 = 0 := funext (by simpa [n] using Fintype.linearIndependent_iff.1 i _ g)
  have z : c.1 = 0 := by simpa [e, g] using z
  simp [Prod.norm_def, g, z] at o

theorem Leaf.nonempty : Nonempty P := denseRange_coord.nonempty

end SteinbergRankThree.Half
