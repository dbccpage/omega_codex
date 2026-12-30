import Gln.GaussianModel.TensorProducts.FibreProduct.Limits
import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.Main

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Finset Product

attribute [local instance] ratField

variable {I : Type} [Fintype I]

namespace Product

section
variable [DecidableEq I] {M P : Type} [CommMonoid M] [Divisors P]

theorem prod_erase_none (g : Option I → M) : ∏ j ∈ univ.erase none, g j = ∏ i, g (some i) := by
  simp [← filter_ne', prod_filter, Fintype.prod_option]

theorem prod_erase_some (g : Option I → M) (i) : ∏ j ∈ univ.erase (some i), g j = g none * ∏ j ∈ univ.erase i, g (some j) := by
  simp [← filter_ne', prod_filter, Fintype.prod_option]

variable {r : Option I → ℕ} [∀ j, NeZero (r j)] {𝓕 : Parts r P} {δ : Cls P →ₗ[ℂ] ℂ} {K : ℂ} (f : 𝓕.Formula δ K) (one : r none = 1)
  {v : ∀ i, Fin (2 * (r (some i) - 1)) → 𝓕.Q (some i) → ℝ} (d : ∀ i a, IsDivisor (v i a))
include one d

theorem exists_fibres : ∃ y : ∀ j, Cls (𝓕.Q j), (∀ j, y j ∈ grade _ (2 * (r j - 1))) ∧ y none = 1 ∧ ∀ i, 𝓕.pull _ (y (some i)) = ∏ a, cl (lift (𝓕.c _) (v i a)) ∧
    factorDegree (legs _ * y (some i)) = num (cls (Limit.z (P := 𝓕.Q (some i))) * cls (Limit.z' (P := 𝓕.Q (some i))) * ∏ a, cls (v i a)) := by
  refine ⟨fun | none => 1 | some i => ∏ a, cl (v i a), ?_, rfl, fun i => ⟨by simp [Parts.pull_cl], ?_⟩⟩
  · rintro (_ | i)
    · simpa [one] using one_mem_grade
    · simpa using prod_mem_grade (s := univ) fun a _ => d i a
  simp only [factorDegree_apply, legs, map_mul, map_prod, toClass_cl (d _ _), toClass_cl (isConvex_z (P := 𝓕.Q (some i))).isDivisor,
    toClass_cl (isConvex_z' (P := 𝓕.Q (some i))).isDivisor]

include f

theorem Parts.Formula.base_eq {A : 𝓕.Q none → ℝ} (a : IsDivisor A) :
    δ (cl (fun p => (𝓕.c none p).z) * cl (lift (𝓕.c none) A) * ∏ i, ∏ a, cl (lift (𝓕.c _) (v i a))) = K * factorDegree (cl Limit.z * cl A) *
      ∏ i, num (cls (Limit.z (P := 𝓕.Q (some i))) * cls (Limit.z' (P := 𝓕.Q (some i))) * ∏ a, cls (v i a)) := by
  obtain ⟨y, m, -, e⟩ := exists_fibres one d
  have x := mul_mem_grade (cl_mem_grade (isConvex_z (P := 𝓕.Q none)).isDivisor) (cl_mem_grade a)
  rw [show 1 + 1 = 2 * r none by omega] at x
  have := f x m
  rw [prod_erase_none, prod_erase_none] at this
  simpa only [e, map_mul (𝓕.pull _), Parts.pull_cl, (𝓕.factor none).lift_z] using this

theorem Parts.Formula.single_eq {j} {u : Fin (2 * r (some j)) → 𝓕.Q (some j) → ℝ} (a : ∀ a, IsDivisor (u a)) :
    δ ((∏ a, cl (lift (𝓕.c _) (u a))) * ∏ i ∈ univ.erase j, ∏ a, cl (lift (𝓕.c _) (v i a))) = K * factorDegree (legs (𝓕.Q none)) * num (∏ a, cls (u a)) *
      ∏ i ∈ univ.erase j, num (cls (Limit.z (P := 𝓕.Q (some i))) * cls (Limit.z' (P := 𝓕.Q (some i))) * ∏ a, cls (v i a)) := by
  obtain ⟨y, m, o, e⟩ := exists_fibres one d
  have := f (j := some j) (x := ∏ a, cl (u a)) (by simpa using prod_mem_grade (s := univ) fun i _ => a i) m
  simp only [prod_erase_some, e, o, map_one, one_mul, mul_one, factorDegree_apply (∏ _, _), map_prod, toClass_cl (a _), Parts.pull_cl] at this
  rw [this]; ring

end

abbrev ranks (n : I → ℕ) : Option I → ℕ | none => 1 | some i => n i

open Classical in
theorem nonempty_setting {P : Type} [Divisors P] {n : I → ℕ} [∀ j, NeZero (ranks n j)] (two : ∀ i, 2 ≤ n i) {𝓕 : Parts (ranks n) P} (F : Flows 𝓕)
    (good : ∀ p, Good none (𝓕.c · p)) (zero : ∀ p, F.flow 0 p = p) (le : ∃ C, ∀ t p, majorant (F.flow t p) ≤ C * Real.exp (C * |t|) * majorant p)
    (symmetries : ∀ j, 2 ≤ ranks n j → Symmetries (𝓕.Q j)) {δ : Cls P →ₗ[ℂ] ℂ} (h : IsNumbers (half n) δ)
    (scale : ∀ t {k x}, x ∈ grade P k → δ ((F.isMap t).pull x) = Real.exp (-(half n * t)) * δ x) {K} (ne : K ≠ 0) (f : 𝓕.Formula δ K) : Nonempty (Setting I n P) := by
  let 𝓢 : Factors I n P := {
    two_le := two, chain i := 𝓕.c (some i), det := 𝓕.c none, chains i := 𝓕.chains (some i), dets := 𝓕.chains none
    anomaly i p := (good p).anomaly (some i) none, anomaly' i p := (good p).anomaly' (some i) none, whole i p := (good p).whole (some i)
    obeys i p _ := (good p).obeys (j := some i) (two i)
    flow := F.flow, flow_zero := zero, flow_flow := F.flow_flow, chain_flow i := F.c_flow (some i), det_flow := F.c_flow none, isMap_flow := F.isMap, majorant_flow := le }
  have base : factorDegree (legs (𝓕.Q none)) ≠ 0 := let ⟨_, _, pos⟩ := 𝓕.exists_ample none; Complex.ne_zero_of_re_pos (by simpa using pos)
  exact ⟨{
    toFactors := 𝓢, deg := δ, deg_star := h.real, graded := h.graded, nonneg := h.nonneg, nonneg_convex := h.convex, signed := h.signed, deg_flow := scale
    projection := ⟨{
      B := 𝓕.Q none, places := (𝓕.inst none).toPlaces, Q i := 𝓕.Q (some i), base := 𝓕.factor none, factor i := 𝓕.factor (some i)
      setting i := @Limit.Setting.mk _ (_) _ (𝓕.inst (some i)) (two i) (symmetries (some i) (two i))
      height A := K * factorDegree (cl (Limit.z (P := 𝓕.Q none)) * cl A), height_ne := mul_ne_zero ne base, fibre i := 𝓕.fibre (some i)
      eq a d := f.base_eq rfl d a, single a d := f.single_eq rfl d a }⟩ }⟩

end Product

theorem exists_setting [Nonempty I] (n : I → ℕ) (two : ∀ i, 2 ≤ n i) : ∃ P : Type, Nonempty (Setting I n P) := by
  classical
  have _ : ∀ j, NeZero (ranks n j) := fun | none => ⟨one_ne_zero⟩ | some i => ⟨(two_pos.trans_le (two i)).ne'⟩
  have N : half (ranks n) = half n := by simp [half, Fintype.sum_option]
  obtain ⟨𝓖⟩ := nonempty_geometry (r := ranks n) (o := none) rfl ⟨some (Classical.arbitrary I), two _⟩
  obtain ⟨k, O, _, M, e⟩ := 𝓖.exists_model
  have inv (t) (c : Tuple (ranks n)) (g : c ∈ {c | Good none c}) : (fun j => dilation (ranks n j) t • c j) ∈ {c : Tuple (ranks n) | Good none c} :=
    ⟨⟨fun i j => funext fun _ => by simp only [Chain.smul_anomaly, g.anomaly i j],
      fun i j => funext fun _ => by simp only [smul_mirror_anomaly, absDet_dilation (NeZero.ne _), g.anomaly' i j], fun j => (g.whole j).smul _⟩,
      fun a b => (g.obeys a (b.trans_eq (Chain.smul_fibreWeight ..))).dilation t⟩
  obtain ⟨δ₀, c, h⟩ := exists_computes M 𝓖.powers 𝓖.steady
  let F := flows O none (fun _ => Good.toMatched) inv
  obtain ⟨δ, h, scale, K, ne, f⟩ := F.exists_mean h (c.top _ _ e h) (c.ruzsa _ _ e) (M.convex 𝓖.polytope)
    (𝓖.big.trans_eq (tendsto_nhds_unique tendsto_const_nhds (c.pow (M.near_const 𝓖.polytope.toric) _)))
  rw [N] at h scale
  exact ⟨_, nonempty_setting two F (·.mem) (fun p => Point.ext (by simp [F, Point.flow])) ((Point.exists_flow_le inv).imp fun _ l t p => (l.2 t p).2)
    (O · |>.symmetries) h scale ne f⟩

end GaussianTensorProducts
