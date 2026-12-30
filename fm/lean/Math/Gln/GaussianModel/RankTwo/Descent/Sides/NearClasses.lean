import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Convergence
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.LevelSets
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Surf Points Real
open scoped RealInnerProductSpace
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {R R' : Coeff S} {B : Shallow S} {x : R.Spec B.coeff}
  {U : Set Lattices.Lat} {φ : Lattices.Lat → ℝ} {σ : SitedFieldEmbedding B.K K} {c r ε : ℝ}

namespace IsNearSet
variable {η η' : R.surf.SystemClass₂} {ν ν' : B.coeff.surf.SystemClass₂}

protected theorem map (σ : R'.Hom R) {η} (h : IsNearSet (x.comp σ.spec) U η ν) : IsNearSet x U (σ.cl η) ν :=
  ⟨h.measurable, h.near, h.takes.map, by convert h.takes_compl.map using 1; ext <;> simp⟩

theorem norm_le {ι : Type} {U : ι → _} {θ ν : ι → _} (h : ∀ i, IsNearSet x (U i) (θ i) (ν i)) (t : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ t, c i • exp (B.ξ / 2) • (θ i).2‖ ^ 2 ≤ ∫ Λ, (∑ i ∈ t, c i * centred (U i) Λ) ^ 2 := by
  have u i := (h i).measurable
  have m i := measurable_centred (u i)
  simp only [smul_smul]
  refine (Coeff.Spec.Takes.norm_le (fun i => (h i).takes) (fun i => (h i).takes_compl) t _).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ => Near.integrable _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, integral_finsetSum _ fun _ _ => Near.integrable _]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [real_inner_smul_left, real_inner_smul_right, (h i).near.inner B.sides_pos (u i) (h j).near (u j), mul_mul_mul_comm (c i) (centred _ _),
    integral_const_mul, integral_centred_mul (u i) (u j), show -B.ξ = -(B.ξ / 2 + B.ξ / 2) by simp, exp_neg, exp_add]
  field_simp

variable (h : IsNearSet x U η ν)
include h

protected theorem compl : IsNearSet x Uᶜ (nearSum B.sides - η) (nearSum B.sides - ν) :=
  ⟨h.measurable.compl, h.near.compl B.sides_pos h.measurable, h.takes_compl, by simpa only [sub_sub_cancel] using h.takes⟩

theorem nef : Nef η := h.takes.nef

theorem fst : η.1 = nearDegrees B.sides U := (h.takes.fst_eq h.takes_compl).trans (h.near.fst B.sides_pos h.measurable)

theorem extend (s : IsScalingEmbedding σ c) : IsNearSet ((B.toMap s).spec.comp x) U η ((B.toMap s).cl ν) :=
  ⟨h.measurable, h.near.map s, h.takes.extend _, by convert h.takes_compl.extend (B.toMap s) using 1; ext <;> simp⟩

theorem unique (h' : IsNearSet x U η' ν') : η = η' := Prod.ext (h.fst.trans h'.fst.symm) <| by
  simpa [add_neg_eq_zero, exp_ne_zero] using norm_le (U := fun _ => U) (θ := ![η, η']) (ν := ![ν, ν']) (Fin.forall_fin_two.2 ⟨h, h'⟩) .univ ![1, -1]

theorem nef_of_le (l : |B.ξ| ≤ r) : Nef ((fun _ => 3 * exp r, exp (B.ξ / 2) • η.2) : R.surf.SystemClass₂) := by
  have k := h.compl.nef.fst_nonneg
  have p : 0 ≤ (fun _ => 3 * exp r) - exp (B.ξ / 2) • η.1 := fun i => sub_nonneg.2 <| (mul_le_mul_of_nonneg_left (sub_nonneg.1 (k i)) (exp_nonneg _)).trans <| by
    have := abs_le.1 l
    fin_cases i <;> simp [mul_comm (exp _) 3, mul_left_comm _ (3 : ℝ), ← exp_add] <;> linarith
  convert (R.surf.nef_rulings p).add (h.nef.smul (exp_nonneg (B.ξ / 2))) using 1; ext <;> simp

end IsNearSet

variable {η η' : R.surf.Prim}

theorem exists_near (H : HasImages S) {A : Coeff S} (N : NearData A) (h : IsType φ) : ∃ η, ∀ (B : Shallow S) (x : A.Spec B.coeff), N.NearSidesAt x φ → IsNear x φ η := by
  by_cases! e : ∀ (B : Shallow S) (x : A.Spec B.coeff), ¬N.NearSidesAt x φ
  · exact ⟨0, fun B x a => (e B x a).elim⟩
  obtain ⟨B, x, a⟩ := e
  obtain ⟨θ, k⟩ := Near.exists_sets H N
  choose ν n using k B x φ h.measurable a
  refine (h.exists_vector _ (IsNearSet.norm_le n)).imp fun η l B' x' a' => ⟨h, θ, k B' x' φ h.measurable a', ?_⟩
  obtain ⟨_, n'⟩ := k B' x' φ h.measurable a' 0
  rwa [neg_injective (exp_injective (mul_right_cancel₀ (by positivity) (congrFun (n'.fst.symm.trans (n 0).fst) 1)))]

namespace IsNear

protected theorem map (σ : R'.Hom R) {η} (h : IsNear (x.comp σ.spec) φ η) : IsNear x φ (σ.prim η) :=
  let ⟨θ, n, l⟩ := h.out
  ⟨h.isType, fun q => σ.cl (θ q), fun q => (n q).imp fun _ => .map σ, fun t c => le_of_eq_of_le (by
    rw [← σ.prim.norm_map]; simp only [map_sub, map_sum, map_smul, IsChange.cl_snd]) (l t c)⟩

theorem reduce (y : R'.Spec R) {η'} (h : IsNear (x.comp y) φ η') : ∃ η, IsNear x φ η ∧
    ∀ (F : Coeff S) (e' : F.Hom R') (e : F.Hom R), y.comp e'.spec = e.spec → ∀ X, ⟪e'.prim X, η'⟫ = ⟪e.prim X, η⟫ := by
  obtain ⟨θ', n', l'⟩ := h.out
  choose ν n' using n'
  choose θ a b using fun q => (n' q).takes.factor (n' q).takes_compl
  have n (q : ℚ) : IsNearSet x {Λ | q < φ Λ} (θ q) (ν q) := ⟨(n' q).measurable, (n' q).near, (b q).1, (b q).2⟩
  refine (h.isType.exists_vector _ (IsNearSet.norm_le n)).imp fun η l => ⟨⟨h.isType, θ, fun q => ⟨_, n q⟩, l⟩, fun F e' e comm X => ?_⟩
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨δ, d, le⟩ := exists_pos_mul_lt p (2 * ‖X‖)
  obtain ⟨t, c, -, -, k⟩ := h.isType.exists_steps.choose_spec δ d
  have u := (abs_real_inner_le_norm (e.prim X) _).trans (mul_le_mul_of_nonneg_left (Near.le_of_sq_le_integral (l t c) k) (norm_nonneg _))
  have v := (abs_real_inner_le_norm (e'.prim X) _).trans (mul_le_mul_of_nonneg_left (Near.le_of_sq_le_integral (l' t c) k) (norm_nonneg _))
  simp only [inner_sub_right, inner_sum, inner_smul_right, LinearIsometry.norm_map, fun q => (a q).1.inner_eq (a q).2 comm] at u v
  exact (dist_triangle_right ..).trans ((add_le_add v u).trans (by linarith))

variable (h : IsNear x φ η)
include h

theorem extend (s : IsScalingEmbedding σ c) : IsNear ((B.toMap s).spec.comp x) φ η :=
  ⟨h.isType, h.out.imp fun _ h => ⟨fun q => (h.1 q).elim fun _ h => ⟨_, h.extend s⟩, h.2⟩⟩

theorem norm_le : ‖η‖ ^ 2 ≤ ∫ Λ, φ Λ ^ 2 := h.out.elim fun _ h => by simpa using h.2 ∅ 0

theorem exists_sum (e : 0 < ε) : ∃ (t : Finset ℚ) (c : ℚ → ℝ) (θ : ℚ → R.surf.SystemClass₂), (∀ q : ℚ, ∃ ν, IsNearSet x {Λ | q < φ Λ} (θ q) ν) ∧
    ‖η - ∑ q ∈ t, c q • exp (B.ξ / 2) • (θ q).2‖ ≤ ε ∧ ∀ Λ, |φ Λ - ∑ q ∈ t, c q * centred {Λ | q < φ Λ} Λ| ≤ ε :=
  let ⟨t, c, _, _, k⟩ := h.isType.exists_steps.choose_spec ε e
  ⟨t, c, h.out.imp fun _ h => ⟨h.1, Near.le_of_sq_le_integral (h.2 t c) k, k⟩⟩

theorem exists_empty : ∃ θ ν, IsNearSet x ∅ θ ν := by
  obtain ⟨θ, n, -⟩ := h.out
  obtain ⟨C, b⟩ := h.isType.bdd
  obtain ⟨q, l⟩ := exists_rat_gt C
  exact ⟨θ q, Set.eq_empty_of_forall_notMem (s := {Λ | q < φ Λ}) (fun Λ => (((le_abs_self _).trans (b Λ)).trans_lt l).not_gt) ▸ n q⟩

theorem unique (h' : IsNear x φ η') : η = η' := eq_of_forall_dist_le fun ε e => by
  obtain ⟨t, c, θ, n, l, k⟩ := h.exists_sum (half_pos e)
  obtain ⟨θ', n', l'⟩ := h'.out
  obtain rfl : θ = θ' := funext fun q => (n q).choose_spec.unique (n' q).choose_spec
  have l' := Near.le_of_sq_le_integral (l' t c) k
  rw [← dist_eq_norm] at l l'
  exact (dist_triangle_right ..).trans ((add_le_add l l').trans (add_halves ε).le)

omit h in
theorem nef (r : ℝ) (h : IsType φ) : ∀ᶠ a : ℝ in atTop, ∀ (R : Coeff S) (B : Shallow S) (x : R.Spec B.coeff) η, |B.ξ| ≤ r → IsNear x φ η →
    Nef ((fun _ => a, η) : R.surf.SystemClass₂) ∧ Nef ((fun _ => a, -η) : R.surf.SystemClass₂) := by
  obtain ⟨C, k⟩ := h.exists_steps
  filter_upwards [eventually_ge_atTop (C * (3 * exp r))] with a big R B x η b ⟨_, θ, n, l⟩
  choose ν n using n
  refine IsClosed.closure_subset (s := {η | Nef ((fun _ => a, η) : R.surf.SystemClass₂) ∧ Nef ((fun _ => a, -η) : R.surf.SystemClass₂)})
    ((isClosed_nef.preimage (by fun_prop)).inter (isClosed_nef.preimage (by fun_prop))) (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨t, c, p, le, k⟩ := k _ (half_pos e)
  have key (v : ℚ → R.surf.Prim) (n : ∀ q, Nef ((fun _ => 3 * exp r, v q) : R.surf.SystemClass₂)) : Nef ((fun _ => a, ∑ q ∈ t, c q • v q) : R.surf.SystemClass₂) := by
    convert (R.surf.nef_rulings (a := fun _ => a - (∑ q ∈ t, c q) * (3 * exp r)) fun _ => sub_nonneg.2 (le_trans (by gcongr) big)).add
      (.sum (s := t) fun q _ => (n q).smul (p q)) using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul]
  exact ⟨_, ⟨key _ fun q => (n q).nef_of_le b, by simpa using key _ fun q => (n q).compl.nef_of_le b⟩,
    (dist_eq_norm ..).trans_lt ((Near.le_of_sq_le_integral (l t c) k).trans_lt (half_lt_self e))⟩

end IsNear
end RankTwoForms.Descent
