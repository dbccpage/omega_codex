import Gln.GaussianModel.Ramanujan.FormalSchemes.Germs
import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.Frobenius

namespace RamanujanBound.Formal.Space.Frame
open Filter Topology Finset
open MvPowerSeries (C monomial constantCoeff)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
  (E : 𝔛.Frame) {n : ℤ} {x : 𝔛.Z}

def mono (α : Fin 𝔛.d → Fin p) : 𝔛.O ⊤ := ∏ i, E.y i ^ (α i : ℕ) * E.s ^ (p - α i)

theorem mono_mem (α) : E.mono α ∈ 𝔛.deg ⊤ ((p * 𝔛.d : ℕ) * E.e) := by
  have := SetLike.prod_mem_graded (𝔛.deg ⊤) _ _ (F := .univ) fun i _ =>
    SetLike.mul_mem_graded (SetLike.pow_mem_graded (α i) (E.y_mem i)) (SetLike.pow_mem_graded (p - α i) E.s_mem)
  simp only [← add_smul, Nat.add_sub_cancel' (α _).2.le] at this
  simpa [mono, mul_assoc, mul_left_comm] using this

def Expands (x : 𝔛.Z) (φ : 𝔛.Series) (c : (Fin 𝔛.d → Fin p) → 𝔛.Series) : Prop :=
  𝔛.taylor x E.s ^ (p * (E.m + 𝔛.d)) * φ = ∑ α, c α ^ p * 𝔛.taylor x (E.mono α)

variable {E} in
theorem Expands.unique {φ c c'} (h : E.Expands x φ c) (h' : E.Expands x φ c') : c = c' :=
  sub_eq_zero.1 <| E.independent x _ <| by simpa only [Pi.sub_apply, sub_pow_char, sub_mul, sum_sub_distrib, sub_eq_zero, mono] using h.symm.trans h'

variable {E} in
theorem Expands.sum {ι : Type} [Fintype ι] {g : ι → 𝔛.Series} {c : ι → _} (h : ∀ i, E.Expands x (g i) (c i)) (v : ι → 𝔛.Series) :
    E.Expands x (∑ i, g i * v i ^ p) fun α => ∑ i, c i α * v i := by
  unfold Expands at h ⊢
  simp only [mul_sum, ← mul_assoc, h, sum_mul, sum_pow_char, mul_pow]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)

variable [IsLocallyFinite k p]

theorem exists_expands (x : 𝔛.Z) (φ : 𝔛.Series) : ∃ c, E.Expands x φ c := by
  classical
  obtain ⟨-, -, -, -, U, -, chart, h, -⟩ := 𝔛.ample (U := ⊤) (x := x) trivial
  have (β : Fin 𝔛.d → Fin p) : ∃ (a : _ → 𝔛.Series) (c : _), E.Expands x (∑ γ, monomial (digits γ) 1 * a γ ^ p) c ∧
      ∀ γ, (a γ).constantCoeff = if β = γ then 1 else 0 := by
    obtain ⟨f, m, j⟩ := 𝔛.exists_series chart h (p * 0) (monomial (digits β) 1) (𝔛.d * p + 1)
    obtain ⟨G, -, e⟩ := E.span (F := fun y => if h : y ∈ U then 𝔛.series h f else 0) ⟨U, h, f, m, fun y h => by simp [h]⟩
    obtain ⟨a, s, v⟩ := exists_sum_pow (p := p) (𝔛.series h f)
    refine ⟨a, (G · x), by simpa only [Expands, mono, s, h, dite_true] using e.self_of_nhds, fun γ => frobenius_inj k p ?_⟩
    rw [frobenius_def, v, j _ (Nat.lt_succ_of_le (degree_digits γ))]
    simp [MvPowerSeries.coeff_monomial, digits_injective.eq_iff, eq_comm]
  choose a c e v using this
  have : IsUnit (Matrix.of a) := by
    rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      show constantCoeff.mapMatrix (.of a) = 1 from Matrix.ext v]
    simp
  obtain ⟨u, rfl, -⟩ := exists_sum_pow (p := p) φ
  obtain ⟨w, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 this u
  refine ⟨_, (congrArg _ ?_).trans (Expands.sum e w)⟩
  simp only [Matrix.vecMul, dotProduct, sum_pow_char, mul_sum, sum_mul, Matrix.of_apply]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem expand_row (σ : Twist k R p) {𝒱 : 𝔛.LocalSystem R} (fixed : ∀ x y, σ.symm (𝒱.move x y)⁻¹.val = (𝒱.move x y)⁻¹.val)
    {F : 𝔛.Z → 𝔛.SeriesOver R} (h : 𝒱.IsRow (p * n) F) :
    ∃ G : (Fin 𝔛.d → Fin p) → 𝔛.Z → 𝔛.SeriesOver R, (∀ α, 𝒱.IsRow (n + E.m * E.e) (G α)) ∧
      ∀ x, 𝔛.scalar R (𝔛.taylor x E.s ^ (p * (E.m + 𝔛.d))) * F x = ∑ α, 𝔛.scalar R (𝔛.taylor x (E.mono α)) * σ.series (G α x) := by
  choose c hc using fun x (β : Fin 𝔛.d → Fin p) => E.exists_expands x (monomial (digits β) 1)
  let T α x : 𝔛.SeriesOver R →+ 𝔛.SeriesOver R :=
    .mk' (fun t => ∑ β, 𝔛.scalar R (c x β α) * σ.part β t) (by simp [mul_add, sum_add_distrib])
  refine ⟨fun α x => T α x (F x), fun α x => ((h x).map (T α) (fun N => ⟨p * N + 𝔛.d * p, fun y t o => ?_⟩) fun r f a => ?_).congr ?_, fun x => ?_⟩
  · exact sum_induction _ (fun t : 𝔛.SeriesOver R => N ≤ t.order) (fun _ _ => le_order_add) (by simp) fun β _ =>
      le_order_mul_left _ (σ.le_order_part β o)
  · obtain ⟨G, g, e⟩ := E.span a
    refine ((g α).tmul (σ.symm r)).congr (e.mono fun y e => ?_)
    obtain ⟨u, s, -⟩ := exists_sum_pow (p := p) (f y)
    have part β : σ.part β (𝔛.scalar R (f y)) = 𝔛.scalar R (u β) := by
      rw [← σ.part_sum β fun γ => 𝔛.scalar R (u γ), ← s]; simp
    have := congrFun ((Expands.sum (hc y) u).unique (c' := (G · y)) (s ▸ e)) α
    simp only [T, AddMonoidHom.mk'_apply, σ.part_C_mul, part, ← this, map_sum, map_mul, mul_sum, scalar_left_comm _ (C _)]
  · exact .of_forall fun y => by simp only [T, AddMonoidHom.mk'_apply, σ.part_mul_C, fixed, sum_mul, mul_assoc]
  · conv_lhs => rw [← σ.sum_part (F x)]
    simp only [T, AddMonoidHom.mk'_apply, map_sum, mul_sum, map_mul, σ.series_map, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [← sum_mul]; congr 1
    simpa [mul_comm (c x β _ ^ p)] using congrArg (𝔛.scalar R) (hc x β)

end RamanujanBound.Formal.Space.Frame
