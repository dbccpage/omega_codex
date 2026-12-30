import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.BilinearForm
import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Invariance
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Basic
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorSeries

namespace RamanujanBound.Formal.Trace
open TopologicalSpace MvPowerSeries Space
variable {k : Type} [Field k] {p : ℕ} {𝔛 : Space k p} (J : 𝔛.Jacobian) {U V : Opens 𝔛.Z} {x : 𝔛.Z} {n m : ℤ}

theorem mem_of_eq {f : 𝔛.O U} (h : f ∈ 𝔛.deg U n) (e : n = m) : f ∈ 𝔛.deg U m := e ▸ h

theorem isJac_jac (c : 𝔛.IsChart U) {B : Type*} [CommRing B] (φ : 𝔛.O U →+* B) :
    IsJac (φ.comp (algebraMap (𝔛.deg U 0) (𝔛.O U))) fun y => φ (J.jac U y) :=
  ⟨fun y i => ⟨fun f g => by simp, fun f g => by simp [J.leibniz _ _ _ _ c]⟩, fun y i j e l => by simp [(J.jac U).map_eq_zero_of_eq y e l]⟩

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem exists_coordinates (c : 𝔛.IsChart U) (h : x ∈ U) : ∃ y : Fin 𝔛.d → 𝔛.deg U 0, IsUnit (jacobi fun i => 𝔛.series h (y i)) := by
  choose y m e using fun i => 𝔛.exists_series c h 0 (X i) 2
  exact ⟨fun i => ⟨y i, m i⟩, isUnit_iff_constantCoeff.2 (by rw [constantCoeff_jacobi fun i j => e i _ (by simp)]; exact isUnit_one)⟩

theorem exists_factor (x : 𝔛.Z) : ∃ j : 𝔛.Seriesˣ, ∀ {U : Opens 𝔛.Z}, 𝔛.IsChart U → ∀ (h : x ∈ U) y,
    𝔛.series h (J.jac U y) = j * jacobi fun i => 𝔛.series h (y i) := by
  have (U) (c : 𝔛.IsChart U) (h : x ∈ U) : ∃ j, ∀ y, 𝔛.series h (J.jac U y) = j * jacobi fun i => 𝔛.series h (y i) := by
    obtain ⟨y, b⟩ := 𝔛.exists_basis c
    obtain ⟨z, u⟩ := exists_coordinates c h
    obtain ⟨j, e⟩ := u.dvd (a := 𝔛.series h (J.jac U z))
    let φ := (𝔛.series h).toRingHom.comp (algebraMap (𝔛.deg U 0) (𝔛.O U))
    have N : IsJac φ fun y : Fin 𝔛.d → _ => jacobi (φ ∘ y) := by
      refine ⟨fun y i => ?_, fun y i j e => isJac_jacobi.alt _ i j (congrArg φ e)⟩
      have D := isJac_jacobi.der (φ ∘ y) i
      constructor <;> simp [Function.comp_update, D.add, D.mul]
    have E (f) : 𝔛.series h (J.jac U f) * jacobi (φ ∘ y) = (jacobi fun i => 𝔛.series h (f i)) * 𝔛.series h (J.jac U y) :=
      (isJac_jac J c _).mul_eq N b f
    refine ⟨j, fun f => (u.mul (isUnit_of_dvd_unit (N.dvd (by simp) b z) u)).mul_left_cancel ?_⟩
    linear_combination (jacobi fun i => 𝔛.series h (z i)) * E f + (jacobi fun i => 𝔛.series h (f i)) * (jacobi (φ ∘ y) * e - E z)
  choose j e using this
  have res {U V : Opens 𝔛.Z} (l : V ≤ U) (c c' h) : j U c (l h) = j V c' h := by
    obtain ⟨z, u⟩ := exists_coordinates c (l h)
    refine u.mul_right_cancel ?_
    rw [← e U c (l h), ← 𝔛.series_res l h, J.res l z c c', e V c' h]
    simp
  have c := 𝔛.isChart_chart x
  have h := 𝔛.mem_chart x
  obtain ⟨y, n⟩ := J.exists_ne h c
  have u : IsUnit (𝔛.series h (J.jac _ y)) := isUnit_iff_constantCoeff.2 (by simpa)
  rw [e _ c h] at u
  refine ⟨(isUnit_of_mul_isUnit_left u).unit, fun {U} c' h' y => ?_⟩
  obtain ⟨V, l, cV, hV⟩ := 𝔛.exists_chart (U := U ⊓ 𝔛.chart x) ⟨h', h⟩
  rw [e U c' h', res (l.trans inf_le_left) c' cV hV, ← res (l.trans inf_le_right) c cV hV, IsUnit.unit_spec]

noncomputable def factor (x : 𝔛.Z) : 𝔛.Seriesˣ := (exists_factor J x).choose

theorem series_jac (c : 𝔛.IsChart U) (h : x ∈ U) (y) : 𝔛.series h (J.jac U y) = factor J x * jacobi fun i => 𝔛.series h (y i) :=
  (exists_factor J x).choose_spec c h y

theorem exists_trace (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U (J.weight + p * n)) :
    ∃ g ∈ 𝔛.deg U (J.weight + n), ∀ x (h : x ∈ U), 𝔛.series h g = trace p (factor J x) 1 (𝔛.series h f) := by
  obtain ⟨y, b⟩ := 𝔛.exists_basis c
  obtain ⟨w, mw, ew⟩ := 𝔛.exists_inverse c (J.mem y c) fun x h z =>
    let ⟨f, n⟩ := J.exists_ne h c; n ((isJac_jac J c (𝔛.ev h).toRingHom).eq_zero (by simp) b z f)
  obtain ⟨u, mu, v, mv, e⟩ := 𝔛.exists_units c n
  obtain ⟨a, ea⟩ := b.2 ⟨f * w * v ^ p, mem_of_eq (SetLike.mul_mem_graded (SetLike.mul_mem_graded m mw) (SetLike.pow_mem_graded p mv)) (by ring)⟩
  refine ⟨J.jac U y * u * a top, mem_of_eq (SetLike.mul_mem_graded (SetLike.mul_mem_graded (J.mem y c) mu) (a top).2) (by ring), fun x h => ?_⟩
  have ef : f = u ^ p * (f * w * v ^ p) * J.jac U y := by
    trans f * (u * v) ^ p * (J.jac U y * w)
    · simp [e, ew]
    · ring
  have es : ∑ α, 𝔛.series h (a α) ^ p * mono (fun i => 𝔛.series h (y i)) α = 𝔛.series h (f * w * v ^ p) := by
    have := congrArg ((𝔛.series h).toRingHom.comp (algebraMap (𝔛.deg U 0) (𝔛.O U))) ea
    simp only [map_sum, map_mul, map_pow, map_prod] at this
    exact this
  have := coord_sum (fun i => 𝔛.series h (y i)) top fun α => 𝔛.series h (a α)
  rw [es, coord, show mono (fun i => 𝔛.series h (y i)) (Fin.rev ∘ top (p := p)) = 1 by simp only [mono, Function.comp_apply, top, Fin.rev_rev]; simp] at this
  rw [ef]
  generalize f * w * v ^ p = f₀ at this
  simp only [map_mul, map_pow, series_jac J c, trace_apply, Function.iterate_one]
  rw [mul_left_comm _ (_ ^ p * _), Units.inv_mul_cancel_left, mul_assoc (_ ^ p), cartier_pow_mul]
  rw [one_mul] at this
  rw [this]; ring

theorem isGerm_trace {F : 𝔛.Z → 𝔛.Series} (g : 𝔛.IsGerm (J.weight + p * n) x F) :
    𝔛.IsGerm (J.weight + n) x fun z => trace p (factor J z) 1 (F z) := by
  obtain ⟨U, h, f, m, e⟩ := g
  obtain ⟨V, l, c, h⟩ := 𝔛.exists_chart h
  obtain ⟨g, m, t⟩ := exists_trace J c (𝔛.res_mem l m)
  exact ⟨V, h, g, m, fun z h => by simp [t, e]⟩

theorem exists_global_trace (j : ℕ) {f : 𝔛.O ⊤} (m : f ∈ 𝔛.deg ⊤ (J.weight + p ^ j * n)) :
    ∃ g ∈ 𝔛.deg ⊤ (J.weight + n), ∀ x, 𝔛.taylor x g = trace p (factor J x) j (𝔛.taylor x f) := by
  induction j generalizing f with
  | zero => exact ⟨f, by simpa using m, by simp [trace_apply]⟩
  | succ j ih =>
    obtain ⟨g, m, e⟩ := 𝔛.exists_taylor_eq fun x =>
      isGerm_trace J (x := x) (n := p ^ j * n) (F := (𝔛.taylor · f)) ⟨⊤, trivial, f, mem_of_eq m (by ring), fun _ _ => rfl⟩
    simpa [e, trace_apply] using ih m

theorem exists_global_jacobi {Y : Fin 𝔛.d → 𝔛.O ⊤} (m : ∀ i, Y i ∈ 𝔛.deg ⊤ (p * n)) :
    ∃ D ∈ 𝔛.deg ⊤ (J.weight + p * 𝔛.d * n), ∀ x, 𝔛.taylor x D = factor J x * jacobi fun i => 𝔛.taylor x (Y i) := by
  refine 𝔛.exists_taylor_eq fun x => ?_
  obtain ⟨U, l, c, h⟩ := 𝔛.exists_chart (Opens.mem_top x)
  obtain ⟨u, mu, v, mv, e⟩ := 𝔛.exists_units c n
  let y (i) : 𝔛.deg U 0 := ⟨v ^ p * 𝔛.res l (Y i), mem_of_eq (SetLike.mul_mem_graded (SetLike.pow_mem_graded p mv) (𝔛.res_mem l (m i))) (by ring)⟩
  refine ⟨U, h, (u ^ 𝔛.d) ^ p * J.jac U y,
    mem_of_eq (SetLike.mul_mem_graded (SetLike.pow_mem_graded p (SetLike.pow_mem_graded _ mu)) (J.mem y c)) (by ring), fun z h => ?_⟩
  rw [map_mul, series_jac J c, mul_left_comm, map_pow, map_pow, ← jacobi_pow_mul]
  simp only [← map_pow, ← map_mul, y, ← mul_assoc, ← mul_pow, e, one_pow, one_mul, series_res]

end RamanujanBound.Formal.Trace
