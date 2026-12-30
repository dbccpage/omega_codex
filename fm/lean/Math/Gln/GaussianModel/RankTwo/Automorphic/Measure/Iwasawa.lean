import Gln.GaussianModel.RankTwo.Automorphic.Measure.Defs

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
variable {F : Type} [Field F] [NumberField F]

section Ring
variable {R : Type} [CommRing R] (g : GL (Fin 2) R)

theorem coe_det_two : g.det.1 = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := Matrix.det_fin_two _

theorem isCoprime_row : IsCoprime (g.1 1 0) (g.1 1 1) :=
  ⟨-g.1 0 1 * g.det⁻¹.1, g.1 0 0 * g.det⁻¹.1, by linear_combination g.det.mul_inv - coe_det_two g * g.det⁻¹.1⟩

theorem exists_triangular (h : g.1 1 0 = 0) : ∃ x a d, g = upperRightHom x * diagonalGL a d := by
  obtain ⟨⟨a, p⟩, d, q⟩ : IsUnit (g.1 0 0) ∧ IsUnit (g.1 1 1) := by
    simpa only [coe_det_two, h, mul_zero, sub_zero, IsUnit.mul_iff] using g.det.isUnit
  exact ⟨g.1 0 1 * d⁻¹.1, a, d, by ext i j; fin_cases i <;> fin_cases j <;> simp [← p, ← q, h]⟩

end Ring

theorem exists_inv_length {c d : mixedSpace F} (h : IsCoprime c d) : ∃ r, star r = r ∧ r ^ 2 * (c * star c + d * star d) = 1 := by
  have key {K : Type} [RCLike K] {c d : K} (h : IsCoprime c d) : ∃ r, star r = r ∧ r ^ 2 * (c * star c + d * star d) = 1 := by
    have : 0 < ‖c‖ ^ 2 + ‖d‖ ^ 2 := by obtain n | n := h.ne_zero_or_ne_zero <;> positivity
    refine ⟨((√(‖c‖ ^ 2 + ‖d‖ ^ 2))⁻¹ : ℝ), by simp, ?_⟩
    simp only [RCLike.star_def, RCLike.mul_conj]; norm_cast
    rw [inv_pow, Real.sq_sqrt this.le, inv_mul_cancel₀ this.ne']
  choose r a b using fun w => key (h.map ((Pi.evalRingHom _ w).comp (RingHom.fst ..)))
  choose s p q using fun w => key (h.map ((Pi.evalRingHom _ w).comp (RingHom.snd ..)))
  exact ⟨(r, s), Prod.ext (funext a) (funext p), Prod.ext (funext b) (funext q)⟩

variable (F) in
def maxCompact : Subgroup (GA F) :=
  (unitarySubgroup (GL (Fin 2) (mixedSpace F))).comap (map arch) ⊓ ⨅ v, (localLevel v ⊤).comap (map (ev v))

theorem mem_maxCompact {k : GA F} : k ∈ maxCompact F ↔ (map arch k).1 * star (map arch k).1 = 1 ∧ ∀ v, map (ev v) k ∈ localLevel v ⊤ :=
  and_congr ⟨fun h => congrArg Units.val h.2, fun h => ⟨Units.ext (mul_eq_one_comm.1 h), Units.ext h⟩⟩ Subgroup.mem_iInf

theorem isCompact_units {M : Type} [Monoid M] [TopologicalSpace M] [T1Space M] [ContinuousMul M] {S : Set M} (c : IsCompact S) :
    IsCompact {u : Mˣ | u.1 ∈ S ∧ u⁻¹.1 ∈ S} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 c))

open Classical in
theorem entry_mem_cube {k : GA F} (h : k ∈ maxCompact F) (i j) : k.1 i j ∈ cube F 1 := by
  obtain ⟨u, m⟩ := mem_maxCompact.1 h
  have key {K : Type} [RCLike K] (y : Fin 2 → K) (h : y 0 * star (y 0) + y 1 * star (y 1) = 1) : ∀ j, ‖y j‖ ≤ 1 := by
    simp only [RCLike.star_def, RCLike.mul_conj] at h; norm_cast at h
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> nlinarith
  have e : arch (k.1 i 0) * star (arch (k.1 i 0)) + arch (k.1 i 1) * star (arch (k.1 i 1)) = 1 := by simpa [Matrix.mul_apply] using congr($u i i)
  refine ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, fun v => (mem_localLevel_top.1 (m v)).1 i j⟩ <;> refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => ?_
  · exact key (fun j => (arch (k.1 i j)).1 w) congr(($e).1 w) j
  · exact key (fun j => (arch (k.1 i j)).2 w) congr(($e).2 w) j

theorem isCompact_maxCompact : IsCompact (maxCompact F : Set (GA F)) := by
  have c : Continuous fun k : GA F => (map arch k).1 := Units.continuous_val.matrix_map continuous_arch
  convert (isCompact_units (isCompact_cube (K := F) (r := 1)).matrix).inter_right (isClosed_eq (c.mul c.star) (continuous_const (y := 1))) using 1
  exact Set.ext fun k => ⟨fun h => ⟨⟨entry_mem_cube h, entry_mem_cube (inv_mem h)⟩, (mem_maxCompact.1 h).1⟩,
    fun h => mem_maxCompact.2 ⟨h.2, fun v => mem_localLevel_top.2 ⟨fun i j => (h.1.1 i j).2 v, fun i j => (h.1.2 i j).2 v⟩⟩⟩

theorem iwasawa_local_special {v : Place F} (g : GAt v) : ∃ k ∈ localLevel v ⊤, k.det = 1 ∧ (g * k).1 1 0 = 0 := by
  have key {c d : v.adicCompletion F} (h : ‖c‖ ≤ ‖d‖) : ∃ x, ‖x‖ ≤ 1 ∧ c = d * x :=
    ⟨c / d, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _), (mul_div_cancel_of_imp' fun e => by simpa [e] using h).symm⟩
  obtain ⟨x, l, e⟩ | ⟨x, l, e⟩ := (le_total ‖g.1 1 0‖ ‖g.1 1 1‖).imp key key
  · exact ⟨lowerGL (-x), by simpa [mem_localLevel_top, lowerGL] using l, det_lowerGL _, by simp [Matrix.mul_apply, e]⟩
  · exact ⟨⟨!![-x, -1; 1, 0], !![0, 1; -1, -x], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩,
      by simpa [mem_localLevel_top] using l, Units.ext (by simp), by simp [Matrix.mul_apply, e]⟩

theorem iwasawa_arch (g : GL (Fin 2) (mixedSpace F)) : ∃ k : GL (Fin 2) (mixedSpace F), k.1 * star k.1 = 1 ∧ k.det = 1 ∧ (g * k).1 1 0 = 0 := by
  obtain ⟨r, s, e⟩ := exists_inv_length (isCoprime_row g)
  let A := !![r * g.1 1 1, r * star (g.1 1 0); -r * g.1 1 0, r * star (g.1 1 1)]
  have : A * star A = 1 := Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, s] <;> grind
  exact ⟨⟨A, star A, this, mul_eq_one_comm.1 this⟩, this, Units.ext (by simp [A]; grind), by simp [A, Matrix.mul_apply]; ring⟩

theorem GA.det_eq_one {g : GA F} (a : (map arch g).det = 1) (b : ∀ v, (map (ev v) g).det = 1) : g.det = 1 :=
  Units.ext (Adele.ext ((RingHom.map_det ..).trans ((congrArg Units.val a).trans arch.map_one.symm))
    fun v => (RingHom.map_det ..).trans (congrArg Units.val (b v)))

theorem exists_iwasawa (g : GA F) : ∃ (x : Adele F) (a d : Idele F), ∃ k ∈ maxCompact F, k.det = 1 ∧ g = upperRightHom x * diagonalGL a d * k := by
  choose z m o e using fun v => iwasawa_local_special (map (ev v) g)
  obtain ⟨y, u, p, q⟩ := iwasawa_arch (map arch g)
  obtain ⟨k, rfl, b⟩ := GA.exists y z (.of_forall m)
  simp only [← b, ← map_mul] at m o e q
  obtain ⟨x, a, d, h⟩ := exists_triangular (g * k) (Adele.ext (q.trans arch.map_zero.symm) e)
  exact ⟨x, a, d, k⁻¹, inv_mem (mem_maxCompact.2 ⟨u, m⟩), by simp [GA.det_eq_one p o], eq_mul_inv_of_mul_eq h⟩

theorem exists_iwasawa_special {g : GA F} (h : g.det = 1) :
    ∃ (x : Adele F) (d : Idele F), ∃ k ∈ maxCompact F, k.det = 1 ∧ g = upperRightHom x * diagonalGL d⁻¹ d * k := by
  obtain ⟨x, a, d, k, m, o, rfl⟩ := exists_iwasawa g
  simp only [map_mul, det_upper, det_diagonalGL, o, one_mul, mul_one] at h
  exact ⟨x, d, k, m, o, by rw [eq_inv_of_mul_eq_one_left h]⟩

end Automorphic
