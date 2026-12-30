import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.Averaging
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.Main
namespace SteinbergForms.Definite.Wang.Signs
open GaussianFoundations.Ideles Filter Crossing Tests MeasureTheory Function
variable [Datum] {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ} {U : Wide} {N : ℕ} {h : (Full D)ˣ} {e : LeafGroup → ℝ}

theorem flat_of (e : realMat h.1 = 1) : h ∈ flat := mem_flat.2 fun w x => (congrArg (Commute x) (congrFun e w)).mpr (.one_right x)

theorem exists_group_le_averagingAdeleSubgroup (pos : N ≠ 0) : ∃ U : Wide, U.P.full.Integral ∧ ‖(N : ℚ_[U.p])‖ = 1 ∧ U.group ≤ averagingAdeleSubgroup U := by
  obtain ⟨r, large⟩ := ((eventually_cofinite.1 Fibres.eventually_splitPrime).image pnorm).bddAbove
  obtain ⟨⟨v, prime⟩, lt, -⟩ := Takagi.exists_prime mild_level.isOpen_norms 1 (r ⊔ N)
  have := Fact.mk prime
  obtain ⟨P, -, int⟩ := (not_not.1 fun bad => (sup_lt_iff.1 lt).1.not_ge (large ⟨v, bad, rfl⟩)) _ rfl
  obtain ⟨U, u, top, le⟩ := exists_mild P
  exact ⟨⟨U ⊓ CM.units, inf_le_right, u.level, u.finiteIndex, fun _ => top.ge trivial, fun r m => u.real m.1 r, _, P, fun m => (le _ m.1).elim fun c i => ⟨c.1, i⟩⟩,
    int, Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime pos (sup_lt_iff.1 lt).2 prime), fun h m => ⟨⟨m.2, let ⟨z, _, e⟩ := u.bounded.choose_spec.2 h m.1
      (flat.mul_mem_cancel_left (mem_flat.2 (scalar_central z).1)).1 (flat_of e)⟩, le _ m.1⟩⟩

theorem exists_start (f : IsForm a φ) (ne : φ 1 ≠ 0) (pos : N ≠ 0) (level : ∀ g, ∀ k ∈ Adelic.level D ∅ N, φ (g * k) = φ g) :
    ∃ U e, IsTest U e ∧ U.group ≤ averagingAdeleSubgroup U ∧ (cylinder U pos).Carries e ∧ act e φ 1 ≠ 0 := by
  obtain ⟨U, int, unit, calm⟩ := exists_group_le_averagingAdeleSubgroup pos
  have o := Full.isOpenQuotientMap_toGc
  obtain ⟨ψ, val⟩ : ∃ ψ : LeafGroup → ℂ, ∀ g, ψ (Full.toGc g) = φ g := ⟨fun u => φ (surjInv o.surjective u).1, fun g => by
    simpa using f.unseen (x := g⁻¹ * surjInv o.surjective (Full.toGc g)) (by simp [surjInv_eq]) g⟩
  have cont : Continuous ψ := o.continuous_comp_iff.1 ((f.continuous.comp continuous_subtype_val).congr fun g => (val g).symm)
  obtain ⟨C, le⟩ : ∃ C, ∀ u, ‖ψ u‖ ≤ C := by simpa only [o.surjective.forall, val, mul_one] using f.exists_bound 1
  have b : Bounded fun u => (ψ u / φ 1).re := ⟨by fun_prop, C / ‖φ 1‖, fun u => (Complex.abs_re_le_norm _).trans (by grw [norm_div, le])⟩
  obtain ⟨e, near, c⟩ := (cylinder U pos).exists_carries
    (((b.1.comp (map_continuous realFactor.incl)).tendsto 1).eventually_const_lt (u := 0) (by simp [show ψ 1 = φ 1 by simpa using val 1, ne]))
  obtain ⟨i, big⟩ := near.exists_pos b <| by
    rintro _ ⟨⟨g, m, rfl⟩, lt⟩
    obtain ⟨r, s, a, e, l, b, rfl⟩ := exists_of_core m
    refine lt_of_lt_of_eq lt (congrArg (fun z => (z / φ 1).re) ?_)
    rw [val, ← Full.toGc_toG, proj_toG, map_mul, map_mul G.realPart, e, G.realPart_of_level b, G.realPart_real, mul_one, mul_one, incl_ofD, Full.toGc_toG, val]
    exact ((level _ _ b).trans (f.fixed.of_pow (h := s) ⟨fun w x => (congrArg (Commute x ·.1) (congrFun e w)).mpr (.one_right x), mem_silent.1 a⟩ (fun _ _ => ⟨1, by simp⟩) _)).symm
  refine ⟨U, e i, Tests.isTest (c i) int unit, calm, c i, fun z => big.ne' ?_⟩
  obtain ⟨k, nz, p⟩ := exists_preserving
  have j : Integrable fun u => e i u * ψ u := (near.1 i).ofReal.mul_bdd cont.aestronglyMeasurable (.of_forall le)
  have zero : ∫ u, e i u * ψ u = 0 := by
    simp only [act, one_mul, ← val] at z
    replace z := (integral_map p.aemeasurable (p.map_eq ▸ j.smul_measure_nnreal.1)).trans z
    rw [p.map_eq, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at z
    exact (mul_eq_zero.1 z).resolve_left (mod_cast nz)
  have := integral_re (j.div_const (φ 1))
  rw [integral_div, zero] at this
  simpa [mul_div_assoc] using this

theorem op_swap {φ : Forms.auto} (t : IsTest U e) {pos : N ≠ 0} (c : (cylinder U pos).Carries e) (f : Fixed φ.1) (level : ∀ g, ∀ k ∈ Adelic.level D ∅ N, φ.1 (g * k) = φ.1 g)
    (m : h ∈ averagingAdeleSubgroup U) (ψ) : dot (op e ψ) (op e (Forms.shift h φ)) = dot (op e ψ) (Forms.shift h (op e φ)) := by
  rw [shift_dot, dot_op t.isFinite.integrable, dot_op t.isFinite.integrable]
  refine integral_congr_ae (.of_forall fun g => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_))
  have core := mem_cylinder.1 (c.support (mod_cast z))
  obtain ⟨r, s, a, one, l, b, rfl⟩ := exists_of_core core
  have x : Forms.shift (s * l).1 φ = φ := Subtype.ext <| funext fun g => ((congrArg φ.1 (mul_assoc ..).symm).trans (level _ _ b)).trans
    (f.of_pow (h := s) ⟨fun w x => (congrArg (Commute x ·.1) (congrFun one w)).mpr (.one_right x), mem_silent.1 a⟩ (fun _ _ => ⟨1, by simp⟩) _)
  have y := shift_period t (g := NormOneGroup.real D ∅ r * (NormOneGroup.real D ∅ r * s * l)⁻¹) (fun u => c.congr
    (mul_mem_cancel_right (mem_cylinder.2 (mul_mem (silent_le_core (real_silent r)) (inv_mem core))))
    (by rw [map_mul, ← Full.toGc_toG, proj_toG]; simp [one, G.realPart_of_level b])) ψ
  conv_rhs => rw [← shift_dot, mul_assoc, Subgroup.coe_mul, shift_mul, x, ← shift_mul, ((plain_of_mem_averagingSubgroup m).commute r).eq, ← y]
  rw [dot_shift, ← shift_mul, ← shift_mul]; congr 3; simp [mul_assoc]

end SteinbergForms.Definite.Wang.Signs
