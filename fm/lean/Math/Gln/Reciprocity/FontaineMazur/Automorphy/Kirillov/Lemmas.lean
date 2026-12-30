import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.Local
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Volume
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.EulerFactors
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree

open NumberField Filter MeasureTheory Set Real
open FontaineMazurTheory.Automorphy.Hecke (act push HasMass away algebra IsSpherical)

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F : G K n → ℂ}

theorem whittaker_equivariant (hF : IsAutomorphic F) (cont : Continuous F) (x : Fin n → Fin n → Adele K) (g : G K n) :
    psi K (superSum x) * whittaker F (upper x * g) = whittaker F g := by
  rw [hF.fixedBy.whittaker_upper cont, ← mul_assoc, psi_mul_conj, one_mul]

variable (K n) in
theorem exists_tube_volumes : ∃ C : ℕ, ∀ᶠ M : ℕ in divisible,
    quotientMeasure (unipotent n K) (tube (ball K n M)) ≤ (M ^ C : ℕ) ∧
      1 ≤ (M ^ C : ℕ) * quotientMeasure (unipotent n K) (tube (near K n M)) := by
  obtain ⟨c, up⟩ := exists_quotientMeasure_ball_le K n
  obtain ⟨d, low⟩ := exists_le_quotientMeasure K n
  refine ⟨c + d, ?_⟩
  filter_upwards [divisible_le_atTop up, divisible_le_atTop low, eventually_ge_nat 1] with M up low pos
  have le {e} (h : e ≤ c + d) : (M : ENNReal) ^ e ≤ (M ^ (c + d) : ℕ) := mod_cast Nat.pow_le_pow_right pos h
  exact ⟨((measure_mono fun _ => mem_tube'.1).trans up).trans (le (by omega)),
    (low _ _ fun γ hγ g hg => mul_mem_mul (mem_unip.2 (mem_unipotent_iff_exists.1 (rat_mem_unipotent hγ))) hg).trans
      (mul_le_mul' (le (by omega)) le_rfl)⟩

variable (K) in
theorem exists_slab_volume_le_pow (hn : 0 < n) (c : ℕ) : ∃ C : ℕ, ∀ᶠ M : ℕ in divisible,
    quotientMeasure ⊤ {g : G K n | degree g ∈ Icc 0 (c * log M)} ≤ (M ^ C : ℕ) := by
  obtain ⟨C, -, h⟩ := exists_quotientMeasure_degree_Icc_le K n hn
  refine ⟨2, (eventually_ge (C * c)).mono fun M hM => (h _ _).trans (ENNReal.ofReal_le_natCast.2 ?_)⟩
  grw [sub_zero, ← mul_assoc, hM, log_le_self M.cast_nonneg, sq, Nat.cast_mul]

variable (n) in
theorem exists_finite_form {k : ℕ} {a : Place K → Fin k → ℂ} (ha : IsUnitary a) (c : ℕ) :
    ∃ C : ℕ, ∀ᶠ M : ℕ in divisible, ∀ N, ∃ t ∈ algebra K n N, HasMass (away K n N) (M ^ C) t ∧ ∀ F g, IsSpherical N F →
      ((∀ y, F y ≠ 0 → degree y ≤ degree g + c * log M) → raise (off N a) F g = act t F g) ∧
      ((∀ y, F y ≠ 0 → degree g - c * log M ≤ degree y) → lower (off N a) F g = act (push dual t) F g) := by
  obtain ⟨C, h⟩ := Hecke.exists_hasMass_weighted K n k
  refine ⟨C * (c + 1), (eventually_ge (exp 1)).mono fun M hM N =>
    ⟨_, Hecke.weighted_mem (Hecke.omits_off N a) 1 (c * log M), ?_, fun F g _ =>
      ⟨fun hF => Hecke.raise_eq_act hF _ le_rfl, fun hF => Hecke.lower_eq_act hF _ (by simp)⟩⟩⟩
  refine (h N _ 1 1 _ (Hecke.omits_off N a) (Hecke.norm_off_le (fun v i => (ha v i).le) N) (by simp) (by positivity)).mono
    (fun _ hr => hr.1) ?_
  have pos := (exp_pos 1).trans_le hM
  grw [one_mul, exp_nat_mul, exp_add, exp_nat_mul, exp_log pos, hM, ← pow_succ, pow_mul']

variable (n) in
theorem exists_removal {k : ℕ} {a : Place K → Fin k → ℂ} (ha : IsUnitary a) :
    ∃ C : ℕ, ∀ᶠ M : ℕ in divisible, ∀ N w x, N ∣ M → IsSpherical N w → (∀ y, w y ≠ 0 → x ≤ degree y) →
      ∃ t, HasMass (ball K n (M ^ C)) (M ^ C) t ∧ lower (off M a) w = act t (lower (off N a) w) := by
  obtain ⟨C, h⟩ := Hecke.exists_remove (K := K) (n := n) (k := k)
  refine ⟨C, (eventually_ge_nat 1).mono fun M pos N w x dvd sph low => ?_⟩
  obtain ⟨t, -, mass, eq⟩ := h N M a pos dvd fun v i => (ha v i).le
  exact ⟨t, mass.mono inter_subset_left le_rfl, eq x w low sph⟩

end FontaineMazurTheory.Automorphy.Kirillov
