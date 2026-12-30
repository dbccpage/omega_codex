import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.Tilt
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.PadicExponential
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.PeriodInverses
import Gln.PadicHodgeTheory.DeRham.PeriodRings.CyclotomicPeriod

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

variable (p) in
structure Periods (B : Type) [NormedCommRing B] [NormedAlgebra ℚ_[p] B] [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] where
  j : Ainf p →+* B
  r : ℝ
  norm_j : ∀ a, ‖j a‖ ≤ 1
  smul_j : ∀ (g : PadicAbsoluteGaloisGroup₃ p) a, g • j a = j (WittVector.map (flatMap g) a)
  smul_const : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (c : ℚ_[p]), g • algebraMap ℚ_[p] B c = algebraMap ℚ_[p] B c
  norm_smul : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (b : B), ‖g • b‖ = ‖b‖
  le_r : 𝐪 ≤ r
  r_lt : r < 1
  norm_prime_aux : ‖j ⟦pF p⟧ₜ‖ ≤ r
  inv_root : ∀ c > 1, ∃ n v, j ⟦rt n (pF p)⟧ₜ * v = 1 ∧ ‖v‖ ≤ c
  inv_eps : ∃ c ≥ 1, ∀ n i : ℕ, ¬ p ^ n ∣ i → ∃ v, (j ⟦rt n (epsF p)⟧ₜ ^ i - 1) * v = 1 ∧ ‖v‖ ≤ c

variable (p) in
def periodsI : Periods p (ExtendedRobbaInterval p) where
  j := ainfToRobbaInterval p
  r := 𝐪 ^ rad p
  norm_j := norm_toInterval_le_one
  smul_j g := robbaIntervalMap_toInterval (.gal g)
  smul_const g := (robbaIntervalMap (.gal g)).commutes
  norm_smul g := norm_robbaIntervalMap (.gal g)
  le_r := PeriodsAux.q_le_rad
  r_lt := PeriodAux.q_rad_lt_one
  norm_prime_aux := PeriodsAux.norm_teichmuller_primeFlat_le
  inv_root _ := PeriodsAux.exists_inv_root
  inv_eps := PeriodsAux.exists_inv_eps

variable (p) in
def periodsB : Periods p (ExtendedRobbaField p) where
  j := ainfToRobbaField p
  r := 𝐪 ^ rad p
  norm_j := norm_toRobba_le_one
  smul_j g := robbaMap_toRobba (.gal g)
  smul_const g := (robbaMap (.gal g)).commutes
  norm_smul g := norm_robbaMap (.gal g)
  le_r := PeriodsAux.q_le_rad
  r_lt := PeriodAux.q_rad_lt_one
  norm_prime_aux := (PeriodAux.norm_res_le (ainfToRobbaInterval p _)).trans PeriodsAux.norm_teichmuller_primeFlat_le
  inv_root c h := by
    obtain ⟨n, v, hv, le⟩ := PeriodsAux.exists_inv_root (p := p) h
    exact ⟨n, res p v, by rw [← res_toInterval, ← map_mul, hv, map_one], (PeriodAux.norm_res_le v).trans le⟩
  inv_eps := by
    obtain ⟨c, hc, h⟩ := PeriodsAux.exists_inv_eps (p := p)
    refine ⟨c, hc, fun n i hi => ?_⟩
    obtain ⟨v, hv, le⟩ := h n i hi
    refine ⟨res p v, ?_, (PeriodAux.norm_res_le v).trans le⟩
    have := congrArg (res p) hv
    rwa [map_mul, map_sub, map_pow, map_one] at this

variable {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra ℚ_[p] B]
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (𝒬 : Periods p B)

variable {B' : Type} [NormedCommRing B'] [NormOneClass B'] [IsUltrametricDist B'] [CompleteSpace B'] [NormedAlgebra ℚ_[p] B']
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B'] (𝒬' : Periods p B')

structure Periods.IsHom (k : ℕ) (φ : B →ₐ[ℚ_[p]] B') : Prop where
  norm_le : ∀ b, ‖φ b‖ ≤ ‖b‖
  smul : ∀ (g : PadicAbsoluteGaloisGroup₃ p) b, φ (g • b) = g • φ b
  map_j : ∀ a, φ (𝒬.j a) = 𝒬'.j (WittVector.frobenius^[k] a)

theorem isHom_res : (periodsI p).IsHom (periodsB p) 0 (res p) :=
  ⟨PeriodAux.norm_res_le, fun g => res_robbaIntervalMap (.gal g), res_toInterval⟩
theorem isHom_frob : (periodsI p).IsHom (periodsB p) 1 (frob p) :=
  ⟨PeriodAux.norm_frob_le, fun g => frob_robbaIntervalMap (.gal g), frob_toInterval⟩

namespace Periods

def lg (x : Flat p) : B := padicBanachLog p (𝒬.j ⟦x⟧ₜ)

omit [CompleteSpace B] in
theorem norm_sub_one_le {x : Flat p} {n : ℕ} (h : nrm (x - 1) ≤ 𝐪 ^ p ^ n) : ‖𝒬.j ⟦x⟧ₜ - 1‖ ≤ 𝒬.r ^ (n + 1) := by
  have dvd : pF p ∣ rt n x - 1 := by
    rw [flat_dvd_iff, tiltNorm_pFlat]
    refine le_of_pow_le_pow_left₀ (pow_ne_zero n (Fact.out : p.Prime).ne_zero) PeriodAux.q_pos.le ?_
    rwa [← nrm_pow, sub_pow_char_pow, root_pow₂, one_pow]
  obtain ⟨z, hz⟩ := dvd
  obtain ⟨b, hb⟩ := CycloAux.exists_teich_sub_one (rt n x)
  have e := congrArg 𝒬.j (eq_add_of_sub_eq hb)
  rw [hz, map_sub, map_one, map_add, map_mul, map_mul, map_mul, map_natCast, mul_comm, mul_comm (𝒬.j ⟦pF p⟧ₜ)] at e
  have np : ‖(p : B)‖ = 𝐪 := by rw [← map_natCast (algebraMap ℚ_[p] B), norm_algebraMap', Padic.norm_p]
  have le : ‖𝒬.j ⟦rt n x⟧ₜ - 1‖ ≤ 𝒬.r := by
    rw [e]
    exact LogAux.add_le ((LogAux.mul_le (𝒬.norm_j _)).trans (np.trans_le 𝒬.le_r))
      ((LogAux.mul_le (𝒬.norm_j _)).trans 𝒬.norm_prime_aux)
  have := LogAux.steps le 𝒬.le_r 𝒬.r_lt.le n
  rw [← map_pow, ← map_pow, root_pow₂] at this
  rw [pow_succ]
  exact this.trans (mul_le_mul_of_nonneg_left le (pow_nonneg ((norm_nonneg _).trans le) n))
omit [CompleteSpace B] in
theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.PeriodsAux.lt_one {x : Flat p} (h : nrm (x - 1) ≤ 𝐪) : ‖𝒬.j ⟦x⟧ₜ - 1‖ < 1 := by
  have := 𝒬.norm_sub_one_le (x := x) (n := 0) (by rwa [pow_zero, pow_one])
  rw [zero_add, pow_one] at this
  exact this.trans_lt 𝒬.r_lt
theorem periodLog_mul {x y : Flat p} (hx : nrm (x - 1) ≤ 𝐪) (hy : nrm (y - 1) ≤ 𝐪) : 𝒬.lg (x * y) = 𝒬.lg x + 𝒬.lg y := by
  rw [lg, map_mul, map_mul, padicBanachLog_mul (PeriodsAux.lt_one 𝒬 hx) (PeriodsAux.lt_one 𝒬 hy), lg, lg]
theorem smul_periodLog (g : PadicAbsoluteGaloisGroup₃ p) {x : Flat p} (hx : nrm (x - 1) ≤ 𝐪) : g • 𝒬.lg x = 𝒬.lg (g • x) := by
  let f : B →ₐ[ℚ_[p]] B := { MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) B g with commutes' := 𝒬.smul_const g }
  have := map_padicLog f (AddMonoidHomClass.isometry_of_norm f (𝒬.norm_smul g)).continuous (PeriodsAux.lt_one 𝒬 hx)
  rw [lg, lg, smul_flat_def, ← WittVector.map_teichmuller, ← 𝒬.smul_j]
  exact this

end Periods

theorem periodLog_epsPow (κ : ℤ_[p]) : (periodsI p).lg (epsPow κ) = (κ : ℚ_[p]) • tI p :=
  log_flat_eq_smul_period_t (y := ⟨fun n => (eps p).1 n ^ κ.appr n, fun n => by
    beta_reduce
    rw [pow_right_comm, (eps p).2 n]
    exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 (PadicInt.zmod_congr_of_sub_mem_span n _ _ _
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ) (κ.appr_spec _)) (κ.appr_spec _)))
      (eps_prim n).pow_eq_one⟩) fun _ => rfl
theorem periodLog_eq_res_log {x : Flat p} (hx : nrm (x - 1) ≤ 𝐪) : (periodsB p).lg x = res p (DeRhamLocal.lg x) :=
  (map_padicLog (res p) continuous_res (PeriodAux.lt_one hx)).symm
theorem exists_flat_near (n : ℕ) {y : ℂ_[p]} (h : ‖y - 1‖ ≤ 𝐪 ^ (n + 2)) : ∃ z : Flat p, sharp p z = y ∧ nrm (z - 1) ≤ 𝐪 ^ p ^ n := by
  obtain ⟨w, rfl, hw⟩ := exists_root_near h
  obtain ⟨x, rfl⟩ := exists_sharp_eq (LogAux.norm_le_one (hw.trans PeriodAux.q_lt_one.le))
  have c := (TiltAux.coeff_eq_mk (x := x) (n := 0) (a := 1)).2 (by rwa [PeriodAux.root_zero₃, map_one])
  have le := (nrm_le_iff_coeff (x := x - 1) (n := 0)).2 (by rw [map_sub, c, map_one, map_one, sub_self])
  rw [pow_zero, pow_one] at le
  refine ⟨x ^ p ^ n, map_pow .., ?_⟩
  rw [← one_pow (p ^ n), ← sub_pow_char_pow, nrm_pow]
  exact pow_le_pow_left₀ (nrm_nonneg _) le _
omit [NormOneClass B] [CompleteSpace B] in
theorem Periods.norm_coeff_le (P : Polynomial B) {c : ℝ} (h : ∀ z : Flat p, ‖P.eval (𝒬.j ⟦z⟧ₜ)‖ ≤ c) (i : ℕ) : ‖P.coeff i‖ ≤ c := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, cop, hi, deg⟩ : ∃ N, ¬ p ∣ N ∧ i < N ∧ P.natDegree < N := by
    have := Nat.le_mul_of_pos_left (i + P.natDegree) hp.pos
    exact ⟨p * (i + P.natDegree) + 1, fun d => hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right _ _)).1 d),
      by omega, by omega⟩
  obtain ⟨ζ, hζ⟩ := PeriodsAux.exists_primitiveRoot cop
  have e : ∑ l ∈ Finset.range N, 𝒬.j (⟦ζ ^ l⟧ₜ ^ (N - i)) * P.eval (𝒬.j ⟦ζ ^ l⟧ₜ) = N * P.coeff i := by
    have s : ∀ k ∈ Finset.range N, ∑ l ∈ Finset.range N, 𝒬.j (⟦ζ ^ l⟧ₜ ^ (N - i)) * (P.coeff k * 𝒬.j ⟦ζ ^ l⟧ₜ ^ k) =
        if k = i then N * P.coeff k else 0 := fun k hk => by
      have := congrArg (fun a => 𝒬.j a * P.coeff k) (PeriodsAux.sum_pow_eq hζ hi (Finset.mem_range.1 hk))
      simp only [apply_ite 𝒬.j, map_natCast, map_zero, ite_mul, zero_mul, map_sum, Finset.sum_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul, map_pow]
      ring
    simp only [Polynomial.eval_eq_sum_range' deg, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl s, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi)]
  rw [← PeriodsAux.inv_smul_natCast_mul cop (P.coeff i), _root_.norm_smul, PeriodsAux.norm_inv_natCast cop, one_mul, ← e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0)) fun l _ =>
    (LogAux.mul_le (𝒬.norm_j _)).trans (h _)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
