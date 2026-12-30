import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Chambers
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice

noncomputable section

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles Filter Topology Matrix

section
variable [Datum] {K : Type} [NormedField K] {e : Split K} {v : Place E}

theorem Split.IsAt.exists_ringEquiv (a : e.IsAt v) :
    ∃ ψ : K ≃+* v.adicCompletion E, (∀ x, ‖ψ x‖ = ‖x‖) ∧ ∀ r, ψ (e.val r) = Away.fin v a.ne_lam r := by
  have s : Function.Surjective e.val := fun x => ⟨trd (e.single (.single 0 0 x)), by rw [← e.trace_mat, e.mat_single]; simp⟩
  obtain ⟨ψ, h⟩ : ∃ ψ : K →+* _, ∀ r, ψ (e.val r) = Away.fin v a.ne_lam r :=
    ⟨e.val.liftOfSurjective s ⟨Away.fin v a.ne_lam, fun _ => a.val_eq_zero.1⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  exact ⟨.ofBijective ψ ⟨ψ.injective, fun x => ⟨_, (h _).trans (Scal.fin_single _ x)⟩⟩, s.forall.2 fun r => (congrArg norm (h r)).trans (a r).symm, h⟩

theorem Forms.modulus_gl (a : e.IsAt v) (m) : modulus (e.gl m) = ‖m.1.det‖ := by
  have b : (1 - e.idem) • (e.gl m).1 = (1 - e.idem) • 1 := by
    rw [e.val_gl, smul_add, sub_smul _ _ (e.single _), e.idem_smul_single, one_smul, sub_self, add_zero]
  have b : Away.inf (reducedNorm₂ (e.gl m).1) = 1 := by simpa [reducedNorm_smul, a.idem_eq] using congrArg (Away.inf <| reducedNorm₂ ·) b
  have x : (Away.idele (unitReducedNorm₂ (e.gl m))).1 = Away.adele (reducedNorm₂ (e.gl m).1) + adeleAt lam 1 := rfl
  refine (inorm_eq (Away.idele (unitReducedNorm₂ (e.gl m)))).trans ?_
  rw [x, finprod_eq_single _ v fun w n => ?_]
  · simp [← Away.inf_apply, b, ev_adeleAt_ne a.ne_lam, ← a _, ← e.det_mat, -Split.det_mat]
  · obtain rfl | h := eq_or_ne w lam
    · simp
    · simp [ev_adeleAt_ne h, ← Away.fin_apply h, ← Addr.reducedNorm_fin, a.fin_gl h n]

theorem Forms.modulus_level {N k} (h : k ∈ level N) : modulus k = 1 := by
  obtain ⟨g, m, x⟩ := (isCompact_level (N := N)).exists_isMaxOn ⟨k, h⟩ continuous_modulus.continuousOn
  have a k (h : k ∈ level N) : modulus k ≤ 1 := by simpa [modulus_pos] using x (mul_mem h m : k * g ∈ level N)
  exact (a k h).antisymm (by simpa [inv_le_one₀ (modulus_pos k)] using a _ (inv_mem h))

theorem Forms.exists_central {x : ℝ} (h : 0 < x) : ∃ z, modulus (central z) * x = 1 := by
  let z t := Units.map (Away.proj lam).toMonoidHom (realIdele E t)
  have a t : Away.idele (z t) = realIdele E t := Units.ext <| show Away.adele (Away.proj lam _) + _ = _ from Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w lam
    · simp
    · simp [ev_adeleAt_ne h, Away.ev_proj h]
  have b u : unitReducedNorm₂ (central u) = u ^ 3 := Units.ext (by simp)
  refine ⟨z (Real.log x / 3), ?_⟩
  simp [modulus, b, a, ← Real.exp_nat_mul, mul_div_cancel₀, Real.exp_neg (Real.log x), Real.exp_log h, h.ne']

end

namespace Forms

def power (t x : ℝ) : Circle := .exp (t * Real.log x)

variable {t x y : ℝ}

theorem power_mul (a : x ≠ 0) (b : y ≠ 0) : power t (x * y) = power t x * power t y := by simp [power, Real.log_mul a b, mul_add]
@[simp] theorem power_one : power t 1 = 1 := by simp [power]
@[simp] theorem power_inv : power t x⁻¹ = (power t x)⁻¹ := by simp [power]
@[simp] theorem power_pow (n : ℕ) : power t (x ^ n) = power t x ^ n := by simp [power, mul_left_comm t]

theorem coe_power (h : 0 < x) : (power t x : ℂ) = (x : ℂ) ^ (t * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by simp [h.ne']), ← Complex.ofReal_log h.le, power, Circle.coe_exp]; push_cast; ring_nf

theorem continuous_power {X : Type*} [TopologicalSpace X] {f : X → ℝ} (c : Continuous f) (z : ∀ x, f x ≠ 0) : Continuous fun x => power t (f x) :=
  Circle.exp.continuous.comp (continuous_const.mul (c.log z))

theorem exists_power (h : 1 < x) (c : Circle) {a : ℂ} (z : a ≠ 0) (b d : ℂ) : ∃ t, power t x ^ 3 = c ∧ a + b / power t x + d / power t x ^ 2 ≠ 0 := by
  obtain ⟨μ, m⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ)⁻¹ three_pos
  by_contra! k
  have k (ν : ℂ) (e : ν ^ 3 = μ ^ 3) : a + b * ν + d * ν ^ 2 = 0 := by
    obtain ⟨θ, o⟩ := (Complex.norm_eq_one_iff ν⁻¹).1 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 (by rw [← norm_pow, inv_pow, e, m]; simp))
    have p : power (θ / Real.log x) x = ν⁻¹ := by rw [power, div_mul_cancel₀ _ (Real.log_pos h).ne']; exact o
    simpa [p] using k (θ / Real.log x) (Circle.ext (by simp [p, e, m]))
  obtain ⟨ζ, r⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 three_ne_zero⟩
  have s : 1 + ζ + ζ ^ 2 = 0 := by simpa [Finset.sum_range_succ] using r.geom_sum_eq_zero (by simp)
  have k (n : ℕ) := k (ζ ^ n * μ) (by rw [mul_pow, pow_right_comm, r.pow_eq_one]; simp)
  exact z (by linear_combination (k 0 + k 1 + k 2 - (b * μ + d * μ ^ 2 * (1 - ζ + ζ ^ 2)) * s) / 3)

theorem norm_det_ne {p : ℕ} [Fact p.Prime] (s : GL (Fin 3) ℚ_[p]) : ‖s.1.det‖ ≠ 0 := norm_ne_zero_iff.2 s.det.ne_zero

theorem hasSatake_twist {p : ℕ} [Fact p.Prime] {f : GL (Fin 3) ℚ_[p] → ℂ} {α} (h : HasSatake f α) (t) :
    HasSatake (fun s => power t ‖s.1.det‖ * f s) fun i => α i / power t p where
  unramified s k m := by rw [h.unramified s k m]; simp [(mem_maximalAt.1 m).2]
  sum s i := by
    have d : (minusculeAt p i).1.det = p ^ i.1 := by
      refine det_diagonal.trans ?_
      rw [Fin.prod_univ_three]; fin_cases i <;> simp [pow_succ]
    rw [finsum_mem_congr rfl (g := fun c => power t ‖s.1.det‖ / power t p ^ i.1 * f (s * c.out)), ← mul_finsum_mem, h.sum]
    · fin_cases i <;> simp <;> ring
    · rintro _ ⟨k, rfl⟩
      obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul (maximalAt p) (k.1 * minusculeAt p i)
      congr 1
      rw [Units.val_mul, det_mul, norm_mul, power_mul (norm_det_ne _) (norm_det_ne _)]
      erw [e]
      simp [(mem_maximalAt.1 k.2).2, (mem_maximalAt.1 l.2).2, d, div_eq_mul_inv]

variable [Datum]

structure IsEigen (ω : Scalˣ →ₜ* Circle) (N : ℕ) (α : Place E → Fin 3 → ℂ) (φ : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℂ) : Prop where
  continuous : Continuous fun x : _ × _ => φ x.1 x.2
  left (δ h s) : φ (unitAddr δ * h) (unitMat δ * s) = φ h s
  centre (z h s) : φ (central z * h) s = ω z * φ h s
  right (h s) : ∀ k ∈ level N, φ (h * k) s = φ h s
  satake : ∀ᶠ v in cofinite, ∀ (p : ℕ) [Fact p.Prime] (e : Split ℚ_[p]), e.IsAt v → e.Integral → ∀ h s, HasSatake (fun m => φ (h * e.gl m) s) (α v)

namespace IsEigen

variable {ω N α} {φ φ' : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℂ} (F : IsEigen ω N α φ)
include F

theorem mul_right (c) : IsEigen ω N α fun h s => φ h (s * c) :=
  ⟨F.continuous.comp (continuous_id.prodMap (continuous_mul_const c)), fun δ h s => by rw [mul_assoc, F.left], fun _ _ _ => F.centre ..,
    fun _ _ => F.right _ _, F.satake.mono fun _ a p _ e t i _ _ => a p e t i _ _⟩

theorem add (F' : IsEigen ω N α φ') : IsEigen ω N α fun h s => φ h s + φ' h s :=
  ⟨F.continuous.add F'.continuous, by simp [F.left, F'.left], by simp [F.centre, F'.centre, mul_add], fun h s k m => by rw [F.right _ _ _ m, F'.right _ _ _ m],
    (F.satake.and F'.satake).mono fun _ a p _ e t i h s => (a.1 p e t i h s).add (a.2 p e t i h s)⟩

theorem twist (t) : ∃ ω', IsEigen ω' N (fun v i => α v i / power t (pnorm v)) fun h s => power t (modulus h) * power t ‖s.1.det‖ * φ h s := by
  have z h := (modulus_pos h).ne'
  refine ⟨⟨.mk' (fun u => power t (modulus (central u)) * ω u) (by simp [power_mul, z, mul_mul_mul_comm]),
    (continuous_power (by fun_prop) fun _ => z _).mul ω.continuous⟩, ?_, fun δ h s => ?_, fun u h s => ?_, fun h s k m => ?_, ?_⟩
  · exact ((continuous_power (by fun_prop) fun _ => z _).subtype_val.mul
      (continuous_power (by fun_prop) fun _ => norm_det_ne _).subtype_val).mul F.continuous
  · rw [F.left, Units.val_mul, det_mul, norm_mul, power_mul (norm_det_ne _) (norm_det_ne _), map_mul, power_mul (z _) (z _), modulus_unitAddr]
    simp only [power_inv, val_unitMat, Circle.coe_mul, Circle.coe_inv]; field_simp
  · show _ = ((power t (modulus (central u)) * ω u : Circle) : ℂ) * _
    simp only [F.centre, map_mul, power_mul (z _) (z _), Circle.coe_mul]; ring
  · rw [F.right _ _ _ m, map_mul, modulus_level m, mul_one]
  · filter_upwards [F.satake] with v a p _ e b i h s
    obtain ⟨ψ, iso, -⟩ := b.exists_ringEquiv
    simpa [pnorm_eq iso, modulus_gl b, power_mul (z _) (norm_det_ne _), mul_assoc, mul_left_comm] using
      (hasSatake_twist (a p e b i h s) t).map (.mulLeft ℂ (power t (modulus h) * power t ‖s.1.det‖ : ℂ))

theorem exists_compact : ∃ C : Set (Addrˣ × GL (Fin 3) ℚ_[ℓ]), IsCompact C ∧ ∀ h s, ∃ x ∈ C, ∃ u : Circle, ∀ k, φ (x.1 * k) x.2 = u * φ (h * k) s := by
  obtain ⟨C, C', a, b, c⟩ := cocompact_units
  refine ⟨_, a.prod b, fun h s => ?_⟩
  obtain ⟨z, e⟩ := exists_central (mul_pos (modulus_pos h) ((norm_nonneg _).lt_of_ne' (norm_det_ne s)))
  obtain ⟨δ, m⟩ := c (central z * h) s (by rwa [map_mul, mul_assoc])
  exact ⟨(_, _), m, ω z, by simp [mul_assoc, F.left, F.centre]⟩

theorem exists_form (n : N ≠ 0) (a : ∀ h, IsHarmonic (φ h)) {g s} (z : φ g s ≠ 0) : ∃ F : SteinbergForm, F.α = α := by
  obtain ⟨g, z⟩ : ∃ g, φ g 1 ≠ 0 := by
    have o : IsOpenEmbedding (Units.val : GL (Fin 3) ℚ_[ℓ] → _) := by
      let _ : NormedRing (M3 ℚ_[ℓ]) := Matrix.linftyOpNormedRing
      have : HasSummableGeomSeries (M3 ℚ_[ℓ]) := @instHasSummableGeomSeriesOfCompleteSpace _ _ (inferInstanceAs (CompleteSpace (Fin 3 → Fin 3 → ℚ_[ℓ])))
      exact Units.isOpenEmbedding_val
    obtain ⟨d, k, m, e⟩ := denseRange_matL.exists_mem_open (o.isOpenMap _ (isOpen_iwahoriAt.preimage (continuous_mul_const s)))
      (.image _ ⟨s⁻¹, by simp⟩)
    obtain ⟨δ, rfl⟩ : ∃ δ, unitMat δ = k := ⟨.mk0 d fun h => k.ne_zero (by rw [e, h, map_zero]), Units.ext e.symm⟩
    exact ⟨unitAddr δ * g, by rwa [← (a _).iwahori _ _ m, one_mul, F.left]⟩
  obtain ⟨C, c, r⟩ := F.exists_compact
  obtain ⟨B, p, b⟩ := (c.image F.continuous).isBounded.exists_pos_norm_le
  obtain ⟨M, n, l⟩ := exists_level_conj g n
  refine ⟨⟨fun h s => (B : ℂ)⁻¹ * φ (h * g) s, by simp [z, p.ne'], fun h s => ?_, fun ε e => ?_, by simp [mul_assoc, F.left],
    fun h => (a _).map (.mulLeft _), ω, by simp [mul_assoc, F.centre, mul_left_comm], M, n, fun h s k m => ?_, α, ?_⟩, rfl⟩
  · obtain ⟨x, m, u, e⟩ := r (h * g) s
    have e : φ x.1 x.2 = u * φ (h * g) s := by simpa using e 1
    simpa [e, abs_of_pos p, inv_mul_le_one₀ p] using b _ ⟨x, m, rfl⟩
  · have : ∀ᶠ k in 𝓝 1, ∀ x ∈ C, ‖φ (x.1 * (g⁻¹ * k * g)) x.2 - φ (x.1 * 1) x.2‖ ≤ B * ε :=
      c.eventually_forall_of_forall_eventually fun x _ => (Continuous.tendsto' ((F.continuous.comp₂ (by fun_prop) (by fun_prop)).sub
        (F.continuous.comp₂ (by fun_prop) (by fun_prop))).norm _ 0 (by simp)).eventually_le_const (mul_pos p e)
    refine this.mono fun k t h s => ?_
    obtain ⟨x, m, u, e⟩ := r (h * g) s
    have := t x m
    rw [e, e] at this
    simpa [← mul_sub, mul_assoc, abs_of_pos p, inv_mul_le_iff₀ p] using this
  · rw [← F.right (h * g) s _ (l k m)]; simp [mul_assoc]
  · filter_upwards [F.satake, eventually_glAt_mem g] with v a b p _ e t i h s
    exact (HasSatake.translate (φ := (φ · s)) (a p e t i · s) (b p e t i) h).map (.mulLeft ℂ _)

theorem exists_twist (n : N ≠ 0) (a : ∀ h, IsCochain (φ h)) {c : Circle} (r : ∀ h s, φ h (s * rotationAt ℓ ^ 3) = c * φ h s) {g s} (z : φ g s ≠ 0) :
    ∃ (F : SteinbergForm) (t : ℝ), ∀ v i, α v i = (pnorm v : ℂ) ^ (t * Complex.I) * F.α v i := by
  obtain ⟨t, rfl, z⟩ := exists_power (Nat.one_lt_cast.2 Datum.prime.1.one_lt) c z (φ g (s * rotationAt ℓ)) (φ g (s * rotationAt ℓ ^ 2))
  obtain ⟨ω, T⟩ := F.twist t
  have d s (n : ℕ) : (power t ‖(s * rotationAt ℓ ^ n).1.det‖ : ℂ) = power t ‖s.1.det‖ / power t ℓ ^ n := by
    rw [Units.val_mul, det_mul, norm_mul, power_mul (norm_det_ne _) (norm_det_ne _)]; simp [det_rotationAt, div_eq_mul_inv]
  obtain ⟨F, e⟩ := ((T.add (T.mul_right (rotationAt ℓ))).add (T.mul_right (rotationAt ℓ ^ 2))).exists_form n
    (fun h => ((a h).twist fun x => power t (modulus h) * power t x).average fun s => by rw [r, d, Circle.coe_pow]; field_simp) (g := g) (s := s) <| by
      convert mul_ne_zero (power t (modulus g) * power t ‖s.1.det‖).coe_ne_zero z using 1
      rw [d s 2, ← pow_one (rotationAt ℓ), d s 1, Circle.coe_mul]; ring
  refine ⟨F, t, fun v i => ?_⟩
  rw [e, ← Complex.ofReal_natCast, ← coe_power (one_pos.trans (one_lt_pnorm' v)), mul_div_cancel₀ _ (Circle.coe_ne_zero _)]

end IsEigen

end Forms

end SteinbergRankThree
