import Gln.PadicHodgeTheory.DeRham.RobbaRings.Basic
import Gln.PadicHodgeTheory.DeRham.RobbaRings.DenseLocalization

noncomputable section

namespace DeRhamLocal

open WittVector Filter Topology ActionAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_robbaMap (e : Isom p) : ∃ f : ExtendedRobbaField p →ₐ[ℚ_[p]] ExtendedRobbaField p, (∀ b, ‖f b‖ = ‖b‖) ∧
    ∀ a, f (ainfToRobbaField p a) = ainfToRobbaField p (WittVector.map e.hom a) := by
  have key : ∀ (a : Ainf p) (k : ℕ) (b c : ExtendedRobbaField p), ainfToRobbaField p (piA p) ^ k * b = ainfToRobbaField p a →
      ainfToRobbaField p (WittVector.map e.hom (piA p)) ^ k * c = ainfToRobbaField p (WittVector.map e.hom a) → ‖c‖ = ‖b‖ :=
    fun a k b c hb hc => by
      have h₁ := congrArg norm hb
      have h₂ := congrArg norm hc
      rw [norm_mul, norm_pow] at h₁ h₂
      rw [norm_toRobba_map, norm_toRobba_map, ← h₁] at h₂
      exact mul_left_cancel₀ (pow_ne_zero k (norm_ne_zero_iff.2 (isUnit_toRobba_p_mul_teichmuller pFlat_ne_zero).ne_zero)) h₂
  obtain ⟨F, le, hF⟩ := denseB.exists_extend (isUnit_toRobba_p_mul_teichmuller pFlat_ne_zero) ((ainfToRobbaField p).comp (WittVector.map e.hom))
    (by rw [RingHom.comp_apply, map_p_mul_teichmuller_pFlat]; exact isUnit_toRobba_p_mul_teichmuller (isom_ne_zero e pFlat_ne_zero))
    fun a k b c hb hc => (key a k b c hb hc).le
  refine ⟨toAlg F fun c => by rw [← jB_zW_eq_algebraMap, hF, RingHom.comp_apply, map_padicIntToAinf], fun b => ?_, hF⟩
  refine denseB.induction (P := fun b => ‖F b‖ = ‖b‖)
    (isClosed_eq (continuous_of_norm_le F le).norm continuous_norm) (fun a k b hb => key a k b _ hb ?_) b
  have := congrArg F hb
  rwa [map_mul, map_pow, hF, hF] at this

def robbaMap (e : Isom p) : ExtendedRobbaField p →ₐ[ℚ_[p]] ExtendedRobbaField p := (exists_robbaMap e).choose
theorem norm_robbaMap (e : Isom p) (b : ExtendedRobbaField p) : ‖robbaMap e b‖ = ‖b‖ := (exists_robbaMap e).choose_spec.1 b
theorem robbaMap_toRobba (e : Isom p) (a : Ainf p) : robbaMap e (ainfToRobbaField p a) = ainfToRobbaField p (WittVector.map e.hom a) :=
  (exists_robbaMap e).choose_spec.2 a
theorem continuous_robbaMap (e : Isom p) : Continuous (robbaMap e) :=
  continuous_of_norm_le (robbaMap e : ExtendedRobbaField p →+* ExtendedRobbaField p) fun b => (norm_robbaMap e b).le

theorem exists_robbaIntervalMap (e : Isom p) : ∃ f : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaInterval p,
    (∀ b, res p (f b) = robbaMap e (res p b)) ∧ ∀ b, frob p (f b) = robbaMap e (frob p b) := by
  have hu : IsUnit (ainfToRobbaInterval p (WittVector.map e.hom (piA p))) := by
    rw [map_p_mul_teichmuller_pFlat]; exact isUnit_toInterval_p_mul_teichmuller (isom_ne_zero e pFlat_ne_zero)
  have key : ∀ ρ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p, (∀ a, ρ (ainfToRobbaInterval p (WittVector.map e.hom a)) = robbaMap e (ρ (ainfToRobbaInterval p a))) →
      ∀ (a : Ainf p) (k : ℕ) (b c : ExtendedRobbaInterval p), ainfToRobbaInterval p (piA p) ^ k * b = ainfToRobbaInterval p a →
      ainfToRobbaInterval p (WittVector.map e.hom (piA p)) ^ k * c = ainfToRobbaInterval p (WittVector.map e.hom a) → ‖ρ c‖ = ‖ρ b‖ :=
    fun ρ hρ a k b c hb hc => by
      rw [← norm_robbaMap e (ρ b)]
      refine congrArg norm (((hu.map ρ).pow k).mul_left_cancel ?_)
      conv_lhs => rw [← map_pow, ← map_mul, hc, hρ, ← hb]
      rw [hρ, map_mul ρ, map_mul (robbaMap e), map_pow ρ, map_pow (robbaMap e)]
  have hr : ∀ a, res p (ainfToRobbaInterval p (WittVector.map e.hom a)) = robbaMap e (res p (ainfToRobbaInterval p a)) := fun a => by
    rw [res_toInterval, res_toInterval, robbaMap_toRobba]
  have hf : ∀ a, frob p (ainfToRobbaInterval p (WittVector.map e.hom a)) = robbaMap e (frob p (ainfToRobbaInterval p a)) := fun a => by
    rw [frob_toInterval, frob_toInterval, robbaMap_toRobba, frobenius_map]
  obtain ⟨F, le, hF⟩ := denseI.exists_extend (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) ((ainfToRobbaInterval p).comp (WittVector.map e.hom)) hu
    fun a k b c hb hc => by rw [norm_robbaInterval_eq_max, norm_robbaInterval_eq_max, key _ hr a k b c hb hc, key _ hf a k b c hb hc]
  have cF := continuous_of_norm_le F le
  refine ⟨toAlg F fun c => by rw [← jI_zW_eq_algebraMap, hF, RingHom.comp_apply, map_padicIntToAinf], ?_, ?_⟩
  · exact denseI.ext (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) (F := (res p : ExtendedRobbaInterval p →+* ExtendedRobbaField p).comp F)
      (G := ((robbaMap e).comp (res p) : ExtendedRobbaInterval p →+* ExtendedRobbaField p)) (continuous_res.comp cF)
      ((continuous_robbaMap e).comp continuous_res) fun a => (congrArg (res p) (hF a)).trans (hr a)
  · exact denseI.ext (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) (F := (frob p : ExtendedRobbaInterval p →+* ExtendedRobbaField p).comp F)
      (G := ((robbaMap e).comp (frob p) : ExtendedRobbaInterval p →+* ExtendedRobbaField p)) (continuous_frob.comp cF)
      ((continuous_robbaMap e).comp continuous_frob) fun a => (congrArg (frob p) (hF a)).trans (hf a)

def robbaIntervalMap (e : Isom p) : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaInterval p := (exists_robbaIntervalMap e).choose
theorem res_robbaIntervalMap (e : Isom p) (b : ExtendedRobbaInterval p) : res p (robbaIntervalMap e b) = robbaMap e (res p b) := (exists_robbaIntervalMap e).choose_spec.1 b
theorem frob_robbaIntervalMap (e : Isom p) (b : ExtendedRobbaInterval p) : frob p (robbaIntervalMap e b) = robbaMap e (frob p b) :=
  (exists_robbaIntervalMap e).choose_spec.2 b
theorem norm_robbaIntervalMap (e : Isom p) (b : ExtendedRobbaInterval p) : ‖robbaIntervalMap e b‖ = ‖b‖ := by
  rw [norm_robbaInterval_eq_max, norm_robbaInterval_eq_max, res_robbaIntervalMap, frob_robbaIntervalMap, norm_robbaMap, norm_robbaMap]
private theorem ext_robbaInterval {b c : ExtendedRobbaInterval p} (h₁ : res p b = res p c) (h₂ : frob p b = frob p c) : b = c :=
  Subtype.ext (Prod.ext h₁ h₂)
theorem robbaIntervalMap_toInterval (e : Isom p) (a : Ainf p) : robbaIntervalMap e (ainfToRobbaInterval p a) = ainfToRobbaInterval p (WittVector.map e.hom a) :=
  ext_robbaInterval (by rw [res_robbaIntervalMap, res_toInterval, res_toInterval, robbaMap_toRobba]) (by rw [frob_robbaIntervalMap, frob_toInterval, frob_toInterval, robbaMap_toRobba, frobenius_map])
theorem continuous_robbaIntervalMap (e : Isom p) : Continuous (robbaIntervalMap e) :=
  continuous_of_norm_le (robbaIntervalMap e : ExtendedRobbaInterval p →+* ExtendedRobbaInterval p) fun b => (norm_robbaIntervalMap e b).le
theorem exists_fixes_norm_robbaMap_sub_le (b : ExtendedRobbaField p) {η : ℝ} (pos : 0 < η) :
    ∃ S, ∀ e : Isom p, e.Fixes S → ‖robbaMap e b - b‖ ≤ η := by
  have closed : IsClosed {b : ExtendedRobbaField p | Tendsto (fun e => robbaMap e b) (fixing p) (𝓝 b)} := by
    refine isClosed_of_closure_subset fun b hb => tendsto_fixing.2 fun η pos => ?_
    obtain ⟨c, hc, near⟩ := Metric.mem_closure_iff.1 hb (η / 3) (by positivity)
    obtain ⟨S, hS⟩ := tendsto_fixing.1 hc (η / 3) (by positivity)
    refine ⟨S, fun e he => ?_⟩
    rw [dist_eq_norm] at near
    have h₁ : robbaMap e b - b = robbaMap e (b - c) + (robbaMap e c - c) - (b - c) := by rw [map_sub]; ring
    have h₂ := norm_sub_le (robbaMap e (b - c) + (robbaMap e c - c)) (b - c)
    have h₃ := norm_add_le (robbaMap e (b - c)) (robbaMap e c - c)
    rw [norm_robbaMap] at h₃
    rw [h₁]
    linarith [hS e he]
  have teich : ∀ x : Flat p, Tendsto (fun e => robbaMap e (ainfToRobbaField p (teichmuller p x))) (fixing p)
      (𝓝 (ainfToRobbaField p (teichmuller p x))) := fun x => tendsto_fixing.2 fun η pos => by
    obtain ⟨δ, δpos, hδ⟩ := exists_teichmuller_near (p := p) pos
    obtain ⟨S, hS⟩ := exists_fixes_nrm_le x δpos
    exact ⟨S, fun e he => by rw [robbaMap_toRobba, map_teichmuller]; exact hδ _ _ (hS e he)⟩
  have hj : ∀ a : Ainf p, Tendsto (fun e => robbaMap e (ainfToRobbaField p a)) (fixing p) (𝓝 (ainfToRobbaField p a)) := fun a => by
    refine closed.mem_of_tendsto (tendsto_expansion (ainfToRobbaField p) norm_toRobba_le_one norm_p_B a) (.of_forall fun N => ?_)
    simp only [Set.mem_ofPred_eq, map_sum, map_mul, map_pow, map_natCast]
    exact tendsto_finsetSum _ fun n _ => (teich _).const_mul _
  refine tendsto_fixing.1 (denseB.induction closed (fun a k b hb => ?_) b) η pos
  have ne := ((isUnit_toRobba_p_mul_teichmuller (pFlat_ne_zero (p := p))).pow k).ne_zero
  rw [eq_div_of_mul_eq ne ((mul_comm _ _).trans hb)]
  simp only [map_div₀, map_pow]
  exact (hj a).div ((hj _).pow k) ne
theorem exists_fixes_norm_robbaIntervalMap_sub_le (b : ExtendedRobbaInterval p) {η : ℝ} (pos : 0 < η) :
    ∃ S, ∀ e : Isom p, e.Fixes S → ‖robbaIntervalMap e b - b‖ ≤ η := by
  classical
  obtain ⟨S, hS⟩ := exists_fixes_norm_robbaMap_sub_le (res p b) pos
  obtain ⟨T, hT⟩ := exists_fixes_norm_robbaMap_sub_le (frob p b) pos
  refine ⟨S ∪ T, fun e he => ?_⟩
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_robbaIntervalMap, frob_robbaIntervalMap]
  exact max_le (hS e (he.mono Finset.subset_union_left)) (hT e (he.mono Finset.subset_union_right))

instance : MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaField p) where
  smul g b := robbaMap (.gal g) b
  one_smul := denseB.ext (isUnit_toRobba_p_mul_teichmuller pFlat_ne_zero) (F := (robbaMap (.gal (1 : PadicAbsoluteGaloisGroup₃ p)) : ExtendedRobbaField p →+* ExtendedRobbaField p)) (G := RingHom.id _)
    (continuous_robbaMap _) continuous_id fun a => (robbaMap_toRobba _ a).trans (congrArg _ (map_gal_one a))
  mul_smul g h := denseB.ext (isUnit_toRobba_p_mul_teichmuller pFlat_ne_zero) (F := (robbaMap (.gal (g * h)) : ExtendedRobbaField p →+* ExtendedRobbaField p))
    (G := ((robbaMap (.gal g)).comp (robbaMap (.gal h)) : ExtendedRobbaField p →+* ExtendedRobbaField p)) (continuous_robbaMap _)
    ((continuous_robbaMap _).comp (continuous_robbaMap _)) fun a => by
      change robbaMap _ _ = robbaMap _ (robbaMap _ _)
      rw [robbaMap_toRobba, robbaMap_toRobba, robbaMap_toRobba, map_gal_mul]
  smul_zero g := map_zero (robbaMap (.gal g))
  smul_add g := map_add (robbaMap (.gal g))
  smul_one g := map_one (robbaMap (.gal g))
  smul_mul g := map_mul (robbaMap (.gal g))

instance : MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) where
  smul g b := robbaIntervalMap (.gal g) b
  one_smul := denseI.ext (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) (F := (robbaIntervalMap (.gal (1 : PadicAbsoluteGaloisGroup₃ p)) : ExtendedRobbaInterval p →+* ExtendedRobbaInterval p)) (G := RingHom.id _)
    (continuous_robbaIntervalMap _) continuous_id fun a => (robbaIntervalMap_toInterval _ a).trans (congrArg _ (map_gal_one a))
  mul_smul g h := denseI.ext (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) (F := (robbaIntervalMap (.gal (g * h)) : ExtendedRobbaInterval p →+* ExtendedRobbaInterval p))
    (G := ((robbaIntervalMap (.gal g)).comp (robbaIntervalMap (.gal h)) : ExtendedRobbaInterval p →+* ExtendedRobbaInterval p)) (continuous_robbaIntervalMap _)
    ((continuous_robbaIntervalMap _).comp (continuous_robbaIntervalMap _)) fun a => by
      change robbaIntervalMap _ _ = robbaIntervalMap _ (robbaIntervalMap _ _)
      rw [robbaIntervalMap_toInterval, robbaIntervalMap_toInterval, robbaIntervalMap_toInterval, map_gal_mul]
  smul_zero g := map_zero (robbaIntervalMap (.gal g))
  smul_add g := map_add (robbaIntervalMap (.gal g))
  smul_one g := map_one (robbaIntervalMap (.gal g))
  smul_mul g := map_mul (robbaIntervalMap (.gal g))

theorem smul_eq_robbaMap (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaField p) : g • b = robbaMap (.gal g) b := rfl
theorem smul_eq_robbaIntervalMap (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : g • b = robbaIntervalMap (.gal g) b := rfl
theorem continuous_orbit_robba (b : ExtendedRobbaField p) : Continuous fun g : PadicAbsoluteGaloisGroup₃ p => g • b :=
  continuous_orbit (fun g => norm_robbaMap (.gal g)) b fun _ pos =>
    (exists_fixes_norm_robbaMap_sub_le b pos).imp fun _ h g => h (.gal g)
theorem continuous_orbit_robbaInterval (b : ExtendedRobbaInterval p) : Continuous fun g : PadicAbsoluteGaloisGroup₃ p => g • b :=
  continuous_orbit (fun g => norm_robbaIntervalMap (.gal g)) b fun _ pos =>
    (exists_fixes_norm_robbaIntervalMap_sub_le b pos).imp fun _ h g => h (.gal g)

variable (p) in
theorem exists_thetaI : ∃ θ : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ℂ_[p], (∀ b, ‖θ b‖ ≤ ‖b‖) ∧ ∀ a, θ (ainfToRobbaInterval p a) = theta p a := by
  obtain ⟨F, le, hF⟩ := denseI.exists_extend (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) (theta p)
    (Ne.isUnit (norm_pos_iff.1 (norm_theta_p_mul_teichmuller_pFlat (p := p) ▸ mul_pos q_pos q_pos))) theta_bound
  exact ⟨toAlg F fun c => by rw [← jI_zW_eq_algebraMap, hF, theta_padicIntToAinf], le, hF⟩

variable (p) in
def thetaI : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ℂ_[p] := (exists_thetaI p).choose
theorem norm_thetaI_le (b : ExtendedRobbaInterval p) : ‖thetaI p b‖ ≤ ‖b‖ := (exists_thetaI p).choose_spec.1 b
theorem thetaInterval_toInterval (a : Ainf p) : thetaI p (ainfToRobbaInterval p a) = theta p a := (exists_thetaI p).choose_spec.2 a
theorem thetaI_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : thetaI p (g • b) = galoisPadicComplex g (thetaI p b) := by
  have cθ : Continuous (thetaI p) := continuous_of_norm_le (thetaI p : ExtendedRobbaInterval p →+* ℂ_[p]) norm_thetaI_le
  refine denseI.ext (isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero) (F := ((thetaI p).comp (robbaIntervalMap (.gal g)) : ExtendedRobbaInterval p →+* ℂ_[p]))
    (G := (galoisPadicComplex g).comp (thetaI p : ExtendedRobbaInterval p →+* ℂ_[p])) (cθ.comp (continuous_robbaIntervalMap _))
    ((continuous_of_norm_le _ fun c => (norm_galoisPadicComplex g c).le).comp cθ) (fun a => ?_) b
  change thetaI p (robbaIntervalMap _ _) = galoisPadicComplex g (thetaI p _)
  rw [robbaIntervalMap_toInterval, thetaInterval_toInterval, thetaInterval_toInterval]
  exact theta_map_gal g a
theorem thetaI_eq_zero_iff {b : ExtendedRobbaInterval p} : thetaI p b = 0 ↔ ainfToRobbaInterval p (omega p) ∣ b := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨c, rfl⟩
    rw [map_mul, thetaInterval_toInterval, theta_eq_zero_iff.2 dvd_rfl, zero_mul]
  change b ∈ {b | ainfToRobbaInterval p (omega p) ∣ b}
  rw [← (isClosed_dvd omega_ne_zero).closure_eq, Metric.mem_closure_iff]
  intro η pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 𝐪 ^ n < η / 2 := exists_pow_lt_of_lt_one (half_pos pos) (q_lt_one (p := p))
  have qn := pow_pos (q_pos (p := p)) n
  obtain ⟨a, k, b', hb, near⟩ := denseI b _ qn
  have small : ‖thetaI p b'‖ ≤ 𝐪 ^ n := by
    have := (norm_thetaI_le (b - b')).trans near
    rwa [map_sub, h, zero_sub, norm_neg] at this
  obtain ⟨x, hx⟩ := exists_sharp_eq (c := thetaI p b' / (p : ℂ_[p]) ^ n) (by
    rw [norm_div, norm_pow, norm_p_C]; exact (div_le_one qn).2 small)
  have pn : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have e : ainfToRobbaInterval p (piA p) ^ k * (b' - ainfToRobbaInterval p ((p : Ainf p) ^ n * teichmuller p x)) =
      ainfToRobbaInterval p (a - piA p ^ k * ((p : Ainf p) ^ n * teichmuller p x)) := by
    rw [mul_sub, hb, map_sub, map_mul _ (piA p ^ k), map_pow]
  have zero : thetaI p (b' - ainfToRobbaInterval p ((p : Ainf p) ^ n * teichmuller p x)) = 0 := by
    rw [map_sub, thetaInterval_toInterval, map_mul, map_pow, map_natCast, theta_teichmuller, hx, mul_div_cancel₀ _ pn, sub_self]
  refine ⟨b' - ainfToRobbaInterval p ((p : Ainf p) ^ n * teichmuller p x), ?_, ?_⟩
  · refine ((isUnit_toInterval_p_mul_teichmuller pFlat_ne_zero).pow k).dvd_mul_left.1 ?_
    rw [e]
    refine map_dvd _ (theta_eq_zero_iff.1 ?_)
    rw [← thetaInterval_toInterval, ← e, map_mul, zero, mul_zero]
  · have hp : ‖(p : ExtendedRobbaInterval p) ^ n‖ = 𝐪 ^ n := by
      rw [norm_robbaInterval_eq_max, map_pow, map_pow, map_natCast, map_natCast, max_self, norm_pow, norm_p_B]
    have le : ‖ainfToRobbaInterval p ((p : Ainf p) ^ n * teichmuller p x)‖ ≤ 𝐪 ^ n := by
      rw [map_mul, map_pow, map_natCast]
      refine (norm_mul_le _ _).trans ?_
      rw [hp]
      exact mul_le_of_le_one_right qn.le (norm_toInterval_le_one _)
    rw [dist_eq_norm, ← sub_add]
    linarith [norm_add_le (b - b') (ainfToRobbaInterval p ((p : Ainf p) ^ n * teichmuller p x))]

end DeRhamLocal
