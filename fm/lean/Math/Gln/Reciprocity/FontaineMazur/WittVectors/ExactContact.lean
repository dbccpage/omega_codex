import Gln.Reciprocity.FontaineMazur.WittVectors.WeightedTeichmuller
import Gln.Reciprocity.FontaineMazur.WittVectors.Ground

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

open FontaineMazurTheory.Window IsDedekindDomain
open Real (exp log)

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {p L r : ℕ} [hp : Fact p.Prime] {ν : ℝ≥0}

theorem exists_point_of_mem {𝔭 : HeightOneSpectrum (𝓞 F)} (mem : 𝔭 ∈ primeSupport (p : 𝓞 F)) :
    ∃ P : ResiduePoint (𝓞 F), P.ideal = 𝔭 ∧ P.p = p := by
  obtain ⟨P, rfl⟩ : ∃ P : ResiduePoint (𝓞 F), P.ideal = 𝔭 := ⟨_, 𝔭.ideal_point⟩
  have zero : P.toResidue p = 0 := (P.ideal.one_le_ord_algebraMap_iff (K := F) (Nat.cast_ne_zero.2 hp.out.ne_zero)).1
    ((P.ideal.ord_algebraMap_nonneg _).lt_of_ne' (mem_primeSupport.1 mem))
  rw [map_natCast, CharP.cast_eq_zero_iff _ P.p, Nat.prime_dvd_prime_iff_eq P.prime.out hp.out] at zero
  exact ⟨P, rfl, zero⟩

theorem sum_lebesgueWeight_window (hν : 0 < ν) :
    ∑ j : Fin L, p ^ (L - 1 - j) * lebesgueWeight (win p ν j) = (p - 1) * L * ν * p ^ (L - 1) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  rw [Finset.sum_eq_card_nsmul (b := ((p : ℝ) - 1) * ν * p ^ (L - 1)) fun j _ => ?_]
  · simp; ring
  have pos : (0 : ℝ) < p ^ (j : ℕ) * ν := by positivity
  rw [← logInner_eq_lebesgueWeight (b := Window.firstDigitRamp (p ^ (j : ℕ) * ν) (p * (p ^ (j : ℕ) * ν))) fun i μ ne => ?_, win,
    logInner_window_firstDigitRamp pos le_rfl (le_mul_of_one_le_left pos.le p1) le_rfl, ← pow_sub_mul_pow (p : ℝ) (show (j : ℕ) ≤ L - 1 by omega)]
  · ring
  have mem := isSupportedIn_window _ _ _ ne
  rw [Window.firstDigitRamp_apply pos.le, if_pos ⟨Nat.lt_one_iff.1 mem.1, mem.2⟩]

theorem divisorPairing_eq (a : 𝓞 F) (y x : A) : (A.divisorPairing a).pair y x =
    ∑ 𝔭 ∈ primeSupport a, 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y (𝔭.nnord a • x) := rfl

section Root
variable {s : 𝓞 F} (root : s ^ r = p)
include root

theorem exponent_ne_zero : r ≠ 0 := by rintro rfl; exact hp.out.ne_one (by simpa using root.symm)

omit hp in
theorem one_le_ord {𝔭 : HeightOneSpectrum (𝓞 F)} (mem : 𝔭 ∈ primeSupport (p : 𝓞 F)) : 1 ≤ 𝔭.ord (s : F) :=
  (𝔭.ord_algebraMap_nonneg _).lt_of_ne' fun zero => mem_primeSupport.1 mem (by simp [← root, zero])

theorem house_form_le (n : ℕ) (a b : Unit → ZMod (p ^ L)) :
    house (((boxRep one a : ℤ) + -s ^ n * (boxRep one b : ℤ) : 𝓞 F) : F) ≤ exp (n * (log p / r)) * (2 * p ^ L) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
  have hr := exponent_ne_zero root
  have norm : ‖φ s‖ = exp (log p / r) := (pow_left_inj₀ (by positivity) (by positivity) hr).1 <| by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log (Nat.cast_pos.2 hp.out.pos)]
    simpa using congrArg (fun a : 𝓞 F => ‖φ a‖) root
  have box (a : Unit → ZMod (p ^ L)) : ‖((boxRep one a : ℤ) : ℂ)‖ ≤ p ^ L := by
    rw [show (boxRep one a : ℤ) = (a ()).val by simp [boxRep]]
    exact_mod_cast (a ()).val_le
  simp only [canonicalEmbedding.apply_at, RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_neg, map_pow, map_intCast]
  grw [norm_add_le, norm_mul, norm_neg, norm_pow, box, box, norm, ← Real.exp_nat_mul]
  linear_combination (p : ℝ) ^ L * Real.one_le_exp (x := n * (log p / r)) (by positivity)

variable (A) (hν : 0 < ν) {E E' : SampleSpace → Unit → ZMod (p ^ L)} (hE : Uniform (pair E E'))
include hν hE

theorem contact_le (δ : ℝ≥0) : (A.divisorPairing p).pair (graph A ν (teich p L s) E E') (δ • info A E) ≤
    (p - 1) * L * ν * p ^ (L - 1) * (log p / r) := by
  have doubles (m : ℕ) : 2 ^ m * (A.divisorPairing p).pair (graph A ν (teich p L s) E E') (δ • info A E) ≤
      (A.divisorPairing p).pair (graph A ν (teich p L (s ^ 2 ^ m)) E E') ((2 ^ m * δ) • info A E) := by
    rw [divisorPairing_eq, divisorPairing_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun 𝔭 mem => ?_
    obtain ⟨P, rfl, rfl⟩ := exists_point_of_mem mem
    rw [mul_left_comm, smul_smul, smul_smul, mul_left_comm _ _ δ]
    exact mul_le_mul_of_nonneg_left (doubling hν hE (one_le_ord root mem) _ m) P.ideal.normalizedLogNorm_pos.le
  have ne : s ≠ 0 := ne_zero_pow (exponent_ne_zero root) (root ▸ Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨P, rfl⟩ := ResiduePoint.exists_p_eq (F := F) hp.out
  have joint := (uniformMod_boxRep one hE.fst hE.independent).prodMk (uniformMod_boxRep one hE.snd hE.independent.symm) (.comp_left .rfl _)
  have logs : meanLogAbs ((P.p : 𝓞 F) : F) = log P.p := by simp
  have obtuse {b : Fin L → 𝓞 F} (ne : ∀ j, b j ≠ 0) : ⟪graph A ν b E E', info A E⟫ ≤ 0 := by
    have full := (stack_diag A hν joint.snd).1
    have scaled : A.HasFullNorm (fun j : Fin L => win P.p ν j) ((-b) • diag F L (boxRep one ∘ E')) := by
      refine full.of_digitPoint_eq (full.isLocal.comp ((-b) • ·)) ?_
      rw [← A.digitPoint_linearMap full.isLocal (T := Matrix.toLin' (Matrix.diagonal (-b)))
        (by simp [Finset.prod_eq_zero_iff, ne]) (by simp +contextual [Pi.single_apply])]
      congr 1
      funext o j; simp [Matrix.mulVec_diagonal]
    rw [inner_comm, graph, form, add_comm]
    exact scaled.inner_digitPoint_add_nonpos (Z := E) (hE.independent.symm.comp_left fun e j => -b j * (boxRep one e : ℤ))
      (.comp_left .rfl fun e _ => ((boxRep one e : ℤ) : 𝓞 F)) (dependsOnVar_info hE.fst.isLocal)
  let D (ε : ℝ) := ∑ j : Fin L, (lebesgueWeight (win P.p ν j) + ε) * (P.p ^ (L - 1 - j) * (log P.p / r) + ε)
  have lim : Continuous fun ε => D ε + 2 * log P.p * δ * ‖info A E‖ * L * ε := by fun_prop
  refine ge_of_tendsto (x := 𝓝[>] 0) ((lim.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  · simp only [D, ← sum_lebesgueWeight_window hν, mul_zero, add_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have two := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  obtain ⟨m, big, height⟩ := (((Real.tendsto_exp_atTop.comp (two.atTop_mul_const hε)).eventually_ge_atTop (2 * (P.p : ℝ) ^ L)).and
    (eventually_all.2 fun j : Fin L => (two.atTop_mul_const (r := P.p ^ (L - 1 - j) * (log P.p / r) + ε) (by positivity)).eventually
      (eventually_nearHeightLE A (a := fun _ : Unit => win P.p ν j) (fun _ => oneDigit_window (mul_pos ((frob P Unit).pow_pos j) hν) _) hε))).exists
  replace height : NearHeightLE (L * ε) (graph A ν (teich P.p L (s ^ 2 ^ m)) E E') (2 ^ m * D ε) := by
    have full := full_form A hν joint (-teich P.p L (s ^ 2 ^ m))
    replace height (j U) := height j U 0
    simp only [path, dilate_zero_left] at height
    rw [graph, stack, eq_sum_entries full]
    refine (NearHeightLE.coneSum fun j _ => height j _ (full_entry full j) fun o _ => ?_).mono (by simp)
      (by simp [D, Finset.mul_sum, mul_left_comm])
    have := (house_form_le root (2 ^ m * P.p ^ (L - 1 - j)) (E o) (E' o)).trans (mul_le_mul_of_nonneg_left big (Real.exp_pos _).le)
    rw [pow_mul] at this
    exact this.trans_eq (by simp [mul_add, Real.exp_add, mul_assoc])
  obtain ⟨Λ, Λ_eq⟩ : ∃ Λ : ℝ≥0, Λ = 2 * (log P.p * ‖(2 ^ m * δ) • info A E‖) :=
    CanLift.prf _ (mul_nonneg two_pos.le (mul_nonneg (Real.log_natCast_nonneg _) (EuclideanCone.norm_nonneg _)))
  have general := excess_le_add_sqrt (Λ := Λ) (Λ' := Λ) (v := P.p) (z := (2 ^ m * δ) • info A E)
    (y := graph A ν (teich P.p L (s ^ 2 ^ m)) E E') (by rw [logs, Λ_eq]) (by rw [logs, Λ_eq])
  have bound : lipschitzHeight Λ 0 (graph A ν (teich P.p L (s ^ 2 ^ m)) E E') ≤ _ := height Λ
  have zero := mul_nonpos_of_nonneg_of_nonpos (logs ▸ Real.log_natCast_nonneg P.p : 0 ≤ meanLogAbs _)
    (mul_nonpos_of_nonneg_of_nonpos (2 ^ m * δ).coe_nonneg (obtuse (b := teich P.p L (s ^ 2 ^ m)) fun _ => pow_ne_zero _ (pow_ne_zero _ ne)))
  rw [lipschitzHeight_smul_info, BusemannPairing.excess, EuclideanCone.inner_smul_right, mul_zero, mul_zero, Real.sqrt_zero] at general
  rw [Λ_eq, EuclideanCone.norm_smul] at bound
  push_cast at bound
  exact le_of_mul_le_mul_left (a := 2 ^ m) (by linarith [doubles m]) (by positivity)

theorem le_contact : (p - 1) * L * ν * p ^ (L - 1) * (log p / r) ≤
    (A.divisorPairing p).pair (graph A ν (teich p L s) E E') ((p ^ (L - 1) * (p * ν) / r : ℝ≥0) • info A E) := by
  rw [divisorPairing_eq, show log p = meanLogAbs ((p : 𝓞 F) : F) by simp, meanLogAbs_eq_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun 𝔭 mem => ?_
  obtain ⟨P, rfl, rfl⟩ := exists_point_of_mem mem
  have hr := exponent_ne_zero root
  have pos : (0 : ℝ) < P.ideal.nnord s := by rw [HeightOneSpectrum.coe_nnord]; exact Int.cast_pos.2 (one_le_ord root mem)
  have joint := (uniformMod_boxRep one hE.fst hE.independent).prodMk
    ((uniformMod_boxRep one hE.snd hE.independent.symm).sub_left (T := 0) fun _ _ _ => rfl) (.comp_left .rfl _)
  have le := le_pair_stack (A := A) hν joint (NNReal.coe_pos.1 pos).ne' (P.ideal.coe_nnord s).le
  rw [sum_lebesgueWeight_window hν, P.scaledPairing_pair, le_inv_mul_iff₀ pos, stack_box hν hE.fst] at le
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le.trans_eq ?_) P.ideal.normalizedLogNorm_pos.le)
  · simp [← root, HeightOneSpectrum.coe_nnord]
    field_simp
  rw [smul_smul, smul_smul, graph, ← root, HeightOneSpectrum.nnord_pow]
  congr 2
  · funext o j; simp [diag]
  · field_simp

end Root

variable {O : Type} [CommRing O] {σ : O →+* 𝓞 F} {s : O} (root : s ^ r = p) {k : ℕ} {u t : ℝ}
include root

theorem sum_conePairing_le_sum {E : SampleSpace → Fin 2 → ZMod (p ^ k)} (hE : Uniform E) (ht : 0 ≤ t) :
    letI f (t : ℝ) := ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), conePairing 𝔭 (t * 𝔭.ord (p : F))
      (graphAt A σ p u (entries k (WittVector.teichmuller p s)) E) (info A (E · 1))
    f t ≤ f (p ^ (k - 1) * p / r * exp u) := by
  replace root : σ s ^ r = p := by simpa using congrArg σ root
  have both : Uniform (pair (fun o (_ : Unit) => E o 1) fun o (_ : Unit) => E o 0) :=
    hE.comp (f := fun v => (fun _ => v 1, fun _ => v 0)) (.of_bijective (bijective_iff_has_inverse.2
      ⟨fun w => ![w.2 (), w.1 ()], fun v => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩))
  have eq (δ : ℝ≥0) : (A.divisorPairing p).pair (graph A (expFrequency u) (teich p k (σ s)) (fun o _ => E o 1) fun o _ => E o 0)
      (δ • info A fun o (_ : Unit) => E o 1) = ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), conePairing 𝔭 (δ * 𝔭.ord (p : F))
      (graphAt A σ p u (entries k (WittVector.teichmuller p s)) E) (info A (E · 1)) := by
    rw [divisorPairing_eq]
    refine Finset.sum_congr rfl fun 𝔭 _ => .symm ?_
    rw [conePairing, smul_smul, graphAt_eq hE 0, graph, ← info_comp_of_injective (const_injective (α := Unit))]
    congr 3
    · funext o j
      simp only [Pi.add_apply, comp_apply, slope, Pi.neg_apply, Pi.smul_apply]
      simp [diag, lineValue, entries_teichmuller, teich, boxRep, mul_comm]
    · rw [← Real.toNNReal_coe (r := _ * δ)]
      simp [mul_comm, HeightOneSpectrum.coe_nnord]
  lift t to ℝ≥0 using ht
  have le := (contact_le A root (expFrequency_pos u) both t).trans (le_contact A root (expFrequency_pos u) both)
  rwa [eq, eq, show ((p ^ (k - 1) * (p * expFrequency u) / r : ℝ≥0) : ℝ) = p ^ (k - 1) * p / r * exp u by simp; ring] at le

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F} (W : ReceivesPaths A G V)
  (inj : Function.Injective σ)

open FontaineMazurTheory.Registers in
theorem loss_le {d d' : Λ} (pos : 0 < d) (apart : d ⊓ d' = 0) (total : d + d' = P p) {δ : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (deep : p ^ (k - 1) * p / r * exp u ≤ t ^ 2 * δ) :
    (stacksAt W inj p k u).loss (G.pairingAt (δ • d)) 1 (entries k (WittVector.teichmuller p s)) ≤ 2 * t * log (p ^ k : ℕ) := by
  have hE := (Placement.std (Fin 2 → ZMod (p ^ k)) 0).uniform
  have one : Uniform ((Placement.std (Fin 2 → ZMod (p ^ k)) 0).get · 1) := hE.comp (isBalanced_eval 1)
  rw [Stacks.loss, Ground.pairingAt_pair (smul_depth_pos hδ pos), div_le_iff₀ (size_pos (smul_depth_pos hδ pos))]
  obtain ⟨tame, eq⟩ := filt_graph (p := p) W inj u (entries k (WittVector.teichmuller p s))
  set y := Point.filt ((stacksAt W inj p k u).point (graphRow (entries k (WittVector.teichmuller p s)))) with hy
  set x := Point.filt (G.points.info fun v : Fin 2 → ZMod (p ^ k) => v 1)
  have hx : x = info _ ((Placement.std (Fin 2 → ZMod (p ^ k)) 0).get · 1) :=
    filt_info (Traces.isUniform_addMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod (p ^ k)) 1))
  have nx : ‖x‖ ^ 2 = log (p ^ k : ℕ) := by rw [hx, one.norm_info_sq, ZMod.card]
  have ny : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (EuclideanCone.norm_nonneg _) (EuclideanCone.norm_nonneg _)).1
    (((stacksAt W inj p k u).norm_sq (freeRows_graphRow _)).trans (by simp [nx]))
  have acute : 0 ≤ ⟪y, x⟫ := by
    rw [inner_comm, hx, hy, filt_point W inj (freeRows_graphRow _)]
    exact W.inner_window_nonneg ((freeRows_graphRow _).alwaysFull A u inj hE) ((dependsOnVar_info one.isLocal).isFinitelySupported one.isLocal)
  have mono {d : Λ} (hd : 0 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) : pairing (a • d) y x ≤ pairing (b • d) y x := by
    obtain ⟨c, hc, rfl⟩ := exists_nonneg_add_of_le le
    lift a to ℝ≥0 using ha
    lift c to ℝ≥0 using hc
    have flat (a : ℝ≥0) : HtLE (a • x) 0 := by simpa using (htLE_points_info _).smul a
    rw [← NNReal.coe_add, ← pairing_smul_right hd, ← pairing_smul_right hd, ← smul_coneAdd_smul]
    exact le_of_add_le_of_nonneg_left (le_pairing_coneAdd_of_htLE_zero hd (flat a) (flat c) y)
      (mul_nonneg (size_nonneg hd) (by rw [EuclideanCone.inner_smul_right]; positivity))
  set δ₀ := p ^ (k - 1) * p / r * exp u with hδ₀
  have h₀ : 0 ≤ δ₀ := by positivity
  have h₁ : 0 ≤ t * δ := by positivity
  have whole : pairing ((t * δ) • P p) y x ≤ pairing (δ₀ • P p) y x := by
    rw [eq, hx, ← W.point_info one.isLocal]
    refine le_of_tendsto_of_tendsto' (W.tendsto_pairing_prime tame (isTame_info _) h₁ hp.out)
      (W.tendsto_pairing_prime tame (isTame_info _) h₀ hp.out) fun v => ?_
    simp only [← Finset.sum_div, mul_right_comm _ (Int.cast _ : ℝ) (exp v)]
    rw [hδ₀, mul_assoc _ (exp u), ← Real.exp_add]
    exact div_le_div_of_nonneg_right (sum_conePairing_le_sum root hE (by positivity)) (Real.exp_pos v).le
  have part : pairing ((t * δ) • d) y x ≤ pairing (δ₀ • d) y x := by
    obtain le | le := le_total (t * δ) δ₀
    · exact mono pos.le h₁ le
    rw [← total, smul_add, smul_add, pairing_add_depth (Depth.smul_inf_smul_eq_zero apart h₁ h₁),
      pairing_add_depth (Depth.smul_inf_smul_eq_zero apart h₀ h₀)] at whole
    linarith [mono (apart.ge.trans inf_le_right) h₀ le]
  rw [mul_smul] at part
  have le := ((pairing_swap (smul_nonneg hδ.le pos.le) y x ht.le).trans part).trans
    (le_of_abs_le (abs_pairing_le (smul_nonneg h₀ pos.le) y x))
  simp only [size_smul, ny, ← nx] at le ⊢
  have := size_pos pos
  have spare : 0 ≤ t ^ 2 * δ * size d * ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_left (by linear_combination le + size d * ‖x‖ ^ 2 * deep + spare / 2) ht

end FontaineMazurTheory.Witt
