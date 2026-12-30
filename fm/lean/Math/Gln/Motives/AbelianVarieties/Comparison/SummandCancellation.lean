import Gln.GaussianModel.Foundations.SlidingFunctions.AllResults
import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.CharacterCoefficient

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis.TraceSum
open Filter Asymptotics GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems GaussianFoundations.SlidingFunctions.Consequences
open GaussianFoundations.Motives (IsFrobenius InInertia)
open scoped Classical

section Groups
variable {G k V U : Type} [Group G] [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U]

theorem isChar_character (ρ : Representation k G V) (j : k →+* ℂ) : IsChar ⊤ fun σ => j (ρ.character σ) := by
  let b := Module.finBasis k V
  let A : G →* Matrix _ _ k := MonoidHom.comp (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom ρ
  have := isChar_trace (j.mapMatrix.toMonoidHom.comp A)
  convert this using 2 with σ
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k b, Matrix.trace, map_sum]
  rfl

theorem exists_complement (ρ : Representation k G V) (τ : Representation k G U) (π : V →ₗ[k] U)
    (surj : Function.Surjective π) (eqv : ∀ σ x, π (ρ σ x) = τ σ (π x)) (j : k →+* ℂ) :
    ∃ g : G → ℂ, IsChar ⊤ g ∧ ∀ σ, j (τ.character σ) + g σ = j (ρ.character σ) := by
  have inv (σ) : LinearMap.ker π ≤ (LinearMap.ker π).comap (ρ σ) := fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker, eqv, LinearMap.mem_ker.1 hx, map_zero]
  refine ⟨_, isChar_character (ρ.subrepresentation _ inv) j, fun σ => ?_⟩
  rw [← map_add, add_comm]
  refine congrArg j (Eq.trans ?_ (_root_.Motives.Galois.trace_eq_add _ _ (inv σ)).symm)
  refine congrArg₂ (· + ·) rfl ?_
  rw [← LinearMap.trace_conj' _ (π.quotKerEquivOfSurjective surj)]
  refine congrArg _ (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := surj y
  rw [LinearEquiv.conj_apply_apply, ← eqv,
    show (π.quotKerEquivOfSurjective surj).symm (π x) = Submodule.Quotient.mk x from
      (LinearEquiv.symm_apply_eq _).2 rfl]
  rfl

open _root_.Motives.Galois in
theorem coeff_eq_mult {f : G → ℂ} (h : IsChar ⊤ f) {ψ : G →* ℂ} {γ : ℂ} (c : Coeff ψ f γ) : γ = mult ⊤ f ψ := by
  obtain ⟨d, ρ, irr, e⟩ := isIrr_hom (H := ⊤) ψ
  rw [unit_top, one_mul] at e
  obtain ⟨a, -, own, other⟩ := Characters.separate 1 (parts ⊤ f) irr
  simp only [mul_one] at own
  rw [show char (fun σ => ρ σ) = ψ from e] at own
  rw [e] at other
  have whole (σ) : convolve a f σ = mult ⊤ f ψ * ψ σ := by
    have : convolve a f σ = ∑ u ∈ parts ⊤ f, mult ⊤ f u * convolve a u σ := by
      simp only [convolve, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← congrFun h.sum_parts (g * σ)]
      simp [Finset.mul_sum, mul_left_comm]
    rw [this, Finset.sum_eq_single (ψ : G → ℂ), own]
    · intro u m ne
      rw [other u m (isIrr_of_mem (mem_parts.1 m)) ne, Pi.zero_apply, mul_zero]
    · intro n
      rw [mult_eq_zero.2 (mt mem_parts.2 n), Nat.cast_zero, zero_mul]
  let x : MonoidAlgebra ℂ G := ∑ g ∈ a.support, a g • MonoidAlgebra.of ℂ G g
  have shift (y : G → ℂ) (σ) : ev y (x * MonoidAlgebra.of ℂ G σ) = convolve a y σ := by
    simp only [x, Finset.sum_mul, smul_mul_assoc, ← map_mul, map_sum, map_smul, ev_of, smul_eq_mul]
    rfl
  have all (μ) : ev f (x * μ) = mult ⊤ f ψ * ev ψ μ := by
    induction μ using ring_induction with
    | of σ => rw [shift, whole, ev_of]
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
    | smul r y hy => simp only [mul_smul_comm, map_smul, hy]
  have one : ev ψ x = 1 := by
    have := shift ψ 1
    rwa [map_one, mul_one, own, map_one] at this
  obtain ⟨μ, h1, h2⟩ := c
  have := h2 x
  rwa [all, h1, one, mul_one, mul_one, eq_comm] at this
end Groups

theorem exists_comp {M : Type} [Field M] [NumberField M] (e e' : M →+* ℂ) : ∃ τ : ℂ →+* ℂ, τ.comp e = e' := by
  let i : M ≃+* e.fieldRange := e.rangeRestrictFieldEquiv
  have : Algebra.IsAlgebraic ℚ e.fieldRange := ⟨fun x => by
    obtain ⟨y, rfl⟩ := i.surjective x
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom i.toRingHom.toRatAlgHom⟩
  obtain ⟨τ, h⟩ := Relations.exists_automorphism (e'.comp i.symm.toRingHom)
  exact ⟨τ.toRingHom, RingHom.ext fun x => (h (i x)).trans (by simp)⟩

theorem main_unique {s : ℝ → ℂ} {m m' : ℂ} {C C' : ℕ}
    (h : (fun x : ℝ => s x - m * x) =O[atTop] fun x : ℝ => √x * Real.log x ^ C)
    (h' : (fun x : ℝ => s x - m' * x) =O[atTop] fun x : ℝ => √x * Real.log x ^ C') : m = m' := by
  have small (C : ℕ) : (fun x : ℝ => √x * Real.log x ^ C) =o[atTop] fun x : ℝ => x := by
    have := (isBigO_refl (fun x : ℝ => √x) atTop).mul_isLittleO
      (isLittleO_log_rpow_rpow_atTop (C : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num))
    refine this.congr' (.of_forall fun x => by simp) ((eventually_ge_atTop 0).mono fun x hx => ?_)
    simp only [← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt hx
  have := ((h'.trans_isLittleO (small _)).sub (h.trans_isLittleO (small _)))
  by_contra ne
  have pos : 0 < ‖m - m'‖ := norm_sub_pos_iff.2 ne
  obtain ⟨x, le, hx⟩ := ((this.def (half_pos pos)).and (eventually_gt_atTop 0)).exists
  rw [show s x - m' * x - (s x - m * x) = (m - m') * x by ring, norm_mul, Complex.norm_real] at le
  have : 0 < ‖x‖ := norm_pos_iff.2 hx.ne'
  nlinarith

variable {ℓ : ℕ} [Fact ℓ.Prime] {θ : ℝ}

theorem sum_summand {r : ℕ} {ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]} (h : HasExponent ρ θ) (ι : ℚ_[ℓ] →+* ℂ)
    {f g : GalQ → ℂ} (hf : IsChar ⊤ f) (hg : IsChar ⊤ g) (sum : ∀ σ, f σ + g σ = ι (ρ σ).trace) :
    ∃ b : ℕ → ℂ, (∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → f σ = b p) ∧
      (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, b p * Real.log p) -
        mult ⊤ f (cyclo ι ^ ⌊θ⌋₊) * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1)) =O[atTop] fun x : ℝ => x ^ (θ + 1 / 2) * Real.log x ^ 2 := by
  obtain ⟨L, _, _, _, Θ, F, G⟩ := exists_ground
  obtain ⟨int, -, _⟩ := G.sections
  obtain ⟨_, E, _⟩ := G.exists_of_finally G.finally_packets
  let 𝒢 := lift (G.tower E)
  obtain ⟨S, e, small, good⟩ := h.exists_system
  have most : ∀ᶠ p in atTop, p.Prime → IsGoodPrime ρ p :=
    (h.unramified.and (eventually_ne_atTop ℓ)).mono fun _ h prime => ⟨prime, h.2, h.1 prime⟩
  have traces (p) (g : IsGoodPrime ρ p) := rational_traces int small (good p g) (isFrobenius_frobOf g.1) ι
  have sys : IsSystem ι ⊤ (S.char ι) := by simpa using S.isSystem ι
  have whole : S.char ι = f + g := funext fun σ => by rw [System.char, e, ← sum, Pi.add_apply]
  have mem {u} (m : u ∈ parts ⊤ f) : u ∈ pieces ⊤ (S.char ι) := by
    rw [whole, hf.pieces_add hg]
    exact Multiset.mem_add.2 (.inl (mem_parts.1 m))
  refine ⟨fun p => f (𝒢.galois (𝒢.frob p)), most.mono fun p hp prime σ hσ => ?_, ?_⟩
  · rw [← hf.sum_parts]
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun u m => congrArg _ ?_
    simpa using (((good p (hp prime)).isGood ι).of_mem sys.isChar (mem m)).frob_pow
      (isIrr_of_mem (mem m)).isChar.mem_classes hσ.mod (𝒢.isFrobenius prime) 1
  refine (IsBigO.fun_sum (s := parts ⊤ f) fun u m => (sum_motive 𝒢 (θ := θ) (good := Nat.Prime) ⟨_, sys, mem m⟩ (fun w pure => ?_)
    (fun _ => id) (.of_forall fun _ => id)).const_mul_left (mult ⊤ f u : ℂ)).congr' (.of_forall fun x => ?_)
    ((eventually_gt_atTop 0).mono fun x p => ?_)
  · obtain ⟨p, prime, g⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually most).exists
    have i := isIrr_of_mem (mem m)
    obtain ⟨z, root⟩ := Multiset.card_pos_iff_exists_mem.1 (i.dim_pos.trans_eq (i.isChar.card_eigen (σ := frobOf p) trivial).symm)
    have := PureSystem.norm_eigen (S := S) (ι := ι) (j := 1) (by simpa using mem m) pure (good p (g prime))
      (isFrobenius_frobOf prime).mod (mem_rational _) z (by simpa)
    refine (Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.2 prime.one_lt)).1
      ((this.trans (pow_one _)).ge.trans ((traces p (g prime)).2 z ?_))
    rw [sys.isChar.eigen_eq_bind trivial]
    exact Multiset.mem_bind.2 ⟨u, mem m, root⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr (by ext p; simp [Nat.mem_primesLE]) fun p _ => ?_
      simpa [Finset.sum_mul, mul_assoc] using congrArg (· * (Real.log p : ℂ)) (congrFun hf.sum_parts _)
    · simp +contextual [mul_div_assoc, mult_eq_zero.2]
  · simp [error, Real.rpow_add p, Real.sqrt_eq_rpow, mul_assoc]

theorem exists_matrices {W : Type} [AddCommGroup W] [Module ℚ_[ℓ] W] [FiniteDimensional ℚ_[ℓ] W]
    (R : Representation ℚ_[ℓ] GalQ W) (cont : ∀ (v : W) (l : W →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous fun σ => l (R σ v)) :
    ∃ (r : ℕ) (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]), ∀ σ, (ρ σ).trace = R.character σ ∧ (R σ = 1 → ρ σ = 1) := by
  let b := Module.finBasis ℚ_[ℓ] W
  refine ⟨_, ⟨(LinearMap.toMatrixAlgEquiv b : _ →* _).comp R, continuous_matrix fun i j =>
    (cont (b j) (b.coord i)).congr fun g => (LinearMap.toMatrix_apply b b (R g) i j).symm⟩,
    fun σ => ⟨(LinearMap.trace_eq_matrix_trace _ b _).symm, fun e => ?_⟩⟩
  change LinearMap.toMatrixAlgEquiv b (R σ) = 1
  rw [e, map_one]

end AbelianMotives.ModelBaseHypothesis.TraceSum
