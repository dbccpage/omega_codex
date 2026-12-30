import Gln.GaussianModel.SteinbergRankThree.Frobenius.LimitOverPrimes
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Unif Matrix
open scoped ComplexConjugate
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes}
  {f : SteinbergForm} (A : Algebraic 𝒞 f) {l : Filter (Prime W)} {x : Prime W} {u : Fin A.d → ℂ} {ζ : ℂ}

def Prime.frob (x : Prime W) : (W.artin embE).group := ⟨x.θ, let ⟨_, h, _⟩ := W.mem_pairs.1 x.mem; (Artin.mem_group _).2 ⟨_, h⟩⟩

def symm (α : Fin 3 → ℂ) : Fin 4 → ℂ := ![1, α 0 + α 1 + α 2, α 0 * α 1 + α 0 * α 2 + α 1 * α 2, α 0 * α 1 * α 2]

theorem norm_symm_le (α j) : ‖symm α j‖ ≤ ∏ i, (1 + ‖α i‖) := by
  rw [Fin.prod_univ_three]
  fin_cases j <;> simp [symm] <;> (try grw [norm_add₃_le]) <;> (try simp only [norm_mul]) <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

namespace Algebraic

theorem sum_eq {α : Type} (T : Multiset α) (g : α → Addrˣ) {c : ℂ} (t) (h : ∀ y s, (T.map fun a => f.φ (y * g a) s).sum = c * f.φ (y * t) s) (u) :
    (T.map fun a => A.Y (g a) u).sum = A.Y t (c • u) := by
  classical
  have := A.relation (ι := Option T) (·.elim (-c) 1) (·.elim t (g ·.1)) u fun y s => by
    rw [Fintype.sum_option, ← Finset.sum_map_val]; simp only [Option.elim, Pi.one_apply, one_mul]
    rw [Multiset.map_univ T fun a => f.φ (y * g a) s, h]; simp
  rw [Fintype.sum_option, ← Finset.sum_map_val] at this; simp only [Option.elim, Pi.one_apply, one_smul] at this
  rwa [Multiset.map_univ T fun a => A.Y (g a) u, neg_smul, map_neg, neg_add_eq_zero, eq_comm] at this

theorem act_eigen (e : (A.τ x.frob).1 *ᵥ u = ζ • u) (z : ζ ≠ 0) (g t) (c : ℂ) :
    𝒞.act (x.pair g)⁻¹ (A.Y t (c • u)) = (x.p : ℝ) ^ (-x.order g) • A.Y (x.s.gl g * t) ((c * ζ ^ x.order g) • u) := by
  have pow (j : ℤ) : (A.τ (x.frob ^ j)).1 *ᵥ u = ζ ^ j • u := by
    have step (j : ℤ) : (A.τ (x.frob ^ (j + 1))).1 *ᵥ u = ζ ^ (j + 1) • u ↔ (A.τ (x.frob ^ j)).1 *ᵥ u = ζ ^ j • u := by
      rw [_root_.zpow_add_one, map_mul, Submonoid.coe_mul, ← mulVec_mulVec, e, mulVec_smul, zpow_add_one₀ z, mul_comm, mul_smul, smul_right_inj z]
    induction j with
    | zero => simp
    | succ j ih => exact (step _).2 ih
    | pred j ih => exact (step _).1 (by rwa [sub_add_cancel])
  rw [← x.exp_zpow]
  refine Eq.trans ?_ (A.act (x.pair g)⁻¹ (x.frob ^ (-x.order g)) _ _ (by simp [x.val_pair, Prime.frob]))
  rw [mulVec_smul, pow, smul_smul]; simp [x.val_pair, zpow_ne_zero _ z]

theorem terms {t} (satake : ∀ h s, HasSatake (fun m => f.φ (h * x.s.gl m * t) s) (f.α x.v)) (e : (A.τ x.frob).1 *ᵥ u = ζ • u) (z : ζ ≠ 0) (c : ℂ) :
    Terms 𝒞 x fun j => A.Y t ((c * ((-ζ) ^ j.1 * symm (f.α x.v) j)) • u) := by
  obtain ⟨T, det, hecke, sum⟩ := x.unif.exists_hecke
  have p0 : (x.p : ℂ) ≠ 0 := NeZero.ne _
  have sum (j y s) : symm (f.α x.v) 3 * ((T j).map fun g => f.φ (y * x.s.gl g.1 * t) s).sum = x.p ^ (3 - j.1) * symm (f.α x.v) j * f.φ (y * t) s :=
    (sum _ _ (satake y s) j).trans (by rw [map_one, mul_one]; rfl)
  have n : symm (f.α x.v) 3 ≠ 0 := left_ne_zero_of_mul (sum 0 t⁻¹ 1 ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero _ p0) one_ne_zero) (by simpa using f.ne_zero))
  refine ⟨A.Y t ((c * symm (f.α x.v) 3 * ζ ^ 3 / x.p ^ 6) • u), T, hecke, A.bounded .., fun k m => ?_, fun j => ?_⟩
  · rw [A.act_eigen e z, x.order_eq (j := 0) (by simpa using det_of_mem m)]
    simpa using A.sum_eq {k} (x.s.gl ·.1 * t) (c := 1) t (fun y s => by simpa [mul_assoc] using (satake y s).unramified 1 k.1 m) _
  rw [Multiset.map_congr rfl fun g m => by rw [A.act_eigen e z, x.order_eq (det j g m), ← map_smul],
    A.sum_eq (T j) (x.s.gl ·.1 * t) (c := x.p ^ (3 - j.1) * symm (f.α x.v) j / symm (f.α x.v) 3) t fun y s => by
      rw [div_mul_eq_mul_div, ← sum, mul_div_cancel_left₀ _ n]; simp only [mul_assoc], ← map_smul]
  refine congrArg _ ?_
  simp only [← Complex.coe_smul, smul_smul]; congr 1
  generalize symm (f.α x.v) j = b
  fin_cases j <;> simp <;> field_simp

theorem eventually_near (h : HasReductions 𝒞 l) (large : Tendsto Prime.p l atTop) (places : Tendsto Prime.v l cofinite) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ x in l, ∀ ζ ∈ spectrum ℂ (A.τ x.frob).1, ∃ i, ‖conj ζ - f.α x.v i‖ < ε := by
  by_contra! bad
  obtain ⟨𝒰, le⟩ := @Ultrafilter.exists_le _ _ (frequently_iff_neBot.1 bad)
  obtain ⟨le, bad⟩ := le_inf_iff.1 le
  have k : ∀ᶠ x : Prime W in 𝒰, ∃ v : Fin 4 → Fin A.d → ℂ, ‖v‖ ≤ 1 ∧ (ε / (2 + ε)) ^ 3 ≤ ‖∑ j, v j‖ ∧
      ∀ t (a : ℂ) (c : ℝ), x.s.glAt t ∈ maximalAt x.p → Terms 𝒞 x (c • fun j => A.Y t (a • v j)) := by
    filter_upwards [le_principal_iff.1 bad, le (places.eventually f.satake)] with x ⟨ζ, m, far⟩ satake
    have z : ‖ζ‖ = 1 := by open scoped Matrix.Norms.L2Operator in simpa using spectrum.subset_circle_of_unitary (A.τ x.frob).2 m
    obtain ⟨u, eigen, u0⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 ((spectrum_toLin' (A.τ x.frob).1).ge m)).exists_hasEigenvector
    have u0 := norm_pos_iff.2 u0
    let M := ∏ i, (1 + ‖f.α x.v i‖)
    have M0 : 0 < M := by positivity
    have norm (a : ℂ) : ‖(((M * ‖u‖)⁻¹ : ℝ) * a) • u‖ = ‖a‖ / M := by rw [norm_smul, norm_mul, Complex.norm_of_nonneg (by positivity)]; field_simp
    refine ⟨fun j => (((M * ‖u‖)⁻¹ : ℝ) * ((-ζ) ^ j.1 * symm (f.α x.v) j)) • u, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_, ?_, fun t a c i => ?_⟩
    · rw [norm, div_le_one M0]; simpa [z] using norm_symm_le _ j
    · rw [← Finset.sum_smul, ← Finset.mul_sum, norm, show ∑ j : Fin 4, (-ζ) ^ j.1 * symm (f.α x.v) j = ∏ i, ζ * (conj ζ - f.α x.v i) by
        simp [Fin.sum_univ_four, Fin.prod_univ_three, mul_sub ζ, Complex.mul_conj', z, symm]; ring, norm_prod, ← Finset.prod_div_distrib, ← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      have := norm_le_insert (conj ζ) (f.α x.v i)
      rw [Complex.norm_conj, z] at this
      rw [norm_mul, z, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [far i]
    · convert A.terms (fun h s => HasSatake.translate (φ := (f.φ · s)) (satake x.p x.s x.isAt x.integral · s) i h)
        (Module.End.mem_eigenspace_iff.1 eigen) (by rintro rfl; simp at z) (c * (a * ((M * ‖u‖)⁻¹ : ℝ))) using 2
      rw [Pi.smul_apply, ← map_smul, mul_assoc, mul_smul (c : ℂ), Complex.coe_smul, mul_assoc a, mul_smul a]
  obtain ⟨v, k⟩ := k.choice
  obtain ⟨z, -, lim : Tendsto v 𝒰 _⟩ := (isCompact_closedBall 0 1).ultrafilter_le_nhds (𝒰.map v) (le_principal_iff.2 (k.mono fun _ h => by simpa using h.1))
  have zero := A.faithful (∑ j, z j) fun t a => by
    rw [Finset.smul_sum, map_sum]
    refine h.sum_eq_zero large (fun _ => A.bounded ..) (by simpa using A.bounded t (-∑ j, a • z j)) fun c _ V m => ?_
    have := (A.Y t).continuous_of_finiteDimensional
    refine (Eventually.frequently ?_).filter_mono le
    filter_upwards [k, ((Continuous.tendsto (f := fun z : Fin 4 → Fin A.d → ℂ => c • fun j => A.Y t (a • z j)) (by fun_prop) z).comp lim).eventually_mem m,
      le (places.eventually (eventually_glAt_mem t))] with x k m i
    exact ⟨_, k.2.2 t a c (i x.p x.s x.isAt x.integral), m⟩
  have := ge_of_tendsto ((Continuous.tendsto (f := fun z : Fin 4 → Fin A.d → ℂ => ‖∑ j, z j‖) (by fun_prop) z).comp lim) (k.mono fun _ h => h.2.1)
  simp only [zero, norm_zero] at this; exact this.not_gt (by positivity)

end Algebraic
end
end SteinbergRankThree.Frobenius
