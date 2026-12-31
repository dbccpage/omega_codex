import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Rankin
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Exponential
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.MaximumPrinciple.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window primesIn mem_primesIn eventually_primesIn)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {S : System ⊥ ℓ} {ι : ℚ_[ℓ] →+* ℂ} {x : Fin M.s → ℤ_[ℓ]} {ξ a : ℕ → ℝ}

theorem ae_isFrobMod (p : Nat.Primes) : ∀ᵐ v ∂placesOver D p, IsFrobMod p (T.galois (T.θ (p, v))) := T.isFrobenius p

theorem integral_places {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : PrimePlace L → E} {len P : ℝ}
    (h : ∀ p ∈ primesIn len P, Integrable (fun v => F (p, v)) (placesOver D p)) :
    ∫ ω, F ω ∂window D len P = ∑ p ∈ primesIn len P, (log p / p) • ∫ v, F (p, v) ∂placesOver D p := by
  have e : window D len P = ∑ p ∈ primesIn len P, ENNReal.ofReal (log p / p) • (placesOver D p).map (Prod.mk p) := by
    ext s
    simp [Integers.window_apply, (measurableEmbedding_prodMk_left _).map_apply, preimage]
  rw [e, integral_finsetSum_measure fun p m => ((measurableEmbedding_prodMk_left p).integrable_map_iff.2 (h p m)).smul_measure (by simp)]
  simp only [integral_smul_measure, (measurableEmbedding_prodMk_left _).integral_map, ENNReal.toReal_ofReal (Integers.weight_pos _).le]

theorem integral_primes {F : PrimePlace L → ℝ} {f : Nat.Primes → ℝ} {len P : ℝ} (h : ∀ p ∈ primesIn len P, ∀ᵐ v ∂placesOver D p, f p = F (p, v)) :
    ∫ ω, F ω ∂window D len P = ∑ p ∈ primesIn len P, (log p / p) • f p := by
  rw [integral_places fun p m => (integrable_const _).congr (h p m)]
  exact Finset.sum_congr rfl fun p m => by simp [← integral_congr_ae (h p m)]

theorem measurable_int (x i) : Measurable fun θ => (M.int x i (T.galois θ) : ℝ) := by
  borelize ℤ_[ℓ]
  classical
  have m : Measurable fun y : ℤ_[ℓ] => ((if h : ∃ a : ℤ, y = a then h.choose else 0 : ℤ) : ℝ) :=
    (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne <| (countable_range (Int.cast : ℤ → ℤ_[ℓ])).mono fun y h => by
      by_contra n
      exact h (by rw [dite_eq_right fun ⟨a, e⟩ => n ⟨a, e.symm⟩, Int.cast_zero])
  exact m.comp (f := fun θ => M.form i (T.galois θ) ⬝ᵥ x) (Continuous.measurable (by unfold Coefs.form; fun_prop))

theorem exists_space (M : Coefs ℓ) [Space T c M] : ∃ V : Submodule ℂ (Z → ℂ), FiniteDimensional ℂ V ∧
    ∀ φ, φ ∈ V ↔ Continuous φ ∧ T.Slide c M (fun _ ζ => (φ ζ).re) ∧ T.Slide c M fun _ ζ => (φ ζ).im := by
  let V : Submodule ℂ (Z → ℂ) := {
    carrier := {φ | Continuous φ ∧ T.Slide c M (fun _ ζ => (φ ζ).re) ∧ T.Slide c M fun _ ζ => (φ ζ).im}
    zero_mem' := ⟨continuous_const, Space.zero, Space.zero⟩
    add_mem' h k := ⟨h.1.add k.1, Space.add h.2.1 k.2.1, Space.add h.2.2 k.2.2⟩
    smul_mem' a φ h := ⟨h.1.const_smul a, by convert Space.add (Space.smul a.re h.2.1) (Space.smul (-a.im) h.2.2); simp [sub_eq_add_neg],
      Space.add (Space.smul a.re h.2.2) (Space.smul a.im h.2.1)⟩ }
  refine ⟨V, ?_, fun _ => .rfl⟩
  obtain ⟨𝒮, _, -, h⟩ := Space.finrank_le (T := T) (c := c) (M := M)
  let f : V →ₗ[ℝ] 𝒮 × 𝒮 := {
    toFun φ := (⟨fun _ => ⟨_, Complex.continuous_re.comp φ.2.1⟩, (h _).2 φ.2.2.1⟩, ⟨fun _ => ⟨_, Complex.continuous_im.comp φ.2.1⟩, (h _).2 φ.2.2.2⟩)
    map_add' _ _ := rfl
    map_smul' _ _ := by ext <;> simp }
  have : FiniteDimensional ℝ V := .of_injective f fun φ ψ e => Subtype.ext <| funext fun ζ =>
    Complex.ext (congrArg (·.1.1 0 ζ) e) (congrArg (·.2.1 0 ζ) e)
  exact .right ℝ ℂ V

section
variable [Space T c M] [Tate T c] (of : M.IsModuleOfSystem S) (t : M.t = 0) (no : ∀ j : ℤ, cyclo ι ^ j ∉ pieces ⊤ (S.char ι))
include of t no

theorem integral_slide {φ : Z → ℝ} (h : T.Slide c M fun _ => φ) {g : ℝ → ℝ} (cg : Continuous g) (a b : ℝ) :
    ∫ ζ in Z.pos ⁻¹' Ico a b, φ ζ * g (Z.pos ζ) = 0 := by
  obtain ⟨ψ, e⟩ := Space.exists_continuous h
  have s : T.Slide c M fun _ => ψ 0 := Space.congr h fun _ => ⟨(ψ 0).measurable, Means.locallyBounded (ψ 0).2, e 0⟩
  obtain ⟨V, _, m⟩ := exists_space T c M
  by_contra ne
  obtain ⟨α, k⟩ := exists_exp V (fun φ k => ((m φ).1 k).1) (fun z φ k => by
      rw [m] at k ⊢; exact ⟨k.1.comp (by fun_prop), Space.translate z k.2.1, Space.translate z k.2.2⟩)
    (φ := fun ζ => ψ 0 ζ) ((m _).2 ⟨by fun_prop, s, Space.zero⟩) cg (a := a) (b := b) (by
      simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_ne_zero]
      rw [← integral_indicator (Z.measurable_pos measurableSet_Ico)] at ne
      refine ne_of_eq_of_ne (integral_congr_ae ((e 0).mono fun ζ k => ?_)) ne
      by_cases h : Z.pos ζ ∈ Ico a b <;> simp [h, k, -mem_Ico])
  obtain ⟨j, -, k⟩ := Tate.out (T := T) (c := c) ι of t ((m _).1 k).2.1 ((m _).1 k).2.2
  exact no j k

variable [MeansSlide T c M] (int : M.IsIntegral x)
include c int

theorem tendsto_window (r : Tendsto ξ atTop atTop)
    (b : ∀ B, ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |log ω.1 - ξ i| ≤ B → |a i * M.int x 0 (T.galois (T.θ ω))| ≤ C)
    {g : ℝ → ℝ} (cg : Continuous g) (s len : ℝ) :
    Tendsto (fun i => ∫ ω, a i * M.int x 0 (T.galois (T.θ ω)) * g (log ω.1 - ξ i) ∂window D len (ξ i + s)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun n l => ?_
  obtain ⟨k, -, φ, h⟩ := T.exists_hasMean (ψ := fun i θ => a (n i) * M.int x 0 (T.galois θ)) (r.comp l)
    (fun _ => (measurable_int T x 0).const_mul _) fun B => (b B).imp fun _ h => l.eventually h
  have sl : T.Slide c M fun _ => φ := MeansSlide.out int fun i => by rwa [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)]
  have := (h.mul_continuous (cg.comp Z.continuous_pos)).tendsto_window s len
  simp only [Function.comp_apply, integral_slide T c of t no sl cg, Means.pos_div, Z.pos_real] at this
  exact ⟨k, this⟩

include T in
theorem cancels {u : Nat.Primes → ℝ} (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int x 0 σ = u p) : Cancels u := by
  intro ξ a r b len g cg
  refine (tendsto_window T c of t no int (a := a) r (fun B => (b B).imp fun C k => ?_) cg 0 len).congr' ?_
  · filter_upwards [(tendsto_atTop_add_const_right _ (-B) r).eventually (eventually_primesIn e (2 * B + 1))] with i e
    refine ae_weights.2 fun p => (ae_isFrobMod T p).mono fun v f l => ?_
    rw [e p (mem_primesIn.2 (by simp only at l; grind)) _ f]
    exact k i p l
  · filter_upwards [r.eventually (eventually_primesIn e len)] with i e
    rw [add_zero, integral_primes (f := fun p => a i * u p * g (log p - ξ i))]
    · rfl
    · exact fun p m => (ae_isFrobMod T p).mono fun v f => by simp only [e p m _ f]

end

theorem flat [TraceLocalUpperBound T M] {u : Nat.Primes → ℝ} (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int M.f 0 σ = u p) : Flat u := by
  obtain ⟨δ, pos, h⟩ := TraceLocalUpperBound.out (T := T) (M := M)
  refine ⟨δ, pos, ?_⟩
  filter_upwards [h, e, (tendsto_atTop_add_const_right _ (-1) Integers.tendsto_log_prime).eventually (eventually_primesIn e 1)] with p h e e'
  obtain ⟨v, h, f⟩ := (h.and (ae_isFrobMod T p)).exists
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun q _ => (Integers.weight_pos q).le),
    ENNReal.ofReal_sum_of_nonneg fun q _ => (Integers.weight_pos q).le, Finset.sum_filter]
  rw [e _ f, Integers.window_apply] at h
  refine h.trans (Finset.sum_le_sum fun q m => ?_)
  split_ifs with l
  · exact mul_le_of_le_one_right' prob_le_one
  · rw [measure_eq_zero_iff_ae_notMem.2 ((ae_isFrobMod T q).mono fun v f => by simpa only [mem_ofPred_eq, e' q m _ f]), mul_zero]

variable (ℓ) in
class Cancellation : Prop where
  cancels {S : System ⊥ ℓ} {M : Coefs ℓ} {ι x} {u : Nat.Primes → ℝ} : M.IsModuleOfSystem S → M.t = 0 → (∀ j : ℤ, cyclo ι ^ j ∉ pieces ⊤ (S.char ι)) →
    M.IsIntegral x → (∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int x 0 σ = u p) → Cancels u
  flat {S : System ⊥ ℓ} {M : Coefs ℓ} {u : Nat.Primes → ℝ} : M.IsModuleOfSystem S → M.t = 0 →
    (∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int M.f 0 σ = u p) → Flat u

theorem cancellation [Tate T c] (h : ∀ (S : System ⊥ ℓ) (M : Coefs ℓ), M.IsModuleOfSystem S → M.t = 0 → Space T c M ∧ MeansSlide T c M ∧ TraceLocalUpperBound T M) :
    Cancellation ℓ where
  cancels of t no int e := by obtain ⟨_, _, _⟩ := h _ _ of t; exact cancels T c of t no int e
  flat of t e := by obtain ⟨_, _, _⟩ := h _ _ of t; exact flat T e

end GaussianFoundations.SlidingFunctions.Rankin
