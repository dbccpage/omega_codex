import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Means
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Filter Topology NumberField Systems Systems.Calculus ComplexConjugate
open Motives (inertia IsFrobenius eventually_primes_iff)
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w w' : ℤ} {𝔭 : PrimeIndex k}
  {σ τ : k.fixingSubgroup}

theorem size_eq : size w 𝔭 = (√(normOf 𝔭) : ℂ) ^ w := by
  rw [size, Real.rpow_div_two_eq_sqrt _ (by positivity)]; simp

theorem norm_size : ‖size w 𝔭‖ = size w 𝔭 := congr_arg _ (Complex.norm_of_nonneg (by positivity))

variable [Calculus]

theorem one_lt_sqrt (𝔭 : PrimeIndex k) : 1 < √(normOf 𝔭) :=
  Real.lt_sqrt_of_sq_lt (mod_cast (ideals k).normOf_eq 𝔭 ▸ Nat.one_lt_pow ((ideals k).degOf_pos 𝔭).ne' ((ideals k).prime_primeOf 𝔭).one_lt)

theorem sqrt_ne_zero (𝔭 : PrimeIndex k) : (√(normOf 𝔭) : ℂ) ≠ 0 := mod_cast (one_pos.trans (one_lt_sqrt 𝔭)).ne'

theorem size_ne_zero : size w 𝔭 ≠ 0 := by rw [size_eq]; exact zpow_ne_zero _ (sqrt_ne_zero 𝔭)

theorem size_inj : size w 𝔭 = size w' 𝔭 ↔ w = w' := by
  simp only [size_eq]; exact_mod_cast zpow_right_inj₀ (one_pos.trans (one_lt_sqrt 𝔭)) (one_lt_sqrt 𝔭).ne'

theorem frob (𝔭 : PrimeIndex k) : IsFrobAt 𝔭 (frobAt 𝔭) := (ideals k).isFrobAt_frobAt 𝔭

theorem cyclo_eq (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) : cyclo ι σ = (√(normOf 𝔭) : ℂ) ^ 2 := by
  rw [cyclo_frobAt f (S.goodAt_iff.1 g).inertia_le (S.goodAt_iff.1 g).ne, ← Complex.ofReal_pow]; simp

theorem exists_frobAt {p} (g : S.Good p) (f : IsFrobenius p σ) : ∃ 𝔭, normOf 𝔭 = p ∧ S.GoodAt 𝔭 ∧ IsFrobAt 𝔭 σ := by
  obtain ⟨𝔭, a, b, -⟩ := (ideals k).exists_selects g.prime f g.inertia_le
  have e := (a _).2 ⟨1, rfl⟩
  have d := Nat.dvd_one.1 ((b 1).pow_mem.1 (by simpa only [inv_one, one_mul, mul_one, pow_one] using σ.2))
  exact ⟨𝔭 1, by rw [(ideals k).normOf_eq, d, e, pow_one], S.goodAt_iff.2 (e ▸ g), by simpa [d] using (b 1).isFrobAt⟩

theorem exists_conj_frob (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) (f' : IsFrobAt 𝔭 τ) : ∃ γ, S.hom ι τ * S.hom ι γ = S.hom ι γ * S.hom ι σ := by
  obtain ⟨γ, i⟩ := (ideals k).isFrobAt_exists_conj f f'
  obtain ⟨_, e⟩ := (S.goodAt_iff.1 g).unramified ((ideals k).inInertiaAt_inInertia i)
  have : S.hom ι ((γ * σ * γ⁻¹)⁻¹ * τ) = 1 := congr(ι.mapMatrix $e).trans (map_one _)
  exact ⟨γ, by rw [← mul_inv_cancel_left (γ * σ * γ⁻¹) τ, map_mul, this, mul_one, ← map_mul, inv_mul_cancel_right, map_mul]⟩

theorem IdealMean.of_induce {x : GalQ → ℂ} {m : ℂ} (h : PrimeMean (fun p => induce k.fixingSubgroup ⊤ x (frobOf p) / radius p w) m) (c : x ∈ classes ℂ k.fixingSubgroup)
    (g : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ x p) {F : PrimeIndex k → k.fixingSubgroup} (f : ∀ᶠ 𝔭 in cofinite, IsFrobAt 𝔭 (F 𝔭)) :
    IdealMean (fun 𝔭 => x (F 𝔭) / size w 𝔭) m := by
  refine PrimeMean.congr h ?_
  filter_upwards [eventually_primes_iff.2 g, eventually_primes_iff.2 (inertia_le_of_isOpen k.fixingSubgroup_isOpen), eventually_ofNorm f] with p g i f
  rw [← pow_one (frobOf p), (ideals k).induce_pow p.2 (isFrobenius_frobOf p.2).mod i c g.le, Finset.sum_div]
  refine Finset.sum_congr (by simp [ofNorm]) fun 𝔭 m => ?_
  rw [← under_of_norm (mem_ofNorm.1 m)] at g
  rw [g.frobAt_pow c (frob 𝔭) (f 𝔭 m)]
  simp [(Finset.mem_filter.1 m).2, size, radius, mem_ofNorm.1 m]

variable [Weights]

theorem counts (ι : ℚ_[ℓ] →+* ℂ) : Counts k := by
  have m := IsMotive.unit (ι := ι) k.fixingSubgroup_isOpen
  have := IdealMean.of_induce ((Weights.motives ι).mean m (w := 0) ⟨1, .of_forall fun _ _ _ _ => by rw [unit_apply]; split <;> simp [radius]⟩)
    m.isChar.mem_classes m.eventually_good (.of_forall frob)
  rw [ite_eq_left ⟨0, by simp⟩] at this
  exact ⟨by simpa [size] using this.map Complex.reCLM⟩

theorem mean_motive {U : Motive S ι} (h : U.HasWeight w) (n : ¬U.IsPower) : IdealMean (fun 𝔭 => (U.ρ (frobAt 𝔭)).trace / size w 𝔭) 0 := by
  have := IdealMean.of_induce ((Weights.motives ι).mean U.isMotive ((Weights.system S ι).hasWeight_iff.1 h))
    U.isMotive.isChar.mem_classes U.isMotive.eventually_good (.of_forall frob)
  rw [ite_eq_right fun t => by exact n (U.isPower_iff.2 t)] at this
  simpa using this

theorem orthogonality : Orthogonality := by
  intro k _ ℓ _ S S' ι U U' w w' h h' F f
  have := counts (k := k) ι
  have le {S : System k ℓ} {U : Motive S ι} {w} (h : U.HasWeight w) : ∀ᶠ 𝔭 in cofinite, ‖(U.ρ (F 𝔭)).trace / size w 𝔭‖ ≤ dim U.char := by
    filter_upwards [f, S.eventually_goodAt] with 𝔭 f g
    rw [norm_div, size, Complex.norm_of_nonneg (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (by simpa using U.isMotive.isChar.norm_le (F 𝔭).2 fun z m => (h 𝔭 _ g f z (eigen_char U.ρ _ ▸ m)).le)
  refine IdealMean.hasMean ?_ (((le h).and (le h')).mono fun _ l => norm_mul_le_of_le l.1 ((Complex.norm_conj _).trans_le l.2))
  have c := U.isMotive.isChar.mem_classes
  convert IdealMean.of_induce ((Weights.motives ι).mean_mul U.isMotive U'.isMotive ((Weights.system S ι).hasWeight_iff.1 h)
    ((Weights.system S' ι).hasWeight_iff.1 h')) ⟨fun σ m => by simp [c.1 σ m], fun g m σ => by simp [c.2 g m, U'.isMotive.isChar.mem_classes.2 g m]⟩
    ((U.isMotive.eventually_good.and U'.isMotive.eventually_good).mono fun _ g p => (g.1 p).mul ((g.2 p).comp conj)) f using 2 with 𝔭
  · change _ = _ / size (w + w') 𝔭
    simp [size_eq, zpow_add₀ (sqrt_ne_zero 𝔭), div_mul_div_comm]
  · exact (U.isTwist_iff U').trans (exists_congr fun j => by rw [mul_comm]; rfl)

end GaussianFoundations.SlidingFunctions.SatoTate
