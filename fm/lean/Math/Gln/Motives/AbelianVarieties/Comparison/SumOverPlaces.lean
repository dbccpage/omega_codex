import Gln.Motives.AbelianVarieties.Weights.Defs.PrimeSum
import Gln.Motives.AbelianVarieties.Weights.NumberField.InductionToRationals
import Gln.Motives.AbelianVarieties.Weights.NumberField.TraceSystems
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic
import Gln.Motives.AbelianVarieties.Comparison.SummandCancellation
import Gln.Motives.AbelianVarieties.Comparison.AbelSummation

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis
namespace TraceSum
open Weights Weights.Statement Weights.Field Filter Asymptotics

variable {ℓ : ℕ} [Fact ℓ.Prime] {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
  {w : ℕ} {a : Place K → M} {V : (M →+* PadicAlgCl ℓ) → Type}
  [∀ ι, AddCommGroup (V ι)] [∀ ι, Module (PadicAlgCl ℓ) (V ι)] [∀ ι, FiniteDimensional (PadicAlgCl ℓ) (V ι)]
  {ρ : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V ι)}

theorem character_ind (h : HasTraces w a ρ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → ∀ ι,
    (ind (ρ ι)).character σ = ι (∑ v ∈ ofNorm K p, a v) := by
  filter_upwards [eventually_below (eventually_all.2 h.trace), eventually_not_dvd_discr K] with p tr hd hp σ hσ ι
  obtain ⟨s, hs, e⟩ := trace_ind (ρ ι) hp hd hσ
  rw [Representation.character, e, map_sum]
  exact Finset.sum_congr rfl fun v hv => tr v (below_eq_of_placeNorm_eq hp (mem_ofNorm.1 hv)) ι _ (hs v (mem_ofNorm.1 hv))

theorem exists_integral (h : HasTraces w a ρ) : ∃ (r : ℕ) (R : AbsoluteGaloisGroupOfRationals →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]),
    GaussianFoundations.SlidingFunctions.Consequences.HasExponent R (w / 2) ∧ ∀ ι (j : PadicAlgCl ℓ →+* ℂ), ∃ g : AbsoluteGaloisGroupOfRationals → ℂ,
      GaussianFoundations.SlidingFunctions.Systems.IsChar ⊤ g ∧
        ∀ σ, j ((ind (ρ ι)).character σ) + g σ = j.comp (algebraMap ℚ_[ℓ] _) (R σ).trace := by
  classical
  obtain ⟨W, _, _, _, R, cont, one, ⟨n, tr⟩, ⟨π, surj, eqv⟩, -⟩ :=
    exists_restriction (isContinuous_product fun ι => isContinuous_ind (h.galois ι))
  obtain ⟨r, A, hA⟩ := exists_matrices R cont
  obtain ⟨C, small⟩ := h.small
  replace small : ∀ᶠ p : ℕ in atTop, ∀ v ∈ ofNorm K p,
      IsIntegral ℤ (a v) ∧ ∀ e : M →+* ℂ, ‖e (a v)‖ ≤ |C| * (p : ℝ) ^ (w / 2 : ℝ) := by
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [((eventually_cofinite.1 small).image ResidueFieldSize).eventually_cofinite_notMem] with p hp v hv
    obtain rfl := mem_ofNorm.1 hv
    exact (not_not.1 fun n => hp ⟨v, n, rfl⟩).imp id fun le e => (le e).trans (by gcongr; exact le_abs_self C)
  refine ⟨r, A, ⟨by positivity, ?_, n * ∑ _ : M →+* ℂ, Module.finrank ℚ K * |C|, ?_⟩, fun ι j => ?_⟩
  · filter_upwards [eventually_all.2 fun ι => unramified_ind (h.galois ι)] with p h1 hp σ hσ
    exact (hA σ).2 (one σ (product_eq_one fun ι => h1 ι hp σ hσ))
  · filter_upwards [small, character_ind h] with p small eq hp σ hσ
    have int := IsIntegral.sum a fun v hv => (small v hv).1
    refine ⟨n * ⌊Algebra.trace ℚ M (∑ v ∈ ofNorm K p, a v)⌋, ?_, ?_⟩ <;> rw [Int.cast_mul, Int.cast_natCast]
    · refine (hA σ).1.trans (tr σ _ ?_)
      rw [floor_trace int, trace_pi]
      exact Finset.sum_congr rfl fun ι _ => by rw [product_block]; exact eq hp σ hσ ι
    · rw [abs_mul, Nat.abs_cast, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ((abs_floor_trace_le int).trans (Finset.sum_le_sum fun e _ => ?_)) n.cast_nonneg
      rw [map_sum, mul_assoc]
      refine (norm_sum_le_of_le _ fun v hv => (small v hv).2 e).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact card_ofNorm p
  · obtain ⟨g, hg, e⟩ := exists_complement (overClosure R) (ind (ρ ι)) (LinearMap.proj ι ∘ₗ π)
      ((Function.surjective_eval ι).comp surj) (fun σ x => congrFun (eqv σ x) ι) j
    exact ⟨g, hg, fun σ => by rw [e, Rep.character_overClosure, (hA σ).1, RingHom.comp_apply]⟩

omit [NumberField M] in
theorem mult_ind (ι) (j : PadicAlgCl ℓ →+* ℂ) (k : ℕ) :
    GaussianFoundations.SlidingFunctions.Systems.mult ⊤ (fun σ => j ((ind (ρ ι)).character σ))
      (GaussianFoundations.SlidingFunctions.cyclo (j.comp (algebraMap ℚ_[ℓ] _)) ^ k) = multiplicityOf (ρ ι) (χPow ℓ k) := by
  have c : Motives.Galois.Coeff (Rep.χHom ℓ k) (ind (ρ ι)).character (multiplicityOf (ρ ι) (χPow ℓ k)) := by
    refine coeff_induce toQ_injective (ρ ι) ?_
    rw [show (Rep.χHom ℓ k).comp (toQ K) = Rep.χHom ℓ k from
      MonoidHom.ext fun σ => by simp only [MonoidHom.comp_apply, Rep.coe_χHom, χPow, χ_toQ]]
    exact Rep.coeff_character _ _
  have := coeff_eq_mult (isChar_character (ind (ρ ι)) j) (Rep.coeff_map j c)
  rw [map_natCast, Nat.cast_inj] at this
  rw [this]
  refine congrArg _ (funext fun σ => ?_)
  change j (algebraMap ℚ_[ℓ] _ (χ ℓ σ)) ^ k = j (algebraMap ℚ_[ℓ] _ (χ ℓ σ) ^ (k : ℤ))
  rw [zpow_natCast, map_pow]

theorem sum_embedding (h : HasTraces w a ρ) (ι) (j : PadicAlgCl ℓ →+* ℂ) :
    ∃ C : ℕ, (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
        j.comp ι (a v) * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) : ℝ)) -
        (if Even w then multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)) else 0 : ℕ) * x)
      =O[atTop] fun x : ℝ => √x * Real.log x ^ C := by
  classical
  obtain ⟨r, R, hR, all⟩ := exists_integral h
  obtain ⟨g, hg, e⟩ := all ι j
  obtain ⟨b, hb, can⟩ := sum_summand hR _ (isChar_character (ind (ρ ι)) j) hg e
  rw [floor_half, mult_ind] at can
  obtain ⟨C, small⟩ := h.small
  refine sum_places (h := fun p => if p.Prime then b p * (Real.log p / (p : ℝ) ^ (w / 2 : ℝ) : ℝ) else
    ∑ v ∈ ofNorm K p, j.comp ι (a v) * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) : ℝ))
    (.of_bound C (small.mono fun v hv => ?_)) ?_ ((root_complex can).congr (.of_forall fun N => ?_))
  · have := two_pos.trans_le (two_le_norm_place v)
    rw [norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg (r := _ ^ _) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hv.2 _) (by positivity)).trans_eq (by field_simp)
  · filter_upwards [hb, character_ind h] with p hb eq
    split_ifs with hp
    · obtain ⟨σ, hσ⟩ := exists_isFrobenius hp
      rw [Finset.sum_congr rfl fun v hv => by rw [mem_ofNorm.1 hv], ← Finset.sum_mul, ← map_sum, ← hb hp σ hσ,
        eq hp σ hσ, RingHom.comp_apply]
    · rfl
  · exact congrArg (· - _) (Finset.sum_congr rfl fun p hp => (ite_eq_left (Nat.mem_primesLE.1 hp).2).symm)

end TraceSum

theorem traceSum (ℓ : ℕ) [Fact ℓ.Prime] : Weights.TraceSumTheorem ℓ := by
  intro K M _ _ _ _ w a V _ _ _ ρ galois traces small
  obtain ⟨j⟩ := Weights.Examples.exists_j ℓ
  obtain ⟨ι₀⟩ := Weights.Examples.exists_ι ℓ M
  have all := fun ι j => TraceSum.sum_embedding (ρ := ρ) ⟨galois, traces, small⟩ ι j
  have move (ι : M →+* PadicAlgCl ℓ) (e : M →+* ℂ) : ∃ j : PadicAlgCl ℓ →+* ℂ, j.comp ι = e :=
    (TraceSum.exists_comp (j.comp ι) e).elim fun τ h => ⟨τ.comp j, h⟩
  refine ⟨_, fun ι => ?_, fun e => (move ι₀ e).elim fun j' h => h ▸ all ι₀ j'⟩
  obtain ⟨j', h⟩ := move ι (j.comp ι₀)
  obtain ⟨C, h1⟩ := all ι₀ j
  obtain ⟨C', h2⟩ := all ι j'
  rw [h] at h2
  exact Nat.cast_injective (TraceSum.main_unique h1 h2)

end AbelianMotives.ModelBaseHypothesis
