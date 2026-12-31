import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic
import Gln.Motives.AbelianVarieties.Weights.Examples.Semisimplification
import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Weights.Variety
open Weights.Statement Weights.Examples Filter Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V]
  [FiniteDimensional ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V} {Q : Place K → ℤ[X]} {S : Finset (Place K)} {w : ℕ}

theorem map_rat {k : Type} [Field k] (e : ℚ →+* k) (P : ℤ[X]) :
    (P.map (Int.castRingHom ℚ)).map e = P.map (Int.castRingHom k) := by
  rw [Polynomial.map_map, RingHom.ext_int (e.comp _) (Int.castRingHom k)]

omit [NumberField K] in
theorem exists_semisimplification (h : IsNumberFieldGaloisRepresentation ρ) :
    ∃ τ, IsSemisimplification (d := Module.finrank ℚ_[ℓ] V) ρ τ := by
  let b := Module.finBasis ℚ_[ℓ] V
  let A := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ)
  have hA (σ) : A σ = (LinearMap.toMatrix b b (ρ σ)).map (algebraMap _ _) := rfl
  have c : Continuous A := continuous_matrix fun i j => by
    simp only [hA, Matrix.map_apply, LinearMap.toMatrix_apply]
    exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (h.continuous (b j) (b.coord i))
  obtain ⟨τ, s⟩ := exists_simplifies (ofMatrix A) (isContinuous_ofMatrix c)
  refine ⟨τ, ⟨s.continuous, h.unramified.mono fun v u σ hσ => s.ker σ (ofMatrix_eq_one ?_)⟩, s.semisimple, fun σ => ?_⟩
  · simp [hA, u σ hσ]
  · rw [s.charpoly, ofMatrix_apply, Matrix.charpoly_toLin', hA, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

theorem coeff_le (h : IsLikeCohomology ρ Q S w) :
    ∃ C : ℕ, ∀ᶠ v in cofinite, ∀ i, |((Q v).coeff i : ℝ)| ≤ (ResidueFieldSize v : ℝ) ^ C := by
  let d := Module.finrank ℚ_[ℓ] V
  refine ⟨w * d + d, ?_⟩
  filter_upwards [h.charpoly, S.eventually_cofinite_notMem] with v c hv i
  obtain ⟨σ, hσ⟩ := Field.exists_isFrobeniusAt v
  have monic : (Q v).Monic := monic_of_injective (RingHom.injective_int _) (c σ hσ ▸ (ρ σ).charpoly_monic)
  have deg : (Q v).natDegree = d := by
    rw [← monic.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← c σ hσ, LinearMap.charpoly_natDegree]
  have le : |((Q v).coeff i : ℝ)| ≤ ((ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ)) ^ (d - i) * d.choose i := by
    simpa [deg] using coeff_le_of_roots_le (f := algebraMap ℤ ℂ) i monic (IsAlgClosed.splits _)
      fun z hz => (h.pure v hv z hz).le
  have two := Field.two_le_norm_place v
  have one : (1 : ℝ) ≤ ResidueFieldSize v := mod_cast one_le_two.trans two
  rw [pow_add, pow_mul]
  refine le.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _ |>.trans
    (pow_le_pow_right₀ (one_le_pow₀ one) (Nat.sub_le _ _))) ?_ (by positivity) (by positivity))
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (half_le_self w.cast_nonneg)
  · exact_mod_cast (Nat.choose_le_two_pow d i).trans (Nat.pow_le_pow_left two _)

theorem isSystem (h : IsLikeCohomology ρ Q S w) {d τ} (s : IsSemisimplification (d := d) ρ τ) :
    IsSystem (fun v => (Q v).map (Int.castRingHom ℚ)) fun _ => τ := by
  refine ⟨fun _ => s.1, fun ι => h.charpoly.mono fun v c σ hσ => ?_, (coeff_le h).imp fun C b => b.mono fun v b i => ?_⟩
  · rw [s.2.2, c σ hσ, map_rat, Polynomial.map_map]
    exact congrArg (Polynomial.map · _) (RingHom.ext_int _ _)
  · simp only [coeff_map, eq_intCast, map_intCast, Complex.norm_intCast]
    exact ⟨isIntegral_algebraMap (R := ℤ), fun _ => b i⟩

theorem hasWeight (h : IsLikeCohomology ρ Q S w) : HasWeight (fun v => (Q v).map (Int.castRingHom ℚ)) S w :=
  fun v hv e => by
    rw [rootsIn, map_rat]
    exact h.pure v hv

theorem obeysSatoTate (T : SatoTateTheorem ℓ) {M : Type} [Field M] [NumberField M] {d : ℕ} {Q : Place K → M[X]}
    {τ : Reps ℓ K M d} (ι : M →+* PadicAlgCl ℓ) (j : PadicAlgCl ℓ →+* ℂ) (h : IsSystem Q τ) (hw : HasWeight Q S w)
    (s : (τ ι).IsSemisimpleRepresentation) : ObeysSatoTate (fun v => (Q v).map (j.comp ι)) w j (τ ι) := by
  have := T K M d w Q τ S ι j h hw s
  exact this

theorem theoremD (L : LFunctionZeroFreeHalfPlane ℓ) (T : SatoTateTheorem ℓ) : TheoremD ℓ := by
  intro K V _ _ _ _ _ ρ Q S w h
  obtain ⟨τ, s⟩ := exists_semisimplification h.galois
  refine ⟨?_, ⟨τ, s⟩, fun τ j s => ?_⟩
  · obtain ⟨m, -, H⟩ := L K ℚ _ w _ _ S (isSystem h s) (hasWeight h)
    obtain ⟨-, F, hF, e⟩ := H (Rat.castHom ℂ)
    simp only [rootsIn, map_rat] at e
    exact ⟨m, F, hF, e⟩
  · simpa only [map_rat] using obeysSatoTate T (Rat.castHom _) j (isSystem h s) (hasWeight h) s.2.1

end Weights.Variety
