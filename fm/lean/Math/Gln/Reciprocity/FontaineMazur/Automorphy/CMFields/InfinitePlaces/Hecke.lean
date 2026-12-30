import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Comparison
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.WeilNumbers
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.CMCharacterTwists
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Serre.Tate

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]

structure IsAlgebraicTwist (σ : PadicAlgCl ℓ →+* ℂ) (k : (E →+* ℂ) → ℤ) (m : ℕ) (ψ : Gal(CharactersWithLocalConditions.Qb/E) →* GL (Fin 1) (PadicAlgCl ℓ))
    (z : Place E → ℂ) (T : AutomorphicRepresentationsGL.UC E → AutomorphicRepresentationsGL.UC E) : Prop where
  continuous : Continuous ψ
  deRham : HasDeRhamCoefficients ψ
  weights : ∀ e, HasWeightsAt (extendedTrace ψ) e {m - k (σ.comp (e.comp (algebraMap E CharactersWithLocalConditions.Qb)))}
  values : Matches σ (2 * m) (extendedTrace ψ) fun v => {z v}
  satake : ∀ π : AutomorphicRepresentationsGL.UC E, ∀ᶠ v in cofinite, ∀ Y, Equations.HasSatake v π.1.2 Y → Equations.HasSatake v (T π).1.2 (Y.map (z v * ·))
  parE : ∀ π e, (T π).1.2.parameterAtEmbedding e = (π.1.2.parameterAtEmbedding e).map fun x => (x.1 + 2 * k e, x.2)

namespace Algebraic

structure HasAngles (μ : AutomorphicRepresentationsGL.Hecke E) (k : (E →+* ℂ) → ℤ) : Prop where
  odd : ∀ e, k (ComplexEmbedding.conjugate e) = -k e
  unitary : BaseChangeAndInduction.UH μ
  eq : ∀ w (z : ℂˣ), (μ.co w z : ℂ) = AutomorphicRepresentationsGL.chC (2 * k w.1.embedding) 0 z

noncomputable def inWeight (μ : AutomorphicRepresentationsGL.Hecke E) (m : ℕ) : AutomorphicRepresentationsGL.Hecke E := (AutomorphicRepresentationsGL.Hecke.abs E (-m : ℤ)).mul μ

variable {μ : AutomorphicRepresentationsGL.Hecke E} {k : (E →+* ℂ) → ℤ}

theorem heckeValue_inWeight (m : ℕ) (v : Place E) : heckeValue (inWeight μ m) v = v.asIdeal.absNorm ^ m * heckeValue μ v := by
  simp only [heckeValue, AutomorphicRepresentationsGL.Hecke.loc_apply]
  change (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℂ) ^ ((-m : ℤ) : ℂ) * _ = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, Complex.cpow_intCast]
  simp [SymplecticTransfer.qv]

theorem heckeValue_pow (N : ℕ) (v : Place E) : heckeValue (μ.pow N) v = heckeValue μ v ^ N := by
  simp only [heckeValue, AutomorphicRepresentationsGL.Hecke.loc_apply]; rfl

namespace HasAngles

theorem pow (h : HasAngles μ k) (N : ℕ) : HasAngles (μ.pow N) fun e => N * k e where
  odd e := by rw [h.odd, mul_neg]
  unitary x := (norm_pow (μ.χ x : ℂ) N).trans (by rw [h.unitary, one_pow])
  eq w z := (congrArg (· ^ N) (h.eq w z)).trans <| by
    simp only [AutomorphicRepresentationsGL.chC, mul_zero, Complex.cpow_zero, mul_one, ← zpow_natCast, ← zpow_mul]; congr 1; ring

variable [IsTotallyComplex E]

theorem alg (h : HasAngles μ k) (m : ℕ) : LocalCoefficients.Alg (inWeight μ m) fun e => m - k e := by
  have zero : LocalCoefficients.Alg μ fun e => -k e := LocalCoefficients.Gal.alg_of_loc
    (fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim) fun w z => by
      have square : ((z : ℂ) / ‖(z : ℂ)‖) ^ (2 : ℤ) = z / starRingEnd ℂ z := by
        rw [zpow_ofNat, div_pow, ← Complex.mul_conj', sq, mul_div_mul_left _ _ z.ne_zero]
      rw [h.eq, h.odd, AutomorphicRepresentationsGL.chC, zpow_mul, square, div_zpow]
      simp [div_eq_mul_inv]
  simpa only [neg_neg, sub_eq_add_neg, inWeight] using LocalCoefficients.Det.alg_mul (LocalCoefficients.Gal.alg_norm E (-m)) zero

theorem embeddingParameter_twist_of_hasAngles (h : HasAngles μ k) {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (e : E →+* ℂ) :
    (π.tw μ).parameterAtEmbedding e = (π.parameterAtEmbedding e).map fun x => (x.1 + 2 * k e, x.2) := by
  obtain ⟨w, hw⟩ : ∃ w : AutomorphicRepresentationsGL.CP E, InfinitePlace.mk e = w.1 := ⟨⟨_, IsTotallyComplex.isComplex _⟩, rfl⟩
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ _ e w hw, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ _ e w hw, ((LocalHarmonicAnalysis.locAll.2.1 E n π).2 w).2.2.1 μ _ _ fun z => (congrArg _ (AutomorphicRepresentationsGL.hecke_det_complexInclusion μ w z)).trans (h.eq w z)]
  split_ifs with same
  · simp [same]
  · simp [← (InfinitePlace.mk_eq_iff.1 (hw.trans w.1.mk_embedding.symm)).resolve_left same, h.odd, BaseChangeAndInduction.Ar.negateWeights₃, add_comm]

end HasAngles

end Algebraic

open Algebraic in
theorem exists_isAlgebraicTwist [IsCMField E] (σ : PadicAlgCl ℓ ≃+* ℂ) {k : (E →+* ℂ) → ℤ} (odd : ∀ e, k (ComplexEmbedding.conjugate e) = -k e) :
    ∃ N > (0 : ℤ), ∃ m ψ z T, IsAlgebraicTwist σ.toRingHom (fun e => N * k e) m ψ z T := by
  obtain ⟨μ, -, unitary, eq⟩ := BaseChangeAndInduction.Ar.ex_mu fun w : AutomorphicRepresentationsGL.CP E => k w.1.embedding
  have first : HasAngles μ k := ⟨odd, unitary, eq⟩
  obtain ⟨m, le⟩ := Finite.exists_le fun e => (k e).toNat
  obtain ⟨N, pos, values⟩ := exists_pow_eq (χ := inWeight μ m) (a := fun e => (m - k e).toNat) <| by
    convert first.alg m using 2 with e
    have := le e; omega
  have h := first.pow N
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ (h.alg (m * N)) σ
  obtain ⟨ψ, entry, cont, S, poly⟩ := exists_line hν
  simp only [heckeValue_inWeight] at poly values
  simp only [mul_pow, ← pow_mul, ← heckeValue_pow] at values
  refine ⟨N, mod_cast pos, m * N, ψ, heckeValue (μ.pow N), fun π => ⟨⟨_, π.1.2.tw (μ.pow N)⟩, π.2.1, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ h.unitary π.2.2⟩,
    cont, coefficientsIn_of_isRChar hν entry, hasWeightsAt_of_isRChar hν entry,
    matches_of_values cont poly (fun v => by rw [heckeValue, AutomorphicRepresentationsGL.Hecke.loc_apply, h.unitary]) values,
    fun π => (LocalCoefficients.BaseChangeRankOne.unr_ae (μ.pow N)).mono fun v unr Y sat => ?_, fun π => h.embeddingParameter_twist_of_hasAngles π.1.2⟩
  simpa only [product_heckeSystem, mul_comm] using Equations.HasSatake.twist (Z := fun _ => Y) sat π.2.1 unr

end FontaineMazurTheory.Automorphy.CMFields
