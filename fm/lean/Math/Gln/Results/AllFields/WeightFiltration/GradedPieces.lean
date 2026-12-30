import Gln.Results.AllFields.WeightFiltration.RepresentationStatements
import Gln.Results.AllFields.WeightFiltration.OperatorMatrices
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter FontaineMazurTheory.Checks.DeRhamExamples ReciprocityAllWeights.LocalGlobalCompatibility

namespace MainClauses.ArithmeticGeometry.Mixed

open _root_.MainClauses.ArithmeticGeometry.PureGeometricRepresentations

namespace Gr

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r n : ℕ} [Fact ℓ.Prime] {R R' : Rep k ℓ r} {T : Rep k ℓ n} {w m : ℤ}

def IsDeligne (R : Rep k ℓ r) (w : ℤ) : Prop := ∀ᶠ v in cofinite, ∀ g, IsFrobenius v g → ∀ α, (R g⁻¹).val.charpoly.IsRoot α →
  IsAlgebraic ℚ α ∧ ∀ e : PadicAlgCl ℓ →+* ℂ, ‖e α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ w

theorem isDeligne {j : ℕ} (h : ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasWeight R j) : IsDeligne R j := by
  refine Eventually.mono h fun 𝔭 ⟨P, roots, hP⟩ g ⟨𝔓, max, lies, frob⟩ α root => ⟨?_, fun e => ?_⟩
  · have eq : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ (PadicAlgCl ℓ)) = (R g⁻¹).val.charpoly := by
      rw [(hP 𝔓 max lies).2 g frob, Polynomial.map_map]
      exact congrArg P.map (Subsingleton.elim _ _)
    refine ⟨P.map (Int.castRingHom ℚ), fun z => (Matrix.charpoly_monic (R g⁻¹).val).ne_zero ?_, ?_⟩
    · rw [← eq, z, Polynomial.map_zero]
    · rw [← Polynomial.eval_map_algebraMap, eq]
      exact root
  · have eq : (R g⁻¹).val.charpoly.map e = P.map (algebraMap ℤ ℂ) := by
      rw [(hP 𝔓 max lies).2 g frob, Polynomial.map_map]
      exact congrArg P.map (Subsingleton.elim _ _)
    have mem : e α ∈ P.aroots ℂ := by
      rw [Polynomial.aroots_def, ← eq]
      exact (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := e))
    rw [roots _ mem, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (j : ℝ) / 2 * (2 : ℕ) = j by push_cast; ring,
      Real.rpow_natCast, zpow_natCast]

theorem IsDeligne.twist (pure : IsDeligne R w) (h : IsTwist m R R') : IsDeligne R' (w + 2 * m) := by
  refine (pure.and (eventually_notMem ℓ k)).mono fun 𝔭 ⟨p, away⟩ g ⟨𝔓, max, lies, frob⟩ α root => ?_
  have ne : Ideal.absNorm 𝔭.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot
  rw [h, kappa_frobenius away max lies frob] at root
  obtain ⟨β, hβ, rfl⟩ := ReciprocityAllWeights.WeightMonodromy₂.exists_root_of_smul (zpow_ne_zero m (Nat.cast_ne_zero.2 ne)) root
  obtain ⟨alg, norm⟩ := p g ⟨𝔓, max, lies, frob⟩ β hβ
  refine ⟨.mul ?_ alg, fun e => ?_⟩
  · have := isAlgebraic_algebraMap (A := PadicAlgCl ℓ) ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ m)
    rwa [map_zpow₀, map_natCast] at this
  · rw [map_mul, norm_mul, mul_pow, norm e, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast,
      zpow_add₀ (Nat.cast_ne_zero.2 ne), mul_comm, mul_comm 2 m, _root_.zpow_mul, zpow_ofNat]

theorem IsDeligne.isPure (pure : IsDeligne R w) (σ) : IsPure σ R w :=
  have := infinite_primes k
  Eventually.frequently (pure.mono fun _ p 𝔓 max lies g frob α root => (p g ⟨𝔓, max, lies, frob⟩ α root).2 σ.toRingHom)

omit [NumberField k] in
theorem hasMatrix_tate {A : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]} (h : A.HasMatrix R) (tw : IsTwist m R R') : (negTateTwist A m).HasMatrix R' := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun g => ?_⟩
  have κ : kappa ℓ (g.restrictScalars ℚ) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (cyclotomic k ℓ g) := IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) _
  change _ = (LinearMap.toMatrix b b ((cyclotomic k ℓ g)⁻¹ ^ m • A.act g)).map _
  rw [tw, hb, κ, map_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_zpow₀, map_inv₀]

theorem isPureMotive (c σ) (geo : Geo c R) (pure : IsDeligne R w) : IsPureMotive c σ R w :=
  ⟨geo, pure, pureMotives.2.2.2.1 k c ℓ σ r R w geo (pure.isPure σ),
    WeightMonodromyEveryPrime.st_move k ℓ r R _ (fun T Φ N q h => h.of_retract (X := T⁻¹.val) (Y := T.val) T.mul_inv (by rw [← mul_assoc, T.inv_mul_cancel_left])
      (T.inv_mul_cancel_right _) (by rw [← mul_assoc, T.inv_mul_cancel_left]) (T.inv_mul_cancel_right _))
      (pureWeilDeligne k c ℓ σ r R w geo (pure.isPure σ))⟩

theorem variety (Y : Variety k) (j : ℕ) (m : ℤ) : ∃ (r : ℕ) (R : Rep k ℓ r), (negTateTwist (cohomology Y.g ℓ j) m).HasMatrix R ∧
    (∀ c, Geo c R) ∧ IsDeligne R (j + 2 * m) := by
  obtain ⟨c₀⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  have main (c) := pureMotives.2.2.2.2.1 k c Y.Y Y.g Y.d Y.variety ℓ σ j
  obtain ⟨r, R, coh⟩ := (main c₀).1
  obtain ⟨R', tw⟩ := exists_isTwist R m
  exact ⟨r, R', hasMatrix_tate (A := cohomology Y.g ℓ j) coh tw, fun c => ((st_twist k c ℓ r R m).2 R' tw).1 ((main c).2 r R coh).1,
    (isDeligne (ReciprocityAllWeights.EtaleCohomologyOfVarieties.delignePurity k Y.Y Y.g Y.d Y.variety ℓ j r R coh)).twist tw⟩

end Gr

open Gr in
theorem gr : St_Filt → St_Gr := fun _ k _ ℓ _ w T ⟨n, Y, j, m, sum, sq⟩ => by
  choose r R mat geo pure using fun a => variety (ℓ := ℓ) (Y a) (j a) (m a)
  have rep := IsRep.pi fun a => isRep (mat a)
  obtain ⟨s, ρ, hρ⟩ := rep.matrix
  obtain ⟨D, split⟩ := exists_split hρ mat
  refine ⟨(rep.sq sq).matrix, fun t τ c σ hτ => ?_⟩
  have im := isImage sq hρ hτ
  have p : IsDeligne τ w := (eventually_all.2 pure).mono fun v hv g frob α root => by
    have := im.isRoot _ root
    rw [((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ D).2 _ _ (split g⁻¹)).1, Polynomial.isRoot_prod] at this
    obtain ⟨a, -, ha⟩ := this
    exact sum a ▸ hv a g frob α ha
  refine ⟨isPureMotive c σ (((st_image k c ℓ t s τ ρ).2 im).1 ?_) p, p.isPure σ⟩
  exact (IsobaricReciprocityDirectSums.st_geometric k ℓ s n r D _ (fun a => (R a).comp c.autCongr.symm.toMonoidHom) fun g => split _).2 fun a => geo a c

end MainClauses.ArithmeticGeometry.Mixed
