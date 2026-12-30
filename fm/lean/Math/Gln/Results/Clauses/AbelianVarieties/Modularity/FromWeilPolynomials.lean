import Gln.Results.Clauses.AbelianVarieties.Modularity.Steps
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.EtaleCohomology.Automorphy.HasseWeil
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FontaineSemisimplification
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification
import Gln.Results.Clauses.LFunctions.Varieties.SignAndGrowth
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

set_option autoImplicit false

noncomputable section

open NumberField Filter Polynomial Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (AbelianVariety Tate GaloisGroup HomologyLattice toRep)
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry.DualFunctionalEquation (dual_val_eq)

namespace Modular

variable {k : Fld} [NumberField k] {A : AbelianVariety k} {ℓ N : ℕ} [Fact ℓ.Prime] {ρ : GaloisGroup k →* GL (Fin N) (PadicAlgCl ℓ)}

theorem exists_isTate (T : Tate ℓ A) (h : T.N = N) : ∃ ρ : GaloisGroup k →* GL (Fin N) (PadicAlgCl ℓ), IsTate A ρ := by
  subst h
  exact ⟨(GeneralLinearGroup.map (algebraMap _ _)).comp T.ρ, T, rfl, fun _ => rfl⟩

theorem continuous (Λ : HomologyLattice A) (h : IsTate A ρ) (c) : Continuous (cohomology c ρ) := by
  obtain ⟨T, rfl, e⟩ := h
  have val : Continuous fun g => (dual ρ g).val := by
    simp only [dual_val_eq, e]
    exact ((Units.continuous_val.comp (((Λ.tate ℓ).2 T).1.comp continuous_inv)).matrix_map (continuous_algebraMap _ _)).matrix_transpose
  have : Continuous (dual ρ) := by
    refine Units.continuous_iff.2 ⟨val, ?_⟩
    simp only [← map_inv]
    exact val.comp continuous_inv
  exact this.comp (continuous_autCongr_symm c.symm)

theorem polynomials (weil : MainClauses.AbelianCuspForms.Weil) (A : AbelianVariety k) : ∃ P : MainClauses.AbelianCuspForms.Place k → ℤ[X], IsWeil (fun v => (P v).map (Int.castRingHom ℚ)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (N c) (ρ : GaloisGroup k →* GL (Fin N) (PadicAlgCl ℓ)), IsTate A ρ → ∀ᶠ v in cofinite, Etale.HasPolynomial (cohomology c ρ) v (P v) := by
  obtain ⟨P, h⟩ := Filter.skolem.1 (weil k A)
  refine ⟨P, h.mono fun v ⟨_, size, _⟩ => ⟨fun i => ?_, fun e z hz => ?_⟩, fun ℓ prime N c ρ ⟨T, eq, e⟩ => ?_⟩
  · rw [coeff_map]
    exact isIntegral_algebraMap
  · rw [Etale.roots_rat] at hz
    exact (Real.sqrt_sq (norm_nonneg z)).symm.trans (congrArg _ (size z (mem_aroots.1 hz).2))
  subst eq
  obtain ⟨S, -⟩ := (MainClauses.AbelianCuspForms.coordinates k ℓ A).1 T
  filter_upwards [h, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v ⟨_, _, all⟩ away
  obtain ⟨unr, frob⟩ := all ℓ _ _ S away
  have lin (g) : toRep T.ρ g = toLin' (T.ρ g).val := LinearMap.ext fun _ => rfl
  have : Etale.HasPolynomial (dual ρ) v (P v) := fun 𝔓 max lies => ⟨fun g hg => ?_, fun g hg => ?_⟩
  · exact this.autCongr c.symm
  · have one : (T.ρ g).val = 1 := Matrix.toLin'.injective (by
      rw [← lin, unr g ⟨𝔓, max.isPrime, lies, hg⟩, Matrix.toLin'_one]
      rfl)
    have one' : ρ g = 1 := Units.ext ((e g).trans (by
      rw [one]
      exact Matrix.map_one (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (map_zero _) (map_one _)))
    exact (congrArg (inverseTranspose _ _) one').trans (map_one _)
  · have poly := (frob g ⟨𝔓, max.isPrime, lies, hg⟩).1
    rw [lin, charpoly_toLin'] at poly
    rw [dual_val_eq, inv_inv, charpoly_transpose, e]
    refine (Matrix.charpoly_map (T.ρ g).val (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).trans ?_
    rw [poly, Polynomial.map_map]
    exact congrArg (Polynomial.map · (P v)) (RingHom.ext_int _ _)

theorem eq_replicate {h : Multiset ℤ} {g : ℕ} (mem : ∀ a ∈ h, a = 0 ∨ a = 1) (symm : h = h.map (1 - ·)) (card : h.card = 2 * g) :
    h = Multiset.replicate g 0 + Multiset.replicate g 1 := by
  have split : h = Multiset.replicate (h.count 0) 0 + Multiset.replicate (h.count 1) 1 := Multiset.ext.2 fun a => by
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases m : a ∈ h
    · obtain rfl | rfl := mem a m <;> simp
    · have z := Multiset.count_eq_zero.2 m
      split_ifs <;> subst_vars <;> omega
  have same : h.count 1 = h.count 0 := (congrArg (Multiset.count 1) symm).trans (Multiset.count_map_eq_count' (1 - ·) h sub_right_injective 0)
  have sum := congrArg Multiset.card split
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at sum
  rwa [same, show h.count 0 = g by omega] at split

end Modular

open MainClauses.ArithmeticGeometry.AbelianModularity.Modular

theorem st_semisimple : St_semisimple := by
  intro lattice faltings k _ A ℓ _ c N ρ h
  obtain ⟨Λ⟩ := lattice k A
  refine ⟨continuous Λ h c, fun _ => rfl, ?_⟩
  obtain ⟨T, rfl, e⟩ := h
  have ss : IsSemisimple ρ := by
    obtain rfl : ρ = (GeneralLinearGroup.map (algebraMap _ _)).comp T.ρ := MonoidHom.ext fun g => Units.ext (e g)
    exact (faltings k ℓ A T).1
  intro W st
  obtain ⟨W', st', compl⟩ := Dict.isSemisimple_dual ss W fun g => by
    obtain ⟨g, rfl⟩ := c.autCongr.surjective g
    exact st g
  exact ⟨W', fun g => st' _, compl⟩

theorem st_modularity : St_modularity := by
  intro system lattice weil k _ A
  obtain ⟨Λ⟩ := lattice k A
  obtain ⟨P, pure, poly⟩ := polynomials weil A
  have rank (ℓ : ℕ) [Fact ℓ.Prime] (T : Tate ℓ A) : T.N = 2 * Λ.g := by
    obtain ⟨-, e, -⟩ := (Λ.tate ℓ).2 T
    simpa using e.finrank_eq.symm
  have tate (ℓ : ℕ) [Fact ℓ.Prime] := (Λ.tate ℓ).1.elim fun T => exists_isTate T (rank ℓ T)
  have member (ℓ : ℕ) [Fact ℓ.Prime] (c) (ρ : GaloisGroup k →* GL (Fin (2 * Λ.g)) (PadicAlgCl ℓ)) (h : IsTate A ρ) (R)
      (ss : IsSemisimplification (cohomology c ρ) R) : IsMember (fun v => (P v).map (Int.castRingHom ℚ)) (algebraMap ℚ _) R :=
    ⟨ss.1, ss.2.2, (poly ℓ _ c ρ h).mono fun v has 𝔓 max lies => ⟨fun s hs => ss.eq_one ((has 𝔓 max lies).1 s hs), fun s hs => by
      rw [ss.2.1, (has 𝔓 max lies).2 s hs, Polynomial.map_map]
      exact congrArg (Polynomial.map · (P v)) (RingHom.ext_int _ _)⟩⟩
  obtain ⟨c₀⟩ := Etale.nonempty_equiv k
  obtain ⟨σ₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨ρ₀, tate₀⟩ := tate 2
  obtain ⟨R₀, ss₀, -⟩ := PureGeometricRepresentations.st_above k c₀ 2 _ _ (continuous Λ tate₀ c₀)
  obtain ⟨B, U, D, main, all⟩ := system k ℚ (algebraMap ℚ ℂ) _ _ pure 2 _ R₀ (member 2 c₀ ρ₀ tate₀ R₀ ss₀)
  have side (ℓ : ℕ) [Fact ℓ.Prime] (c σ ρ h R ss) : IsGaloisSide B U D c σ R := all ℓ c σ _ R (fun a => by simp) (member ℓ c ρ h R ss)
  refine ⟨Λ.g, B, U, D, Λ.dim, main, fun τ => ?_, ?_, fun ℓ _ => ⟨tate ℓ, rank ℓ⟩, fun ℓ _ c σ ρ h => ?_⟩
  · obtain ⟨e, rfl⟩ := (Factor.embeddings k).1 2 σ₀ τ
    have a := (side 2 c₀ σ₀ ρ₀ tate₀ R₀ ss₀).main.factors
    have b := (side 2 c₀ (σ₀.trans Complex.conjAe.toRingEquiv) ρ₀ tate₀ R₀ ss₀).main.factors
    refine eq_replicate (main.hodge _) (((a.weights e).unique (b.weights e)).trans ((congrArg D.hodge (RingHom.ext fun x => ?_)).trans (a.symm _))) ?_
    · rw [ComplexEmbedding.conjugate_coe_eq]
      rfl
    have w := a.weights e
    generalize D.hodge _ = h at w
    obtain ⟨_, w, rfl, -⟩ := w
    simp
  · obtain ⟨C, η, L, done⟩ := main.main.completed
    obtain ⟨sign, eq⟩ := Variety.sign done fun v s => by
      obtain ⟨Q, e⟩ := main.main.euler v
      rw [e, e, ← map_neg, ← Complex.ofReal_natCast, Variety.cpow_conj_of_pos (Nat.cast_nonneg _)]
      exact (Polynomial.aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom _ Q).symm
    refine ⟨C, η, L, done, sign, fun s => ?_⟩
    rw [eq s]
    norm_num
  · obtain ⟨R, ss, -⟩ := PureGeometricRepresentations.st_above k c ℓ _ _ (continuous Λ h c)
    have sat := PureGeometricRepresentations.matches_congr c (fun g => (ss.2.1 g).symm) (side ℓ c σ ρ h R ss).main.satake
    rw [show (cohomology c ρ).comp c.autCongr.symm.toMonoidHom = dual ρ from
      MonoidHom.ext fun g => congrArg (dual ρ) (c.autCongr.apply_symm_apply g)] at sat
    exact ⟨fun B' => ⟨fun e => IsobaricReciprocityDirectSums.form_unique e sat, fun e => e ▸ sat⟩, ⟨R, ss⟩, side ℓ c σ ρ h⟩

end MainClauses.ArithmeticGeometry.AbelianModularity
