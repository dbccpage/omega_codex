import Gln.Results.AllFields.AdelicFamilies.HeckeDictionary
import Gln.Results.AllFields.EigenvalueQuarter.DihedralSigns
import Gln.Results.AllFields.RankTwo.FiniteLevel
import Gln.Results.AllFields.RankTwo.InfinitesimalCharacter
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Inputs
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix Complex
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk q finitePlaceEmbedding Sat KO Unif InfAt)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂ (GaloisRep HasPolynomial HasLevel FiniteLevel monic)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.MainStatements₂.Classical2 (two)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
open RankTwoForms.Statement (Eigenform)
open FiniteCoverTheory.Statement (satake IsAlgebraic)
open GeneralLinearForms.Examples₂.RankTwoSatakeParameters (dia_two_eq_diagonalGL)

namespace Join

theorem emb_scalar {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (x : GL (Fin 1) A) :
    RamanujanSelberg.emb ι (blockScalarDiagonal 2 (GeneralLinearGroup.det x) : GL (Fin 2) A) = blockScalarDiagonal 2 (GeneralLinearGroup.det (RamanujanSelberg.emb ι x)) := by
  have e {m : ℕ} (g : GL (Fin m) A) (a b) : (RamanujanSelberg.emb ι g).val a b = (1 : Matrix (Fin m) (Fin m) B) a b + ι (g.val a b - (1 : Matrix (Fin m) (Fin m) A) a b) := rfl
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [e]
  fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal, e]

theorem value (f : Eigenform F) {z : (Ad F)ˣ} {c : ℂ} (h : ∀ g, f.φ (g * blockScalarDiagonal 2 z) = c * f.φ g) : f.ω z = c := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 f.ne_zero
  refine mul_right_cancel₀ ne ((f.central z g).symm.trans (.trans ?_ (h g)))
  rw [dia_two_eq_diagonalGL, Eigen.Level.diag_comm]

theorem character (f : Eigenform F) : RamanujanSelberg.IsCuspForm (fun g : G F 1 => (f.ω (GeneralLinearGroup.det g) : ℂ)) ∧
    ∀ v : Pl F, ¬v.asIdeal ∣ f.level → Sat v (fun g : G F 1 => (f.ω (GeneralLinearGroup.det g) : ℂ)) {f.α v * f.β v} := by
  refine ⟨⟨continuous_subtype_val.comp (f.ω.continuous.comp GeneralLinearGroup.continuous_det), fun γ g => ?_, fun z => ⟨_, fun g => by rw [map_mul, map_mul, Circle.coe_mul]⟩,
    ⟨1, fun g => (Circle.norm_coe _).le⟩, fun i a b => by omega, fun h => Circle.coe_ne_zero _ (congrFun h 1)⟩, fun v j => ?_⟩
  · rw [map_mul, map_mul, Circle.coe_mul, value f (c := 1) fun x => ?_, one_mul]
    rw [dia_two_eq_diagonalGL, Eigen.Level.diag_comm, one_mul, ← f.left (blockScalarDiagonal 2 (GeneralLinearGroup.det γ)) x, ← dia_two_eq_diagonalGL]
    congr 2
    refine Units.ext (Matrix.ext fun a b => ?_)
    fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal]
  · obtain ⟨fx, h⟩ := (GeneralLinearForms.Examples₂.s_cos F v f.φ _ _).1 ((Eigen.one_form f).2 v j)
    have fx' : ∀ x ∈ KO v 1, ∀ g : G F 1, (f.ω (GeneralLinearGroup.det (g * finitePlaceEmbedding v x)) : ℂ) = f.ω (GeneralLinearGroup.det g) := by
      rintro _ ⟨y, rfl⟩ g
      rw [map_mul, map_mul, Circle.coe_mul, value f (z := GeneralLinearGroup.det (finitePlaceEmbedding v _)) (c := 1) fun x => ?_, mul_one]
      rw [one_mul]
      refine (congrArg (fun u => f.φ (x * u)) (emb_scalar _ _).symm).trans (fx _ ⟨blockScalarDiagonal 2 (GeneralLinearGroup.det y), Units.ext (Matrix.ext fun a b => ?_)⟩ x)
      fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal]
    refine ⟨rfl, fx', fun ϖ u i le g => ?_⟩
    have pl := (GeneralLinearForms.Main.Top.s_Ve_uniformiserAndDetCompatibility F 1 v).2.2.2.2.2 (fun g : G F 1 => (f.ω (GeneralLinearGroup.det g) : ℂ)) ϖ fx' g
    interval_cases i
    · rw [pl.2]
      simp [Multiset.esymm]
    · have d : GeneralLinearGroup.det (blockScalarDiagonal 1 ϖ : GL (Fin 1) _) = ϖ := Units.ext (by simp [blockScalarDiagonal])
      rw [pl.1, map_mul, map_mul, Circle.coe_mul, value f (z := GeneralLinearGroup.det (finitePlaceEmbedding v _)) (c := f.α v * f.β v) fun x => ?_]
      · simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]
      · refine (congrArg (fun u => f.φ (x * u)) (emb_scalar _ _).symm).trans ?_
        rw [d]
        exact (h ϖ u x).2

def detRep (r : GaloisRep F ℂ 2) : GaloisRep F ℂ 1 :=
  ⟨(GeneralLinearGroup.scalar (Fin 1)).comp (GeneralLinearGroup.det.comp r.toMonoidHom),
    (Continuous.units_map _ (show Continuous fun x : ℂ => Matrix.diagonal fun _ : Fin 1 => x from (continuous_pi fun _ => continuous_id).matrix_diagonal)).comp
      (Dihedral.continuous_det.comp r.continuous)⟩

omit [NumberField F] in
theorem detRep_val (r : GaloisRep F ℂ 2) (σ) : (detRep r σ).val = diagonal fun _ => (r σ).val.det := rfl

theorem detRep_polynomial {r : GaloisRep F ℂ 2} {v} {α β : ℂ} (h : HasPolynomial r v (monic {α, β})) : HasPolynomial (detRep r) v (monic {α * β}) := fun 𝔓 p o σ =>
  ⟨fun i => Units.ext (by rw [detRep_val, (h 𝔓 p o σ).1 i]; simp), fun i => by
    rw [detRep_val, det_eq_prod_roots_charpoly, (h 𝔓 p o σ).2 i, monic, Polynomial.roots_multiset_prod_X_sub_C, charpoly_diagonal]
    simp [monic]⟩
end Join

open Join in
theorem frobeniusClasses_criterion (b : St_basic) (p : St_spectral) (v : St_vectors) (o : St_bounds) (l : St_galois) (s : St_signs) (d : St_dihedral) : ClassicalFormsAuxiliaryStep := fun F _ _ => by
  have B := b F 2 two_pos
  have S := p F 2 two_pos
  have V := v F 2 two_pos
  have A := l F 2 two_pos
  have L := Eigen.s_level F
  have X := Eigen.s_exponents F
  have poly (f : Eigenform F) (r : GaloisRep F ℂ 2) (v) : FiniteCoverTheory.Statement.HasPolynomial r v (FiniteCoverTheory.Statement.polynomial (satake f) 0 v) ↔ HasPolynomial r v (monic (satake f v)) := by
    simp only [FiniteCoverTheory.Statement.polynomial, monic, pow_zero, one_mul]
    rfl
  have rep (f : Eigenform F) : ∃ π : Rep F 2, ((∀ π', IsVector f.φ π' ↔ π' = π) ∧ (∀ π' : Rep F 2, π'.IsUnitaryCuspidalWithSatake (satake f) ↔ π' = π) ∧
      (∀ v : Pl F, ¬v.asIdeal ∣ f.level → π.HasSatakeParameters v (satake f v)) ∧ (SmFin f.φ ↔ f.φ ∈ π.V) ∧ ∀ r, HasPolynomials f r ↔ Belongs π r) ∧ AuxiliaryRepCondition π ∧
      ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → ∀ ψ ∈ π.V, RamanujanSelberg.HasInfinitesimalCharacter τ ψ l := by
    obtain ⟨c, st⟩ := Eigen.one_form f
    obtain ⟨π, x, y, sa, sm, i⟩ := V.vector f.φ _ c ((off_level f.level_ne_bot).mono st)
    have u : AuxiliaryRepCondition π := ⟨((x π).2 rfl).1, ((x π).2 rfl).2.1⟩
    exact ⟨π, ⟨x, y, fun v j => sa v _ (st v j), sm, fun r => ⟨fun h => (A.almost π r u).2 ((off_level f.level_ne_bot).mono fun v j => ⟨_, sa v _ (st v j), (poly f r v).1 (h v j)⟩),
      fun h v j => (poly f r v).2 (((A.every π r u h).2.2.2.2.1 v).2 _ (sa v _ (st v j)))⟩⟩, u, fun τ l => i τ l (L.1 f)⟩
  have back (π : Rep F 2) (u : AuxiliaryRepCondition π) : ∃ f : Eigenform F, f.φ ∈ π.V ∧ ∀ v : Pl F, ¬v.asIdeal ∣ f.level ↔ ∃ a, π.HasSatakeParameters v a := by
    obtain ⟨𝔫, ne, ψ, m, z, lev⟩ := V.new π u π.V le_rfl (ne_bot_of_gt π.irr.2.2.1) fun ψ m => (π.irr.2.1 ψ m).2.2
    obtain ⟨_, -, au⟩ := S.member π u
    obtain ⟨au, -, c⟩ := au ψ m
    choose! a ha using fun (v : Pl F) (d : ¬v.asIdeal ∣ 𝔫) => ((V.satake π u).2 v).2 ψ m z (spherical (multiplicity_eq_zero_of_not_dvd d ▸ (lev v).1))
    have fin := Ideal.finite_factors ne
    obtain ⟨f, rfl, j, -⟩ := L.2 ψ fin.toFinset a (c z).1 ((B.smooth ψ).2.1.1 au.finite.level) fun v j => (ha v (mt fin.mem_toFinset.2 j)).1
    exact ⟨f, m, fun v => (not_congr ((j v).trans fin.mem_toFinset)).trans (lev v).2⟩
  have artin (f : Eigenform F) (r) (h : HasPolynomials f r) : (Set.range r).Finite ∧ FiniteCoverTheory.Statement.IsIrreducible r ∧ (∀ r', HasPolynomials f r' ↔ ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹) ∧
      (SmFin f.φ → IsAlgebraic f 0) ∧ ∀ τ s t, IsSmooth f.φ → FiniteCoverTheory.Statement.HasExponents f.φ τ s t → s = 0 ∧ t = 0 := by
    obtain ⟨π, ⟨-, -, -, sm, j⟩, u, i⟩ := rep f
    obtain ⟨fin, irr, fl, cj, -⟩ := A.every π r u ((j r).1 h)
    obtain ⟨-, z, O⟩ := o F 2 two_pos π u
    refine ⟨fin, irr, fun r' => (j r').trans (cj r'), fun m τ => ⟨0, le_rfl, 0, le_rfl, (X _ τ _ _ ((B.smooth _).1.1 m).1).2 ?_⟩, fun τ s t m e => ?_⟩
    · convert z.1 fl τ _ (sm.1 m) using 1
      norm_num
    · obtain ⟨ψ, y, ne⟩ := exists_ne π
      have := (O ψ y ne).2.1 τ _ _ (i τ _ ((X _ τ s t m).1 e) ψ y) (z.1 fl τ ψ y)
      have mem (x) (h : x ∈ ({s, t} : Multiset ℂ)) : x = 0 := Multiset.eq_of_mem_replicate (this ▸ h)
      exact ⟨mem s (by simp), mem t (by simp)⟩
  have converse (r : GaloisRep F ℂ 2) (i : FiniteCoverTheory.Statement.IsIrreducible r) :
      ∃ f : Eigenform F, IsAlgebraic f 0 ∧ HasPolynomials f r ∧ ∀ v : Pl F, ¬v.asIdeal ∣ f.level ↔ ∃ P, HasPolynomial r v P := by
    obtain ⟨π, u, x⟩ := A.back r i
    obtain ⟨f, m, j⟩ := back π u
    obtain ⟨π', ⟨y, -, -, sm, e⟩, -⟩ := rep f
    obtain ⟨_, -, au⟩ := S.member π u
    obtain rfl := (y π).1 ((au _ m).2.2 f.ne_zero).2
    exact ⟨f, (artin f r ((e r).2 x)).2.2.2.1 (sm.2 m), (e r).2 x, fun v => (j v).trans ((A.every π r u x).2.2.2.2.1 v).1⟩
  refine ⟨⟨fun f => ⟨(Eigen.one_form f).1, L.1 f, (Eigen.one_form f).2⟩, L.2⟩, X, fun f => (rep f).imp fun _ => And.left, fun π c u => back π ⟨c, u⟩,
    fun f h => (FiniteCoverTheory.Main.artin_at_every_prime F f h).imp fun _ x => x.2.2, artin, fun f r h => ⟨?_, fun w c i => ?_⟩, converse, ?_⟩
  · obtain ⟨c, st⟩ := character f
    obtain ⟨ξ, x, -, sa, -⟩ := (v F 1 one_pos).vector _ _ c ((off_level f.level_ne_bot).mono st)
    have u := (x ξ).2 rfl
    exact ⟨ξ, detRep r, u, fun σ => by simp [detRep_val], ((l F 1 one_pos).almost ξ _ ⟨u.1, u.2.1⟩).2 ((off_level f.level_ne_bot).mono fun v j =>
      ⟨_, sa v _ (st v j), detRep_polynomial ((poly f r v).1 (h v j))⟩)⟩
  · obtain ⟨π, ⟨x, -, -, -, e⟩, u, -⟩ := rep f
    obtain ⟨ψ, m, ne⟩ := exists_ne π
    have j : realPlaceEmbedding₂ w (-1) = blockScalarDiagonal 2 (GeneralLinearGroup.det (realPlaceEmbedding₂ (n := 1) w (-1))) := .trans (congrArg (realPlaceEmbedding₂ w) (Units.ext (Matrix.ext fun a b => by
      fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal]))) (emb_scalar _ _)
    have y := congrFun (s F π r w c u ((e r).1 h) i ψ m).1
    refine (value f fun g => ?_).symm
    rw [dia_two_eq_diagonalGL, Eigen.Level.diag_comm, ← dia_two_eq_diagonalGL]
    refine (((x π).2 rfl).2.2 ψ m ne).2.1 _ _ (fun g => .trans ?_ (y g)) g
    rw [j, dia_two_eq_diagonalGL, ← Eigen.Level.diag_comm]
    rfl
  · obtain ⟨r, i, -⟩ := (d F).1 0
    exact (converse r i).imp fun _ => And.left

end MainClauses.ArithmeticGeometry.Congruence
