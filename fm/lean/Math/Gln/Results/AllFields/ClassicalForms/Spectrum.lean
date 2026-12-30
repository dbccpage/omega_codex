import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.CuspidalRepresentations
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.CuspidalSpectrum

set_option autoImplicit false

open NumberField Matrix Filter
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Ad blockScalarDiagonal)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace jArch finiteAdelicInclusion rt)
open GeneralLinearForms.MainStatements₂.Spectrum (IsUnitary IsAutomorphicCusp free aut_iff)

namespace Spec
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {η : (Ad F)ˣ →* ℂ} {φ : G F n → ℂ}

theorem automorphic (b : Basic F n) (hn : 0 < n) (h : Aut φ) (u : IsUnitary η) (c : HasCharacter η φ) : IsAutomorphicCusp η φ := by
  have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact F
  obtain ⟨r, e, fr⟩ := frame (GeneralLinearForms.BorelJacquet.borelJacquet_lie_algebra_action (k := F) hn (GeneralLinearForms.BorelJacquet.exponentials_generate hn))
  exact (aut_iff η φ).2 ((analytic b hn u fr).1 φ h c)

theorem centre (z : (InfiniteAdeleSpace F)ˣ) (c : HasCharacter η φ) : ∃ a : ℂ, rt (jArch (blockScalarDiagonal n z)) φ = a • φ := by
  have d : blockScalarDiagonal n z = GeneralLinearGroup.scalar (Fin n) z := Units.ext (congrArg diagonal (funext fun a => ite_eq_left a.2))
  obtain ⟨y, e⟩ : ∃ y, jArch (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) y := MainClauses.ArithmeticGeometry.Eigen.emb_scalar _ z
  refine ⟨η y, funext fun g => Eq.trans (congrArg φ ?_) (c y g)⟩
  rw [d, e, RamanujanSelberg.FiniteInfinitePlaceEmbedding.blockScalarDiagonal_eq_scalar]
  exact Units.ext (Matrix.scalar_commute y.val (fun _ => .all ..) g.val).symm

theorem pieces (b : Basic F n) (hn : 0 < n) (h : Aut φ) (u : IsUnitary η) (c : HasCharacter η φ) : ∃ (r : ℕ) (π : Fin r → Rep F n) (ψ : Fin r → G F n → ℂ), φ = ∑ i, ψ i ∧
    ∀ i, AuxiliaryRepCondition (π i) ∧ ψ i ∈ (π i).V ∧ ψ i ≠ 0 ∧ HasCharacter η (ψ i) ∧ Shares φ (ψ i) ∧ ∀ y, rt (finiteAdelicInclusion y) φ = φ → rt (finiteAdelicInclusion y) (ψ i) = ψ i := by
  obtain ⟨-, S, M⟩ := free.borelJacquet F n η hn u
  obtain ⟨f, m, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 ((M.directSum.2 φ).1 (automorphic b hn h u c))
  choose π uc eq using back b hn M
  have md (A) := ((M.simple.2 _).2 ⟨A, rfl⟩).1
  have st (A) := stable b (md A)
  obtain ⟨P, hP, tr, tot, pl⟩ := b.linear
  have sm (A) : f A ∈ P := (hP _).2 (md A _ (m A)).1.smooth
  have key {T : (G F n → ℂ) → G F n → ℂ} (L : ∃ L : Module.End ℂ P, ∀ φ, (L φ).1 = T φ.1) (k : ∀ A, ∀ ψ ∈ S A, T ψ ∈ S A) (a : ℂ)
      (e : T (f.sum fun _ x => x) = a • f.sum fun _ x => x) : ∀ A ∈ f.support, T (f A) = a • f A := by
    obtain ⟨L, hL⟩ := L
    refine (iSupIndep_iff_finsetSum_eq_imp_eq S).1 M.directSum.1 _ _ _ (fun A _ => ⟨k A _ (m A), (S A).smul_mem _ (m A)⟩) ?_
    have := congrArg Subtype.val (map_sum L (fun A => ⟨f A, sm A⟩) f.support)
    simp only [hL, Submodule.coe_sum] at this
    rw [← this, ← Finset.smul_sum]
    exact e
  have R (y : G F n) : ∃ L : Module.End ℂ P, ∀ φ, (L φ).1 = rt y φ.1 := ⟨(LinearMap.funLeft ℂ ℂ (· * y)).restrict fun φ q => (tr φ q y).1, fun _ => rfl⟩
  let s := f.support.equivFin.symm
  refine ⟨_, fun i => π (s i), fun i => f (s i), ?_, fun i => ?_⟩
  · rw [s.sum_comp fun A => f A.1, Finset.sum_coe_sort]
    rfl
  beta_reduce
  generalize s i = t
  obtain ⟨A, a⟩ := t
  refine ⟨uc A, (eq A).ge (m A), Finsupp.mem_support_iff.1 a, (md A _ (m A)).1.central, ⟨fun κ hκ x e => key (R _) (fun B ψ q => (st B ψ q).2.1 κ hκ) x e A a,
    fun z x e => key (R _) (fun B ψ q => ?_) x e A a, ?_, fun x e => key tot (fun B => total_mem b (st B)) x e A a⟩, fun y e => ?_⟩
  · obtain ⟨t, e⟩ := centre z (md B ψ q).1.central
    rw [e]
    exact (S B).smul_mem _ q
  · have k : AutomorphicRepresentation.AtInf fun _ _ j => ∀ B X, ∀ ψ ∈ S B, RamanujanSelberg.lie j X ψ ∈ S B := fun w => ⟨fun e B => (at_lie (st B) w).1 e, fun e q B => (at_lie (st B) w).2 e q⟩
    refine at_imp (at_imp pl b.place fun _ _ _ x y => And.intro x y) k fun _ _ j ⟨x, y⟩ l => ⟨fun t e => key x.2.1 (fun B => laplacian_mem (l B)) t e A a,
      fun t e => ⟨e.1, (y.2.2.2.2 _ ((hP _).1 (sm A))).1, fun v => congrFun (key (x.2.2.1 v) (fun B => capelli_mem (l B) v) _ (funext (e.2.2 v)) A a)⟩⟩
  · exact (key (R _) (fun B ψ q => (st B ψ q).2.2 y) 1 (e.trans (one_smul _ _).symm) A a).trans (one_smul _ _)
end Spec
open Spec

theorem s_spectral (b : St_basic) : St_spectral := fun F _ _ n hn => by
  replace b := b F n hn
  refine ⟨fun π u => ?_, fun φ η => pieces b hn, fun φ η h u c => (free.borelJacquet F n η hn u).1 φ (automorphic b hn h u c), fun _ => ⟨fun π u => ?_, fun A h h' => ?_⟩⟩
  · obtain ⟨η, un, S, A, M, e⟩ := forth b u
    have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact F
    have v (ψ) (m : ψ ∈ π.V) (ne : ψ ≠ 0) : ψ ∈ A.1 := (((M.vectors A ψ).1 (e.le m)).resolve_left ne).1
    refine ⟨η, un, fun ψ m => ?_⟩
    have a := (((M.simple.2 _).2 ⟨A, rfl⟩).1 ψ (e.le m)).1
    have x := π.aut ψ m
    exact ⟨⟨x.toSmFin, x.inv, laplace hn ((aut_iff η ψ).1 a), x.growth, u.1.2.2 ψ m⟩, a.central, fun ne =>
      ⟨(free.borelJacquet F n η hn un).1 ψ a ne, u.1, u.2, fun χ q z => (A.2.1.2 χ (v χ q z)).ge (v ψ m ne)⟩⟩
  · obtain ⟨η, un, S, A, M, e⟩ := forth b u
    exact ⟨_, _, _, vectors hn M u e⟩
  · obtain ⟨η, ⟨un, ce⟩, -⟩ := free.character F ⟨n, hn, A, h, h'⟩
    obtain ⟨-, S, M⟩ := free.borelJacquet F n η hn un
    obtain ⟨π, u, e⟩ := back b hn M ⟨A, ⟨h, h'⟩, ce⟩
    exact ⟨π, u, vectors hn M u e⟩

end MainClauses.ArithmeticGeometry.Congruence
