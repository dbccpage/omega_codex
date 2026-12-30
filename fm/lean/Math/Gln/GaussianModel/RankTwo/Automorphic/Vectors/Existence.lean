import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.Smoothing
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.Recurrence
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F)

open Module.End in
theorem exists_admissible : ∃ M : Submodule ℂ (Fn F), M ⊓ eigen f f.level ≠ ⊥ ∧ (∀ 𝔫 ≠ ⊥, FiniteDimensional ℂ ↥(M ⊓ eigen f 𝔫)) ∧ (∀ φ ∈ M, Smooth φ) ∧
    (∀ i, ∀ φ ∈ M, core i φ ∈ M) ∧ ∀ v k, ∀ φ ∈ M, rightBy (localGL v k) φ ∈ M := by
  have e : Eigen f f.level (.ofNormedAddCommGroup f.φ f.continuous _ f.bounded.choose_spec) := ⟨f.left, f.central, Tate.constant_term f, f.invariant, f.hecke⟩
  obtain ⟨S, c, ⟨steady, s⟩, ne, symm⟩ := e.exists_smoothing (Forms.point_ne f)
  have compact {𝔫} (n : 𝔫 ≠ ⊥) := steady.isCompactOperator f n c.eigen
  have : CompleteSpace (eigen f f.level) := isClosed_eigen.completeSpace_coe
  obtain ⟨μ, n, v⟩ := Spectral.exists_eigenvalue (B := eigen f f.level) (S := S.restrict c.eigen)
    ((compact f.level_ne_bot).codRestrict (fun φ => c.eigen φ.1 φ.2) isClosed_eigen)
    (BoundedContinuousFunction.toLp 2 (glLaw F) ℂ ∘L (eigen f f.level).subtypeL)
    (fun x y => (BoundedContinuousFunction.inner_toLp ..).trans ((symm y x y.2 x.2).trans (BoundedContinuousFunction.inner_toLp ..).symm))
    (x := ⟨_, e⟩) ((BoundedContinuousFunction.inner_toLp ..).trans_ne ne)
  obtain ⟨φ, v⟩ := v.exists_hasEigenvector
  obtain ⟨M, mem⟩ : ∃ M : Submodule ℂ (Fn F), ∀ φ, φ ∈ M ↔ μ⁻¹ • S φ = φ := ⟨eigenspace S.1 μ, fun _ => mem_eigenspace_iff.trans (inv_smul_eq_iff₀ n).symm⟩
  replace s (φ) (m : φ ∈ M) : Smooth φ := (mem φ).1 m ▸ (smooth F).smul_mem _ (s φ)
  refine ⟨M, (Submodule.ne_bot_iff _).2 ⟨φ, ⟨(mem _).2 ((inv_smul_eq_iff₀ n).2 (congrArg Subtype.val v.apply_eq_smul)), φ.2⟩, by simpa using v.2⟩,
    fun 𝔫 n => .of_isCompactOperator_id ?_, s, fun i φ m => ?_, fun v k φ m => ?_⟩
  · have : IsCompactOperator (Subtype.val : ↥(M ⊓ eigen f 𝔫) → _) := by
      convert ((compact n).comp_clm ((M ⊓ eigen f 𝔫).subtypeL.codRestrict _ (·.2.2))).smul μ⁻¹ using 1
      exact funext fun φ => ((mem _).1 φ.2.1).symm
    exact this.codRestrict (V := M ⊓ eigen f 𝔫) (·.2) (.inter ((Set.ext mem : (M : Set (Fn F)) = {φ | _}) ▸ isClosed_eq (by fun_prop) continuous_id) isClosed_eigen)
  · rw [mem, (c.smooth (s φ m)).2, ← map_smul, (mem φ).1 m]
  · rw [mem, c.finite, ← map_smul, (mem φ).1 m]

theorem commute_core : ∀ i j, Commute (core (F := F) i) (core j) := by
  have this (i σ X) : Commute (core (F := F) i) (lie σ X) := i.casesOn (commute_casimir · σ X) (commute_centre · σ X)
  rintro i (σ | σ)
  · exact (((this ..).mul_right (this ..)).sub_right ((this ..).smul_right _)).add_right (((this ..).mul_right (this ..)).smul_right _)
  · exact this ..

theorem exists_space : ∃ (R : Space f) (φ : Fn F), R.Has ∅ φ ∧ Eigen f f.level φ ∧ ∃ y, W φ (diagonalGL y 1) ≠ 0 := by
  obtain ⟨M, ne, finite, s, c, stable⟩ := exists_admissible f
  have := finite _ f.level_ne_bot
  obtain ⟨φ, ⟨m, (e : Eigen f _ φ)⟩, n, common⟩ := Spectral.exists_common core commute_core _ ne fun i φ ⟨m, (e : Eigen f _ φ)⟩ => ⟨c i φ m, by
    have a := e.lie (s φ m)
    have b (σ X Y) := (a σ Y).lie (smooth_lie _ _ _) σ X
    obtain σ | σ := i
    exacts [(eigen f _).add_mem ((eigen f _).sub_mem (b ..) ((eigen f _).smul_mem _ (a ..))) ((eigen f _).smul_mem _ (b ..)), a ..]⟩
  choose μ common using common
  have level (v : Place F) : v.asIdeal * f.level ≠ ⊥ := mul_ne_zero v.ne_bot f.level_ne_bot
  choose P nz recur using fun v => have := finite _ (level v); exists_recurrence (f := f) (level v) (dvd_mul_right ..) M (stable v)
  let R : Space f := ⟨(μ <| .inl ·), (μ <| .inr ·), P, nz⟩
  have has : R.Has ∅ φ := ⟨⟨s φ m, _, f.level_ne_bot, fun _ _ => id, e⟩, (common <| .inl ·), (common <| .inr ·),
    fun v => recur v φ m (e.mono (dvd_mul_left ..) (level v)), fun _ => e.units⟩
  obtain ⟨g, n⟩ : ∃ g, W φ g ≠ 0 := not_forall.1 fun z => n (DFunLike.ext _ _ fun g => (has.hasSum g).unique (by simp [z]))
  obtain ⟨x, a, d, k, i, -, rfl⟩ := exists_iwasawa g
  refine ⟨R, rightBy k φ, has.right fun v _ _ => (mem_maxCompact.1 i).2 v, e.translate (mem_maxCompact.1 i).2, a / d, fun z => n ?_⟩
  rw [W_rightBy, rightBy_apply] at z
  rw [mul_assoc, has.W_upper, show diagonalGL a d = diagonalGL d d * diagonalGL (a / d) 1 by rw [diagonalGL_mul, mul_div_cancel, mul_one], mul_assoc,
    has.W_central, z, mul_zero, mul_zero]

end Automorphic.Vectors
