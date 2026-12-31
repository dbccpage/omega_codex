import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.GrunwaldWang
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseSchilling
import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicPresentation

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise
open SteinbergRankThree.Statement (Adeles)

variable [Datum] {α : Type*} {φ : (Full D)ˣ → α} {v : Place F}

theorem Unsigned.mul_right (u : Unsigned φ) (h) : Unsigned fun g => φ (g * h) := fun a b => by
  obtain ⟨k, p, s, q⟩ := u a b
  have e {A : Type} [Ring A] (ψ : Full D →+* A) (c : ∀ x, Commute x (ψ k)) : ψ (h * k * h⁻¹).1 = ψ k := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, c, mul_assoc, ← map_mul, h.mul_inv, map_one, mul_one]
  refine ⟨h * k * h⁻¹, fun g => by simpa [mul_assoc] using p (g * h), ⟨fun w => ?_, fun v m => ?_⟩, fun v m => ?_⟩
  · rw [e _ (s.1 w)]; exact s.1 w
  · rw [e _ (s.2 v m)]; exact s.2 v m
  · rw [← val_unitNrd, map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact q v m

theorem isEmpty_splitting (h : (ℓ : 𝓞 F) ∈ v.asIdeal) : IsEmpty (Statement.Splitting n v D) := ⟨fun ι => by
  obtain ⟨ρ⟩ := (ι.nonempty_algHom Cyclic.finrank_eq).map Alg.equivOf
  have := (ramified_D h).eq_zero (x := ρ.symm (.diagonal (Pi.single 0 1))) <| by
    rw [← det_algEquiv ρ, ρ.apply_symm_apply, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (Pi.single_eq_of_ne one_ne_zero _)
  simpa using congrFun₂ ((map_eq_zero_iff _ ρ.symm.injective).1 this) 0 0⟩

theorem Statement.Eigenform.IsSteinberg.unsigned {f : Eigenform n F D} (s : f.IsSteinberg) (A : Adeles F D ≃+* Full D)
    (alg : ∀ r : Adele F, A (algebraMap _ _ r) = algebraMap FullAdeleRing _ (Away.proj ∅ r)) : Unsigned fun g => f.φ (Units.mapEquiv A.symm.toMulEquiv g) := fun two d => by
  obtain ⟨T, t⟩ : ∃ T : Finset (Place F), ∀ v, v ∈ T ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by
    simpa using (Ideal.finite_factors (I := .span {(ℓ : 𝓞 F)}) (by simp [NeZero.ne])).exists_finset
  obtain ⟨x, p, q⟩ : ∃ x : D, x ^ 2 = 2 ∧ baseReducedNorm x = 2 ^ (n / 2) := by
    obtain ⟨x, p, q⟩ := Hasse.exists_pow_eq_and_reducedNorm_eq (B := D) (a := ℓ) fun _ => Hasse.isFrobenius.ord_eq
    have e : Even n := even_iff_two_dvd.2 (dvd_trans (by decide) d)
    exact ⟨x ^ (n / 2), by rw [← pow_mul, Nat.div_mul_cancel e.two_dvd, p, map_natCast, two, Nat.cast_ofNat], by
      rw [map_pow, q, e.neg_one_pow, one_mul, (Nat.even_iff.2 (by omega)).neg_pow, two, Nat.cast_ofNat]⟩
  obtain ⟨e, k⟩ : ∃ e : FullAdeleRing, e = ∑ v ∈ T, Scal.single ∅ v 1 := ⟨_, rfl⟩
  have a {v} (m : v ∈ T) (o) : Away.fin v o e = 1 := by
    rw [k, map_sum, Finset.sum_eq_single_of_mem v m fun w _ k => Scal.fin_single_ne o k.symm _, Scal.fin_single]
  have b {v} (m : v ∉ T) (o) : Away.fin v o e = 0 := by
    rw [k, map_sum]; exact Finset.sum_eq_zero fun w k => Scal.fin_single_ne o (ne_of_mem_of_not_mem k m).symm _
  have c : Away.inf e = 0 := by simp [k]
  have i : e * e = e := Scal.ext (by simp [c]) fun v o => by by_cases m : v ∈ T; exacts [by simp [a m], by simp [b m]]
  replace alg (y) : A ((∑ v ∈ T, SteinbergRankThree.Statement.adeleAt v 1) • y) = e • A y := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, alg, k, map_sum (Away.proj ∅)]; rfl
  let j : D →* Full D := ⟨⟨fun x => 1 + e • (Alg.of FullAdeleRing x - 1), by simp⟩, fun x y => by
    simp only [mul_add, add_mul, smul_mul_smul_comm, i, mul_one, one_mul, map_mul, mul_sub, sub_mul]; module⟩
  have w : j x = 1 + e • (Alg.of FullAdeleRing x - 1) := rfl
  lift x to Dˣ using Ne.isUnit (by rintro rfl; simp at p)
  refine ⟨Units.map j x, fun g => ?_, ⟨fun _ => ?_, fun v m => ?_⟩, fun v m => ?_⟩
  · have r : A (Units.mapEquiv A.symm.toMulEquiv (Units.map j x)).1 = j x := A.apply_symm_apply _
    refine (congrArg f.φ (map_mul ..)).trans (s.wang T d (by simpa [two] using t) (fun v m => isEmpty_splitting ((t v).1 m)) _ (A.injective ?_) (A.injective ?_) _)
    · rw [alg, map_sub, r, map_one, w, add_sub_cancel_left, smul_smul, i]
    · rw [alg, map_sub, map_pow, r, ← map_pow, p, map_zero, map_ofNat A]
      show e • (1 + e • (Alg.of FullAdeleRing (2 : D) - 1) - 2) = 0
      simp only [map_ofNat, smul_sub, smul_add, smul_smul, i]; abel
  · simp [w, val_realSplit, c]
  · simp [w, b ((t v).not.2 m)]
  · simp [← Addr.reducedNorm_finiteComponent, w, a ((t v).2 m), q, map_ofNat]

end SteinbergForms
