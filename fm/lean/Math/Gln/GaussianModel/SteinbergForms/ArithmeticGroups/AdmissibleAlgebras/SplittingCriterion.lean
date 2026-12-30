import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicAlgebras
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Artinian.Module

noncomputable section
namespace SteinbergForms.Hasse
open Module TensorProduct Finset Function
set_option linter.unusedSectionVars false

variable {F K R A B : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Field R] [Algebra F R] [Ring A] [Algebra F A]
  [DivisionRing B] [Algebra F B] {σ : Gal(K/F)} {n : ℕ} {a : F}

variable (F K R) in
theorem isSemisimpleRing [IsGalois F K] : IsSemisimpleRing (R ⊗[F] K) :=
  have := Algebra.FormallyUnramified.of_isSeparable F K
  have := Algebra.FormallyUnramified.isReduced_of_field R (R ⊗[F] K)
  have := IsArtinianRing.of_finite R (R ⊗[F] K)
  IsArtinianRing.isSemisimpleRing_of_isReduced _

theorem isNorm_of_surjective [IsGalois F K] {L : Type} [Field L] [Algebra R L] (φ : R ⊗[F] K →ₐ[R] L) (s : Surjective φ) {x : L}
    (h : Algebra.norm R x = algebraMap F R a) : IsNorm K R a := by
  have := isSemisimpleRing F K R
  obtain ⟨e, i, k⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker φ)
  obtain ⟨y, rfl⟩ := s x
  have z : φ e = 0 := k.ge (Ideal.mem_span_singleton_self e)
  have f (w) (m : w ∈ φ.toLinearMap.ker) : Algebra.lmul R _ (e + (1 - e) * y) w = w := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (k.le m)
    show (e + (1 - e) * y) * (e * c) = e * c; linear_combination (1 - y) * c * i.eq
  refine ⟨e + (1 - e) * y, ?_⟩
  rw [← h, Algebra.norm_apply, Algebra.norm_apply, LinearMap.det_eq_det_mul_det φ.toLinearMap.ker _ fun w m => by rwa [Submodule.mem_comap, f w m],
    show LinearMap.restrict (Algebra.lmul R _ (e + (1 - e) * y)) _ = .id from LinearMap.ext fun w => Subtype.ext (f w.1 w.2), LinearMap.det_id, one_mul,
    ← LinearMap.det_conj _ (φ.toLinearMap.quotKerEquivOfSurjective s)]
  congr 1
  rw [← LinearMap.comp_assoc, LinearEquiv.comp_toLinearMap_symm_eq]
  exact Submodule.linearMap_qext _ (LinearMap.ext fun w => show φ ((e + (1 - e) * y) * w) = φ y * φ w by simp [z])

namespace Pres
variable (h : Generates σ n) (z : a ≠ 0)
include h z

theorem torus_injective [Algebra R A] [IsScalarTower F R A] [Nontrivial A] (P : Pres σ n a A) : Injective (P.torus R) :=
  (injective_iff_map_eq_zero _).2 fun t e => by
    have := h.isGalois
    have k {t} (e : P.torus R t = 0) (g) : P.torus R (act R g t) = 0 := by
      obtain ⟨⟨i, l⟩, rfl⟩ := h.bijective.2 g
      dsimp only; clear l
      induction i with
      | zero => simpa
      | succ i ih => rw [← (P.isUnit h z).mul_left_eq_zero, pow_succ', ← act_act, ← j_torus, ih, mul_zero]
    let w := finBasis F K
    obtain ⟨c, rfl⟩ := exists_eq_sum w.span_eq t
    refine sum_eq_zero fun i _ => ?_
    have := sum_eq_zero (s := univ) fun g _ => k (t := (∑ i, c i ⊗ₜ w i) * 1 ⊗ₜ w.traceDual i) (by rw [map_mul, e, zero_mul]) g
    simp only [sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum (act R _), act_tmul] at this
    rw [← map_sum, sum_comm] at this
    simp only [← tmul_sum, ← trace_eq_sum_automorphisms, w.trace_mul_traceDual] at this
    simp [apply_ite P.ι] at this; simp [this]

theorem isNorm_of_module {V : Type} [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower F R V] (d : finrank R V = n) (P : Pres σ n a (End R V)) :
    IsNorm K R a := by
  have := h.isGalois
  have := isSemisimpleRing F K R
  have := nontrivial_of_finrank_pos (h.pos.trans_eq d.symm)
  have := finite_of_finrank_pos (h.pos.trans_eq d.symm)
  let f (v : V) : R ⊗[F] K →ₗ[R] V := (P.torus R).toLinearMap.flip v
  have mul (v s t) : f v (s * t) = P.torus R s (f v t) := congr($(map_mul (P.torus R) s t) v)
  let I (v) : Ideal (R ⊗[F] K) := ⟨(f v).ker.toAddSubmonoid, fun s t (m : f v t = 0) => show f v (s * t) = 0 by rw [mul, m, map_zero]⟩
  have : WellFoundedLT (Ideal (R ⊗[F] K)) := IsArtinianRing.of_finite R (R ⊗[F] K)
  obtain ⟨v, -, m⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True) I ⟨0, trivial⟩
  obtain ⟨e, i, s⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (I v)
  obtain rfl : e = 0 := (map_eq_zero_iff _ (P.torus_injective h z)).1 <| LinearMap.ext fun w => by
    have k : f v e = 0 := s.ge (Ideal.mem_span_singleton_self e)
    have add (t) : f (v + f w e) t = f v t + f w (t * e) := by rw [mul]; exact map_add (P.torus R t) ..
    have : f (v + f w e) e = 0 := m trivial (fun t (u : f _ t = 0) => show f v t = 0 by
      have := mul (v + f w e) (1 - e) t
      rw [u, add, mul_right_comm, i.one_sub_mul_self, mul_comm (1 - e), mul_one_sub] at this
      simpa [mul, k] using this) k
    rwa [add, k, i.eq, zero_add] at this
  have inj : Injective (f v) := (injective_iff_map_eq_zero _).2 fun t m => by simpa using s.le m
  obtain ⟨t, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [d, h.1])).1 inj (P.j v)
  let Q := split R h.pow_eq
  have c : Semiconj (f v) ⇑(Q.torus R t * Q.j) P.j := fun s => by
    have this (t s : R ⊗[F] K) : Q.torus R t s = s * t := by
      clear e
      induction t using TensorProduct.inductionOn with
      | tmul r x => rw [torus_tmul, tmul_eq_smul_one_tmul r, mul_comm, smul_mul_assoc]; rfl
      | add _ _ a b => simp [a, b, mul_add]
    rw [End.mul_apply, this, mul, e]; exact congr($(P.j_torus s) v).symm
  have := nontrivial_of_finrank_pos (R := R) (M := R ⊗[F] K) (by simp [finrank_pos])
  have := c.iterate_right n 1
  rw [← End.pow_apply, ← End.pow_apply, Q.twist_pow h, P.j_pow, IsScalarTower.algebraMap_apply F R (End R V)] at this
  exact ⟨t, smul_left_injective R ((map_ne_zero_iff _ inj).2 one_ne_zero) (by simpa only [algebraMap_end_apply, map_one, mul_one, map_smul] using this)⟩

theorem isNorm (P : Pres σ n a A) (ρ : A →ₐ[F] Matrix (Fin n) (Fin n) R) : IsNorm K R a :=
  ((P.map ρ).map (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars F)).isNorm_of_module h z (finrank_fin_fun R)

variable (d : finrank F B = n ^ 2) (P : Pres σ n a B)
include d P

theorem nonempty_matrices (k : IsNorm K R a) : Nonempty (B →ₐ[F] Matrix (Fin n) (Fin n) R) := by
  obtain ⟨t, e⟩ := k
  obtain ⟨f, -⟩ := P.exists_lift ((split R h.pow_eq).twist h t (by simpa)) h.pos (P.bijective h z d)
  exact ⟨((LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis R (finBasisOfFinrankEq F K h.1))).toAlgHom.restrictScalars F).comp f⟩

theorem nonempty_algHom (k : IsNorm K R a) (r : finrank F R = n) : Nonempty (R →ₐ[F] B) := by
  obtain ⟨ρ⟩ := P.nonempty_matrices h z d k
  have := NeZero.of_pos h.pos
  have := finite_of_finrank_pos (h.pos.trans_eq r.symm)
  have := finite_of_finrank_pos ((pow_pos h.pos 2).trans_eq d.symm)
  let f : B →ₗ[F] Fin n → R := ⟨⟨fun b => (ρ b).mulVec 1, by simp [Matrix.add_mulVec]⟩, by simp [Matrix.smul_mulVec]⟩
  have mul (b c) : f (b * c) = (ρ b).mulVec (f c) := by simp [f]
  have one : f 1 = 1 := by simp [f]
  have i : Injective f := (injective_iff_map_eq_zero _).2 fun b e => by_contra fun z => by simpa [z, e, one] using mul b⁻¹ b
  obtain ⟨φ, e⟩ := projective_lifting_property f ((LinearMap.toSpanSingleton R _ 1).restrictScalars F)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [d, r, finrank_pi_fintype, sq])).1 i)
  replace e (x) : f (φ x) = x • 1 := congr($e x)
  exact ⟨.ofLinearMap φ (i (by rw [e, one, one_smul])) fun x y => i (by rw [mul, e, e, Matrix.mulVec_smul, mul_comm, mul_smul, ← e]; rfl)⟩

end Pres
end SteinbergForms.Hasse
