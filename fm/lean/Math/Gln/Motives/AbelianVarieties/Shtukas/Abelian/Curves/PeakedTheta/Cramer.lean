import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Fibres

noncomputable section
namespace ShtukaTheory.Abelian.Peak
open Polynomial Theta Matrix Real Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r d : ℕ} {C : Tower ℓ g r} {n : ℕ} {δ : Qbar[X]}

namespace Fibres

theorem poleLE_mul {f f' : C.A} {k k' : ℕ} (h : C.PoleLE f k) (h' : C.PoleLE f' k') : C.PoleLE (f * f') (k + k') := by
  intro b hb m hm
  rw [map_mul, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  have : a.1 + a.2 = m := by simp at ha; exact ha.2.2
  by_cases lt : a.1 < -k
  · rw [h b hb _ lt, zero_mul]
  · rw [h' b hb a.2 (by omega), mul_zero]

variable (C n) in
def funs (k : ℕ) : Submodule ℂ ((C.level n →+* ℂ) → ℂ) :=
  .span ℂ ((fun (f : C.level n) χ => χ f) '' {f | C.PoleLE f k})

theorem sum_mem_funs_of_poleLE {m k : ℕ} (c : Fin m → ℂ) {f : Fin m → C.level n} (h : ∀ i, C.PoleLE (f i) k) :
    (fun χ => ∑ i, c i * χ (f i)) ∈ funs C n k := by
  convert Submodule.sum_smul_mem (funs C n k) (t := .univ) c fun i _ => Submodule.subset_span ⟨f i, h i, rfl⟩
  simp

theorem mul_mem_funs_add {k k' : ℕ} {w w'} (h : w ∈ funs C n k) (h' : w' ∈ funs C n k') : w * w' ∈ funs C n (k + k') := by
  have := Submodule.mul_mem_mul h h'
  rw [funs, funs, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨f, a, rfl⟩, _, ⟨f', a', rfl⟩, rfl⟩
  exact ⟨f * f', poleLE_mul a a', funext fun χ => map_mul χ _ _⟩

theorem IsPoint.aeval {e : Qbar →+* ℂ} {χ : C.level n →+* ℂ} (h : IsPoint C e χ) (t : C.level n) (p : Qbar[X]) :
    χ (aeval t p) = (p.map e).eval (χ t) := by
  rw [aeval_def, hom_eval₂, eval_map]
  congr 1
  exact RingHom.ext h

theorem exists_coords {G : Germs (Tors ℓ (HomologyBasisIndex g) n)} (F : C.Frame d G) (e : Qbar →+* ℂ) (ht : C.t ∈ C.level n) {k : ℕ} {w}
    (h : w ∈ funs C n k) : ∃ P : Fin G.D → ℂ[X], (∀ i, (P i).natDegree ≤ k) ∧
      ∀ χ, IsPoint C e χ → ∑ i, (P i).eval (χ ⟨_, ht⟩) * χ ⟨_, F.mem i⟩ = w χ := by
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨P, eq, -⟩ := F.basis u u.2
    refine ⟨fun i => (P i).map e, fun i => natDegree_map_le.trans <| natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_,
      fun χ hχ => ?_⟩
    · by_contra ne
      have := (F.pole P k).1 (by rwa [show _ = _ from eq]) i m ne
      omega
    · have : u = ∑ i, aeval (⟨_, ht⟩ : C.level n) (P i) * ⟨_, F.mem i⟩ := Subtype.ext (by simp [← eq, aeval_subalgebra_coe])
      simp only [this, map_sum, map_mul, IsPoint.aeval hχ]
  | zero => exact ⟨0, by simp, by simp⟩
  | add w w' _ _ a b =>
    obtain ⟨P, a, a'⟩ := a
    obtain ⟨Q, b, b'⟩ := b
    exact ⟨P + Q, fun i => natDegree_add_le_of_degree_le (a i) (b i), fun χ h => by
      simp [add_mul, Finset.sum_add_distrib, a' χ h, b' χ h]⟩
  | smul c w _ a =>
    obtain ⟨P, a, a'⟩ := a
    exact ⟨c • P, fun i => (natDegree_smul_le _ _).trans (a i), fun χ h => by
      simp [mul_assoc, ← Finset.mul_sum, a' χ h]⟩

end Fibres

open Fibres in
theorem cramer (H : C.Generic d δ) : Cramer C d := by
  intro n G F e ht
  have := H.isDomain
  let t : C.level n := ⟨_, ht⟩
  let _ : Algebra Qbar[X] (C.level n) := (aeval t).toRingHom.toAlgebra
  have comb (P : Fin G.D → Qbar[X]) :
      (Fintype.linearCombination Qbar[X] (fun i => (⟨_, F.mem i⟩ : C.level n)) P).1 = ∑ i, aeval C.t (P i) * F.f i := by
    change (∑ i, aeval t (P i) * (⟨_, F.mem i⟩ : C.level n)).1 = _
    simp [aeval_subalgebra_coe, t]
  obtain ⟨f, hf⟩ : ∃ f : Module.Basis (Fin G.D) Qbar[X] (C.level n), ∀ i, ⟨_, F.mem i⟩ = f i := by
    refine ⟨(Pi.basisFun _ _).map (.ofBijective (Fintype.linearCombination Qbar[X] fun i => (⟨_, F.mem i⟩ : C.level n))
      ((Function.bijective_iff_existsUnique _).2 fun u => ?_)), by simp⟩
    simpa only [Subtype.ext_iff, comb] using F.basis u u.2
  have pt {χ : C.level n →+* ℂ} {s : ℂ} (h : Above e χ s) : IsPoint C e χ ∧ χ ⟨_, ht⟩ = s := by
    have h (p : Qbar[X]) : χ (aeval t p) = _ := h p
    exact ⟨fun c => by simpa using h (.C c), by simpa using h .X⟩
  obtain ⟨s, χ₀, hs, ab, ne⟩ := exists_full_fibre f e
  obtain ⟨M, M0, hM⟩ := exists_coeff_bound f e
  obtain ⟨A, A0, hA⟩ := exists_value_bound f e
  set V := of fun i z => χ₀ z (f i)
  obtain ⟨U, U0, hU⟩ := exists_bound fun a : Fin G.D × Fin G.D => Polynomial.C (V⁻¹ a.1 a.2)
  obtain ⟨k, hk⟩ := Finite.exists_le F.e
  have pole (i : Fin G.D) : C.PoleLE (f i) k := by
    have := (F.pole (Pi.single i 1) k).2 fun l m h => by
      obtain rfl : m = 0 := by
        by_contra z
        exact h (by rw [Pi.single_apply]; split_ifs <;> simp [coeff_one, z])
      exact hk l
    simpa [Pi.single_apply, ← hf] using this
  refine ⟨χ₀, fun z i => V⁻¹ z i, fun z => ⟨(pt (ab z)).1, by rw [(pt (ab z)).2]; linarith⟩, fun ψ b hb alg lo hi => ?_⟩
  have mem (z : Fin G.D) (j : ℕ) : (fun χ => ∑ i, V⁻¹ z i * χ (f i)) * ψ z ^ j ∈ funs C n (k + j) := by
    induction j with
    | zero => simpa using sum_mem_funs_of_poleLE _ pole
    | succ j ih =>
      obtain ⟨m, c, u, hu, eq⟩ := alg z
      rw [pow_succ, ← mul_assoc]
      exact mul_mem_funs_add (k' := 1) ih (funext eq ▸ sum_mem_funs_of_poleLE c hu)
  have big := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop k, big.eventually_ge_atTop (M * G.D * U * A), big.eventually_gt_atTop (2 * ‖V.det‖)]
    with j hj b₁ b₂
  simp only [Function.comp] at b₁ b₂
  choose Θ deg eq using fun z => exists_coords F e ht (mem z j)
  simp only [hf, Pi.mul_apply, Pi.pow_apply] at eq ⊢
  have deg (z i : Fin G.D) : (Θ z i).natDegree ≤ 2 * j := (deg z i).trans (by omega)
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  refine ⟨of Θ, fun z i => ⟨deg z i, fun m => ?_⟩, ?_, eq⟩
  · refine (hM (Θ z) (G.D * (U * A) * exp b ^ j) (by positivity) (fun χ s h hs => ?_) i m).trans ?_
    · have := eq z χ (pt h).1
      rw [(pt h).2] at this
      rw [this]
      refine norm_mul_le_of_le (norm_sum_mul_le (fun i => by simpa using hU (z, i) s hs) (hA χ s h hs)) ?_
      rw [norm_pow]
      gcongr
      exact hi z χ (pt h).1 (by rwa [(pt h).2])
    · have two : (2 : ℝ) ^ (Θ z i).natDegree ≤ exp 1 ^ (2 * j) :=
        (pow_le_pow_right₀ one_le_two (deg z i)).trans (by gcongr; linarith [add_one_le_exp 1])
      calc _ = 2 ^ (Θ z i).natDegree * (M * G.D * U * A) * exp b ^ j := by ring
        _ ≤ exp 1 ^ (2 * j) * exp j * exp b ^ j := by gcongr ?_ * ?_ * _
        _ ≤ _ := by
          simp only [← exp_nat_mul, ← exp_add, exp_le_exp]
          push_cast
          linarith
  · by_contra! small
    have diag : (evalRingHom s).mapMatrix (of Θ) * V = diagonal fun z => ψ z (χ₀ z) ^ j := by
      ext z z'
      have := eq z _ (pt (ab z')).1
      rw [(pt (ab z')).2] at this
      refine this.trans ?_
      change (V⁻¹ * V) z z' * _ = _
      rw [nonsing_inv_mul _ ne.isUnit, one_apply, diagonal_apply]
      by_cases h : z = z' <;> simp [h]
    have prod := congrArg (‖·.det‖) diag
    simp only [det_mul, ← RingHom.map_det, det_diagonal, norm_mul, norm_prod, norm_pow, coe_evalRingHom] at prod
    have D1 : (1 : ℝ) ≤ G.D := mod_cast f.index_nonempty.some.pos
    refine lt_irrefl (∏ _z : Fin G.D, exp (-b) ^ j) ?_
    calc _ ≤ ∏ z, ‖ψ z (χ₀ z)‖ ^ j := by gcongr; exact lo _
      _ = _ := prod.symm
      _ ≤ exp (-((b + 10) * j * G.D)) * 2 * ‖V.det‖ := by gcongr; exact norm_eval_le hs fun m => (small m).le
      _ < exp (-((b + 10) * j * G.D)) * exp j := by rw [mul_assoc]; gcongr
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul, ← exp_add, exp_le_exp]
        nlinarith

end ShtukaTheory.Abelian.Peak
