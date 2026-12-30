import Gln.GaussianModel.SteinbergForms.Legs.Points.HeightsAndCongruences
import Gln.GaussianModel.SteinbergForms.Legs.Points.Ideles
import Gln.GaussianModel.SteinbergForms.Legs.Places.AlgebraicIntegerPrimes
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximation.Weak
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Primes

noncomputable section
namespace SteinbergForms.Legs.Hecke
open NumberField GaussianFoundations GaussianFoundations.Motives CM Filter Topology Matrix Function IsLocalRing

def ring (P : Prime) : ValuationSubring Qbar where
  carrier := {x | P.Integral x}
  zero_mem' := ⟨1, P.isPrime.one_notMem, by simpa using isIntegral_zero⟩
  one_mem' := ⟨1, P.isPrime.one_notMem, by simpa using isIntegral_one⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by simpa using b.neg⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, P.isPrime.mul_notMem a c, by simpa [mul_mul_mul_comm] using b.mul d⟩
  add_mem' {x y} := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, P.isPrime.mul_notMem a c, by
    rw [show ((s * t : 𝓞 Qbar) : Qbar) * (x + y) = t * (s * x) + s * (t * y) by push_cast; ring]
    exact (IsIntegral.mul t.2 b).add (IsIntegral.mul s.2 d)⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, s, h, e | e⟩ := Example.exists_fraction _ P.p.2 P.mem x
    · exact .inl ⟨s, h, by rw [mul_comm, e]; exact a.2⟩
    obtain rfl | z := eq_or_ne x 0
    · exact .inl ⟨s, h, by simpa using isIntegral_zero⟩
    · exact .inr ⟨s, h, by rw [mul_comm, ← e, inv_mul_cancel_left₀ z]; exact a.2⟩

instance (P : Prime) : CharP (ResidueField (ring P)) P.p := (CharP.charP_iff_prime_eq_zero P.p.2).2 <| by
  rw [← map_natCast (residue (ring P)), residue_eq_zero_iff]
  intro u
  obtain ⟨⟨x, s, h, i⟩, e⟩ := u.exists_left_inv
  have e : x * P.p.1 = 1 := congr($e.1)
  exact h ((RingOfIntegers.ext (show s * x * P.p.1 = s by rw [mul_assoc, e, mul_one]) : ⟨_, i⟩ * (P.p.1 : 𝓞 Qbar) = s) ▸ P.ideal.mul_mem_left _ P.mem)

theorem eventually_integral (x : Qbar) : ∀ᶠ P in Prime.large, P.Integral x := by
  obtain ⟨z, o, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  exact (Prime.eventually_notMem (x := z) (by simpa)).mono fun P h => ⟨z, h, by simpa using i⟩

theorem integral_of_norm {K : Type} [Field K] [NumberField K] {P : Prime} {i : K →+* Qbar} {a} (h : ‖algebraMap K ((P.under i).adicCompletion K) a‖ ≤ 1) :
    P.Integral (i a) := by
  obtain ⟨b, s, e⟩ := (P.under i).exists_primeCompl_mul_eq_of_integer a (Ideles.valued_algebraMap _ a ▸ Ideles.mem_integers.2 h)
  refine ⟨RingOfIntegers.mapRingHom i s, s.2, ?_⟩
  rw [RingOfIntegers.mapRingHom_apply, ← map_mul, mul_comm, e]
  exact (RingOfIntegers.mapRingHom i b).2

variable [Datum] {p : ℕ} [Fact p.Prime]

theorem exists_transversal {X O : Type} [Ring X] [CommRing O] [IsLocalRing O] [CharP (ResidueField O) p] (π : X →+* Mat (ZMod p)) (onto : Surjective π)
    (ker : ∀ d, π d = 0 → ∃ c, d = p • c) (μ : X →+* Mat O) (b : Fin n → O) (z : residue O ∘ b ≠ 0) :
    ∃ e : Fin n → ResidueField O, e ≠ 0 ∧ ∀ κ : Fin n → ZMod p, ∑ j, (κ j).cast * e j ≠ 0 → ∃ ξ, b ⬝ᵥ ξ = 1 ∧ ∀ a, π a *ᵥ κ = 0 → ∀ i, (p : O) ∣ (μ a *ᵥ ξ) i := by
  obtain ⟨θ, h⟩ : ∃ θ : Mat (ZMod p) →+* Mat (ResidueField O), ∀ d, θ (π d) = (μ d).map (residue O) :=
    ⟨π.liftOfSurjective onto ⟨(residue O).mapMatrix.comp μ, fun d m => by
      obtain ⟨c, rfl⟩ := ker d m
      rw [RingHom.mem_ker, map_nsmul, ← Nat.cast_smul_eq_nsmul (ResidueField O), CharP.cast_eq_zero, zero_smul]⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  obtain ⟨c, o⟩ : ∃ c, (fun j => (residue O ∘ b ᵥ* θ (single j 0 1)) c) ≠ 0 := by
    contrapose! z
    have (j : Fin n) : residue O ∘ b ᵥ* θ (single j j 1) = 0 := by
      rw [← mul_one (1 : ZMod p), ← single_mul_single_same _ j (0 : Fin n), map_mul, ← vecMul_vecMul,
        show _ ᵥ* θ (single j 0 1) = 0 from funext fun c => congrFun (z c) j, zero_vecMul]
    rw [← vecMul_one (_ ∘ b), ← map_one θ, ← sum_single_one, map_sum, vecMul_sum]
    exact Finset.sum_eq_zero fun j _ => this j
  refine ⟨_, o, fun κ s => ?_⟩
  obtain ⟨d, e⟩ := onto (∑ j, (κ j).val • single j 0 1)
  obtain ⟨u, q⟩ := ((residue_ne_zero_iff_isUnit ((b ᵥ* μ d) c)).1 <| by
    rw [RingHom.map_vecMul, ← h, e, map_sum, vecMul_sum]
    simp only [map_nsmul, vecMul_smul, Finset.sum_apply, Pi.smul_apply]
    simpa using s).exists_left_inv
  refine ⟨u • (μ d).col c, by rwa [dotProduct_smul], fun a k i => ?_⟩
  obtain ⟨x, r⟩ := ker (a * d) <| by
    rw [map_mul, e, show ∑ j, (κ j).val • single j (0 : Fin n) (1 : ZMod p) = vecMulVec κ (Pi.single 0 1) by
      simp only [smul_single]; ext i j; by_cases h : 0 = j <;> simp [Matrix.sum_apply, single_apply, vecMulVec_apply, h], mul_vecMulVec, k, zero_vecMulVec]
  refine ⟨u * μ x i c, ?_⟩
  rw [mulVec_smul]; show u * (μ a * μ d) i c = _
  rw [← map_mul, r, map_nsmul, Matrix.smul_apply, nsmul_eq_mul, mul_left_comm]

theorem exists_lift {X R K : Type} [Ring X] [CommRing R] [CommRing K] (φ : R →+* K) (i : Injective φ) (f : X →+* Mat K) (h : ∀ x i j, ∃ r, φ r = f x i j) :
    ∃ g : X →+* Mat R, ∀ x, φ.mapMatrix (g x) = f x := by
  obtain ⟨g, e⟩ : ∃ g : X → Mat R, ∀ x, φ.mapMatrix (g x) = f x := by choose g e using h; exact ⟨g, fun x => Matrix.ext (e x)⟩
  have i : Injective (φ.mapMatrix (m := Fin n)) := map_injective i
  exact ⟨.mk' ⟨⟨g, i (by simp only [e, map_one])⟩, fun _ _ => i (by simp only [e, map_mul])⟩ fun x y => show g _ = g x + g y from i (by simp only [e, map_add]), e⟩

theorem norm_mat_iff {s : Split D FullAdeleRing ℚ_[p]} {v} (a : s.IsAt v) (i : s.Integral) (h x) : (∀ i j, ‖s.mat x i j‖ ≤ 1) ↔ ‖Alg.coords (Addr.fin v h x)‖ ≤ 1 := by
  have := i 1 (s.mat x)
  rw [s.single_mat, a.idem_eq, ← Addr.single_fin h, Addr.single_mem_lattice] at this
  simpa only [Nat.cast_one, norm_one] using this.symm

theorem eventually_integral_algebraicMatrixRep : ∀ᶠ P in Prime.large, ∀ d, ‖Alg.coords (Alg.of ((P.under baseFieldEmbedding₂).adicCompletion F) d)‖ ≤ 1 → ∀ i j, P.Integral (algebraicMatrixRep d i j) := by
  filter_upwards [eventually_all.2 fun x : _ × _ × _ => eventually_integral (algebraicMatrixRep (basisD D x.1) x.2.1 x.2.2)] with P h d l i j
  rw [← (basisD D).sum_repr d, map_sum, Matrix.sum_apply]
  refine sum_mem (S := ring P) fun k _ => ?_
  rw [Algebra.smul_def, map_mul, algebraicMatrixRep_algebraMap, ← Algebra.smul_def]
  exact (ring P).mul_mem _ _ (integral_of_norm (by simpa only [Alg.coord_of] using Alg.norm_coords_le.1 l k)) (h (k, i, j))

theorem toZMod_eq_zero {x : ℤ_[p]} : x.toZMod = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem eventually_transversal (B : GL (Fin n) Qbar) : ∀ᶠ P in Prime.large, ∀ (p : ℕ) [Fact p.Prime] (s : Split D FullAdeleRing ℚ_[p]), P.p.1 = p → s.IsAt (P.under baseFieldEmbedding₂) → s.Integral →
    ∃ (A : Type) (_ : Field A) (φ : ℤ_[p] →+* A) (e : Fin n → A), e ≠ 0 ∧ ∀ κ : Fin n → ℤ_[p], ∑ j, φ (κ j) * e j ≠ 0 →
      ∃ ξ, (∀ j, P.Integral (ξ j)) ∧ B.1 0 ⬝ᵥ ξ = 1 ∧ ∀ a x, PadicInt.Coe.ringHom.mapMatrix x = s.mat (Alg.of FullAdeleRing a) → (∀ i, (p : ℤ_[p]) ∣ (x *ᵥ κ) i) →
        ∀ i, P.Integral ((algebraicMatrixRep a *ᵥ ξ) i / p) := by
  obtain ⟨c, z⟩ : ∃ c, B.1 0 c ≠ 0 := ne_iff.1 ((linearIndependent_rows_iff_isUnit.2 B.isUnit).ne_zero 0)
  filter_upwards [eventually_integral_algebraicMatrixRep, eventually_all.2 fun j => eventually_integral (B.1 0 j), eventually_integral (B.1 0 c)⁻¹] with P mat row inv p _ s hp at_ int
  have : CharP (ResidueField (ring P)) p := CharP.congr _ hp
  let X := (PadicInt.Coe.ringHom.mapMatrix (m := Fin n)).range.comap (s.mat.comp (Alg.of FullAdeleRing))
  have mem (d : X) (i j) : ‖s.mat (Alg.of FullAdeleRing d.1) i j‖ ≤ 1 := d.2.elim fun x (e : _ = s.mat _) => e ▸ (x i j).2
  obtain ⟨ρ, r⟩ := exists_lift PadicInt.Coe.ringHom Subtype.val_injective ((s.mat.comp (Alg.of FullAdeleRing)).comp X.subtype) fun d i j => ⟨⟨_, mem d i j⟩, rfl⟩
  obtain ⟨μ, u⟩ := exists_lift (ring P).subtype Subtype.val_injective (algebraicMatrixRep.comp X.subtype) fun d i j =>
    ⟨⟨_, mat d (by simpa only [Addr.fin_addr] using (norm_mat_iff at_ int (Finset.notMem_empty _) _).1 (mem d)) i j⟩, rfl⟩
  have r' (d i j) : (ρ d i j : ℚ_[p]) = s.mat (Alg.of FullAdeleRing d.1) i j := congr($(r d) i j)
  obtain ⟨e, o, h⟩ := exists_transversal (PadicInt.toZMod.mapMatrix.comp ρ) (fun x => by
    have dense : DenseRange fun a => s.mat (Alg.of FullAdeleRing a) := by
      obtain ⟨k, h⟩ := lam_injective.exists_ne (P.under baseFieldEmbedding₂)
      exact denseRange_comp_of s.mat s.continuous_mat (fun m => ⟨_, s.mat_single m⟩) (lam k) fun _ => by
        rw [s.mat_smul, at_.val_eq_zero.2 (Scal.fin_single_ne _ h.symm _), zero_smul]
    obtain ⟨d, l⟩ := dense.mem_nhds (x := of fun i j => ((x i j).val : ℚ_[p])) <| eventually_all.2 fun i => eventually_all.2 fun j =>
      ContinuousAt.eventually_lt (f := fun m : Mat ℚ_[p] => ‖m i j - (x i j).val‖) (g := fun _ => 1)
        ((continuous_id.matrix_elem i j).sub continuous_const).norm.continuousAt continuousAt_const (by simp)
    let y : Mat ℤ_[p] := of fun i j => ⟨_, (l i j).le⟩
    refine ⟨⟨d, y + of fun i j => ((x i j).val : ℤ_[p]), Matrix.ext fun _ _ => sub_add_cancel ..⟩, Matrix.ext fun i j => ?_⟩
    refine (congrArg PadicInt.toZMod (show ρ _ i j = y i j + (x i j).val from Subtype.ext ((r' ..).trans (sub_add_cancel ..).symm))).trans ?_
    rw [map_add, toZMod_eq_zero.2 ((PadicInt.norm_lt_one_iff_dvd (y i j)).1 (l i j)), zero_add, map_natCast, ZMod.natCast_zmod_val])
    (fun d z => by
      choose x e using fun i j => toZMod_eq_zero.1 (show (ρ d i j).toZMod = 0 from congr($z i j))
      have q : (p : ℚ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
      refine ⟨⟨(p : ℚ)⁻¹ • d.1, of x, ?_⟩, Subtype.ext (show d.1 = p • (p : ℚ)⁻¹ • d.1 by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ q])⟩
      rw [map_rat_smul, eq_inv_smul_iff₀ q]
      ext i j; simp [← r', e, Rat.smul_def, show PadicInt.Coe.ringHom (x i j) = x i j from rfl])
    μ (fun j => ⟨_, row j⟩) (ne_iff.2 ⟨c, (residue_ne_zero_iff_isUnit _).2 (.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (mul_inv_cancel₀ z)))⟩)
  refine ⟨_, inferInstance, (ZMod.castHom dvd_rfl _).comp PadicInt.toZMod, e, o, fun κ k => ?_⟩
  obtain ⟨ξ, one, h⟩ := h (PadicInt.toZMod ∘ κ) k
  refine ⟨(ring P).subtype ∘ ξ, fun j => (ξ j).2, ((ring P).subtype.map_dotProduct ..).symm.trans (congrArg _ one), fun a x m z i => ?_⟩
  obtain ⟨t, q⟩ := h ⟨a, x, m⟩ (funext fun i => by
    rw [RingHom.comp_apply, show ρ ⟨a, x, m⟩ = x from map_injective Subtype.val_injective ((r _).trans m.symm)]
    exact (RingHom.map_mulVec ..).symm.trans (toZMod_eq_zero.2 (z i))) i
  have := congrArg (ring P).subtype q
  rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, u, map_mul, map_natCast] at this
  rw [show (algebraicMatrixRep a *ᵥ _) i = _ from this, mul_div_cancel_left₀ _ (mod_cast (Fact.out : p.Prime).ne_zero)]
  exact t.2

end SteinbergForms.Legs.Hecke
