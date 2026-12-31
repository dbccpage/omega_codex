import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.InvariantRingAction
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.LaurentFamily
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
section

noncomputable section
namespace ChangeOfWeight
namespace MonicMonomialReduction
open Polynomial

section
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (S : Subring B) {r : ℕ} (u : Fin r → B)
  (P : Fin r → Polynomial A)

def degB (i : Fin r) : ℕ := (P i).natDegree + 1

def boundedMonomial (e : ∀ i, Fin (degB P i)) : B := ∏ i, u i ^ (e i : ℕ)

def evalPolyIdeal : Ideal B := Ideal.span (Set.range fun i => (P i).eval₂ φ (u i))

def IsBoundedMonomialCombination (y : B) : Prop :=
  ∃ c : (∀ i, Fin (degB P i)) → B, (∀ e, c e ∈ S) ∧ y - ∑ e, c e * boundedMonomial u P e ∈ evalPolyIdeal φ u P

theorem single_red (hφ : ∀ a, φ a ∈ S) (hm : ∀ i, (P i).Monic) (i : Fin r) (k : ℕ) :
    ∃ c : Fin (degB P i) → B, (∀ m, c m ∈ S) ∧
      u i ^ k - ∑ m : Fin (degB P i), c m * u i ^ (m : ℕ) ∈ evalPolyIdeal φ u P := by
  have h1 : (X ^ k : Polynomial A) %ₘ P i + P i * ((X ^ k : Polynomial A) /ₘ P i) = X ^ k :=
    modByMonic_add_div _ _
  have hdeg : ((X ^ k : Polynomial A) %ₘ P i).natDegree < degB P i :=
    Nat.lt_succ_of_le (natDegree_modByMonic_le _ (hm i))
  generalize (X ^ k : Polynomial A) %ₘ P i = R at h1 hdeg
  generalize (X ^ k : Polynomial A) /ₘ P i = Q at h1
  refine ⟨fun m => φ (R.coeff m), fun m => hφ _, ?_⟩
  have h2 : R.eval₂ φ (u i) = ∑ m : Fin (degB P i), φ (R.coeff m) * u i ^ (m : ℕ) := by
    rw [eval₂_eq_sum_range' φ hdeg, Finset.sum_range]
  have h3 : u i ^ k = R.eval₂ φ (u i) + (P i).eval₂ φ (u i) * Q.eval₂ φ (u i) := by
    have := congrArg (eval₂ φ (u i)) h1
    rw [eval₂_add, eval₂_mul, eval₂_X_pow] at this
    exact this.symm
  rw [h3, ← h2, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem red_of_sub {y z : B} (hz : IsBoundedMonomialCombination φ S u P z) (h : y - z ∈ evalPolyIdeal φ u P) : IsBoundedMonomialCombination φ S u P y := by
  obtain ⟨c, hc, hJ⟩ := hz
  refine ⟨c, hc, ?_⟩
  have : y - ∑ e, c e * boundedMonomial u P e = (y - z) + (z - ∑ e, c e * boundedMonomial u P e) := by ring
  rw [this]; exact Ideal.add_mem _ h hJ

theorem red_add {y z : B} (hy : IsBoundedMonomialCombination φ S u P y) (hz : IsBoundedMonomialCombination φ S u P z) : IsBoundedMonomialCombination φ S u P (y + z) := by
  obtain ⟨c, hc, hJ⟩ := hy
  obtain ⟨c', hc', hJ'⟩ := hz
  refine ⟨fun e => c e + c' e, fun e => S.add_mem (hc e) (hc' e), ?_⟩
  have : y + z - ∑ e, (c e + c' e) * boundedMonomial u P e =
      (y - ∑ e, c e * boundedMonomial u P e) + (z - ∑ e, c' e * boundedMonomial u P e) := by
    simp only [add_mul, Finset.sum_add_distrib]; ring
  rw [this]; exact Ideal.add_mem _ hJ hJ'

theorem red_smul {s y : B} (hs : s ∈ S) (hy : IsBoundedMonomialCombination φ S u P y) : IsBoundedMonomialCombination φ S u P (s * y) := by
  obtain ⟨c, hc, hJ⟩ := hy
  refine ⟨fun e => s * c e, fun e => S.mul_mem hs (hc e), ?_⟩
  have : s * y - ∑ e, s * c e * boundedMonomial u P e = s * (y - ∑ e, c e * boundedMonomial u P e) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [this]; exact Ideal.mul_mem_left _ _ hJ

theorem red_zero : IsBoundedMonomialCombination φ S u P 0 :=
  ⟨fun _ => 0, fun _ => S.zero_mem, by simp⟩

theorem red_sum {ι : Type} (t : Finset ι) (f : ι → B) (h : ∀ i ∈ t, IsBoundedMonomialCombination φ S u P (f i)) :
    IsBoundedMonomialCombination φ S u P (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using red_zero φ S u P
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact red_add φ S u P (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem red_mon (hφ : ∀ a, φ a ∈ S) (hm : ∀ i, (P i).Monic) (k : Fin r → ℕ) :
    IsBoundedMonomialCombination φ S u P (∏ i, u i ^ k i) := by
  choose c hc hJ using fun i => single_red φ S u P hφ hm i (k i)
  refine ⟨fun e => ∏ i, c i (e i), fun e => S.prod_mem fun i _ => hc i (e i), ?_⟩
  rw [← Ideal.Quotient.eq]
  have hq : ∀ i, Ideal.Quotient.mk (evalPolyIdeal φ u P) (u i ^ k i) =
      Ideal.Quotient.mk (evalPolyIdeal φ u P) (∑ m : Fin (degB P i), c i m * u i ^ (m : ℕ)) :=
    fun i => Ideal.Quotient.eq.2 (hJ i)
  rw [map_prod, Finset.prod_congr rfl fun i _ => hq i, ← map_prod, Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib]; rfl

theorem red_mul (hφ : ∀ a, φ a ∈ S) (hm : ∀ i, (P i).Monic) {y z : B} (hy : IsBoundedMonomialCombination φ S u P y)
    (hz : IsBoundedMonomialCombination φ S u P z) : IsBoundedMonomialCombination φ S u P (y * z) := by
  obtain ⟨c, hc, hJ⟩ := hy
  obtain ⟨c', hc', hJ'⟩ := hz
  refine red_of_sub φ S u P (z := (∑ e, c e * boundedMonomial u P e) * ∑ e, c' e * boundedMonomial u P e) ?_ ?_
  · rw [Finset.sum_mul]
    refine red_sum φ S u P _ _ fun e _ => ?_
    rw [Finset.mul_sum]
    refine red_sum φ S u P _ _ fun e' _ => ?_
    have : c e * boundedMonomial u P e * (c' e' * boundedMonomial u P e') =
        (c e * c' e') * ∏ i, u i ^ ((e i : ℕ) + (e' i : ℕ)) := by
      simp only [boundedMonomial, pow_add, Finset.prod_mul_distrib]; ring
    rw [this]
    exact red_smul φ S u P (S.mul_mem (hc e) (hc' e')) (red_mon φ S u P hφ hm _)
  · have : y * z - (∑ e, c e * boundedMonomial u P e) * ∑ e, c' e * boundedMonomial u P e =
        (y - ∑ e, c e * boundedMonomial u P e) * z + (∑ e, c e * boundedMonomial u P e) * (z - ∑ e, c' e * boundedMonomial u P e) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hJ) (Ideal.mul_mem_left _ _ hJ')

end
end MonicMonomialReduction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace MonicMonomialReduction
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem act_red (𝔇 : PatchedFunctor A Δ Tp U) {r : ℕ} (tY : Fin r → Tp) (P : Fin r → Polynomial A)
    (hm : ∀ i, (P i).Monic)
    (hmon : ∀ t, ∃ e : Fin r → ℕ, ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j),
      𝔇.ut n t • v = (∏ i, 𝔇.ut n (tY i) ^ e i) • v)
    (n : ℕ) (y : 𝔇.H n) : ∃ z, IsBoundedMonomialCombination (𝔇.s n) (𝔇.H0 n) (fun i => 𝔇.ut n (tY i)) P z ∧
      ∀ (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), y • v = z • v := by
  have hy : y ∈ Algebra.adjoin (𝔇.H0 n) (Set.range (𝔇.ut n)) := by rw [𝔇.gen n]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨e, he⟩ := hmon t
    exact ⟨_, red_mon _ _ _ _ (𝔇.s0 n) hm e, fun a j v => he n a j v⟩
  | algebraMap s =>
    refine ⟨(s : 𝔇.H n), ?_, fun a j v => rfl⟩
    have := red_smul (𝔇.s n) (𝔇.H0 n) (fun i => 𝔇.ut n (tY i)) P s.2
      (red_mon _ _ _ _ (𝔇.s0 n) hm (fun _ => 0))
    simpa using this
  | add x x' _ _ hx hx' =>
    obtain ⟨z, hz, h⟩ := hx
    obtain ⟨z', hz', h'⟩ := hx'
    exact ⟨z + z', red_add _ _ _ _ hz hz', fun a j v => by rw [add_smul, add_smul, h, h']⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨z, hz, h⟩ := hx
    obtain ⟨z', hz', h'⟩ := hx'
    exact ⟨z * z', red_mul _ _ _ _ (𝔇.s0 n) hm hz hz', fun a j v => by rw [mul_smul, mul_smul, h', h]⟩

end
end MonicMonomialReduction

theorem hGenOf (h : T.AnchoredAnnihilation) : T.HeckeGenerationHypothesis := by
  intro A _ Δ _ Tp _ U 𝔇 p hp 𝒦 V r tY hA0 hmon hP f
  choose P hm hPk using hP
  obtain ⟨⟨x, m⟩, hxm⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) f
  obtain ⟨N, hN⟩ := Submonoid.mem_powers_iff _ _ |>.1 m.2
  choose z hz hact using fun n => MonicMonomialReduction.act_red 𝔇 tY P hm hmon n (x n)
  have hz' : ∀ n, ∃ c : (∀ i, Fin (MonicMonomialReduction.degB P i)) → 𝔇.H n, (∀ e, c e ∈ 𝔇.H0 n) ∧
      z n - ∑ e, c e * MonicMonomialReduction.boundedMonomial (fun i => 𝔇.ut n (tY i)) P e ∈
        MonicMonomialReduction.evalPolyIdeal (𝔇.s n) (fun i => 𝔇.ut n (tY i)) P := hz
  choose c hc hJ using hz'
  have hw : ∀ n, ∃ w : Fin r → 𝔇.H n, ∑ i, w i * (P i).eval₂ (𝔇.s n) (𝔇.ut n (tY i)) =
      z n - ∑ e, c n e * MonicMonomialReduction.boundedMonomial (fun i => 𝔇.ut n (tY i)) P e :=
    fun n => Ideal.mem_span_range_iff_exists_fun.1 (hJ n)
  choose w hw using hw
  have hZ : (fun n => z n) = ∑ e, (fun n => c n e) * ∏ i, (fun n => 𝔇.ut n (tY i)) ^ (e i : ℕ) +
      ∑ i, (fun n => w n i) * (P i).eval₂ (RingHom.pi 𝔇.s) (fun n => 𝔇.ut n (tY i)) := by
    funext n
    have hev : ∀ i, ((P i).eval₂ (RingHom.pi 𝔇.s) (fun n => 𝔇.ut n (tY i))) n =
        (P i).eval₂ (𝔇.s n) (𝔇.ut n (tY i)) := fun i => by
      have := Polynomial.hom_eval₂ (P i) (RingHom.pi 𝔇.s) (Pi.evalRingHom 𝔇.H n) (fun n => 𝔇.ut n (tY i))
      exact this
    simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, hev]
    rw [hw n]; simp only [MonicMonomialReduction.boundedMonomial]; ring
  set g : 𝔇.Tr p := ∑ e, algebraMap _ (𝔇.Tr p) (fun n => c n e) * ∏ i, 𝔇.utT p (tY i) ^ (e i : ℕ) with hg
  have hPe : ∀ i, algebraMap _ (𝔇.Tr p) ((P i).eval₂ (RingHom.pi 𝔇.s) (fun n => 𝔇.ut n (tY i))) =
      (P i).eval₂ (𝔇.alg p) (𝔇.utT p (tY i)) := fun i => Polynomial.hom_eval₂ _ _ _ _
  have hZT : algebraMap _ (𝔇.Tr p) (fun n => z n) =
      g + ∑ i, algebraMap _ (𝔇.Tr p) (fun n => w n i) * (P i).eval₂ (𝔇.alg p) (𝔇.utT p (tY i)) := by
    rw [hZ, map_add, map_sum, map_sum, hg]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, map_prod]
      simp only [map_pow]; rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hPe]
  refine ⟨g, ?_, N, fun j v => ?_⟩
  · have hu : ∀ i, 𝔇.utT p (tY i) ∈ Subring.closure (T.PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)) :=
      fun i => Subring.subset_closure (Or.inr ⟨tY i, rfl⟩)
    have hcc : ∀ e, algebraMap _ (𝔇.Tr p) (fun n => c n e) ∈
        Subring.closure (T.PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)) :=
      fun e => Subring.subset_closure (Or.inl ⟨fun n => c n e, fun n => hc n e, rfl⟩)
    refine Subring.sum_mem _ fun e _ => Subring.mul_mem _ (hcc e) ?_
    exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hu i) _
  · have hK := (h A Δ Tp U 𝔇 p hp 1 0 𝒦 (Or.inr hA0)).1 V (x - fun n => z n)
      (fun W => Filter.Eventually.of_forall fun n j' v' => by
        simp only [Pi.sub_apply, sub_smul, hact n, sub_self]) j v
    have hpf : ((p : ℕ) : 𝔇.Tr p) ^ N * f = algebraMap _ (𝔇.Tr p) x := by
      rw [← hxm, ← hN, map_pow, map_natCast, mul_comm]
    rw [hpf]
    rw [map_sub, sub_smul, sub_eq_zero, hZT, add_smul] at hK
    rw [hK, add_eq_left, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul, hPk i j v, smul_zero]
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
open ChangeOfWeight.T in
theorem occurrence_base_holds : T.PatchedFibreOccurrence := IntegralDuality.occ0_of_opGen opGen_holds
theorem hGenHolds : T.HeckeGenerationHypothesis := hGenOf anchored_killing_holds
end ChangeOfWeight
end
