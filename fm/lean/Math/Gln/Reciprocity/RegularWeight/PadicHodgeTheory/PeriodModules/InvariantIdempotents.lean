import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ConvergentSequences
section

open PadicHodge BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace InvariantIdempotentSpan
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem inv_phi {H : Subgroup (Γ p)} {x : BmaxPlusWithCoefficients p A} (hx : ∀ g ∈ H, gB A g x = x) (n : ℕ) :
    ∀ g ∈ H, gB A g ((fB A)^[n] x) = (fB A)^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro g hg
    rw [Function.iterate_succ_apply', σB_φB, ih g hg]

theorem iter_sum (x : BmaxPlusWithCoefficients p A) (f : ℕ) (hx : (fB A)^[f] x = x) :
    fB A (∑ i ∈ Finset.range f, (fB A)^[i] x) = ∑ i ∈ Finset.range f, (fB A)^[i] x := by
  have e1 := Finset.sum_range_succ' (fun i => (fB A)^[i] x) f
  rw [Finset.sum_range_succ, hx] at e1
  rw [map_sum]
  simp only [← Function.iterate_succ_apply' (fB A)]
  simpa using (add_right_cancel e1).symm

theorem eps_iter {f : ℕ} (ε : ZMod f → AinfWithCoefficients p A) (h : ∀ j, (mφ p A).R (ε j) = ε (j + 1)) (i : ℕ) (j : ZMod f) :
    (fB A)^[i] (rB p A (ε j)) = rB p A (ε (j + i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    change (mφ p A).B _ = _
    rw [Mor.morphism_map_toBmax, h, Nat.cast_succ, add_assoc]

theorem iter_mul (x y : BmaxPlusWithCoefficients p A) (i : ℕ) : (fB A)^[i] (x * y) = (fB A)^[i] x * (fB A)^[i] y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_mul, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem ne_of_lt {f : ℕ} (j : ZMod f) {i : ℕ} (h0 : i ≠ 0) (hi : i < f) : j + (i : ZMod f) ≠ j := by
  intro e
  have : (i : ZMod f) = 0 := by simpa using e
  rw [ZMod.natCast_eq_zero_iff] at this
  exact h0 (Nat.eq_zero_of_dvd_of_lt this hi)

theorem eps_sum {f : ℕ} [NeZero f] {ε : ZMod f → AinfWithCoefficients p A} (hI : CompleteOrthogonalIdempotents ε)
    (h : ∀ j, (mφ p A).R (ε j) = ε (j + 1)) (j : ZMod f) (b : BmaxPlusWithCoefficients p A) :
    rB p A (ε j) * ∑ i ∈ Finset.range f, (fB A)^[i] (rB p A (ε j) * b) = rB p A (ε j) * b := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp only [Function.iterate_zero, id_eq]
    rw [← mul_assoc, ← map_mul, (hI.idem j).eq]
  · intro i hi h0
    rw [iter_mul, eps_iter ε h, ← mul_assoc, ← map_mul,
      hI.ortho (ne_of_lt j h0 (Finset.mem_range.1 hi)).symm, map_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_range.2 hf) h0

end
end InvariantIdempotentSpan

variable (p : ℕ) [Fact p.Prime]

theorem invEps : InvEps p := by
  intro E _ H f _ ε _ hH hR hE hε b hb
  have ff : FF p (OE E) := BreuilKisin.PointClosedness.ffO inferInstance
  have hεg : ∀ g ∈ H, ∀ j, gB (OE E) g (rB p _ (ε j)) = rB p _ (ε j) := fun g hg j => by
    change (mσ (OE E) g).B _ = _
    rw [Mor.morphism_map_toBmax, hε g hg j]
  have hx : ∀ j, ∀ g ∈ H, gB (OE E) g (rB p _ (ε j) * b) = rB p _ (ε j) * b := fun j g hg => by
    rw [map_mul, hεg g hg j, hb g hg]
  have hy : ∀ j, ∀ g ∈ H, gB (OE E) g (∑ i ∈ Finset.range f, (fB (OE E))^[i] (rB p _ (ε j) * b)) =
      ∑ i ∈ Finset.range f, (fB (OE E))^[i] (rB p _ (ε j) * b) := fun j g hg => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => InvariantIdempotentSpan.inv_phi (hx j) i g hg
  have hyf : ∀ j, fB (OE E) (∑ i ∈ Finset.range f, (fB (OE E))^[i] (rB p _ (ε j) * b)) =
      ∑ i ∈ Finset.range f, (fB (OE E))^[i] (rB p _ (ε j) * b) := fun j =>
    InvariantIdempotentSpan.iter_sum _ f (FrobeniusFixedPeriods.fix_f (EichlerShimuraIwahori.fixPhi p) ff hH hR.1 _ (hx j))
  choose c a hca using fun j => PeriodRingFixedPoints.a_fix ff hH _ (hy j) (hyf j)
  have hle : ∀ j, c j ≤ ∑ k, c k := fun j =>
    Finset.single_le_sum (fun k _ => Nat.zero_le (c k)) (Finset.mem_univ j)
  refine ⟨∑ k, c k, fun j => (p : OE E) ^ (∑ k, c k - c j) * a j, ?_⟩
  have hb1 : b = ∑ j, rB p _ (ε j) * b := by
    rw [← Finset.sum_mul, ← map_sum, hE.idem.complete, map_one, one_mul]
  conv_lhs => rw [hb1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (p : BmaxPlusWithCoefficients p (OE E)) ^ (∑ k, c k) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (∑ k, c k - c j) * (p : BmaxPlusWithCoefficients p (OE E)) ^ c j := by
    rw [← pow_add, Nat.sub_add_cancel (hle j)]
  rw [← InvariantIdempotentSpan.eps_sum hE.idem hE.phi j b, e, mul_left_comm, mul_assoc, hca j]
  simp only [map_mul, map_pow, map_natCast]

end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace CyclicIterateUnit
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem cyc_N (x : BmaxPlusWithCoefficients p A) {f : ℕ} (hf : 0 < f) (h : (fB A)^[f] x = x) :
    fB A (∏ j ∈ Finset.range f, (fB A)^[j] x) = ∏ j ∈ Finset.range f, (fB A)^[j] x := by
  obtain ⟨m, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by omega⟩
  rw [map_prod, Finset.prod_range_succ, Finset.prod_range_succ' _ m]
  simp only [← Function.iterate_succ_apply' (fB A), Function.iterate_zero, id]
  rw [h]

theorem iter_unit {c z : BmaxPlusWithCoefficients p A} (hc : IsUnit c) (h : fB A z = c * z) (m : ℕ) :
    ∃ u, IsUnit u ∧ (fB A)^[m] z = u * z := by
  induction m with
  | zero => exact ⟨1, isUnit_one, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, e⟩ := ih
    refine ⟨fB A u * c, (hu.map _).mul hc, ?_⟩
    rw [Function.iterate_succ_apply', e, map_mul, h]; ring

theorem t_dvd (hA : Coef p A) {c z : BmaxPlusWithCoefficients p A} (hc : IsUnit c) (h : fB A z = c * z)
    (hd : xiD p A ∣ io hA z) : tB p A ∣ z := by
  have h1 : tB p A ∣ (mφ p A).B z := fs4 hA z fun m => by
    obtain ⟨u, -, e⟩ := iter_unit hc h (m + 1)
    change xiD p A ∣ io hA ((fB A)^[m + 1] z)
    rw [e, map_mul]
    exact Dvd.dvd.mul_left hd _
  change tB p A ∣ fB A z at h1
  rw [h] at h1
  obtain ⟨q, hq⟩ := h1
  refine ⟨((hc.unit⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) * q, ?_⟩
  calc z = ((hc.unit⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) * (c * z) := by rw [← mul_assoc, hc.val_inv_mul, one_mul]
    _ = _ := by rw [hq]; ring

theorem exists_eq_t_pow_mul_of_unit_eigenvalue (hA : Coef p A) (j : ℕ) : ∀ (z c : BmaxPlusWithCoefficients p A), IsUnit c → fB A z = c * z →
    xiD p A ^ j ∣ io hA z → ∃ z', z = tB p A ^ j * z' := by
  induction j with
  | zero => intro z _ _ _ _; exact ⟨z, by simp⟩
  | succ j ih =>
    intro z c hc h hd
    obtain ⟨z1, rfl⟩ := t_dvd hA hc h ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd)
    obtain ⟨u, hu⟩ := EmbeddingwiseDivisibility.p_unit (p := p) (A := A)
    have e1 : tB p A * ((p : BmaxPlusWithCoefficients p A) * fB A z1 - c * z1) = 0 := by
      have e := h; rw [map_mul] at e
      change (mφ p A).B (tB p A) * fB A z1 = _ at e
      rw [t_phi] at e; linear_combination e
    have e2 := sub_eq_zero.1 (eq_zero_of_t_mul_eq_zero₂ hA _ e1)
    have hφ1 : fB A z1 = (((u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ) : BmaxPlusWithCoefficients p A) * c) * z1 := by
      rw [mul_assoc, ← e2, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    obtain ⟨w, hw⟩ := associated_io_tB_xiD hA
    have h2 : xiD p A ^ (1 + j) ∣ xiD p A ^ 1 * io hA z1 := by
      have e5 : xiD p A ^ 1 * io hA z1 = io hA (tB p A) * io hA z1 * ↑w := by rw [← hw]; ring
      rw [e5, add_comm]
      exact Dvd.dvd.mul_right (by rwa [map_mul] at hd) _
    obtain ⟨z', e3⟩ := ih z1 _ ((Units.isUnit _).mul hc) hφ1 (EmbeddingwiseDivisibility.xi_dvd_cancel hA 1 j h2)
    exact ⟨z', by rw [e3, pow_succ]; ring⟩

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem unit_or {f : ℕ} (hf : 0 < f) {b c : BmaxPlusWithCoefficients p (OE E)} (hc : IsUnit c) (h : fB _ b = c * b)
    (hbf : (fB (OE E))^[f] b = b) : IsUnit b ∨ b ^ f = 0 := by
  have hN := cyc_N b hf hbf
  obtain ⟨e, m, hm⟩ := fs2 (integers_isCoefficientRing E) 0 (∏ j ∈ Finset.range f, (fB (OE E))^[j] b)
    (by rw [pow_zero, one_mul]; exact hN) (by simp)
  rw [pow_zero, one_mul] at hm
  choose u hu hue using iter_unit hc h
  have eN : ∏ j ∈ Finset.range f, (fB (OE E))^[j] b = (∏ j ∈ Finset.range f, u j) * b ^ f := by
    rw [Finset.prod_congr rfl fun j _ => hue j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hV : IsUnit (∏ j ∈ Finset.range f, u j) := IsUnit.prod_iff.2 fun j _ => hu j
  rw [eN] at hm
  by_cases he : e = 0
  · right
    rw [he, map_zero, map_zero] at hm
    exact hV.mul_right_eq_zero.1 ((isUnit_p_bmaxPlusWithCoefficients.pow m).mul_right_eq_zero.1 hm)
  · left
    have hu' : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ m * ((∏ j ∈ Finset.range f, u j) * b ^ f)) := by
      rw [hm]; exact RankOnePeriodDecomposition.aB_unit he
    have hbf' : IsUnit (b ^ f) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu')
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    rw [pow_succ] at hbf'
    exact isUnit_of_mul_isUnit_right hbf'

end
end CyclicIterateUnit
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace IdempotentShiftOperator
noncomputable section

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {e : ι → R}

theorem e_mul_sum (he : CompleteOrthogonalIdempotents e) (k : ι) (x : ι → R) :
    e k * ∑ j, e j * x j = e k * x k := by
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · rw [← mul_assoc, (he.idem k).eq]
  · intro j _ hj; rw [← mul_assoc, he.ortho (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem sum_mul_sum (he : CompleteOrthogonalIdempotents e) (x y : ι → R) :
    (∑ j, e j * x j) * (∑ j, e j * y j) = ∑ j, e j * (x j * y j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc e j * x j * (∑ j, e j * y j) = x j * (e j * ∑ j, e j * y j) := by ring
    _ = x j * (e j * y j) := by rw [e_mul_sum he]
    _ = _ := by ring

theorem sum_c (he : CompleteOrthogonalIdempotents e) (c : R) : ∑ j, e j * c = c := by
  rw [← Finset.sum_mul, he.complete, one_mul]

theorem prod_sum (he : CompleteOrthogonalIdempotents e) (s : Finset ℕ) (x : ℕ → ι → R) :
    ∏ i ∈ s, ∑ j, e j * x i j = ∑ j, e j * ∏ i ∈ s, x i j := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.prod_empty]; exact (sum_c he 1).symm
  · intro a s ha ih
    rw [Finset.prod_insert ha, ih, sum_mul_sum he]
    simp only [Finset.prod_insert ha]

theorem unit_sum (he : CompleteOrthogonalIdempotents e) (x : ι → R) (hx : ∀ j, IsUnit (x j)) :
    IsUnit (∑ j, e j * x j) := by
  refine IsUnit.of_mul_eq_one (∑ j, e j * ((hx j).unit⁻¹ : Rˣ)) ?_
  rw [sum_mul_sum he]
  simp only [IsUnit.mul_val_inv]
  exact sum_c he 1

end

theorem prod_perm {M : Type} [CommMonoid M] {f : ℕ} [NeZero f] (b : ZMod f → M) (k : ZMod f) :
    ∏ i ∈ Finset.range f, b (k - i) = ∏ j, b j := by
  rw [Finset.prod_range (fun i => b (k - i))]
  refine Fintype.prod_bijective (fun i : Fin f => k - ((i : ℕ) : ZMod f)) ?_ _ _ (fun _ => rfl)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i i' h => ?_, by simp [ZMod.card]⟩
  have h2 : ((i : ℕ) : ZMod f) = ((i' : ℕ) : ZMod f) := sub_right_injective h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at h2
  exact Fin.ext h2

section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)}

theorem completeOrthogonalIdempotents_map (hε : SemistableCompatibility.Eps E f ε) : CompleteOrthogonalIdempotents (fun j => rB p (OE E) (ε j)) :=
  hε.idem.map (rB p (OE E))

theorem fB_idempotent_eq_succ (hε : SemistableCompatibility.Eps E f ε) (j : ZMod f) : fB (OE E) (rB p _ (ε j)) = rB p _ (ε (j + 1)) := by
  change (mφ p _).B _ = _
  rw [Mor.morphism_map_toBmax, hε.phi]

theorem fB_iterate_idempotent (hε : SemistableCompatibility.Eps E f ε) (i : ℕ) (j : ZMod f) :
    (fB (OE E))^[i] (rB p _ (ε j)) = rB p _ (ε (j + i)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, fB_idempotent_eq_succ hε]; push_cast; rw [add_assoc]

theorem B_iter (hε : SemistableCompatibility.Eps E f ε) (b : ZMod f → OE E) (i : ℕ) :
    (fB (OE E))^[i] (∑ j, rB p _ (ε j) * aB _ (b j)) = ∑ k, rB p _ (ε k) * aB _ (b (k - i)) := by
  have h1 : (fB (OE E))^[i] (∑ j, rB p _ (ε j) * aB _ (b j)) = ∑ j, rB p _ (ε (j + i)) * aB _ (b j) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, fB_idempotent_eq_succ hε, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient]; push_cast; rw [add_assoc]
  rw [h1]
  exact Fintype.sum_equiv (Equiv.addRight (i : ZMod f)) _ _ (fun j => by simp)

theorem B_unit (hε : SemistableCompatibility.Eps E f ε) (b : ZMod f → OE E) (hb : ∀ j, b j ≠ 0) :
    IsUnit (∑ j, rB p _ (ε j) * aB (p := p) _ (b j)) :=
  unit_sum (completeOrthogonalIdempotents_map hε) _ fun j => RankOnePeriodDecomposition.aB_unit (hb j)

theorem prod_B (hε : SemistableCompatibility.Eps E f ε) (b : ZMod f → OE E) :
    ∏ i ∈ Finset.range f, (fB (OE E))^[i] (∑ j, rB p _ (ε j) * aB _ (b j)) = aB _ (∏ j, b j) := by
  rw [Finset.prod_congr rfl fun i _ => B_iter hε b i, prod_sum (completeOrthogonalIdempotents_map hε)]
  simp only [← map_prod, prod_perm]
  exact sum_c (completeOrthogonalIdempotents_map hε) _

def sOp (Bv : BmaxPlusWithCoefficients p (OE E)) (x : BmaxPlusWithCoefficients p (OE E)) : BmaxPlusWithCoefficients p (OE E) := Bv * fB _ x

omit [FiniteDimensional ℚ_[p] E] [NeZero f] in
theorem sOp_iter (Bv x : BmaxPlusWithCoefficients p (OE E)) (i : ℕ) :
    (sOp Bv)^[i] x = (∏ l ∈ Finset.range i, (fB (OE E))^[l] Bv) * (fB (OE E))^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, sOp, map_mul, map_prod, Finset.prod_range_succ' _ i]
    simp only [← Function.iterate_succ_apply' (fB (OE E)), Function.iterate_zero, id]
    ring

end

end
end IdempotentShiftOperator
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace EigenperiodCoefficients
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

open RankOnePeriodData

theorem b_eig (S : Setup H ψ f β) (g : ℕ) (Bv z b : BmaxPlusWithCoefficients p (OE E))
    (hφ : Bv * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z)
    (hb : tB p _ ^ S.d * z = tB p _ ^ g * S.Pm 0 0 * b) : Bv * fB _ b = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α' * b := by
  have e := congrArg (fB (p := p) (OE E)) hb
  simp only [map_mul, map_pow] at e
  change (mφ p _).B (tB p _) ^ S.d * fB _ z = (mφ p _).B (tB p _) ^ g * fB _ (S.Pm 0 0) * fB _ b at e
  rw [t_phi, S.hα] at e
  have e2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ g * (tB p _ ^ g * (S.Pm 0 0 * ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * b - S.α * (Bv * fB _ b))))
      = 0 := by
    linear_combination Bv * e - (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * (p : BmaxPlusWithCoefficients p (OE E)) ^ g * hb
      - ((p : BmaxPlusWithCoefficients p (OE E)) * tB p _) ^ S.d * hφ
  have e3 := RankOneEigenperiod.eq_zero_of_period_mul_eq_zero S (RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ g _ ((isUnit_p_bmaxPlusWithCoefficients.pow g).mul_right_eq_zero.1 e2))
  linear_combination -(Bv * fB _ b) * S.hαα - S.α' * e3

theorem eig_b (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (g : ℕ)
    {Bv : BmaxPlusWithCoefficients p (OE E)} (hBu : IsUnit Bv)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) (hφ : Bv * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) (hz0 : z ≠ 0) :
    ∃ b, IsUnit b ∧ tB p _ ^ S.d * z = tB p _ ^ g * S.Pm 0 0 * b ∧
      Bv * fB _ b = (p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α' * b := by
  obtain ⟨b, hbi, hb⟩ := dec_t' S hH g z hz
  have fb := FrobeniusFixedPeriods.fix_f hX (BreuilKisin.PointClosedness.ffO inferInstance) hH hR b hbi
  have h := b_eig S g Bv z b hφ hb
  have hc : IsUnit (((hBu.unit⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α')) :=
    (Units.isUnit _).mul ((isUnit_p_bmaxPlusWithCoefficients.pow _).mul (RankOneEigenperiod.a'_unit S 0))
  have hφb : fB _ b = ((hBu.unit⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α') * b := by
    calc fB _ b = (((hBu.unit⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) * Bv) * fB _ b := by
          rw [hBu.val_inv_mul, one_mul]
      _ = ((hBu.unit⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) * (Bv * fB _ b) := by ring
      _ = _ := by rw [h]; ring
  refine ⟨b, (CyclicIterateUnit.unit_or hR.1 hc hφb fb).resolve_right fun h0 => hz0 (ExactPeriodOrder.red_B (n := f) ?_), hb, h⟩
  refine RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ (S.d * f) _ ?_
  rw [pow_mul, ← mul_pow, hb, mul_pow, h0, mul_zero]

theorem nzd (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (g : ℕ)
    {Bv : BmaxPlusWithCoefficients p (OE E)} (hBu : IsUnit Bv)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz0 : z ≠ 0) (hz : IsTwistedInvariantPeriod p H ψ g z) (hφ : Bv * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) :
    z ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) := by
  obtain ⟨b, hu, hb, -⟩ := eig_b hX S hH hR g hBu z hz hφ hz0
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => ?_
  have e : S.Pm 0 0 * (tB p _ ^ g * (x * b)) = 0 := by
    have := congrArg (tB p (OE E) ^ S.d * ·) hx
    simp only [mul_zero] at this
    linear_combination -x * hb + this
  exact hu.mul_left_eq_zero.1 (RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ g _ (RankOneEigenperiod.eq_zero_of_period_mul_eq_zero S e))

theorem cl_c (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (g : ℕ)
    {Bv : BmaxPlusWithCoefficients p (OE E)} (hBu : IsUnit Bv)
    (z z' : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z) (hz' : IsTwistedInvariantPeriod p H ψ g z')
    (hφ : Bv * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) (hφ' : Bv * fB _ z' = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z') :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ aB _ a * z = aB _ b * z' := by
  by_cases hz0 : z = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hz0, map_zero]; ring⟩
  obtain ⟨b, hu, hb, h⟩ := eig_b hX S hH hR g hBu z hz hφ hz0
  obtain ⟨b', hbi', hb'⟩ := dec_t' S hH g z' hz'
  have h' := b_eig S g Bv z' b' hφ' hb'
  set r := b' * ((hu.unit⁻¹ : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) with hr
  have rb : r * b = b' := by rw [hr, mul_assoc, hu.val_inv_mul, mul_one]
  have hα' : IsUnit S.α' := RankOneEigenperiod.a'_unit S 0
  have fr : fB _ r = (p : BmaxPlusWithCoefficients p (OE E)) ^ 0 * r := by
    rw [pow_zero, one_mul]
    have e := congrArg (fun x => Bv * fB (p := p) (OE E) x) rb
    simp only [map_mul] at e
    exact (((isUnit_p_bmaxPlusWithCoefficients.pow S.d).mul hα').mul hu).mul_right_cancel (by
      linear_combination -(fB _ r) * h + e + h' - ((p : BmaxPlusWithCoefficients p (OE E)) ^ S.d * S.α') * rb)
  obtain ⟨e, m, hm⟩ := fs2 (integers_isCoefficientRing E) 0 r fr (by simp)
  rw [pow_zero, one_mul] at hm
  refine ⟨e, (p : OE E) ^ m, Or.inr (pow_ne_zero _ (fun h0 => G.natCast_p_ne_zero_algClosure (congrArg Subtype.val h0))), ?_⟩
  refine RankOnePeriodDecomposition.t_cancel S.d ?_
  rw [map_pow, map_natCast]
  change tB p (OE E) ^ S.d * (rB p _ (aR p _ e) * z) = _
  calc tB p (OE E) ^ S.d * (rB p _ (aR p _ e) * z) = tB p _ ^ g * S.Pm 0 0 * (rB p _ (aR p _ e) * b) := by
        rw [mul_left_comm, hb]; ring
    _ = tB p _ ^ g * S.Pm 0 0 * ((p : BmaxPlusWithCoefficients p (OE E)) ^ m * b') := by rw [← hm, ← rb]; ring
    _ = (p : BmaxPlusWithCoefficients p (OE E)) ^ m * (tB p _ ^ g * S.Pm 0 0 * b') := by ring
    _ = _ := by rw [← hb']; ring

theorem cl_d (hX : EichlerShimuraIwahori.FixPhi p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p)))
    (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {w : Γ p → ℤ} (hc : Crys H (chL ψ)) (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) (g : ℕ)
    {Bv : BmaxPlusWithCoefficients p (OE E)} (hBu : IsUnit Bv)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz0 : z ≠ 0) (hz : IsTwistedInvariantPeriod p H ψ g z) (hφ : Bv * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z)
    (δ : Γ p) (σ : Sg E) (hδσ : Cmp δ σ) :
    0 ≤ (g : ℤ) + w δ ∧ xiD p (OE E) ^ ((g : ℤ) + w δ).toNat ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ z ∧
      ¬ xiD p (OE E) ^ (((g : ℤ) + w δ).toNat + 1) ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ z := by
  obtain ⟨b, hu, hb, -⟩ := eig_b hX S hH hR g hBu z hz hφ hz0
  obtain ⟨L, x, hx, hL, hP⟩ := RankOnePeriodOrder.exists_unit_proj_period_eq_t_pow_mul hD S hc hw δ
  have e := congrArg (pI (sgI E δ)) hb
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, pI_tB, hP] at e
  have e2 : W.tD p ^ S.d * pI (sgI E δ) z = W.tD p ^ (g + L) * (x * pI (sgI E δ) b) := by rw [e]; ring
  obtain ⟨h1, h2, h3⟩ := ExactPeriodOrder.ord_exact ExactPeriodOrder.deRham_t_ne_zero₂ RankOnePeriodOrder.not_isUnit_tD (hx.mul (hu.map _)) e2
  have hn : ((g : ℤ) + w δ).toNat = g + L - S.d := by omega
  rw [← RankOnePeriodOrder.inducedEmbedding_eq_of_compatible hδσ, ExactPeriodOrder.dvd_iff, ExactPeriodOrder.dvd_iff, hn]
  exact ⟨by omega, h2, h3⟩

end
end EigenperiodCoefficients
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ShiftOperatorEigenvector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

open RankOnePeriodData IdempotentShiftOperator

omit [FiniteDimensional ℚ_[p] E] in
theorem sOp_eig {g : ℕ} (Bv z : BmaxPlusWithCoefficients p (OE E)) (h : Bv * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) (n : ℕ) :
    (sOp Bv)^[n] z = (p : BmaxPlusWithCoefficients p (OE E)) ^ (n * g) * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sOp, map_mul, map_pow, map_natCast, mul_left_comm, h]; ring

omit [FiniteDimensional ℚ_[p] E] in
theorem fB_iterate_map_mul (n : ℕ) (x y : BmaxPlusWithCoefficients p (OE E)) :
    (fB (OE E))^[n] (x * y) = (fB (OE E))^[n] x * (fB (OE E))^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

omit [FiniteDimensional ℚ_[p] E] in
theorem fB_iterate_prime_pow (n m : ℕ) : (fB (OE E))^[n] ((p : BmaxPlusWithCoefficients p (OE E)) ^ m) = (p : BmaxPlusWithCoefficients p (OE E)) ^ m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, map_natCast]

omit [FiniteDimensional ℚ_[p] E] in
theorem coe_prod_integerRing {ι : Type} (s : Finset ι) (b : ι → OE E) : (((∏ j ∈ s, b j : OE E)) : Qp p) = ∏ j ∈ s, (b j : Qp p) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
  rfl

variable {ε : ZMod f → AinfWithCoefficients p (OE E)} [NeZero f]

theorem cl_a (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (hε : SemistableCompatibility.Eps E f ε) (b : ZMod f → OE E) (hβ : β * ∏ j, ((b j : OE E) : Qp p) ≠ 1) (g : ℕ)
    (z : BmaxPlusWithCoefficients p (OE E)) (hz : IsTwistedInvariantPeriod p H ψ g z)
    (hφ : (∑ j, rB p _ (ε j) * aB _ (b j)) * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z) : z = 0 := by
  have pf := phi_f hX S hH hR g z hz
  have H1 := sOp_eig _ z hφ f
  rw [sOp_iter, prod_B hε] at H1
  have e2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * (aB _ (S.e * ∏ j, b j - (p : OE E) ^ (S.k + f * S.d)) * z) = 0 := by
    rw [map_sub, map_mul, RankOnePeriodData.aB_p]
    linear_combination (-(aB _ (∏ j, b j))) * pf + (p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) * H1
  have hne : S.e * ∏ j, b j - (p : OE E) ^ (S.k + f * S.d) ≠ 0 := fun h => hβ (by
    have h2 : ((S.e * ∏ j, b j : OE E) : Qp p) = (((p : OE E) ^ (S.k + f * S.d) : OE E) : Qp p) :=
      congrArg Subtype.val (sub_eq_zero.1 h)
    have h4 : ((S.e * ∏ j, b j : OE E) : Qp p) = (S.e : Qp p) * ∏ j, ((b j : OE E) : Qp p) := by
      rw [← coe_prod_integerRing]; rfl
    have h5 : (((p : OE E) ^ (S.k + f * S.d) : OE E) : Qp p) = (p : Qp p) ^ (S.k + f * S.d) := by simp
    rw [h4, h5, S.he] at h2
    have h3 : ((p : Qp p)) ^ (S.k + f * S.d) ≠ 0 := pow_ne_zero _ G.natCast_p_ne_zero_algClosure
    exact mul_left_cancel₀ h3 (by linear_combination h2))
  have e3 := (isUnit_p_bmaxPlusWithCoefficients.pow (f * g)).mul_right_eq_zero.1 e2
  exact (RankOnePeriodDecomposition.aB_unit hne).mul_right_eq_zero.1 e3

end
end ShiftOperatorEigenvector
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace ShiftOperatorInvariance
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

open RankOnePeriodData IdempotentShiftOperator

theorem P_ne (S : Setup H ψ f β) : S.Pm 0 0 ≠ 0 := by
  intro h0
  have e := congrArg (pI (sgI E 1)) S.hPQ
  rw [h0, zero_mul, map_zero, map_pow, pI_tB] at e
  exact pow_ne_zero _ ExactPeriodOrder.deRham_t_ne_zero₂ e.symm

theorem y_ex (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) {w : Γ p → ℤ}
    (hw : ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) (g : ℕ) (hg : ∀ δ, 0 ≤ (g : ℤ) + w δ) :
    ∃ y, y ≠ 0 ∧ IsTwistedInvariantPeriod p H ψ g y := by
  by_cases hgd : S.d ≤ g
  · refine ⟨tB p _ ^ (g - S.d) * S.Pm 0 0, fun h0 => P_ne S (RankOnePeriodDecomposition.eq_zero_of_t_pow_mul_eq_zero₂ _ _ h0), fun h hh => ?_⟩
    rw [map_mul, map_pow]
    change _ * ((mσ _ h).B (tB p _) ^ _ * _) = _
    rw [W.σ_t]
    calc _ = (W.zB p _ (chi h) * tB p _) ^ (g - S.d) *
          (aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h (S.Pm 0 0)) := by ring
      _ = (W.zB p _ (chi h) * tB p _) ^ (g - S.d) * (W.zB p _ (chi h) ^ S.d * S.Pm 0 0) := by rw [S.hP h hh]
      _ = W.zB p _ (chi h) ^ (g - S.d + S.d) * (tB p _ ^ (g - S.d) * S.Pm 0 0) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hgd]
  · have hA := integers_isCoefficientRing E
    have hx : IsTwistedInvariant H (fun h => (RankOnePeriodScalar.rOne ψ h).val) S.d (fun _ : Fin 1 => S.Pm 0 0) :=
      (CharacterEigenbasisInvariant.invariant_rankOne_iff S.d _).2 S.hP
    have hdv : xiD p (OE E) ^ (S.d - g) ∣ io hA (S.Pm 0 0) :=
      EmbeddingwiseDivisibility.xi_pow_dvd_of_idempotent_mul _ _ fun σ => by
        obtain ⟨δ, hδ⟩ := TwistedPeriodCancellation.ex_cmp σ
        exact EmbeddingwiseDivisibility.xiD_pow_dvd_eS_mul_of_dvd σ _ _ (PeriodCoordinateOrder.pow_dvd_projection_of_hasIntegralEigenbasis hH hx δ σ hδ (fun _ => w δ) (CharacterEigenbasisInvariant.bdRPlusEigenbasis_of_character hw δ) _
          (fun s => by have := hg δ; omega) 0)
    have hαu : IsUnit S.α := IsUnit.of_mul_eq_one S.α' S.hαα
    obtain ⟨y, hy⟩ := CyclicIterateUnit.exists_eq_t_pow_mul_of_unit_eigenvalue hA (S.d - g) (S.Pm 0 0) S.α hαu (by rw [S.hα, mul_comm]) hdv
    refine ⟨y, fun h0 => P_ne S (by rw [hy, h0, mul_zero]), fun h hh => ?_⟩
    refine TwistedPeriodCancellation.unit_mul_t_pow_mul_cancel hA (RankOnePeriodDecomposition.isUnit_zB_chi h) (S.d - g) ?_
    have e := S.hP h hh
    rw [hy, map_mul, map_pow] at e
    change _ * ((mσ _ h).B (tB p _) ^ _ * _) = _ at e
    rw [W.σ_t] at e
    calc _ = aB _ ((ψ h : (OE E)ˣ) : OE E) * ((W.zB p _ (chi h) * tB p _) ^ (S.d - g) * gB _ h y) := by ring
      _ = W.zB p _ (chi h) ^ (S.d - g + g) * (tB p _ ^ (S.d - g) * y) := by
          rw [e, Nat.sub_add_cancel (by omega : g ≤ S.d)]
      _ = _ := by ring

variable {ε : ZMod f → AinfWithCoefficients p (OE E)} [NeZero f]

omit [FiniteDimensional ℚ_[p] E] in
theorem gB_sum_idempotent_mul_aB (hσε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) (b : ZMod f → OE E) (h : Γ p) (hh : h ∈ H) :
    gB _ h (∑ j, rB p _ (ε j) * aB _ (b j)) = ∑ j, rB p _ (ε j) * aB _ (b j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, FrobeniusFixedPeriods.galoisAction_coeff_eq]
  change (mσ _ h).B (rB p _ (ε j)) * _ = _
  rw [Mor.morphism_map_toBmax, hσε h hh j]

omit [FiniteDimensional ℚ_[p] E] in
theorem inv_s {g : ℕ} {Bv : BmaxPlusWithCoefficients p (OE E)} (hB : ∀ h ∈ H, gB _ h Bv = Bv) (x : BmaxPlusWithCoefficients p (OE E))
    (hx : IsTwistedInvariantPeriod p H ψ g x) : IsTwistedInvariantPeriod p H ψ g (sOp Bv x) := by
  intro h hh
  have e := congrArg (fB (p := p) (OE E)) (hx h hh)
  rw [map_mul, map_mul, map_pow, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_padicInt_scalar] at e
  rw [sOp, map_mul, hB h hh, show gB _ h (fB _ x) = fB _ (gB _ h x) from σB_φB h x]
  calc _ = Bv * (aB _ ((ψ h : (OE E)ˣ) : OE E) * fB _ (gB _ h x)) := by ring
    _ = _ := by rw [e]; ring

end
end ShiftOperatorInvariance
end PeriodModule
end
section

open PadicHodge PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace IdempotentShiftSum
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p}

open RankOnePeriodData IdempotentShiftOperator

theorem shift_sum {R : Type} [CommRing R] (c : R) (a : ℕ → R) (m : ℕ) (h : a (m + 1) = c ^ (m + 1) * a 0) :
    ∑ i ∈ Finset.range (m + 1), c ^ (m - i) * a (i + 1) = c * ∑ i ∈ Finset.range (m + 1), c ^ (m - i) * a i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, pow_zero, one_mul, h, Nat.sub_zero, mul_add,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [← mul_assoc, ← pow_succ', show m - (i + 1) + 1 = m - i by omega]
  · ring

variable {ε : ZMod f → AinfWithCoefficients p (OE E)} [NeZero f]

theorem cl_e (hX : EichlerShimuraIwahori.FixPhi p) (S : Setup H ψ f β) (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (hε : SemistableCompatibility.Eps E f ε) (hσε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) (b : ZMod f → OE E)
    (h1 : β * ∏ j, ((b j : OE E) : Qp p) = 1) (g : ℕ) (y : BmaxPlusWithCoefficients p (OE E)) (hy0 : y ≠ 0) (hy : IsTwistedInvariantPeriod p H ψ g y) :
    ∃ z, z ≠ 0 ∧ IsTwistedInvariantPeriod p H ψ g z ∧
      (∑ j, rB p _ (ε j) * aB _ (b j)) * fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z := by
  set Bv := ∑ j, rB p _ (ε j) * aB (p := p) _ (b j) with hBv
  have hBσ := ShiftOperatorInvariance.gB_sum_idempotent_mul_aB hσε b
  obtain ⟨j, hj⟩ : ∃ j, rB p _ (ε j) * y ≠ 0 := by
    by_contra hc0
    have hc : ∀ i, rB p _ (ε i) * y = 0 := fun i => not_not.1 fun h => hc0 ⟨i, h⟩
    apply hy0
    have hc1 : ∑ i, rB p _ (ε i) = 1 := (completeOrthogonalIdempotents_map hε).complete
    calc y = (∑ i, rB p _ (ε i)) * y := by rw [hc1, one_mul]
      _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => hc i
  set x0 := rB p _ (ε j) * y with hx0
  have hix0 : IsTwistedInvariantPeriod p H ψ g x0 := fun h hh => by
    rw [hx0, map_mul]
    change _ * ((mσ _ h).B (rB p _ (ε j)) * _) = _
    rw [Mor.morphism_map_toBmax, hσε h hh j]
    calc _ = rB p _ (ε j) * (aB _ ((ψ h : (OE E)ˣ) : OE E) * gB _ h y) := by ring
      _ = _ := by rw [hy h hh]; ring
  have hit : ∀ i, IsTwistedInvariantPeriod p H ψ g ((sOp Bv)^[i] x0) := fun i => by
    induction i with
    | zero => exact hix0
    | succ i ih => rw [Function.iterate_succ_apply']; exact ShiftOperatorInvariance.inv_s (fun h hh => hBσ h hh) _ ih
  have hbe : aB (p := p) _ (∏ j, b j) * aB _ S.e = (p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) := by
    rw [← map_mul, ← RankOnePeriodData.aB_p]
    congr 1
    apply Subtype.ext
    have h5 : (((p : OE E) ^ (S.k + f * S.d) : OE E) : Qp p) = (p : Qp p) ^ (S.k + f * S.d) := by simp
    show ((∏ j, b j : OE E) : Qp p) * (S.e : Qp p) = (((p : OE E) ^ (S.k + f * S.d) : OE E) : Qp p)
    rw [ShiftOperatorEigenvector.coe_prod_integerRing, S.he, h5]
    linear_combination (p : Qp p) ^ (S.k + f * S.d) * h1
  have pf := phi_f hX S hH hR g y hy
  have hTf : (sOp Bv)^[f] x0 = ((p : BmaxPlusWithCoefficients p (OE E)) ^ g) ^ f * x0 := by
    rw [sOp_iter, prod_B hε, hx0, ShiftOperatorEigenvector.fB_iterate_map_mul, fB_iterate_idempotent hε, ZMod.natCast_self, add_zero]
    refine (isUnit_p_bmaxPlusWithCoefficients.pow (S.k + f * S.d)).mul_left_cancel ?_
    rw [← pow_mul, mul_comm g f]
    linear_combination (aB _ (∏ j, b j) * rB p _ (ε j)) * pf
      + ((p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * rB p _ (ε j) * y) * hbe
  set c := (p : BmaxPlusWithCoefficients p (OE E)) ^ g with hc
  have hcu : IsUnit c := isUnit_p_bmaxPlusWithCoefficients.pow g
  set z := ∑ i ∈ Finset.range f, c ^ (f - 1 - i) * (sOp Bv)^[i] x0 with hz
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h0
    have e : rB p _ (ε j) * z = c ^ (f - 1 - 0) * x0 := by
      rw [hz, Finset.mul_sum, Finset.sum_eq_single 0]
      · have hid : rB p _ (ε j) * rB p _ (ε j) = rB p _ (ε j) := ((completeOrthogonalIdempotents_map hε).idem j).eq
        simp only [Function.iterate_zero, id]
        rw [hx0]
        linear_combination (c ^ (f - 1 - 0) * y) * hid
      · intro i hi hi0
        rw [sOp_iter, hx0, ShiftOperatorEigenvector.fB_iterate_map_mul, fB_iterate_idempotent hε]
        have hne : j ≠ j + (i : ZMod f) := fun h => hi0 (Nat.eq_zero_of_dvd_of_lt
          ((ZMod.natCast_eq_zero_iff i f).1 (by linear_combination -h)) (Finset.mem_range.1 hi))
        have ho : rB p _ (ε j) * rB p _ (ε (j + (i : ZMod f))) = 0 := (completeOrthogonalIdempotents_map hε).ortho hne
        linear_combination (c ^ (f - 1 - i) * (∏ l ∈ Finset.range i, (fB (OE E))^[l] Bv) *
          (fB (OE E))^[i] y) * ho
      · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos f)) h
    rw [h0, mul_zero] at e
    exact hj ((hcu.pow _).mul_right_eq_zero.1 e.symm)
  · intro h hh
    rw [hz, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hc, map_pow, map_natCast]
    have := hit i h hh
    linear_combination ((p : BmaxPlusWithCoefficients p (OE E)) ^ g) ^ (f - 1 - i) * this
  · change sOp Bv z = c * z
    have lin : sOp Bv z = ∑ i ∈ Finset.range f, c ^ (f - 1 - i) * (sOp Bv)^[i + 1] x0 := by
      rw [hz, sOp, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hc, map_pow, map_natCast, Function.iterate_succ_apply', sOp]
      ring
    have hf : f - 1 + 1 = f := Nat.sub_add_cancel (NeZero.pos f)
    rw [lin, hz, ← hf]
    exact shift_sum c (fun i => (sOp Bv)^[i] x0) (f - 1) (by simp only [Function.iterate_zero, id]; rw [hf, hTf])

end
end IdempotentShiftSum

theorem perChrE_of (p : ℕ) [Fact p.Prime] (hX : EichlerShimuraIwahori.FixPhi p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) : PerChrE p := by
  intro E _ H f g _ ε b ψ β w hB hH hRx hε hσε hb0 hc hFm hw
  obtain ⟨S⟩ := RankOnePeriodData.setup hX hD hH hRx.1 hB hc hFm hw
  have hBu := IdempotentShiftOperator.B_unit hε b hb0
  refine ⟨fun h1 z hz hφ => ShiftOperatorEigenvector.cl_a hX S hH hRx.1 hε b h1 g z hz hφ,
    fun z hz0 hz hφ => EigenperiodCoefficients.nzd hX S hH hRx.1 g hBu z hz0 hz hφ,
    fun h1 => ⟨fun z z' hz hz' hφ hφ' => EigenperiodCoefficients.cl_c hX S hH hRx.1 g hBu z z' hz hz' hφ hφ',
      fun z hz0 hz hφ δ σ hδσ => EigenperiodCoefficients.cl_d hX hD S hH hRx.1 hc hw g hBu z hz0 hz hφ δ σ hδσ,
      fun hg => ?_⟩⟩
  obtain ⟨y, hy0, hy⟩ := ShiftOperatorInvariance.y_ex S hH hw g hg
  exact IdempotentShiftSum.cl_e hX S hH hRx.1 hε hσε b h1 g y hy0 hy

end PeriodModule
end
