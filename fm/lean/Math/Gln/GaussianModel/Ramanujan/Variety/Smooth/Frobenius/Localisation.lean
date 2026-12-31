import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FFinite

noncomputable section
namespace RamanujanBound
open Finset
variable {R S : Type*} [CommRing R] [CommRing S] {Q p : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → R} {s : R}

def basisOfBijective [Algebra R S] {e : ι → S} (h : Function.Bijective fun c : ι → R => ∑ i, algebraMap R S (c i) * e i) : Module.Basis ι R S :=
  .ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination R e) (by convert h; simp [Fintype.linearCombination_apply, Algebra.smul_def])).symm

private theorem flat_of_bijective (f : R →+* S) {e : ι → S} (h : Function.Bijective fun c : ι → R => ∑ i, f (c i) * e i) : f.Flat :=
  let _ := f.toAlgebra
  have := Module.Free.of_basis (basisOfBijective (R := R) h)
  inferInstanceAs (Module.Flat R S)

private theorem card_of_bijective [Nontrivial R] (f : R →+* S) {e : ι → S} {e' : κ → S} (h : Function.Bijective fun c : ι → R => ∑ i, f (c i) * e i)
    (h' : Function.Bijective fun c : κ → R => ∑ i, f (c i) * e' i) : Fintype.card ι = Fintype.card κ :=
  let _ := f.toAlgebra
  Fintype.card_congr ((basisOfBijective (R := R) h).indexEquiv (basisOfBijective h'))

theorem IsFrobBasis.flat [AddPow R Q] (h : IsFrobBasis Q e) : (AddPow.hom R Q).Flat := flat_of_bijective _ h

theorem IsFrobBasis.card_eq [AddPow R Q] [Nontrivial R] {e' : κ → R} (h : IsFrobBasis Q e) (h' : IsFrobBasis Q e') :
    Fintype.card ι = Fintype.card κ := card_of_bijective (AddPow.hom R Q) h h'

private theorem bijective_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) {e : ι → S} {e' : κ → T}
    (h : Function.Bijective fun c : ι → R => ∑ i, f (c i) * e i) (h' : Function.Bijective fun c : κ → S => ∑ i, g (c i) * e' i) :
    Function.Bijective fun c : κ × ι → R => ∑ i, g.comp f (c i) * (g (e i.2) * e' i.1) := by
  convert h'.comp (h.comp_left.comp (Equiv.curry κ ι R).bijective)
  simp [Fintype.sum_prod_type, sum_mul, mul_assoc]

theorem IsFrobBasis.card_eq_of_finite [AddPow R Q] [AddPow S Q] [Algebra R S] [Module.Free R S] [Module.Finite R S] [Nontrivial S] {e' : κ → S}
    (h : IsFrobBasis Q e) (h' : IsFrobBasis Q e') : Fintype.card ι = Fintype.card κ := by
  have := (algebraMap R S).domain_nontrivial
  let b := Module.Free.chooseBasis R S
  have B : Function.Bijective fun c : _ → R => ∑ i, algebraMap R S (c i) * b i := by
    convert b.equivFun.symm.bijective; simp [Algebra.smul_def]
  have H := bijective_comp (AddPow.hom R Q) _ h B
  rw [show (algebraMap R S).comp (AddPow.hom R Q) = (AddPow.hom S Q).comp (algebraMap R S) by ext; simp] at H
  have := card_of_bijective _ H (bijective_comp _ (AddPow.hom S Q) B h')
  rw [Fintype.card_prod, Fintype.card_prod, mul_comm] at this
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos this

theorem IsPBasis.isReduced [DecidableEq ι] [hp : Fact p.Prime] (h : IsPBasis p e) : IsReduced R :=
  (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun a z => congrFun (h.1 (a₁ := fun _ => a) (a₂ := 0) (by simp [z, hp.out.ne_zero])) 0

variable [Algebra R S] (T : Submonoid R) [IsLocalization T S]

theorem exists_frobComb [AddPow R Q] {c : ι → S} {a : R} (h : ∑ i, c i ^ Q * algebraMap R S (e i) = algebraMap R S a) :
    ∃ t ∈ T, ∃ d : ι → R, (∀ i, algebraMap R S (d i) = algebraMap R S t * c i) ∧ ∑ i, d i ^ Q * e i = t ^ Q * a := by
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite T c
  choose d hd using ht
  simp only [Algebra.smul_def] at hd
  obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := T) (S := S) (x := ∑ i, d i ^ Q * e i) (y := t ^ Q * a)
    (by simp [hd, ← h, mul_sum, mul_pow, mul_assoc])
  refine ⟨u * t, T.mul_mem u.2 t.2, fun i => u * d i, by simp [hd, mul_assoc], ?_⟩
  simp only [mul_pow, mul_assoc, ← mul_sum]
  rw [← pow_sub_one_mul (AddPow.ne_zero R) u.1, mul_assoc, hu, mul_assoc]

include T in
theorem isFrobBasis_localization [AddPow R Q] [AddPow S Q] (ind : ∀ c : ι → R, ∑ i, c i ^ Q * e i = 0 → ∀ i, algebraMap R S (c i) = 0)
    (span : ∀ a, ∃ c : ι → S, ∑ i, c i ^ Q * algebraMap R S (e i) = algebraMap R S a) : IsFrobBasis Q fun i => algebraMap R S (e i) := by
  refine isFrobBasis_iff.2 ⟨fun c h => funext fun i => ?_, fun z => ?_⟩
  · obtain ⟨t, ht, d, hd, H⟩ := exists_frobComb T (h.trans (map_zero _).symm)
    exact (IsLocalization.map_units S ⟨t, ht⟩).mul_right_eq_zero.1 (hd i ▸ ind d (by simpa using H) i)
  · obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj T z
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S t).exists_left_inv
    obtain ⟨c, hc⟩ := span (a * t ^ (Q - 1))
    refine ⟨fun i => u * c i, ?_⟩
    simp only [mul_pow, mul_assoc, ← mul_sum, hc, map_mul, map_pow, ← ht, mul_pow_sub_one (AddPow.ne_zero R)]
    rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

include T in
theorem FrobDual.localization [AddPow R Q] [AddPow S Q] (D : FrobDual Q e s) (h : IsUnit (algebraMap R S s)) :
    IsFrobBasis Q fun i => algebraMap R S (e i) := by
  refine isFrobBasis_localization T (fun c z i => h.mul_left_eq_zero.1 (by rw [← map_mul, ← D.θ_sum, z]; simp)) fun a => ?_
  obtain ⟨u, hu⟩ := h.exists_left_inv
  refine ⟨fun i => u * algebraMap R S (D.θ i a), ?_⟩
  simp only [mul_pow, mul_assoc, ← mul_sum, ← map_pow, ← map_mul, ← map_sum, D.sum_θ]
  rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]

include T in
theorem IsFrobBasis.localization [AddPow R Q] [AddPow S Q] (h : IsFrobBasis Q e) : IsFrobBasis Q fun i => algebraMap R S (e i) :=
  h.dual.some.localization T (by simp)

variable [Fact p.Prime] [CharDvd R p]

include T in
theorem IsPBasis.localization [DecidableEq ι] (h : IsPBasis p e) : IsPBasis p fun i => algebraMap R S (e i) := by
  have := CharDvd.map p (algebraMap R S)
  simpa only [map_smallMonomial] using IsFrobBasis.localization (S := S) T h

theorem IsFrobBasis.exists_dual [IsNoetherianRing R] [F : FFinite R p] (h : IsFrobBasis p fun i => algebraMap R S (e i)) :
    ∃ s ∈ T, Nonempty (FrobDual p e s) := by
  have := CharDvd.map p (algebraMap R S)
  obtain ⟨ind, span⟩ := isFrobBasis_iff.1 h
  obtain ⟨s, hs, ker⟩ : ∃ s ∈ T, ∀ c, frobComb p e c = 0 → s • c = 0 := by
    obtain ⟨n, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (frobComb p e).ker)
    have (j : Fin n × ι) : ∃ t : T, t * c j.1 j.2 = 0 := by
      refine (IsLocalization.map_eq_zero_iff T S _).1 (congrFun (ind (fun i => algebraMap R S (c j.1 i)) ?_) _)
      simpa using congrArg (algebraMap R S) (hc.le (Submodule.subset_span ⟨j.1, rfl⟩))
    choose t ht using this
    refine ⟨∏ j, t j, prod_mem fun j _ => (t j).2, hc.ge.trans (Submodule.span_le (p := (LinearMap.lsmul R (ι → R) (∏ j, (t j : R))).ker) |>.2 ?_)⟩
    rintro _ ⟨j, rfl⟩
    exact funext fun i => eq_zero_of_zero_dvd (ht (j, i) ▸ mul_dvd_mul_right (dvd_prod_of_mem (fun j => (t j : R)) (mem_univ (j, i))) _)
  obtain ⟨t, ht, coker⟩ : ∃ t ∈ T, ∀ a, ∃ c, frobComb p e c = t ^ p * a := by
    obtain ⟨n, g, hg⟩ := F.out
    choose t ht d _ hd using fun j => exists_frobComb T (span (algebraMap R S (g j))).choose_spec
    choose u hu using fun j => dvd_prod_of_mem t (mem_univ j)
    refine ⟨∏ j, t j, prod_mem fun j _ => ht j, fun a => ?_⟩
    obtain ⟨c, rfl⟩ := hg a
    refine ⟨∑ j, (u j * c j) • d j, ?_⟩
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_smulₛₗ, frobComb_apply, hd, hu j]; simp only [AddPow.hom_apply, smul_eq_mul]; ring
  refine ⟨_, T.mul_mem (T.mul_mem ht hs) (T.mul_mem ht hs), FrobDual.of_killed (fun c z i => ?_) fun a => ?_⟩
  · rw [mul_assoc, show s * c i = 0 from congrFun (ker c z) i, mul_zero]
  · obtain ⟨c, hc⟩ := coker a
    exact ⟨s • c, by rw [← frobComb_apply, map_smulₛₗ, hc]; simp only [AddPow.hom_apply, smul_eq_mul]; ring⟩

theorem IsPBasis.exists_dual [DecidableEq ι] [IsNoetherianRing R] [FFinite R p] (h : IsPBasis p fun i => algebraMap R S (e i)) :
    ∃ s ∈ T, ∀ n, Nonempty (FrobDual (p ^ n) (smallMonomial (Q := p ^ n) e) s) := by
  obtain ⟨s, hs, ⟨D⟩⟩ := IsFrobBasis.exists_dual (S := S) (p := p) (e := ratioMonomial (Q := p) e 1) T (by simpa [map_smallMonomial] using h)
  exact ⟨s ^ 2, pow_mem hs 2, by simpa using D.iterate⟩

end RamanujanBound
