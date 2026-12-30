import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.Defs

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Alpha

variable {p : ℕ} [Fact p.Prime]

theorem p_pow (c : PerfectTestObject p) (k n : ℕ) : (p : AA c k n) ^ n = 0 := by
  rw [← map_natCast (AA.mk c k n), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

theorem map_eq_val {S : Type} [CommRing S] {n : ℕ} (h : (p : S) ^ n = 0) (ρ : ℤ_[p] →+* S) (a : ℤ_[p]) :
    ρ a = ((PadicInt.toZModPow n a).val : S) := by
  have : a - ((PadicInt.toZModPow n a).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  obtain ⟨b, hb⟩ := this
  rw [← sub_eq_zero, ← map_natCast ρ, ← map_sub, hb, map_mul, map_pow, map_natCast, h, zero_mul]

def twR (c : PerfectTestObject p) (g : Γ p) (k n : ℕ) : AA (c.tw g) k n →+* AA c k n where
  toFun := AA.tw g c k n
  map_one' := (congrArg (AA.tw g c k n) (map_one (AA.mk (c.tw g) k n)).symm).trans ((AA.tw_mk g c k n _).trans (map_one _))
  map_mul' _ _ := rfl
  map_zero' := map_zero _
  map_add' := map_add _

theorem twistRingHom_apply (c : PerfectTestObject p) (g : Γ p) (k n : ℕ) (x) : twR c g k n x = AA.tw g c k n x := rfl

theorem map_mem {Γ A B : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing B] (S : Setting p Γ A) (φ : A →+* B) (I : Ideal B)
    (hI : ∀ x ∈ S.I, φ x ∈ I) {k n : ℕ} {a : A} (h : a ∈ S.J k n) : φ a ∈ I ^ k ⊔ Ideal.span {(p : B) ^ n} := by
  have : S.J k n ≤ (I ^ k ⊔ Ideal.span {(p : B) ^ n}).comap φ := by
    refine sup_le (le_trans ?_ (Ideal.comap_mono le_sup_left)) ?_
    · exact (Ideal.pow_right_mono (J := I.comap φ) hI k).trans (Ideal.le_comap_pow _ k)
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, map_natCast]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  exact this h

theorem SA_I : (AinfSetting p).I = RingHom.ker (θ p) := rfl

theorem mk_eq_zero (c : PerfectTestObject p) {k n : ℕ} {y : WittVector p c.T} (h : y ∈ WittIdealKerThetaPowSupPPow c k n) : AA.mk c k n y = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 h

theorem alg_eq_zero (c : PerfectTestObject p) {k n : ℕ} {a : Ainf p} (h : a ∈ (AinfSetting p).J k n) : algebraMap (Ainf p) (AA c k n) a = 0 := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
  refine mk_eq_zero c ?_
  rw [WittIdealKerThetaPowSupPPow]
  refine map_mem (AinfSetting p) _ _ (fun x hx => ?_) h
  rw [SA_I, RingHom.mem_ker] at hx
  rw [RingHom.mem_ker, ← RingHom.comp_apply, ← c.ho, RingHom.comp_apply, hx, map_zero]

theorem smul_periodQuotient_eq_zero_of_mem (c : PerfectTestObject p) {k n : ℕ} {a : Ainf p} (h : a ∈ (AinfSetting p).J k n) (y : AA c k n) : a • y = 0 := by
  rw [Algebra.smul_def, alg_eq_zero c h, zero_mul]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Alpha
