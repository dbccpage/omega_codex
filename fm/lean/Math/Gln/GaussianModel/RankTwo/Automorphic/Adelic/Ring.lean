import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.Foundations.Ideles.Adeles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Automorphic
open NumberField IsDedekindDomain Filter GaussianFoundations.Ideles RankTwoForms.Statement
variable {F : Type} [Field F] [NumberField F] {v w : Place F} {𝔪 𝔫 : Ideal (𝓞 F)}

@[simp] theorem arch_adeleAt (x) : arch (adeleAt v x) = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_zero

open Classical in
@[simp] theorem ev_adeleAt (x) : ev v (adeleAt v x) = x := Pi.single_eq_same (M := fun w : Place F => w.adicCompletion F) v x

open Classical in
@[simp] theorem ev_adeleAt_ne (h : w ≠ v) (x) : ev w (adeleAt v x) = 0 := Pi.single_eq_of_ne (M := fun w : Place F => w.adicCompletion F) h x

theorem adele_ext_at (v : Place F) {z z' : Adele F} (a : arch z = arch z') (b : ev v z = ev v z') (c : ∀ w ≠ v, ev w z = ev w z') : z = z' :=
  Adele.ext a fun w => (eq_or_ne w v).elim (· ▸ b) (c w)

@[simp] theorem adeleAt_zero : adeleAt v 0 = 0 := by apply adele_ext_at v <;> simp +contextual
theorem adeleAt_add (x y) : adeleAt v (x + y) = adeleAt v x + adeleAt v y := by apply adele_ext_at v <;> simp +contextual
theorem mul_adeleAt (z : Adele F) (x) : z * adeleAt v x = adeleAt v (ev v z * x) := by apply adele_ext_at v <;> simp +contextual

@[simp] theorem arch_atFin (u) : arch (atFin v u).1 = 1 := arch_eq_one_iff.2 fun _ => inf_atFin u
@[simp] theorem ev_atFin (u) : ev v (atFin v u).1 = u := by rw [← fin_eq_ev, fin_self]
@[simp] theorem ev_atFin_ne (h : w ≠ v) (u) : ev w (atFin v u).1 = 1 := by rw [← fin_eq_ev, fin_ne h]; rfl

def mkAdele (y : mixedEmbedding.mixedSpace F) (z : ∀ v : Place F, v.adicCompletion F) (h : ∀ᶠ v in cofinite, ‖z v‖ ≤ 1) : Adele F :=
  withArch y (0, ⟨z, h.mono fun _ => mem_integers.2⟩)

@[simp] theorem arch_mkAdele (y z h) : arch (mkAdele (F := F) y z h) = y := arch_withArch ..
@[simp] theorem ev_mkAdele (y z h) : ev v (mkAdele y z h) = z v := rfl

theorem exists_idele (z : ∀ v : Place F, v.adicCompletion F) (n : ∀ v, z v ≠ 0) (h : ∀ᶠ v in cofinite, ‖z v‖ = 1) :
    ∃ x : Idele F, arch x.1 = 1 ∧ ∀ v, ev v x.1 = z v :=
  ⟨.mkOfMulEqOne (mkAdele 1 z (h.mono fun _ => le_of_eq)) (mkAdele 1 (fun v => (z v)⁻¹) (h.mono fun _ h => by simp [h]))
    (by apply Adele.ext <;> simp [n]), by simp⟩

def absAt (v : Place F) (𝔫 : Ideal (𝓞 F)) : ℝ := (pnorm v : ℝ)⁻¹ ^ multiplicity v.asIdeal 𝔫

theorem strictAnti_inv_pnorm (v : Place F) : StrictAnti fun n : ℕ => (pnorm v : ℝ)⁻¹ ^ n :=
  pow_right_strictAnti₀ (inv_pos.2 (pnorm_pos v)) (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))

theorem absAt_pos (v : Place F) (𝔫) : 0 < absAt v 𝔫 := pow_pos (inv_pos.2 (pnorm_pos v)) _
theorem absAt_le_one (v : Place F) (𝔫) : absAt v 𝔫 ≤ 1 := (strictAnti_inv_pnorm v).antitone (Nat.zero_le _)
theorem absAt_eq_one (h : ¬v.asIdeal ∣ 𝔫) : absAt v 𝔫 = 1 := by simp [absAt, multiplicity_eq_zero_of_not_dvd h]
@[simp] theorem absAt_top : absAt v ⊤ = 1 := absAt_eq_one (by simpa using v.prime.not_dvd_one)

theorem absAt_le_pow (h : 𝔫 ≠ ⊥) {n : ℕ} : absAt v 𝔫 ≤ (pnorm v : ℝ)⁻¹ ^ n ↔ v.asIdeal ^ n ∣ 𝔫 :=
  (strictAnti_inv_pnorm v).le_iff_ge.trans (FiniteMultiplicity.of_prime_left v.prime h).pow_dvd_iff_le_multiplicity.symm

theorem absAt_eq_one_iff (h : 𝔫 ≠ ⊥) : absAt v 𝔫 = 1 ↔ ¬v.asIdeal ∣ 𝔫 :=
  ((strictAnti_inv_pnorm v).injective.eq_iff (b := 0)).trans (multiplicity_eq_zero (.of_prime_left v.prime h))

theorem eventually_absAt (𝔫 : Ideal (𝓞 F)) : ∀ᶠ v in cofinite, absAt v 𝔫 = 1 := by
  obtain rfl | h := eq_or_ne 𝔫 0
  · exact .of_forall fun v => by rw [absAt, multiplicity, emultiplicity_zero_right]; simp
  · exact mem_of_superset (Ideal.finite_factors h).compl_mem_cofinite fun _ => absAt_eq_one

theorem absAt_mul (m : 𝔪 ≠ ⊥) (n : 𝔫 ≠ ⊥) : absAt v (𝔪 * 𝔫) = absAt v 𝔪 * absAt v 𝔫 := by
  rw [absAt, multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero m n)), pow_add]; rfl

theorem absAt_span {a : 𝓞 F} (h : a ≠ 0) : absAt v (.span {a}) = ‖algebraMap F (v.adicCompletion F) a‖ := by
  rw [norm_eq_zpow (((valued_algebraMap v _).trans (v.valuation_of_algebraMap a)).trans (v.intValuation_eq_exp_neg_multiplicity h))]
  simp [absAt]

theorem norm_le_absAt {a : 𝓞 F} (h : a ∈ 𝔫) : ‖algebraMap F (v.adicCompletion F) a‖ ≤ absAt v 𝔫 :=
  (norm_le_pow_iff ..).2 (Ideal.le_of_dvd (pow_multiplicity_dvd ..) h)

theorem mem_iff_absAt (h : 𝔫 ≠ ⊥) {a : 𝓞 F} : a ∈ 𝔫 ↔ ∀ v : Place F, ‖algebraMap F (v.adicCompletion F) a‖ ≤ absAt v 𝔫 := by
  conv_lhs => rw [← Ideal.iInf_maxPowDividing_eq h]
  simp only [Ideal.mem_iInf, absAt, norm_le_pow_iff, HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity h]

theorem exists_norm_eq_absAt (v : Place F) (h : 𝔫 ≠ ⊥) : ∃ a ∈ 𝔫, ‖algebraMap F (v.adicCompletion F) a‖ = absAt v 𝔫 := by
  obtain ⟨a, m, n⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2
    ((FiniteMultiplicity.of_prime_left v.prime h).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)))
  refine ⟨a, m, (norm_le_absAt m).antisymm ?_⟩
  rw [← absAt_span (by rintro rfl; simp at n)]
  exact (strictAnti_inv_pnorm v).antitone (not_lt.1 fun l => n (Ideal.dvd_span_singleton.1 (pow_dvd_of_le_multiplicity l)))

theorem inCompletion_iff (h : 𝔫 ≠ ⊥) {z : Adele F} : InCompletion 𝔫 z ↔ arch z = 0 ∧ ∀ v, ‖ev v z‖ ≤ absAt v 𝔫 := by
  refine and_congr (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.symm (forall_congr' fun v => ?_)
  have (a : 𝓞 F) : Valued.v (z.2 v) ≤ v.intValuation a ↔ ‖ev v z‖ ≤ ‖algebraMap F (v.adicCompletion F) a‖ := by
    rw [Valued.toNormedField.norm_le_iff, valued_algebraMap, ← v.valuation_of_algebraMap (K := F)]; rfl
  obtain ⟨a, m, e⟩ := exists_norm_eq_absAt v h
  simp only [this]
  exact ⟨fun ⟨_, m, l⟩ => l.trans (norm_le_absAt m), fun l => ⟨a, m, e ▸ l⟩⟩

theorem exists_nat_mul_le {ι : Type} [Finite ι] (z : ι → Adele F) (h : 𝔫 ≠ ⊥) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i v, ‖(N : v.adicCompletion F)‖ * ‖ev v (z i)‖ ≤ absAt v 𝔫 := by
  cases nonempty_fintype ι
  choose N n m using fun i => exists_nat_mul_integral (z i)
  refine ⟨𝔫.absNorm * ∏ i, N i, by simp [Finset.prod_eq_zero_iff, n, Ideal.absNorm_eq_zero_iff, h], fun i v => ?_⟩
  have a : ‖(N i : v.adicCompletion F)‖ * ‖ev v (z i)‖ ≤ 1 := by simpa using m i v
  grw [Nat.cast_mul, norm_mul, norm_nat_le_of_dvd v (Finset.dvd_prod_of_mem N (Finset.mem_univ i)), mul_assoc, a]
  simpa using norm_le_absAt (v := v) 𝔫.absNorm_mem

theorem exists_sub_le_absAt (z : Adele F) (h : 𝔫 ≠ ⊥) : ∃ a : F, ∀ v, ‖ev v z - algebraMap F _ a‖ ≤ absAt v 𝔫 := by
  obtain ⟨a, m⟩ := exists_add_integral z
  obtain ⟨b, l⟩ := exists_int_congr m (mt Ideal.absNorm_eq_zero_iff.1 h)
  refine ⟨b - a, fun v => le_trans ?_ (norm_le_absAt 𝔫.absNorm_mem)⟩
  rw [map_sub, sub_sub_eq_add_sub]
  simpa only [map_add, ev_algebraMap, map_natCast] using l v

end Automorphic
