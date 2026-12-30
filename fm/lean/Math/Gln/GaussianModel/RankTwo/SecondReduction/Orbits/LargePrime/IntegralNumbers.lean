import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Defs
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem intEmb_injective : Function.Injective intEmb := datum.emb.injective.comp NumberField.RingOfIntegers.coe_injective

theorem powers_intEmb (p : RayPrime) (a : FldInt) : Powers (W.Integral (W.primes.div p)) (intEmb a) := .of_isIntegral (a.2.map datum.emb.toIntAlgHom)

theorem div_above_ne {p : RayPrime} {z} (m : (W.primes.div p).1 z ≠ 0) : ((W.wide datum.datumEmbedding).div (some p.above)).1 z ≠ 0 := right_ne_zero_of_mul m

theorem powers_inv_of_notMem {p : RayPrime} {a : FldInt} (h : a ∉ p.asIdeal) : Powers (W.Integral (W.primes.div p)) (intEmb a)⁻¹ := .of_size fun z m => by
  refine (W.abs_le_exp ..).1 ?_ (inv_ne_zero fun e => h (by simp_all [intEmb]))
  rw [show intEmb a = datum.datumEmbedding a from rfl, ← map_inv₀, AllFields.abs_le_iff (h := div_above_ne m), Spot.abs, map_inv₀, zero_div, Real.exp_zero]
  exact (inv_eq_one.2 ((NumberField.FinitePlace.norm_embedding ..).symm.trans ((NumberField.FinitePlace.norm_eq_one_iff_notMem (K := Fld) ..).2 h))).le

theorem powers_inv_intEmb {p : RayPrime} [p.Principal] {a : FldInt} (h : ¬p.gen ∣ a) : Powers (W.Integral (W.primes.div p)) (intEmb a)⁻¹ :=
  powers_inv_of_notMem (p.mem_iff_dvd.not.2 h)

theorem exists_gen_mul (p : RayPrime) : ∃ u ∉ p.asIdeal, p.gen * u = p.1 * p.nu := by
  obtain ⟨u, e⟩ := p.dvd_mul_nu.2 (p.natCast_mem.2 dvd_rfl)
  have : (p.1 : ℝ)⁻¹ * 1 = (p.1 : ℝ)⁻¹ * ‖p.toPadic u‖ := by simpa using congr(‖p.toPadic ($e : FldInt)‖)
  exact ⟨u, p.notMem_iff_norm.2 (mul_left_cancel₀ (by simp [p.2.ne_zero]) this.symm), e.symm⟩

theorem intEmb_gen_ne_zero (p : RayPrime) : intEmb p.gen ≠ 0 := by simp [intEmb]

theorem powers_gen_div (p : RayPrime) : Powers (W.Integral (W.primes.div p)) (intEmb p.gen / p.1) ∧ Powers (W.Integral (W.primes.div p)) (p.1 / intEmb p.gen) := by
  obtain ⟨u, n, e⟩ := exists_gen_mul p
  have : intEmb p.gen / p.1 = intEmb p.nu / intEmb u :=
    (div_eq_div_iff (by simp [p.2.ne_zero]) fun z => n (by simp_all [intEmb])).2 (by simpa [mul_comm] using congr(intEmb $e))
  rw [← inv_div (intEmb p.gen), this, inv_div]
  exact ⟨(powers_intEmb p _).mul (powers_inv_of_notMem n), (powers_intEmb p u).mul (powers_inv_of_notMem p.nu_notMem)⟩

theorem powers_fermat (p : RayPrime) (a : FldInt) : Powers (W.Integral (W.primes.div p)) ((intEmb a ^ p.1 - intEmb a) / p.1) := by
  obtain ⟨r, e⟩ : p.gen ∣ (a ^ p.1 - a) * p.nu := p.dvd_mul_nu.2 (p.mem_ideal.2 (by simp))
  rw [← map_pow, ← map_sub, ← mul_inv_cancel_right₀ (b := intEmb p.nu) (by simp [intEmb]) (intEmb (_ - _)), ← map_mul, e, map_mul, mul_assoc, mul_div_right_comm]
  exact (powers_gen_div p).1.mul ((powers_intEmb p r).mul (powers_inv_of_notMem p.nu_notMem))

theorem powers_inv_nat {p : RayPrime} {n : ℕ} (h : ¬p.1 ∣ n) : Powers (W.Integral (W.primes.div p)) (n : Qbar)⁻¹ := by
  simpa using powers_inv_of_notMem (W := W) (p.natCast_mem.not.2 h)

theorem powers_inv_int {p : RayPrime} {n : ℤ} (h : ¬(p.1 : ℤ) ∣ n) : Powers (W.Integral (W.primes.div p)) (n : Qbar)⁻¹ := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using powers_inv_nat (W := W) (mod_cast h)
  · simpa using (powers_inv_nat (W := W) (p := p) (n := n) (by simpa [Int.natCast_dvd_natCast] using h)).neg

theorem integral_int_at (p : RayPrime) {k : τ → ℤ} {n : τ → ℕ} {B : ℕ} (s : Short n) (h : ∀ᶠ i in τ.𝒰, |k i| ≤ B ^ n i) :
    W.Integral (W.primes.div p) fun i => k i := by
  obtain ⟨c, s⟩ := s
  refine AllFields.integral_of_isIntegral Fact.out (.int (C := c * B) ((h.and s).mono fun i h => ?_)) (.of_forall fun _ => isIntegral_intCast _)
  calc |(k i : ℝ)| ≤ (B : ℝ) ^ n i := mod_cast h.1
    _ ≤ Real.exp B ^ (c * τ.N i) := (pow_le_pow_left₀ B.cast_nonneg (by linarith [Real.add_one_le_exp B]) _).trans (pow_le_pow_right₀ (Real.one_le_exp B.cast_nonneg) h.2)
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

variable [Sheaves L] [Places L] (F : Far W) {a : F.I → Qbar}

theorem mem_integers_iff_eventually_powers_integral : a ∈ F.integralSequences ↔ ∀ᶠ i in F.𝒰, Powers (W.Integral (W.primes.div (F.p i))) (a i) := .rfl

theorem isIntegral_mem (h : ∀ᶠ i in F.𝒰, IsIntegral ℤ (a i)) : a ∈ F.integralSequences := h.mono fun _ => .of_isIntegral

theorem int_mem (n : F.I → ℤ) : (fun i => (n i : Qbar)) ∈ F.integralSequences := Eventually.of_forall fun _ => .int _

theorem intEmb_mem (n : F.I → FldInt) : (fun i => intEmb (n i)) ∈ F.integralSequences := Eventually.of_forall fun _ => powers_intEmb ..

theorem gen_mem : (fun i => intEmb (F.p i).gen) ∈ F.integralSequences := F.intEmb_mem _

theorem gen_div_mem : (fun i => intEmb (F.p i).gen / (F.q i : ℕ)) ∈ F.integralSequences := Eventually.of_forall fun _ => (powers_gen_div _).1

theorem div_gen_mem : (fun i => (F.q i : ℕ) / intEmb (F.p i).gen) ∈ F.integralSequences := Eventually.of_forall fun _ => (powers_gen_div _).2

theorem nat_mem (n : F.I → ℕ) : (fun i => (n i : Qbar)) ∈ F.integralSequences := Eventually.of_forall fun _ => .nat _

theorem inv_mem {n : F.I → ℤ} (h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ n i) : (fun i => (n i : Qbar)⁻¹) ∈ F.integralSequences := h.mono fun _ => powers_inv_int

theorem eventually_not_dvd {n : ℤ} (h : n ≠ 0) : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ n :=
  (F.tendsto.eventually_gt_atTop n.natAbs).mono fun _ l d => l.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 h) (Int.natCast_dvd.1 d))

theorem mem_of_mul {n : ℤ} (z : n ≠ 0) (h : ∀ i, IsIntegral ℤ (n * a i)) : a ∈ F.integralSequences := by
  convert mul_mem (F.inv_mem (F.eventually_not_dvd z)) (F.isIntegral_mem (.of_forall h)) using 1
  ext i; simp [z]

omit [Sheaves L] [Places L] [World L] in
theorem exists_multiple (α : Qbar) : ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ (n * α) := by
  simpa using ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic α)).exists_integral_multiple

theorem const_mem (α : Qbar) : (fun _ => α) ∈ F.integralSequences := let ⟨_, z, h⟩ := exists_multiple α; F.mem_of_mul z fun _ => h

def Solves (a α : F.I → Qbar) : Prop := a ∈ F.integralSequences ∧ (fun i => (a i ^ (F.q i : ℕ) - a i - α i) / (F.q i : ℕ)) ∈ F.integralSequences

namespace Solves
variable {F} {b α β : F.I → Qbar}

theorem exists_eq (h : F.Solves a α) : ∃ r ∈ F.integralSequences, ∀ i, a i ^ (F.q i : ℕ) - a i = α i + (F.q i : ℕ) * r i :=
  ⟨_, h.2, fun i => by have : ((F.q i : ℕ) : Qbar) ≠ 0 := by simp
                       field_simp; ring⟩

theorem add (h : F.Solves a α) (k : F.Solves b β) : F.Solves (a + b) (α + β) := by
  refine ⟨add_mem h.1 k.1, F.mem_integers_iff_eventually_powers_integral.2 ?_⟩
  filter_upwards [F.mem_integers_iff_eventually_powers_integral.1 h.1, F.mem_integers_iff_eventually_powers_integral.1 k.1, F.mem_integers_iff_eventually_powers_integral.1 h.2, F.mem_integers_iff_eventually_powers_integral.1 k.2] with i x y u v
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq (R := (powerRing (W.Integral (W.primes.div (F.p i)))).comap C) (F.prime_q i) ⟨_, x.mem⟩ ⟨_, y.mem⟩
  replace e := congrArg Subtype.val e
  push_cast at e
  convert (u.add v).add ((x.mul y).mul (C_mem_powerRing.1 r.2)) using 1
  have : ((F.q i : ℕ) : Qbar) ≠ 0 := by simp
  simp only [Pi.add_apply, e]; field_simp; ring

theorem mul (h : F.Solves b 0) (k : F.Solves a α) : F.Solves (b * a) (b * α) := by
  refine ⟨mul_mem h.1 k.1, F.mem_integers_iff_eventually_powers_integral.2 ?_⟩
  filter_upwards [F.mem_integers_iff_eventually_powers_integral.1 h.1, F.mem_integers_iff_eventually_powers_integral.1 k.1, F.mem_integers_iff_eventually_powers_integral.1 h.2, F.mem_integers_iff_eventually_powers_integral.1 k.2] with i x y u v
  convert (u.mul (C_mem_powerRing.1 (C_pow (a := a i) ▸ pow_mem y.mem (F.q i : ℕ)))).add (x.mul v) using 1
  simp only [Pi.mul_apply, Pi.zero_apply]; ring

theorem fld (n : F.I → FldInt) : F.Solves (fun i => intEmb (n i)) 0 :=
  ⟨F.intEmb_mem n, Eventually.of_forall fun i => by simpa only [Pi.zero_apply, sub_zero] using! powers_fermat (F.p i) (n i)⟩

theorem int (n : F.I → ℤ) : F.Solves (fun i => n i) 0 := by simpa using fld (F := F) (n ·)

theorem inv {n : F.I → ℤ} (h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ n i) : F.Solves (fun i => (n i : Qbar)⁻¹) 0 := by
  refine ⟨F.inv_mem h, F.mem_integers_iff_eventually_powers_integral.2 ?_⟩
  filter_upwards [h, F.mem_integers_iff_eventually_powers_integral.1 (int (F := F) n).2] with i h u
  convert (u.mul (C_mem_powerRing.1 (C_pow (a := (n i : Qbar)⁻¹) ▸ pow_mem (powers_inv_int h).mem (F.q i + 1 : ℕ)))).neg using 1
  have : (n i : Qbar) ≠ 0 := fun e => h (by simp [Int.cast_eq_zero.1 e])
  simp only [Pi.zero_apply, inv_pow]; field_simp; ring

theorem emb (r : Fld) : F.Solves (fun _ => datum.emb r) 0 := by
  obtain ⟨n, z, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Fld).2 (Algebra.IsAlgebraic.isAlgebraic r)).exists_integral_multiple
  convert (inv (F.eventually_not_dvd z)).mul (show F.Solves (fun _ => datum.emb (n • r)) 0 from fld fun _ => ⟨_, h⟩) using 1 <;> ext <;> simp [z]

theorem sub (h : F.Solves a α) (k : F.Solves b β) : F.Solves (a - b) (α - β) := by
  convert h.add ((int fun _ => -1).mul k) using 1 <;> ext <;> simp [sub_eq_add_neg]

end Solves

theorem solves_origin (α : Qbar) : F.Solves (F.origin α) fun _ => α := by
  let := datum.emb.toAlgebra
  induction (Module.Basis.ofVectorSpace Fld Qbar).mem_span α using Submodule.span_induction with
  | zero => simpa using! Solves.int (F := F) 0
  | add _ _ _ _ h k => simpa using! h.add k
  | smul r x _ h => exact (show F.origin (r • x) = _ from funext (F.origin_mul r x)) ▸ (Solves.emb r).mul h
  | mem _ h =>
    obtain ⟨e, rfl⟩ := h
    have k (i) : F.origin (Module.Basis.ofVectorSpace Fld Qbar e) i ^ (F.q i : ℕ) - F.origin (Module.Basis.ofVectorSpace Fld Qbar e) i = e.1 := by
      rw [origin, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]
      refine Classical.epsilon_spec (p := fun z : Qbar => z ^ (F.q i : ℕ) - z = e.1) ?_
      obtain ⟨z, h⟩ := IsAlgClosed.eval_surjective (p := (X ^ (F.q i : ℕ) - X : Qbar[X]))
        (by rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ (F.prime_q i).one_lt]; simp) e.1
      exact ⟨z, .trans (show _ = eval z (X ^ (F.q i : ℕ) - X : Qbar[X]) by simp) h⟩
    generalize F.origin _ = z at k
    obtain ⟨n, o, h⟩ := exists_multiple e.1
    refine ⟨F.mem_of_mul o fun i => ?_, by simpa [k] using F.const_mem 0⟩
    obtain ⟨m, eq⟩ := Nat.exists_eq_add_of_le' (F.prime_q i).two_le
    have d : (C (n ^ (m + 1)) * X : ℤ[X]).degree < (m + 2 : ℕ) := (degree_C_mul_X_le _).trans_lt (by exact_mod_cast by omega)
    refine IsIntegral.of_aeval_monic (monic_X_pow_sub d) ?_ ?_
    · rw [natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow])).trans (degree_X_pow _))]; omega
    · convert ((isIntegral_intCast n).pow (m + 1)).mul h using 1
      rw [← k i, eq]; simp; ring

theorem origin_mem (α : Qbar) : F.origin α ∈ F.integralSequences := (F.solves_origin α).1

theorem exists_origin (α : Qbar) : ∃ r ∈ F.integralSequences, ∀ i, F.origin α i ^ (F.q i : ℕ) - F.origin α i = α + (F.q i : ℕ) * r i := (F.solves_origin α).exists_eq

theorem q_pos (i) : (0 : ℝ) < (F.q i : ℕ) := by simp

theorem exists_tendsto_angle [F.Principal] (θ : Adele) : ∃ j : F.I → FldInt, Tendsto (fun i => j i * (F.p i).inv) F.𝒰 (𝓝 θ) :=
  have ⟨_, t⟩ := RayPrime.exists_tendsto_angle θ; ⟨_, t.comp (tendsto_inf.2 ⟨F.tendsto_primes, tendsto_principal.2 (.of_forall Principal.out)⟩)⟩

theorem density_arc (θ) {S} (h : Angle.Jordan S) : F.Density (F.arc θ S) (MeasureTheory.volume.real S) :=
  ((RayPrime.tendsto_residues h).comp F.tendsto_primes).congr fun i => by simp [RayPrime.card_arc, coe_q]

theorem density_tile (θ) {d r} (l : r < d) : F.Density (F.arc θ (Angle.tile d r)) (1 / d) := Angle.volume_tile l ▸ F.density_arc θ Angle.jordan_tile

theorem monic_equation (a J i) : (F.equation a J i).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_equation (a J i) : (F.equation a J i).natDegree = (J i).card := natDegree_finsetProd_X_sub_C_eq_card ..

variable [Countable F.I]

theorem integral_pow (h : a ∈ F.integralSequences) {n : F.scale → ℕ} (s : Short n) : F.Integral fun i => a i.1 ^ n i := ((F.mem_integers_iff_eventually_powers_integral.1 h).and (short_at s)).mono fun _ h => h.1 h.2

theorem integral_const (h : a ∈ F.integralSequences) : F.Integral fun i => a i.1 := by simpa using F.integral_pow h (.const 1)

theorem integral_int {k : F.scale → ℤ} {n : F.scale → ℕ} {B : F.I → ℕ} (s : Short n) (h : ∀ᶠ i in F.scale.𝒰, |k i| ≤ B i.1 ^ n i) : F.Integral fun i => k i :=
  ((short_at s).and (eventually_along.1 h)).mono fun i h => integral_int_at (B := B i) _ h.1 h.2

theorem modulus_eq (a J ε i n) : F.modulus a J ε (i, n) = (Width.N τ).equation (J i) (fun j => a i + intEmb j) (fun _ => ε) n := (Finset.prod_pow ..).symm

omit [Countable F.I] in
theorem ratio_len_at {ε : ℝ} (z : 0 ≤ ε) (i) : ((Width.N τ).times (F.q i)).Ratio ((Width.N τ).len ε) (ε / (F.q i : ℕ)) :=
  (((Width.N τ).ratio_len z).div_const _).congr fun n => by simp [div_div, mul_comm]

theorem isMonic_modulus_at {i} (h : Powers (W.Integral (W.primes.div (F.p i))) (a i)) (J) {ε : ℝ} (z : 0 ≤ ε) :
    IsMonic (W.Integral (W.primes.div (F.p i))) ((Width.N τ).times (F.q i)) (fun n => F.modulus a J ε (i, n)) (ε * ((J i).card / (F.q i : ℕ))) := by
  convert IsMonic.prod (s := J i) fun j _ => IsMonic.pow (h.add (powers_intEmb _ j)) (F.ratio_len_at z i) using 1
  · exact funext (F.modulus_eq a J ε i)
  · simp; ring

theorem isMonic_modulus (h : a ∈ F.integralSequences) {J} {ε t : ℝ} (d : F.Density J t) (z : 0 ≤ ε) : IsMonic F.Integral F.high (F.modulus a J ε) (ε * t) :=
  isMonic_along (fun _ => (F.monic_equation ..).pow _) ((F.mem_integers_iff_eventually_powers_integral.1 h).mono fun _ h => F.isMonic_modulus_at h J z) (Tendsto.const_mul ε d)

end RankTwoForms.Points.Far
