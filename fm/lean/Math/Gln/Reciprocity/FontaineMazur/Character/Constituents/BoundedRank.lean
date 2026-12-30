import Gln.Reciprocity.FontaineMazur.Character.Constituents.ReadingBox
import Gln.Reciprocity.FontaineMazur.Character.Constituents.ShortCombinationNorm

noncomputable section

open Real Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Poles FontaineMazurTheory.Boxes
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Character

variable {Γ : Type} [Group Γ] {p : ℕ} [Fact p.Prime] {B : AdicBase p} {W : FrobeniusSetting Γ} {L : AdicRep Γ B.toBase} {R : L.Reader}
  {l : L.M →ₛₗ[B.toCl] PadicAlgCl p}

theorem exists_reduction (bound : ∀ f, ‖l f‖ ≤ 1) (n : ℕ) : ∃ (G : Type) (_ : AddCommGroup G) (r : PadicAlgCl p →+ G)
    (Z : L.Reg n →+ G), (∀ x, r x = 0 → ‖x‖ ≤ ‖B.toCl B.gen‖ ^ n) ∧ ∀ f, Z (Submodule.Quotient.mk f) = r (l f) := by
  let N := (IsUltrametricDist.closedBall_openAddSubgroup (PadicAlgCl p) (pow_pos B.norm_gen_pos n)).toAddSubgroup
  have zero (x) : QuotientAddGroup.mk' N x = 0 ↔ ‖x‖ ≤ ‖B.toCl B.gen‖ ^ n :=
    (QuotientAddGroup.eq_zero_iff x).trans mem_closedBall_zero_iff
  refine ⟨_, _, QuotientAddGroup.mk' N, QuotientAddGroup.lift _ ((QuotientAddGroup.mk' N).comp l.toAddMonoidHom) ?_,
    fun x => (zero x).1, fun _ => rfl⟩
  rintro _ ⟨f, -, rfl⟩
  refine (zero (l (B.gen ^ n • f))).2 ?_
  rw [l.map_smulₛₗ, _root_.norm_smul, map_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (bound f)

theorem eventually_value_eq (bound : ∀ f, ‖l f‖ ≤ 1) (e : L.M) {s : Set Γ} {j : ℕ}
    (finite : ((fun φ => l (L.ρ (φ ^ j)⁻¹ e)) '' s).Finite) (φ : Γ) :
    ∀ᶠ n in atTop, ∀ φ' ∈ s, φ⁻¹ * φ' ∈ L.kernel n → l (L.ρ (φ' ^ j)⁻¹ e) = l (L.ρ (φ ^ j)⁻¹ e) := by
  have small (x : PadicAlgCl p) : ∀ᶠ n : ℕ in atTop, x ≠ 0 → ‖B.toCl B.gen‖ ^ n < ‖x‖ := eventually_imp_distrib_left.2 fun ne =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one B.norm_gen_pos.le B.norm_gen_lt).eventually_lt_const (_root_.norm_pos_iff.2 ne)
  filter_upwards [finite.eventually_all.2 fun x _ => small (x - l (L.ρ (φ ^ j)⁻¹ e))] with n hn φ' mem near
  obtain ⟨G, _, r, Z, zero, hZ⟩ := exists_reduction bound n
  have one := L.act_eq_one near
  rw [map_mul, map_inv, inv_mul_eq_one] at one
  have : L.act n (φ' ^ j)⁻¹ = L.act n (φ ^ j)⁻¹ := by simp only [map_inv, map_pow, one]
  by_contra ne
  refine (hn _ ⟨φ', mem, rfl⟩ (sub_ne_zero.2 ne)).not_ge (zero _ ?_)
  rw [map_sub, sub_eq_zero, ← hZ, ← hZ]
  exact congrArg (fun σ : Equiv.Perm (L.Reg n) => Z (σ (Submodule.Quotient.mk e))) this

theorem eventually_mul_pow_le_two_pow (c : ℝ) (A : ℕ) : ∀ᶠ k : ℕ in atTop, c * k ^ A ≤ 2 ^ k := by
  filter_upwards [((tendsto_pow_const_div_const_pow_of_one_lt A one_lt_two).const_mul c).eventually_le_const
    (u := 1) (by simp)] with k hk
  rwa [← mul_div_assoc, div_le_one (by positivity)] at hk

theorem exists_card_le (integral : R.IsIntegral W) (balanced : R.IsBalanced) (stages : ∀ n, ∃ S : W.Stage, S.level ≤ L.kernel n)
    {e : L.M} (he : R.IsIntegralVector W e) (bound : ∀ f, ‖l f‖ ≤ 1)
    (finite : ∀ q j : ℕ, ((fun φ => l (L.ρ (φ ^ j)⁻¹ e)) '' {φ | W.IsFrob q φ}).Finite) :
    ∃ m : ℕ, ∀ (ι : Type) [Fintype ι] (q j : ι → ℕ) (φ : ι → Γ), (∀ i, W.IsFrob (q i) (φ i)) →
      (∀ i, IsIntegral ℤ (l (L.ρ (φ i ^ j i)⁻¹ e))) → LinearIndependent ℤ (fun i => l (L.ρ (φ i ^ j i)⁻¹ e)) →
      Fintype.card ι ≤ m := by
  classical
  obtain ⟨ℓ, hℓ, card⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ∀ n, ∃ a, Nat.card (L.Reg n) = ℓ ^ a :=
    ⟨_, B.prime_char, fun n => B.exists_card_level _ n⟩
  have := NeZero.of_pos hℓ.pos
  have logℓ : 0 < log ℓ := log_pos (mod_cast hℓ.one_lt)
  obtain ⟨C, unseen⟩ := le_inner_box he
  obtain ⟨m, hm⟩ := exists_nat_ge ((64 * (L.rank * B.unit * (ℓ + 2)) + 72) / log ℓ)
  refine ⟨m, fun ι _ q j φ frob int independent => ?_⟩
  obtain ⟨D, separated⟩ := exists_eq_zero_of_norm_le B int independent
  obtain ⟨n₀, value⟩ := (eventually_all.2 fun i => eventually_value_eq bound e (finite (q i) (j i)) (φ i)).exists
  obtain ⟨σ, hσ, σ_eq⟩ : ∃ σ > 0, σ = ((L.kernel n₀).index : ℝ)⁻¹ :=
    ⟨_, inv_pos.2 (mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero), rfl⟩
  obtain ⟨T, hT, hT'⟩ := exists_ge_ge (ℓ + 1) (D * ℓ)
  obtain ⟨A, hA, box⟩ := eventually_box integral balanced (by omega) hT
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [box (ε := σ / 24) logℓ (by positivity), eventually_gt_atTop n₀,
    ((tendsto_pow_atTop hA.ne').comp cast).eventually_gt_atTop (C : ℝ), cast.eventually_ge_atTop (2 * T + 4 + log ℓ),
    (cast.atTop_mul_const logℓ).eventually_ge_atTop (8 * C : ℝ),
    eventually_all.2 fun i => eventually_mul_pow_le_two_pow ((exp 1 * q i ^ j i) ^ C) (A * C)] with k box hk large hash root short
  dsimp only [Function.comp] at large
  have pos : 0 < k := by omega
  obtain ⟨S, level⟩ := stages (T * k + (ℓ + 1) * k)
  obtain ⟨near, height, congruent⟩ := box S level
  have seeds : log (Nat.card (Fin (ℓ ^ k))) = k * log ℓ := by simp
  have few : ℓ ^ k ≤ 2 ^ (ℓ * k) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
  obtain ⟨G, _, r, Z, zero, hZ⟩ := exists_reduction bound (T * k + (ℓ + 1) * k)
  let z (i) (s : Fin (ℓ ^ k)) := s.1 • r (l (L.ρ (φ i ^ j i)⁻¹ e))
  have range (i s) : z i s ∈ Z.range := nsmul_mem (AddMonoidHom.mem_range.2 ⟨_, hZ _⟩) _
  have count := card_mul_le_dist_sq S.toModel (Y := R.box S (T * k) (T * k + (ℓ + 1) * k) 1 (k ^ A) 1) (k := k) hℓ
    (card _).choose_spec (by simp) range (fun s s' eq => ?_) (fun t i hi => ?_) (Λ := T) (mod_cast by omega)
  · rw [seeds, Hash.error, L.log_card_reg] at count
    have unit : 0 ≤ B.unit := log_natCast_nonneg _
    have : 4 * (L.rank * B.unit * (T * k + (ℓ + 1) * k : ℕ)) / T ≤ 8 * (L.rank * B.unit * k) := by
      rw [div_le_iff₀ (mod_cast by omega)]
      grw [hT]
      push_cast; linarith
    refine Nat.cast_le.1 (le_trans ((le_div_iff₀ logℓ).2 (le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 pos))) hm)
    push_cast at near
    linarith
  · have := separated (ℓ * k) (Nat.mul_pos hℓ.pos pos) (fun i => (s i).1 - (s' i).1)
      (fun i => by have := (s i).2.trans_le few; have := (s' i).2.trans_le few; zify at *; rw [abs_le]; omega)
      (le_trans (zero _ (by
        simpa only [sub_smul, natCast_zsmul, Finset.sum_sub_distrib, map_sub, map_sum, map_nsmul, sub_eq_zero] using eq))
        (pow_le_pow_of_le_one B.norm_gen_pos.le B.norm_gen_lt.le (by nlinarith)))
    exact funext fun i => Fin.ext (by simpa [sub_eq_zero] using congrFun this i)
  · have prime := W.prime_of_isFrob (frob i)
    have good := W.good_of_isFrob (frob i)
    have one : (1 : ℝ) ≤ q i ^ j i := one_le_pow₀ (mod_cast prime.pos)
    refine (inner_shifted_erase_le S.toModel range hi prime (by positivity) hσ height
      (σ_eq ▸ S.le_share (L.kernel n₀) (level.trans (L.kernel_anti (by nlinarith))) (frob i)) (fun v hv s => ?_)
      (fun v => unseen S (large.trans_le (le_mul_of_one_le_left (by positivity) one)) ?_ i (S.frob v ^ j i))
      (congruent prime good (j i))).trans ?_
    · rw [map_nsmul, hZ, value i _ (S.isFrob prime good v) hv]
    · rw [← mul_assoc, mul_pow, ← pow_mul, add_one_mul, pow_add]
      exact mul_le_mul (mod_cast few) (short i) (by positivity) (by positivity)
    · have sq := mul_self_sqrt (show 0 ≤ k * log ℓ by positivity)
      rw [seeds, mul_left_comm √_, sq,
        show (2 * (σ / 24 * (k * log ℓ)) + σ / 24 * (k * log ℓ)) / σ = k * log ℓ / 8 by field]
      linarith

end FontaineMazurTheory.Character
