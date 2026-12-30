import Gln.GaussianModel.Foundations.Integers.Rigidity.FlowEquivariance
import Gln.GaussianModel.Foundations.Integers.Rigidity.TranslateBounds
import Gln.GaussianModel.Foundations.Integers.Rigidity.IntegerPowers
import Gln.GaussianModel.Foundations.Orbits.ClosedOrbits

noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Filter Topology GaussianFoundations.Flow Places Subgroup
variable {L F : Lin} [World L] [Sheaves L] [Places L] [Tensor F] {Z : Flow} {b : Curve L .line} {c : Curve L Z}

structure PrimePoints (b : Curve L .line) : Prop where
  out {F : Lin} [Tensor F] (x x' : b.Valued F) {u} : (∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), b.C X → x X = x' X) → 0 < line.pos u →
    b.periods x = zpowers u → b.periods x' = zpowers u → (∃ p : Nat.Primes, line.pos u = Real.log p) ∧ ∃ s s', b.Meet x s x' s'

theorem log_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)

def Moves (x : b.Valued F) : Prop := x (b.A (line.real 1)) ≠ x (b.A 1)

theorem PrimePoints.exists_prime (P : PrimePoints b) {x : b.Valued F} (ne : Moves x) {t} (pos : 0 < t) (m : line.real t ∈ b.periods x) :
    ∃ (q : Nat.Primes) (k : ℕ), b.periods x = zpowers (line.real (Real.log q)) ∧ Real.exp t = (q.1 ^ k : ℕ) := by
  obtain ⟨ℓ, n, e⟩ : ∃ ℓ ≥ 0, b.periods x = zpowers (line.real ℓ) := by
    obtain d | ⟨a, e⟩ := (toAddSubgroup' ((b.periods x).comap line.realHom)).dense_or_cyclic
    · exact (ne (by simpa using (b.mem_periods (u := line.real 1)).1 (((b.isClosed_periods x).preimage line.continuous_real).closure_subset (d 1)) _ (b.alg_code 1))).elim
    rw [← AddSubgroup.zmultiples_eq_closure, ← zmultiples_abs] at e
    exact ⟨|a|, abs_nonneg a, Subgroup.ext fun z => SetLike.ext_iff.1 e (line.pos z)⟩
  obtain ⟨k, h⟩ := mem_zpowers_iff.1 (e ▸ m)
  obtain rfl : k * ℓ = t := by simpa using congrArg line.pos h
  lift k to ℕ using Int.cast_nonneg_iff.1 (pos_of_mul_pos_left pos n).le
  obtain ⟨q, rfl : ℓ = _⟩ := (P.out x x (u := line.real ℓ) (by simp) (pos_of_mul_pos_right pos (by simp)) e e).1
  exact ⟨q, k, e, by simp [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]⟩

def PrimePlaces (τ τ' : Embedding b c) : Prop := ∀ᶠ p : Nat.Primes in cofinite,
  ∃ v : c.Periodic, Z.pos v.period = Real.log p ∧ Moves (τ.pull (c.place v.place)) ∧ Moves (τ'.pull (c.place v.place))

namespace Embedding
variable [MovingDivisors b] [PurePlaces b] [Fibres b] (τ : Embedding b c)

theorem exists_period : ∃ a > 0, ∀ v, ∀ u ∈ c.stab v, line.real (Z.pos u * a) ∈ b.periods (τ.pull (c.place v)) := by
  obtain ⟨⟨a, speed⟩, near⟩ := τ.exists_speed
  have ne : a ≠ 0 := by
    rintro rfl
    have k : b.C (τ (b.A 1)) := τ.const_eq ▸ const_of_fixed (by simp) fun ξ => by simpa using speed ξ 1
    exact (b.gap_le 1 k).not_gt (by simpa [← τ.dist_eq (b.alg_code 1) (b.alg_of_const k), k] using b.gap_pos)
  let H : Subgroup Z.ker :=
    { carrier := {g | τ.Respects g 0}
      one_mem' := by simp [Respects]
      mul_mem' h k := by simpa using Respects.mul h k
      inv_mem' {g} h t := by simpa using congr(c.tr g.1⁻¹ $((h t).symm)) }
  have := H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds (((continuous_subtype_val.tendsto 1).eventually near).mono fun g h => h g.2))
  refine ⟨|H.index.factorial * a|, by positivity, fun v u m => ?_⟩
  have r : τ.Respects (Z.phase u ^ H.index.factorial) 0 :=
    H.pow_mem_of_index_ne_zero_of_dvd H.index_ne_zero_of_finite ⟨_, Z.pos_phase u⟩ fun _ => Nat.dvd_factorial
  replace r := ((speed (Z.pos u)).pow H.index.factorial).mul r
  rw [← Commute.mul_pow (Z.real_comm ..), Z.real_mul_phase, add_zero, mul_left_comm] at r
  have k : line.real (Z.pos u * (H.index.factorial * a)) ∈ b.periods (τ.pull (c.place v)) := fun _ _ B h => by
    simpa [← r.apply h] using c.mem_stab.1 (pow_mem m _) _ (τ.alg h)
  obtain e | e := abs_choice (H.index.factorial * a) <;> simpa only [e, mul_neg, line.real_neg, inv_mem_iff]

theorem periods_pull (P : PrimePoints b) {i} (V : PrimePlaces τ i) {p : Nat.Primes} {v : c.Periodic} (e : Z.pos v.period = Real.log p)
    (ne : Moves (τ.pull (c.place v.place))) : b.periods (τ.pull (c.place v.place)) = zpowers (line.real (Real.log p)) := by
  obtain ⟨a, pos, h⟩ := τ.exists_period
  have key {p : Nat.Primes} {v : c.Periodic} (e : Z.pos v.period = Real.log p) ne :=
    Real.rpow_def_of_pos (Nat.cast_pos.2 p.2.pos) a ▸ P.exists_prime ne (mul_pos (log_pos p) pos) (e ▸ h v.place _ (v.stab_eq.ge (mem_zpowers _)))
  obtain ⟨n, rfl⟩ := exists_nat_of_rpow (V.mono fun p ⟨_, e, ne, _⟩ => let ⟨_, _, _, h⟩ := key e ne; ⟨_, h⟩)
  obtain ⟨q, k, r, h⟩ := key e ne
  replace h : p.1 ^ n = q.1 ^ k := mod_cast h
  rwa [(Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow (h ▸ dvd_pow_self _ (Nat.cast_pos.1 pos).ne'))]

theorem exists_angle (P : PrimePoints b) {i} (V : PrimePlaces τ i) : ∀ᶠ p : Nat.Primes in cofinite,
    ∃ v : c.Periodic, Z.pos v.period = Real.log p ∧ ∀ t t', ∃ ξ, |ξ| ≤ Real.log p / 2 ∧
      ∀ B : L.Sub Unit, b.Alg B → val v.place (τ (b.tr (line.real t) B)) = val v.place (i (b.tr (line.real (ξ + t')) B)) := by
  filter_upwards [V] with p ⟨v, e, m, m'⟩
  have per := i.periods_pull P (V.mono fun _ => .imp fun _ => .imp_right And.symm) e m'
  obtain ⟨s, s', h⟩ := (P.out _ _ (by simp +contextual) (log_pos p) (τ.periods_pull P V e m) per).2
  refine ⟨v, e, fun t t' => ?_⟩
  obtain ⟨n, l, -⟩ := existsUnique_add_zsmul_mem_Ico (log_pos p) (t - line.pos s + line.pos s' - t') (-(Real.log p / 2))
  refine ⟨_, abs_le.2 ⟨l.1, by linarith [l.2]⟩, fun B a => ?_⟩
  have := (h _ (b.alg_tr (line.real t * s⁻¹) a)).trans (b.mem_periods.1 (per.ge (zpow_mem_zpowers _ n)) _ (by simpa)).symm
  simp only [pull_apply, c.place_apply, b.tr_tr, inv_mul_cancel_right] at this
  rw [this]; congr 5; ext; simp; ring

end Embedding
end GaussianFoundations.Integers.Rigid
