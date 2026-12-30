import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.FullSets
import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Lattices.ShortIntegerMatrices

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Lattices Planes Points.Rows Finset
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {X : ℕ} {z y : Qbar} {p : RayPrime}

def IsFarey (X : ℕ) (z : Qbar) : Prop := ∃ γ : Γ₀, size (ofSL γ.1) ^ fldDeg ≤ X ∧ γ.1 1 1 ≠ 0 ∧ z = intEmb (γ.1 0 1) / intEmb (γ.1 1 1)

theorem le_root {x : ℝ} (p : 0 < x) (l : x ^ fldDeg ≤ X) : x ≤ fldRoot (X ^ 2) := by
  have := (pow_pos p _).trans_le l
  refine le_of_pow_le_pow_left₀ (n := 2 * fldDeg) (by simp [fldDeg_pos.ne']) (by positivity) ?_
  grw [fldRoot_pow (by positivity), pow_mul', l]

theorem exists_farey : ∃ c > 0, ∀ n > 0, ∃ S : Finset Qbar, #S = 2 * n ^ 2 ∧ ∀ z ∈ S, IsFarey (c * n) z := by
  classical
  obtain ⟨c, hc, C, hC, H⟩ := exists_slopes
  obtain ⟨m, H, one, big⟩ := ((Filter.eventually_forall_ge_atTop.2 H).and ((Filter.eventually_ge_atTop 1).and (Filter.eventually_ge_atTop (2 / c)))).exists
  refine ⟨⌈(C * m) ^ fldDeg⌉₊, by positivity, fun n o => ?_⟩
  have o : (1 : ℝ) ≤ n := mod_cast o
  obtain ⟨x, l, e⟩ : ∃ x ≥ (1 : ℝ), x ^ fldDeg = n := ⟨_, Real.one_le_rpow o (by positivity), Real.rpow_inv_natCast_pow n.cast_nonneg fldDeg_pos.ne'⟩
  obtain ⟨T, card, inj, H⟩ := H (m * x) (by nlinarith)
  obtain ⟨S, s, k⟩ := exists_subset_card_eq (n := 2 * n ^ 2) (s := T.image fun γ : IntMat => datum.emb (γ 0 1 / γ 1 1)) <| by
    rw [card_image_of_injOn fun _ a _ b e => inj a b (datum.emb.injective e)]; rify
    grw [← card, mul_pow, pow_mul' x, e, ← le_self_pow₀ one (n := 2 * fldDeg) (by simp [fldDeg_pos.ne']), ← big]; exact le_of_eq (by field)
  refine ⟨S, k, fun z k => ?_⟩
  obtain ⟨γ, i, rfl⟩ := mem_image.1 (s k)
  obtain ⟨s, b, v⟩ := H γ i
  obtain ⟨γ, d, rfl⟩ := IntMat.mem_even.1 v
  simp only [ofInt_of, IntMat.mat_of] at s b ⊢
  have := size_pos (ofSL γ)
  refine ⟨⟨γ, d⟩, ?_, fun z : γ 1 1 = 0 => (b (Classical.arbitrary _)).not_gt (by simp [z]; positivity), map_div₀ ..⟩
  grw [s, ← mul_assoc, mul_pow, e, Nat.cast_mul, ← Nat.le_ceil]

theorem not_dvd_of_lt {b : FldInt} (n : b ≠ 0) (l : ‖(b : Adele)‖ ^ fldDeg < p.1) : b ∉ p.asIdeal := fun d => l.not_ge (p.le_norm_of_mem n d)

theorem not_dvd_entry {γ : SL(2, FldInt)} (s : size (ofSL γ) ^ fldDeg ≤ X) (n : γ 1 1 ≠ 0) (l : X ^ 2 < p) : γ 1 1 ∉ p.asIdeal :=
  not_dvd_of_lt n (by grw [← ofSL_apply, abs_le_size, s]; norm_cast; nlinarith)

theorem not_powers_prime : ¬Powers (IntegralAtPrime W p) ((p : ℕ) : Qbar)⁻¹ := fun h => by
  have v := (AllFields.vanishes_prime_pow (W := W) p.rat ((Width.N τ).ratio_len zero_le_one) (power_one_nonneg (p := p)) (power_le zero_le_one)).mul_right (h ((Width.N τ).short_len 1))
  obtain ⟨z, n⟩ : ∃ z, (power W p 1).1 z ≠ 0 := by
    by_contra! e
    simpa [show power W p 1 = 0 from Subtype.ext (funext e)] using (modulus_power (W := W) (p := p) one_pos).pos
  have o : 0 < (power W p 1).1 z := lt_of_le_of_ne (power_one_nonneg z) n.symm
  obtain ⟨i, h, k⟩ := ((v.le z n (-(power W p 1).1 z / 2) (by change -(power W p 1).1 z < _; linarith)).and (τ.tendsto_N.eventually_gt_atTop 0)).exists
  have k : (0 : ℝ) < τ.N i := mod_cast k
  simp [p.2.ne_zero] at h; nlinarith

theorem distinct_add {c u : Qbar} (d : Distinct (IntegralAtPrime W p) c y) (h : Powers (IntegralAtPrime W p) u) : Distinct (IntegralAtPrime W p) c (y + (p : ℕ) * u) := by
  have a := sub_ne_zero.2 d.1
  have b : ((p : ℕ) : Qbar) ≠ 0 := mod_cast p.2.ne_zero
  have n : c ≠ y + (p : ℕ) * u := fun e => not_powers_prime (by convert h.mul d.2 using 1; field_simp; linear_combination e)
  refine ⟨n, ?_⟩
  have n := sub_ne_zero.2 n
  obtain ⟨e, o, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic (c - (y + (p : ℕ) * u))⁻¹)).exists_integral_multiple
  obtain ⟨m, e', k, eq⟩ := WfDvdMonoid.max_power_factor o (Nat.prime_iff_prime_int.1 p.2).irreducible
  have H : Powers (IntegralAtPrime W p) ((p : ℕ) ^ m * (c - (y + (p : ℕ) * u))⁻¹) := by
    have : (e' : Qbar) ≠ 0 := Int.cast_ne_zero.2 fun e => k (e ▸ dvd_zero _)
    convert (powers_inv (W := W) k).mul (.of_isIntegral i) using 1
    rw [eq, zsmul_eq_mul]; push_cast; field_simp
  clear eq
  induction m with
  | zero => simpa using H
  | succ m I => exact I (by convert ((Powers.nat ((p : ℕ) ^ m)).add (h.mul H)).mul d.2 using 1; push_cast; field_simp; ring)

namespace IsFarey
variable (f : IsFarey X z)
include f

theorem basis (B : G) : ∃ B', size B' ≤ size B * fldRoot (X ^ 2) ∧ ∀ {s w : Leg}, (w : ℝ) ≤ s → Near 0 ⟨B', s, w, 0⟩ ⟨B, s, w, z⟩ := by
  obtain ⟨⟨γ, (m : auxMu ∣ γ 1 0)⟩, s, n, rfl⟩ := f
  have := size_pos B
  exact ⟨B * ofSL γ, by grw [size_mul_le, le_root (size_pos _) s], fun l => by simpa using Near.rational (B := B) l (γ := .of γ m) (by simpa using n)⟩

variable (l : X ^ 2 < p)
include l

theorem powers : Powers (IntegralAtPrime W p) z := by
  obtain ⟨⟨γ, m⟩, s, n, rfl⟩ := f
  rw [div_eq_mul_inv]; exact (powers_intEmb _).mul (powers_intEmb_inv (not_dvd_entry s n l))

theorem distinct (g : IsFarey X y) (d : z ≠ y) : Distinct (IntegralAtPrime W p) z y := by
  obtain ⟨⟨γ, m⟩, s, n, rfl⟩ := f
  obtain ⟨⟨δ, _⟩, s', n', rfl⟩ := g
  have e : intEmb (γ 0 1) / intEmb (γ 1 1) - intEmb (δ 0 1) / intEmb (δ 1 1) = intEmb ((δ⁻¹ * γ) 0 1) / intEmb (γ 1 1 * δ 1 1) := by
    rw [div_sub_div _ _ (intEmb_ne_zero (not_dvd_entry s n l)) (intEmb_ne_zero (not_dvd_entry s' n' l)), mul_entry, inv_entries]; simp; ring
  refine ⟨d, ?_⟩
  rw [e, inv_div, div_eq_mul_inv]
  refine (powers_intEmb _).mul (powers_intEmb_inv (not_dvd_of_lt (fun h => sub_ne_zero.2 d (by rw [e, h]; simp)) ?_))
  have := size_pos (ofSL γ)
  grw [← ofSL_apply, (abs_le_size ..).trans ((congrArg size (map_mul ..)).trans_le (size_mul_le ..)), map_inv, size_inv, mul_pow, s', s, ← sq]; exact mod_cast l

theorem exists_int : ∃ (n : ℤ) (u : Qbar), Powers (IntegralAtPrime W p) u ∧ z = n + (p : ℕ) * u := by
  obtain ⟨⟨γ, m⟩, s, n, rfl⟩ := f
  have d := not_dvd_entry s n l
  obtain ⟨j, e⟩ := ZMod.intCast_surjective (p.residue (γ 0 1) / p.residue (γ 1 1))
  obtain ⟨u, e⟩ : p.gen ∣ (γ 0 1 - j * γ 1 1) * p.nu := p.dvd_mul_nu.2 (p.mem_ideal.2 (by simp [e, p.mem_ideal.not.1 d]))
  have e := congrArg intEmb e
  have := intEmb_ne_zero d; have := intEmb_ne_zero p.nu_notMem
  have : ((p : ℕ) : Qbar) ≠ 0 := mod_cast p.2.ne_zero
  simp only [map_sub, map_mul, map_intCast] at e
  exact ⟨j, _, ((powers_gen_div.mul (powers_intEmb u)).mul (powers_intEmb_inv d)).mul (powers_intEmb_inv p.nu_notMem), by field_simp; linear_combination e⟩

theorem irrational (h : ∀ n : ℤ, Distinct (IntegralAtPrime W p) y n) : Distinct (IntegralAtPrime W p) z y :=
  let ⟨n, _, u, e⟩ := f.exists_int (W := W) l; e ▸ (distinct_add (h n) u).symm

end IsFarey

theorem nodes_farey {S : Finset Qbar} (f : ∀ z ∈ S, IsFarey X z) (l : X ^ 2 < p) : Nodes (IntegralAtPrime W p) S :=
  ⟨fun z m => (f z m).powers l, fun z m y k => (f z m).distinct l (f y k)⟩

end RankTwoForms.Points.Knives.Short
