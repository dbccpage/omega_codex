import Gln.GaussianModel.SteinbergForms.Leaf.Period.MooreDeterminant
import Gln.GaussianModel.SteinbergForms.Leaf.Period.BoundedPoints

noncomputable section
namespace SteinbergForms.Leaf.Shtuka
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n] {z : Shtuka K n} {t μ η : ℝ}

variable (z) in
def incidence (j : ℕ) : K := ∑ i, z.period i ^ ℓ ^ j * z.dual i

variable (K n) in
def tube (j : ℕ) : Set (Shtuka K n) :=
  {z | log z.base ≠ 0 ∧ |Real.logb ℓ z.base.size - j| ≤ 2 / 3 ∧ (ℓ : ℝ)⁻¹ ^ (ℓ : ℝ)⁻¹ ≤ ‖z.incidence j‖}

variable (z) in
def lattice (j : ℕ) : Set (Fin n → ℚ_[ℓ]) := {s | ‖z.site s‖ ^ 2 ≤ max ‖(unity : Roots ℂ_[ℓ])‖ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • z.base‖}

theorem lattice_mono : Monotone z.lattice := fun i j l s h => le_trans (a := ‖z.site s‖ ^ 2) h <| max_le_max_left _ <| by
  rw [← Roots.height_le_iff (K := ℂ_[ℓ]), Roots.height_smul, Roots.height_smul]; gcongr ?_ * _
  rw [← NNReal.coe_le_coe]; simpa using pow_le_pow_right₀ ell_gt.le l
@[simp] theorem incidence_sl_smul (γ : SL(n, ℚ_[ℓ])) (j) : (γ • z).incidence j = z.incidence j := by simp [incidence, dual_sl_smul]
@[simp] theorem sl_smul_mem_tube (γ : SL(n, ℚ_[ℓ])) (j) : γ • z ∈ tube K n j ↔ z ∈ tube K n j := by simp [tube]
theorem mem_lattice_sl_smul (γ : SL(n, ℚ_[ℓ])) (j s) : s ∈ (γ • z).lattice j ↔ s ᵥ* γ.1 ∈ z.lattice j := by
  simp only [lattice, base_sl_smul]; simp [sl_smul, site_smul]

theorem exists_basis (o : z.base ≠ 0) {r : ℝ} (p : 0 < r) (l : r < 1) : ∃ a : Matrix (Fin n) (Fin n) ℚ_[ℓ], ∀ s, ‖z.site (s ᵥ* a)‖ ≤ r ↔ ‖s‖ ≤ 1 := by
  let A := {a : Matrix (Fin n) (Fin n) ℚ_[ℓ] // ∀ i, ‖(a • z).entry i‖ ≤ r}
  obtain ⟨C, -, l⟩ := Roots.exists_height_le K l
  have b : BddAbove (Set.range fun a : A => (a.1 • z).base.height) :=
    ⟨_, Set.forall_mem_range.2 fun a => height_base_le fun i j => l _ ((norm_le_pi_norm _ j).trans (a.2 i))⟩
  obtain ⟨c, k, q : c ≠ 0⟩ := ((((continuous_pi fun i => continuous_pi fun j => (z.entry i j).continuous_smul).norm.tendsto 0).eventually_le_const (u := r)
    (by simpa [← Pi.zero_def])).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  let a : A := ⟨c • 1, fun i => by convert (norm_le_pi_norm _ i).trans k using 2; ext1; simp [entry_smul, site_apply, one_apply]⟩
  have : Nonempty A := ⟨a⟩
  obtain ⟨a, h⟩ := exists_lt_of_lt_ciSup <| half_lt_self <| lt_of_lt_of_le (pos_iff_ne_zero.2 (by simp [a, base_smul, o, q])) (le_ciSup b a)
  refine ⟨a, fun v => ?_⟩
  rw [← site_smul]; refine ⟨fun l => (pi_norm_le_iff_of_nonempty _).2 fun k => ?_, fun l => (pi_norm_le_iff_of_nonempty _).2 fun j => ?_⟩
  · have := le_ciSup b ⟨updateRow 1 k v * a, fun i => by rw [mul_smul, entry_update]; obtain rfl | e := eq_or_ne i k <;> simp [a.2, *]⟩
    dsimp only at this; rw [mul_smul, base_smul, det_update, Roots.height_smul] at this
    rw [← zpow_zero (ℓ : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, zero_add, zpow_one]
    exact lt_of_lt_of_le (b := 2) (lt_of_mul_lt_mul_right' (α := ℝ≥0) (this.trans_lt ((div_lt_iff₀' two_pos).1 h))) (mod_cast ell_prime.two_le)
  · rw [site_apply]; refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p.le fun i _ => le_trans ?_ ((norm_le_pi_norm _ j).trans (a.2 i))
    rw [← Roots.height_le_iff, Roots.height_smul]; exact mul_le_of_le_one_left' ((norm_le_pi_norm v i).trans l)

omit [NeZero n] in
theorem nnnorm_pi_pow (v : Fin n → Tilted) : ‖v ^ ℓ‖₊ = ‖v‖₊ ^ ℓ := by
  simp [Pi.nnnorm_def, apply_sup_eq_sup_comp_of_linearOrder _ (pow_left_mono (M := ℝ≥0) ℓ) (by simp), Function.comp_def]

def roots (z : Shtuka K n) (s : Fin n → ℚ_[ℓ]) (j : Fin n) : Tilted := (Roots.up (z.site s j)).root
omit [NeZero n] in theorem nnnorm_roots (s) : ‖z.roots s‖₊ = ‖z.site ((ℓ : ℚ_[ℓ])⁻¹ • s)‖₊ := by
  simp only [Pi.nnnorm_def, roots, Roots.root, Roots.nnnorm_coord, ← Roots.nnnorm_up (z.site _ _), map_smul, Pi.smul_apply]; simp only [← map_smul, Roots.nnnorm_up]
omit [NeZero n] in theorem nnnorm_roots_pow (s) : ‖z.roots s ^ ℓ‖₊ = ‖z.site s‖₊ := by simp [Pi.nnnorm_def, roots, Roots.root_pow]
omit [NeZero n] in theorem nnnorm_roots_le (s) : ‖z.roots s‖₊ ≤ 1 := pi_nnnorm_le_iff.2 fun _ => Roots.nnnorm_root_le

structure Transverse (z : Shtuka K n) (μ η : ℝ) : Prop where
  pos : 0 < η
  small : 50 * η ≤ μ
  first : μ ≤ 1 ∧ 2 ≤ η * ℓ
  second : μ ≤ z.base.size ∧ 2 * z.base.size ≤ η * ℓ
  out : ∃ (π : Fin n → Tilted) (Q : _), (∀ i, untilt (π i) = toC (z.period i)) ∧ z.IsDual Q ∧ pw η ≤ z.base.leg (∑ i, teich (π i) * Q i)

theorem tilt_le {π : Fin n → Tilted} (h : ∀ i, untilt (π i) = toC (z.period i)) (i) : ‖π i‖₊ ≤ 1 := by
  rw [← nnnorm_untilt, h]; exact (norm_toC _).trans_le (z.nnnorm_period_le i)

namespace Transverse
variable (h : z.Transverse μ η)
include h

theorem equation : ∃ U : Module.End Tilted (Fin n → Tilted), (∀ v, ‖U v‖₊ ≤ pw (η - η * ℓ) * ‖v‖₊) ∧ (∀ v, ‖v‖₊ ≤ pw (μ - η) * ‖U v‖₊) ∧
    ∀ ν s, 2 * η ≤ ν → ν ≤ μ → ‖z.site s‖₊ ≤ pw ν → ‖z.roots s - U (z.roots s ^ ℓ)‖₊ ≤ pw (ν - η) := by
  obtain ⟨p, _, ⟨_, _⟩, ⟨_, _⟩, π, Q, P, d, I⟩ := h
  have c₁ := onCircle_leg Roots.unity_ne; have c₂ := onCircle_leg d.ne
  let r (i) := z.base.lead (Q i)
  have R (i) : Leads _ _ 1 (Q i) (r i) := .lead d.ne (d.le i)
  replace I : pw η ≤ ‖π ⬝ᵥ r‖₊ := (le_max_iff.1 <| I.trans <| (c₂.le_iff (c₂.sum fun i => c₂.mul (.teich (tilt_le P i)) (R i)) le_sup_left).2 le_sup_right).resolve_left
    (by simp; linarith)
  have o : π ⬝ᵥ r ≠ 0 := nnnorm_pos.1 ((negPower_pos _).trans_le I)
  obtain ⟨E, e⟩ : ∃ E : Module.End Tilted (Fin n → Tilted), ∀ v, E v = (v ⬝ᵥ r / π ⬝ᵥ r) • π :=
    ⟨⟨⟨fun v => (v ⬝ᵥ r / π ⬝ᵥ r) • π, by simp [add_div, add_smul]⟩, by simp [mul_div_assoc, mul_smul]⟩, fun _ => rfl⟩
  have EE (v) : E (E v) = E v := by simp [e, o]
  have E₀ (v) : ‖E v‖₊ ≤ pw (-η) * ‖v ⬝ᵥ r‖₊ := by grw [e, nnnorm_smul, nnnorm_div, ← I, pi_nnnorm_le_iff.2 (tilt_le P), negPower_neg, mul_one, inv_mul_eq_div]; simp
  have E₁ (v) : ‖E v‖₊ ≤ pw (-η) * ‖v‖₊ := (E₀ v).trans <| mul_le_mul_right (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ =>
    (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one (nnnorm_le_pi_nnnorm v i) (R i).1)) _
  have M {a b : Tilted} {c} (A : ‖a‖₊ ≤ pw (c + η)) (B : ‖b‖₊ ≤ pw (c + η)) (v) : ‖a • (v - E v) + b • E v‖₊ ≤ pw c * ‖v‖₊ := by
    rw [← add_neg_cancel_right c η, pw_add, mul_assoc]; refine nn_add_le ?_ ?_ <;> rw [nnnorm_smul]
    exacts [mul_le_mul' A (nn_sub_le (le_mul_of_one_le_left' (negPower_zero ▸ negPower_anti (by linarith))) (E₁ v)), mul_le_mul' B (E₁ v)]
  have L {y : Roots ℂ_[ℓ]} (o : y ≠ 0) : ‖y.lead ℓ‖₊ = pw y.size := by
    rw [Roots.nnnorm_lead, ← map_natCast (algebraMap ℚ_[ℓ] _), Roots.leg_algebraMap o, pw]; congr 1; ext; simp
  obtain ⟨⟨a, ea⟩, b, eb⟩ := And.intro (exists_eq' (a' := Roots.lead unity ℓ)) (exists_eq' (a' := z.base.lead ℓ))
  have A := L Roots.unity_ne; have B := L d.ne
  rw [ea, Roots.size_unity] at A; rw [eb] at B
  have a0 : a ≠ 0 := nnnorm_pos.1 (A ▸ negPower_pos _)
  have b0 : b ≠ 0 := nnnorm_pos.1 (B ▸ negPower_pos _)
  obtain ⟨U, u⟩ : ∃ U : Module.End Tilted (Fin n → Tilted), ∀ v, U v = -a⁻¹ • (v - E v) + -b⁻¹ • E v := ⟨-a⁻¹ • (1 - E) + -b⁻¹ • E, fun _ => rfl⟩
  refine ⟨U, fun v => u v ▸ M (by simp [A, ← negPower_neg]; linarith) (by simp [B, ← negPower_neg]; linarith) v, fun v => ?_, fun ν s _ _ k => ?_⟩
  · convert M (a := -a) (b := -b) (c := μ - η) (by simpa [A]) (by simpa [B]) (U v) using 2
    simp only [u, map_add, map_smul, map_sub, EE]; match_scalars <;> field_simp <;> ring
  have k (j) : ‖Roots.up (z.site s j)‖₊ ≤ pw ν := by simpa using (nnnorm_le_pi_nnnorm _ j).trans k
  have F (j) := Roots.leads_fn Roots.unity_ne (k j) (by simp; nlinarith [ell_gt]) (by simp; linarith)
  have G (j) := Roots.leads_fn d.ne (k j) (by nlinarith [ell_gt]) (by linarith)
  rw [ea] at F; rw [eb] at G
  set m := z.roots s
  have S : ‖(m ^ ℓ + b • m) ⬝ᵥ r‖₊ ≤ pw z.base.size * pw ν := (c₂.le_iff (c₂.sum (s := univ) fun j => c₂.mul (G j) (R j)) le_rfl).1 (by simp [d.site])
  have T : ‖(π ⬝ᵥ r) • (m ^ ℓ + a • m - E (m ^ ℓ + a • m))‖₊ ≤ pw 1 * pw ν := pi_nnnorm_le_iff.2 fun j => by
    obtain ⟨α, l⟩ := z.log_row (s, 0)
    simp only [row_apply, Pi.zero_apply, zero_smul, add_zero] at l
    have := (c₁.le_iff (c₁.sub (c₁.mul (F j) (c₁.sum (s := univ) fun i => c₁.mul (.teich (tilt_le P i)) (.teich (R i).1)))
      (c₁.mul (c₁.sum (s := univ) fun i => c₁.mul (F i) (.teich (R i).1)) (.teich (tilt_le P j)))) le_rfl).1 <| by
        simp [Roots.leg_unity_eq, l, P, mul_assoc, ← mul_sum, mul_comm _ (toC (z.period j))]
    rw [Roots.size_unity, mul_comm] at this; rwa [smul_sub, e, smul_smul, mul_div_cancel₀ _ o]
  grw [nnnorm_smul, ← I, ← le_inv_mul_iff₀ (negPower_pos _)] at T
  rw [show m - U (m ^ ℓ) = a⁻¹ • (m ^ ℓ + a • m - E (m ^ ℓ + a • m)) + b⁻¹ • E (m ^ ℓ + b • m) by
    simp only [u, map_add, map_smul]; match_scalars <;> field_simp <;> ring]
  refine nn_add_le ?_ ?_ <;> rw [nnnorm_smul, nnnorm_inv]
  · grw [A, T]; simp [← negPower_neg, ← pw_add]; linarith
  · grw [B, E₀, S]; simp [← negPower_neg, ← pw_add]; linarith

theorem gap {s} (l : ‖z.site s‖₊ ≤ pw (2 * η)) : ‖z.site s‖₊ ≤ pw (μ - η) := by
  obtain ⟨U, -, u, k⟩ := h.equation
  have := h.pos; have := h.small
  rw [← nnnorm_roots_pow]; refine (u _).trans (mul_le_of_le_one_right' ?_)
  simpa using nn_sub_le (z.nnnorm_roots_le s) ((k _ s le_rfl (by linarith) l).trans (negPower_le_one.2 (by linarith)))

theorem volume (N : 50 * n ^ 2 * η ≤ μ) {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (A : ∀ s, ‖z.site (s ᵥ* a)‖₊ ≤ pw (2 * η) ↔ ‖s‖ ≤ 1) : ‖a.det‖ = 1 := by
  obtain ⟨U, u, -, k⟩ := h.equation
  have ⟨p, _, ⟨_, _⟩, ⟨_, _⟩, _, _, _, d, _⟩ := h
  have : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  have q : 0 < μ / 8 := by linarith
  have c := onCircle_gauss q
  have E {s} (l : ‖s‖ ≤ 1) := (k (μ / 4) _ (by linarith) (by linarith) ((h.gap ((A s).2 l)).trans (negPower_anti (by linarith)))).trans (negPower_anti (v := μ / 8) (by linarith))
  have L {s} (l : ‖s‖ ≤ 1) (j) : Leads _ (μ / 8) 1 _ (z.roots (s ᵥ* a) j) := Roots.leads_root q <| by
    rw [Roots.nnnorm_up]; exact (nnnorm_le_pi_nnnorm _ j).trans ((h.gap ((A s).2 l)).trans (negPower_anti (by linarith)))
  have S (i : Fin n) : ‖(Pi.single i 1 : Fin n → ℚ_[ℓ])‖ ≤ 1 := by simp [Pi.norm_single]
  have D := moore p u (fun i => E (S i)) (fun _ => nnnorm_roots_le _) (by nlinarith [mul_pos p (one_pos.trans_le this)]) fun k i e => by
    have s : ‖fun i => (k i : ℚ_[ℓ])‖ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2 fun _ => IsUltrametricDist.norm_natCast_le_one ..
    have E := E s; set m := z.roots ((fun i => (k i : ℚ_[ℓ])) ᵥ* a)
    have : ‖m - ∑ i, k i • z.roots (Pi.single i 1 ᵥ* a)‖₊ ≤ pw (μ / 8) := pi_nnnorm_le_iff.2 fun j => by
      rw [Pi.sub_apply, Finset.sum_apply]
      refine (c.le_iff (c.sub (L s j) (c.sum fun i => c.nsmul (L (S i) j) (k i))) (by simp)).1 ?_
      simp only [← site_smul]; simp [site_apply, Pi.single_apply, smul_sum, Nat.cast_smul_eq_nsmul]
    by_contra! l
    replace l := nn_add_lt (this.trans_lt (powNeg_lt_powNeg_iff.2 (by linarith))) l; rw [sub_add_cancel] at l
    have : ‖m‖₊ ≤ pw (2 * η) := by
      by_contra! k
      refine (nn_add_lt ((E.trans (negPower_anti (by linarith))).trans_lt k) ((u (m ^ ℓ)).trans_lt ?_)).ne (by simp)
      rw [nnnorm_pi_pow, ← pow_sub_one_mul ell_ne, ← mul_assoc]
      refine mul_lt_of_lt_one_left k.pos ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ l zero_le (by have := ell_prime.two_le; omega)) (negPower_pos _)).trans_le ?_)
      rw [negPower_pow, ← pw_add, negPower_le_one, Nat.cast_pred ell_prime.pos]; linarith
    rw [nnnorm_roots, ← smul_vecMul, A] at this
    exact ell_gt.not_ge (by simpa [e] using (norm_le_pi_norm _ i).trans this)
  set M := of fun i => z.roots (Pi.single i 1 ᵥ* a)
  have G : Leads (gauss (μ / 8)) (μ / 8) 1 (((ℓ : ℚ_[ℓ])⁻¹ • a) • z).mat.det M.det := by
    have e (i j) : Leads (gauss (μ / 8)) (μ / 8) 1 ((((ℓ : ℚ_[ℓ])⁻¹ • a) • z).mat i j) (M i j) := by
      convert L (S i) j using 1 <;> simp [mat, entry_smul, site_apply, smul_sum, mul_smul, M]
    rw [det_apply, det_apply]; refine c.sum fun σ => ?_
    have := prod_hom_rel (r := Leads (gauss (μ / 8)) (μ / 8) 1) (s := univ) (by simp [Leads]) fun i _ _ => c.mul (e (σ i) i)
    obtain e | e := Int.units_eq_one_or σ.sign
    exacts [by simpa [e], by simpa [e] using c.sub (.teich (a := 0) (by simp)) this]
  have l : pw (μ / 8) * 1 < pw (n * η * n) := by simp; linarith
  have lo := lt_of_not_ge (mt (c.le_iff G le_rfl).1 (l.trans_le D).not_ge)
  have hi := (c.le_iff G (D := 1) (by simp [q.le])).2 G.1
  have B {y : Roots ℂ_[ℓ]} (o : y ≠ 0) (a : μ ≤ y.size) (b : 2 * y.size ≤ η * ℓ) : gauss (μ / 8) (fn ((ℓ : ℚ_[ℓ])⁻¹ • y)) ∈ Set.Icc (pw η) 1 := by
    have s : ℓ * ((ℓ : ℚ_[ℓ])⁻¹ • y).size = y.size := by simp [Roots.size_smul]
    have : (2 : ℝ) ≤ ℓ := mod_cast ell_prime.two_le
    rw [Roots.gauss_fn (by nlinarith) (by linarith)]; refine ⟨?_, (Roots.norm_lt_one _).le⟩
    rw [Roots.nnnorm_eq (by simpa), negPower_le_negPower, div_le_iff₀] <;> nlinarith
  have B₁ := B Roots.unity_ne (by simpa) (by simpa); have B₂ := B d.ne ‹_› ‹_›
  rw [show (((ℓ : ℚ_[ℓ])⁻¹ • a) • z).mat.det = a.det • (fn ((ℓ : ℚ_[ℓ])⁻¹ • unity : Roots ℂ_[ℓ]) ^ (n - 1) * fn ((ℓ : ℚ_[ℓ])⁻¹ • z.base)) by
    rw [det_mat, base_smul, det_smul, Fintype.card_fin, ← pow_sub_one_mul (NeZero.ne n)]
    simp only [map_smul, _root_.smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]; congr 1; ring, Roots.gauss_smul q, map_mul, map_pow] at lo hi
  grw [B₁.2, B₂.2, one_pow, mul_one, mul_one, mul_one, pw, NNReal.rpow_lt_rpow_iff q] at lo
  grw [← B₁.1, ← B₂.1, pow_sub_one_mul (NeZero.ne n), negPower_pow] at hi
  replace hi := (mul_lt_mul_of_pos_left (powNeg_lt_powNeg_iff.2 (show η * n < μ / 8 by nlinarith [mul_pos p (one_pos.trans_le this)])) (NNReal.rpow_pos lo.pos)).trans_le hi
  rw [pw, ← NNReal.mul_rpow, ← NNReal.one_rpow (μ / 8), NNReal.rpow_lt_rpow_iff q, mul_inv_lt_iff₀ SteinbergRankThree.Half.ell_pos, one_mul] at hi
  refine le_antisymm ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ 0).2 (by simpa)) (not_lt.1 fun l => lo.not_ge ?_)
  exact ((Padic.norm_le_pow_iff_norm_lt_pow_add_one a.det (-1)).2 (by simpa)).trans_eq (_root_.zpow_neg_one _)

end Transverse
end SteinbergForms.Leaf.Shtuka
