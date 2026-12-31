import Gln.GaussianModel.Foundations.Motives.GaloisMarks.MarkingAverages
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Defs

noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] {M Ω ξ ℓ e δ ε : ℝ} {w : ℕ}

theorem Strips.profiles (A : Strips D G) (ξ f) (k : Fits w ℓ e) : A.C.Profiles fun g => A.strip ξ ℓ e (g * f) :=
  ⟨fun _ => A.isOpenProfile _ _ _ k.thick.le, fun _ => A.energy_ne_top _ _ k, fun a b => mul_right_cancel ((mem_of_constIndicatorProfile_pos a).2.symm.trans (mem_of_constIndicatorProfile_pos b).2)⟩

theorem Strips.sum_mass_mul [Fintype G] (A : Strips D G) (ξ f) (p : 0 ≤ ℓ) : ∑ g, mass (A.strip ξ ℓ e (g * f)) = e * ℓ := by
  simpa only [A.mass_eq _ _ _ p] using A.sum_mass ξ e p

abbrev Strips.probe (A : Strips D G) (Ω ξ : ℝ) (g : G) := A.strip ξ (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ g

abbrev Strips.StripKernel (A : Strips D G) (w : ℕ) (Ω ξ : ℝ) (g : G) := A.K w ξ (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ g

abbrev cop (G : Type) [Fintype G] (w : ℕ) : ℝ := co G w (((w : ℝ) ^ 5) ^ 2)⁻¹ (((w : ℝ) ^ 5) ^ 5)⁻¹

namespace Setup
variable (A : Setup D G)

def start (i : Bool) : ℝ := bif i then A.y else 0
def length (i : Bool) : ℝ := bif i then A.ι - A.y else A.x

theorem isMark (g) {B} (l : A.b ≤ B) : A.C.IsMark B (A.γ g • A.m) :=
  ⟨(Aut.lawSupportedIn_smul_iff ..).2 (A.markingLawSupportedInIcc.mono (Icc_subset_Icc (by simpa) l)), by simp [A.mean], fun τ => On.compl (A.on g τ) A.disjoint⟩

namespace BoundsData
variable {A}

theorem inv_le (k : A.BoundsData Ω) (n : ℕ) (p : n ≠ 0 := by norm_num) : 0 < (Ω ^ n)⁻¹ ∧ (Ω ^ n)⁻¹ ≤ 10000⁻¹ :=
  ⟨inv_pos.2 (k.pow n p).pos, inv_anti₀ (by norm_num) (k.pow n p).big⟩

variable (h : A.BoundsData w)
include h

theorem fits (k : A.BoundsData Ω) : Fits w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ :=
  ⟨(k.inv_le 2).1, by linarith [k.inv_le 2], (k.inv_le 5).1, by linarith [k.inv_le 5, h.big]⟩

theorem fits_length (i) : Fits w (A.length i) A.ι⁻¹ := by
  have := A.cut
  refine ⟨?_, ?_, inv_pos.2 A.ι_pos, (inv_le_iff_one_le_mul₀ A.ι_pos).2 (by linarith [h.b, A.one_le])⟩ <;> cases i <;> simp [length] <;> linarith

variable [Fintype G]

theorem isLocalizedTestProfile_probe (k : A.BoundsData Ω) (ξ f) (l : (Ω ^ 2)⁻¹ ≤ ε) (s : ε ≤ 1 / 4) : A.C.IsLocalizedTestProfile (ξ - A.t) ε fun g => A.probe Ω ξ (g * f) := by
  have p := k.pos; have i := h.fits k
  refine ⟨A.profiles ξ f i, s, ?_, fun a => ⟨(mem_of_constIndicatorProfile_pos a).1.1.le, by linarith [(mem_of_constIndicatorProfile_pos a).1.2]⟩,
    fun _ z => (constIndicatorProfile_le i.thick.le z).trans (by linarith [k.inv_gap 2 5, i.thick]), ?_⟩
  · simp only [A.mass_eq _ _ _ i.pos.le]; positivity
  · simp only [A.mass_eq _ _ _ i.pos.le, Finset.mul_sum, Finset.sum_mul]; gcongr with g
    grw [A.toReal_energy_le _ _ i, ← l]; field_simp; linarith [k.Γ_le]

@[reducible] def background : Background A.C w where
  I := Bool × G
  bound := 8 * A.b
  ψ i := A.strip (-(A.start i.1 + A.length i.1)) (A.length i.1) A.ι⁻¹ i.2
  mark i := A.γ i.2 • A.m
  height := 0
  bound_pos := by linarith [A.one_le]
  profiles := ⟨fun _ => A.isOpenProfile _ _ _ (inv_pos.2 A.ι_pos).le, fun i => A.energy_ne_top _ _ (h.fits_length i.1), fun {i j z} a b => by
    obtain ⟨a, c⟩ := mem_of_constIndicatorProfile_pos a; obtain ⟨b, d⟩ := mem_of_constIndicatorProfile_pos b
    refine Prod.ext ?_ (c.symm.trans d)
    have := A.cut
    revert a b; cases i.1 <;> cases j.1 <;> simp [start, length] <;> intros <;> linarith⟩
  isMark i := A.isMark _ (by linarith [A.one_le])
  ht_mark i τ := neutral_iff_le.1 ((Aut.neutral_smul _).2 (A.neutral τ))
  wide := by
    simp only [Fintype.sum_prod_type, A.sum_mass _ _ (h.fits_length _).pos.le]
    have : A.ι⁻¹ * A.len ≤ 1 := inv_mul_le_one_of_le₀ A.len_mem.2 A.ι_pos.le
    simp [length, len] at this ⊢; nlinarith [h.b_le, A.b_pos]

theorem top_eq : h.background.top = 8 * A.b * (A.len / A.ι) := by
  simp only [Background.top, Fintype.sum_prod_type, A.sum_mass _ _ (h.fits_length _).pos.le]
  simp only [length, len, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]; ring

theorem top_mem : 4 * A.b ≤ h.background.top ∧ h.background.top ≤ 8 * A.b := by
  have := A.ι_pos; have := A.b_pos
  rw [top_eq]; constructor <;> field_simp <;> linarith [A.len_mem]

theorem cost_background_le_mul_exp_neg : h.background.cost ≤ w * exp (-A.t) := by
  have := A.ι_pos; have := A.b_pos; have := h.pos; have := A.Γ_nonneg
  refine (Finset.sum_le_card_nsmul _ _ (w * exp (-A.t) / (2 * Fintype.card G)) fun i _ => ?_).trans_eq (by simp; field_simp)
  have f := h.fits_length i.1; have := f.pos
  have e : -(A.start i.1 + A.length i.1) - A.t ≤ -A.t := by have := A.cut; cases i.1 <;> simp [start, length] <;> linarith
  dsimp only
  grw [(A.comass_le _ _ f).2, A.toReal_energy_le _ _ f, e, mul_zero, add_zero]; field_simp
  have l : A.length i.1 ≤ A.ι := by have := A.cut; cases i.1 <;> simp [length] <;> linarith
  have a := mul_le_mul_of_nonneg_left h.Γ A.b_pos.le
  have b := mul_le_mul_of_nonneg_left h.b_le (a := w * A.ι ^ 2) (by positivity)
  grw [l]; nlinarith [show 0 ≤ w ^ 2 * A.ι ^ 2 by positivity]

theorem free {φ : A.Z → ℝ} (k : ∀ z, 0 < φ z → 0 ≤ A.Z.pos z + A.t ∨ A.Z.pos z + A.t ∈ Icc (-A.y) (-A.x) ∨ A.Z.pos z + A.t ≤ -1) :
    h.background.Free φ := fun i z z' a b e => by
  have a := (mem_of_constIndicatorProfile_pos a).1; have b := k z' b; have := A.cut
  revert a; cases i.1 <;> simp only [start, length, Bool.cond_true, Bool.cond_false, mem_Ioo, mem_Icc] at * <;> grind

theorem sees [Averages L] (l : w ≤ Ω) (far : Beyond Ω ξ) (f) (d : Ω⁻¹ ≤ δ) (s : δ ≤ 1 / 2) :
    h.background.Sees (ξ - A.t) δ (fun g => A.probe Ω ξ (g * f)) (A.load ξ) fun g ω => A.γ (g * f * (A.F ω)⁻¹) • A.m := by
  classical
  have k := h.mono l
  have i := A.ι_pos; have b := A.b_pos; have p := k.pos; have := h.pos
  have e : (Ω ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← inv_pow, d]
  have big : 100 * A.b / A.ι * (Ω ^ 2)⁻¹ ≤ δ ^ 2 * w := by grw [e, mul_comm, (div_le_iff₀ i).2 h.b]
  obtain ⟨c₁, c₂, c₃, c₄, -⟩ := A.cut
  refine ⟨(inv_pos.2 p).trans_le d, h.isLocalizedTestProfile_probe k ξ f e (by nlinarith [inv_pos.2 p]),
    fun g => (A.avg ξ).of_marks (A.marks.map fun x => A.γ (g * f * x⁻¹) • A.m), fun g ω => A.isMark _ (by dsimp; linarith), ?_, fun g z => ?_, fun g => ?_⟩
  · rw [top_eq, ← mul_sub, sub_div' i.ne', mul_comm _ A.ι, abs_mul, abs_div]
    grw [k.degree far, ← big, abs_of_pos i, abs_of_pos (by dsimp; positivity)]; dsimp; field_simp; norm_num
  · have : ∑ p ∈ (A.load ξ).support, log p / p = A.ι * (A.load ξ).degree := by
      rw [degree_eq le_rfl, Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finsupp.mem_support_iff] at hq; rw [load_apply] at hq ⊢; split_ifs at hq ⊢ <;> first | contradiction | field_simp
    rw [this]
    exact mul_le_mul ((constIndicatorProfile_le (by positivity) z).trans (by linarith [k.inv_gap 2 5, k.inv_le 5])) (by nlinarith [k.degree_le far, h.big])
      (mul_nonneg i.le (A.avg ξ).degree_nonneg) (sq_nonneg _)
  set E := fun (q : Nat.Primes) => if log q < ξ + (Ω ^ 2)⁻¹ ∨ ξ + A.y ≤ log q ∧ log q < ξ + A.y + (Ω ^ 2)⁻¹ then (1 : ℝ) else 0
  have int : Integrable (fun ω => E ω.1) (loads D (A.load ξ)) := (IsMarks.of_prime E).integrable id
  refine ⟨fun ω => E ω.1, int, ?_, ae_loads.2 fun q hq => ?_⟩
  · set u := A.ι⁻¹ • (weights (Ω ^ 2)⁻¹ ξ + weights (Ω ^ 2)⁻¹ (ξ + A.y))
    have : ∫ ω, E ω.1 ∂loads D (A.load ξ) ≤ u.degree := by
      rw [integral_loads (A.load_nonneg ξ) (Finset.subset_union_left (s₂ := u.support)) int, degree_eq (Finset.subset_union_right (s₁ := (A.load ξ).support))]
      gcongr with q
      have := mul_pos (inv_pos.2 i) (weight_pos q)
      simp only [integral_const, probReal_univ, one_mul, u, E, load_apply, Finsupp.smul_apply, Finsupp.add_apply, weights_apply, smul_eq_mul,
        mul_add, mul_ite, mul_zero, mul_one]
      generalize A.ι⁻¹ * (log q / q) = r at *; generalize (Ω ^ 2)⁻¹ = e; clear * - this c₁ c₂; grind
    simp only [u, degree_smul, map_add] at this
    dsimp only
    grw [this, (k.weight far (by positivity) le_rfl).2, (k.weight far (by positivity) (by linarith)).2, ← big]; field_simp; norm_num
  · filter_upwards [A.col_frob (k.far_good far (A.mem_of_load hq.ne').1)] with v hv lt
    have z : E q = 0 := by simp only [E] at lt ⊢; split_ifs at lt ⊢ <;> simp at lt ⊢
    obtain ⟨j, x, y⟩ : ∃ j, ξ + A.start j + (Ω ^ 2)⁻¹ ≤ log q ∧ log q < ξ + A.start j + A.length j := by
      have hq := hq.ne'
      simp only [E, load_apply, Bool.exists_bool, start, length, Bool.cond_true, Bool.cond_false, ite_ne_right_iff] at z hq ⊢
      replace hq := hq.1; generalize (Ω ^ 2)⁻¹ = e at *; clear * - z hq; grind
    refine ⟨k.far_good far (A.mem_of_load hq.ne').1, (j, g * f * (A.F (q, v))⁻¹), (rampDist₁_le_dist ..).trans (by simp [z]), fun u hu => ?_⟩
    obtain ⟨⟨a, a'⟩, c⟩ := mem_of_constIndicatorProfile_pos hu
    dsimp only [Strips.strip]
    rw [slab_apply_of_mem, z, load_apply]
    · have := weight_pos q; split_ifs <;> [linarith; (rw [mul_zero]; positivity)]
    · simp [hv, c, A.C.pos_frob]; constructor <;> linarith

end BoundsData
end Setup
end GaussianFoundations.Motives.Marks
