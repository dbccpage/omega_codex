import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.Kernels.Jets

noncomputable section
namespace RankTwoForms.Square.Factor
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Far Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor)
  {x : PrimePlace L} {χ ψ : Posn → ℝ} {ε : ℝ} {ξ t : Posn} {ℓ θ h τ : ℝ} {N : ℕ} {n : ℤ} {U V A B : L.Sub ι}

def jetsOver (χ ψ : Posn → ℝ) (U A : L.Sub ι) : ℝ := F.width * exc U (A ⊔ (F.K (χ + ψ)).pow ι) / mass ψ

@[simp] theorem jetsOver_zero : F.jetsOver 0 ψ U A = F.jets ψ U A := by simp [jetsOver, jets]

theorem jetsOver_sup : F.jetsOver χ ψ (U ⊔ V) ⊥ = F.jetsOver χ ψ U V + F.jetsOver χ ψ V ⊥ := by simp only [jetsOver, exc, bot_sup_eq, sup_assoc]; ring

theorem width_mul_excess_kernel_add (p : Profile χ) (q : Profile ψ) (m : mass χ + mass ψ ≤ F.width) : F.width * exc (F.K χ) (F.K (χ + ψ)) = mass ψ := by
  rw [excess_of_ge₂ (F.K_add_le_left p q), mul_sub, F.rk_K p (by linarith [q.mass_nonneg]), F.rk_K (p.add q) (mass_add p q ▸ m), mass_add p q]; ring

theorem jetsOver_le_card (p : Profile χ) (q : Profile ψ) (m : mass χ + mass ψ ≤ F.width) (u : U ≤ (F.K χ).pow ι) : F.jetsOver χ ψ U A ≤ Nat.card ι := by
  have := F.width_pos
  refine div_le_of_le_mul₀ q.mass_nonneg (by simp) ?_
  grw [excess_mono₃ u le_sup_right, excess_pow, mul_left_comm, F.width_mul_excess_kernel_add p q m]

structure Scales (ε : ℝ) (χ : Posn → ℝ) (ℓ θ h : ℝ) (N : ℕ) : Prop where
  profile : Profile χ
  small : ε ≤ 1 / 2
  long : 0 < ℓ
  short : sideOf ℓ ≤ ε
  pos : 0 < h
  thin : h ≤ ε * θ
  layers : θ ≤ ε * h * N
  wide : mass χ + ℓ * (θ + h) ≤ F.width

namespace Scales
variable {F} (s : F.Scales ε χ ℓ θ h N)
include s

theorem volume_le : ℓ ≤ ε := (le_sideOf ℓ).trans s.short
theorem ε_pos : 0 < ε := s.long.trans_le s.volume_le
theorem thick : 0 < θ := pos_of_mul_pos_right (s.pos.trans_le s.thin) s.ε_pos.le
theorem N_pos : (0 : ℝ) < N := pos_of_mul_pos_right (s.thick.trans_le s.layers) (mul_pos s.ε_pos s.pos).le
theorem two_le : 2 * h ≤ θ := by nlinarith [s.thin, s.thick, s.small]
theorem wide_strip : mass χ + mass (strip ξ ℓ θ) ≤ F.width := by rw [mass_strip s.long.le]; linarith [s.wide, mul_pos s.long s.pos]
theorem mass_add_mass_strip_le_width : mass χ + mass (strip ξ ℓ h) ≤ F.width := by rw [mass_strip s.long.le]; linarith [s.wide, mul_pos s.long s.thick]

end Scales

variable [Q.Crossings]

def layerLoss (x : PrimePlace L) (τ : ℝ) (χ ψ : Posn → ℝ) (N : ℕ) (U : L.Sub ι) : ℝ := F.width / mass ψ *
  ∑ j ∈ .range N, Q.loss x τ (U ⊓ (F.K (χ + (j / N : ℝ) • ψ)).pow ι) ((F.K (χ + ((j + 1) / N : ℝ) • ψ)).pow ι)

variable (u : 0 < Q.unit x) (e : t = ξ + n • x.1.frob)
include u e

theorem reductionRankModulo_strips (c : Profile χ) (p : 0 ≤ h) (l : h ≤ θ) :
    Q.reductionRankModulo x ((θ - h) * exp (min ξ.1 t.1)) (F.K (χ + strip ξ ℓ θ)) (F.K (χ + strip t ℓ h)) = 0 := by
  have := Crossings.vanishes F (τ := (θ - h) * exp (min ξ.1 t.1)) n u c (profile_strip (ξ := ξ) (ℓ := ℓ) (p.trans l)) (profile_strip (ξ := t) (ℓ := ℓ) p) le_rfl <|
    .of_forall fun σ k => by
      have b := mem_boxAt_of_strip k; have a := add_mem_boxAt.1 (e ▸ b)
      have : exp (min ξ.1 t.1) * exp (-min σ.1 (σ + n • x.1.frob).1) ≤ 1 := by
        rw [← exp_add, exp_le_one_iff, add_neg_nonpos_iff]; exact min_le_min a.1.1.le b.1.1.le
      rw [strip_of_mem a, strip_of_mem b]; nlinarith
  simp only [T_width, inf_top_eq] at this
  rw [reductionRankModulo, this, zero_div]

theorem length_strips (z : n ≠ 0) (c : Profile χ) (p : 0 ≤ h) (q : 0 ≤ θ) (l : 0 ≤ ℓ) (k : sideOf ℓ ≤ 1 / 2) (m : mass χ + ℓ * (θ + h) ≤ F.width) (a : 0 ≤ τ) :
    τ * (ℓ * h - F.width * Q.reductionRankModulo x τ (F.K (χ + strip ξ ℓ θ)) (F.K (χ + strip t ℓ h))) ≤ ℓ * (exp (min ξ.1 t.1 + sideOf ℓ) * θ * h) := by
  have far {n : ℤ} (z : n ≠ 0) : Disjoint (boxAt ξ ℓ) (boxAt (ξ + n • x.1.frob) ℓ) := disjoint_boxAt_of_dist <| by
    have : sideOf ℓ ≤ log x.1 := by linarith [log_two_gt_d9, log_le_log two_pos (show (2 : ℝ) ≤ x.1 from mod_cast x.1.2.two_le)]
    grw [dist_self_add_right, ← Posn.abs_fst_le, Prod.smul_fst, zsmul_eq_mul, abs_mul, ← show (1 : ℝ) ≤ |(n : ℝ)| from mod_cast Int.one_le_abs z, one_mul,
      ← le_abs_self, this, RayPrime.frob_fst]
  have := Crossings.length F (a := τ * Q.unit x) u c (profile_strip (ξ := ξ) (ℓ := ℓ) q) (profile_strip (ξ := t) (ℓ := ℓ) p)
    (openProfile_iff.1 (openProfile_strip p)).2.2.1 (strip_inf_strip q p (e ▸ far z))
    (by rw [mass_add (by profile) (by profile), mass_add c (by profile), mass_strip l, mass_strip l]; linarith) le_rfl (by positivity)
  have b : cross (n • x.1.frob) (strip ξ ℓ θ) (strip t ℓ h) ≤ mass (strip ξ ℓ (exp (min ξ.1 t.1 + sideOf ℓ) * θ * h)) := by
    refine integral_mono_of_nonneg (.of_forall fun σ => ?_) (profile_strip (by positivity)).integrable (.of_forall fun σ => ?_) <;>
      simp only [strip_apply, Pi.zero_apply] <;> split_ifs with a b <;> first | positivity | (simp only [mul_zero, zero_mul]; positivity) | skip
    gcongr; rw [← min_add_add_right]; exact min_le_min a.2.1.le b.2.1.le
  rw [tsum_eq_single n fun k z => integral_eq_zero_of_ae <| .of_forall fun σ => by
    by_contra c
    have b := mem_boxAt_of_strip (right_ne_zero_of_mul c)
    refine disjoint_left.1 (far (sub_ne_zero.2 z.symm)) (mem_boxAt_of_strip (right_ne_zero_of_mul (left_ne_zero_of_mul c))) ?_
    rwa [← add_mem_boxAt (t := k • x.1.frob), add_assoc, ← add_smul, sub_add_cancel, ← e]] at this
  simp only [T_width, inf_top_eq, excTo_eq_reductionRankModulo, mass_strip l] at this b
  exact le_trans (le_of_mul_le_mul_left (by linarith) u) b

variable {F} (z : n ≠ 0) (s : F.Scales ε χ ℓ θ h N) (d : 2 * τ ≤ h * exp (min ξ.1 t.1)) (l : U ≤ (F.K χ).pow ι)
include z s d l

theorem Scales.far_image : F.jetsOver χ (strip ξ ℓ θ) U ⊥ ≤ F.width / (ℓ * h) * Q.reductionRankModulo x (θ * exp (min ξ.1 t.1)) U ((F.K (χ + strip t ℓ h)).pow ι) +
    4 * Nat.card ι * ε + F.layerLoss x τ χ (strip ξ ℓ θ) N U := by
  have ⟨c, small, long, short, pos, thin, layers, wide⟩ := s
  have := s.thick; have := s.N_pos; have := s.two_le; have := s.ε_pos; have w := F.width_pos
  have η : θ / N ≤ ε * h := (div_le_iff₀ s.N_pos).2 layers
  have η' : θ / N ≤ h / 2 := by nlinarith
  set m := exp (min ξ.1 t.1) with hm; have : 0 < m := exp_pos _
  let C (j : ℕ) := χ + strip ξ ℓ (j / N * θ)
  have C0 : C 0 = χ := by simp [C]
  have CN : C N = χ + strip ξ ℓ θ := by simp only [C, div_self s.N_pos.ne', one_mul]
  have Cs j : C (j + 1) = C j + strip ξ ℓ (θ / N) := by simp only [C, add_assoc, ← strip_add]; congr 2; push_cast; ring
  have Cp j : Profile (C j) := c.add (profile_strip (by positivity))
  have anti j : (F.K (C (j + 1))).pow ι ≤ (F.K (C j)).pow ι := pow_mono (Cs j ▸ F.K_add_le_left (Cp j) (by profile))
  have a : 0 < (θ - h) * m := by nlinarith
  have b : τ ≤ (h - θ / N) * m := by nlinarith
  have key := excTo_layers x.2 (a := (θ - h) * m * Q.unit x) (b := (h - θ / N) * m * Q.unit x) (by gcongr ?_ * _ * _; linarith [div_pos s.thick s.N_pos])
    (U := U) (Φ := (F.K (χ + strip t ℓ h)).pow ι) (K := fun j => (F.K (C j)).pow ι) (M := fun j => (F.K (C j + strip t ℓ h)).pow ι)
    (V := fun j => U ⊓ (F.K (C j)).pow ι) N fun j => ⟨inf_le_left, inf_le_right, anti j, pow_mono <|
      F.K_anti (by profile) ((Cp j).add (by profile)) (add_le_add_left (le_add_of_nonneg_right (profile_strip (by positivity)).nonneg) _)⟩
  have back j : Q.reductionRankModulo x ((h - θ / N) * m) (F.K (C j + strip t ℓ h)) (F.K (C (j + 1))) = 0 := by
    rw [Cs, hm, min_comm]; exact F.reductionRankModulo_strips (n := -n) u (by simp [e]) (Cp j) (by positivity) (by linarith)
  simp only [excTo_eq_reductionRankModulo, reductionRankModulo_pow, back, C0, CN, hm ▸ F.reductionRankModulo_strips u e c pos.le (by linarith : h ≤ θ), mul_zero, add_zero, ← Finset.mul_sum,
    ← mul_sub] at key
  have piece : F.width * ((θ - h) * m) * ∑ j ∈ .range N, (Q.reductionRankModulo x ((θ - h) * m) (F.K (C j)) (F.K (C j + strip t ℓ h)) -
      Q.reductionRankModulo x ((θ - h) * m) (F.K (C (j + 1))) (F.K (C j + strip t ℓ h))) ≤ m * exp (sideOf ℓ) * ℓ * θ * h := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (ℓ * (exp (min ξ.1 t.1 + sideOf ℓ) * (θ / N) * h)) fun j k => ?_).trans_eq (by simp [exp_add, ← hm]; field_simp)
    have k : mass (C j) + ℓ * (θ / N + h) ≤ F.width := by
      have : (j + 1 : ℝ) / N ≤ 1 := (div_le_one s.N_pos).2 (mod_cast Finset.mem_range.1 k)
      rw [mass_add c (by profile), mass_strip long.le]; linear_combination wide + ℓ * θ * this
    have h₁ := F.length_strips u e z (Cp j) pos.le (by positivity) long.le (short.trans small) k a.le
    have h₂ := F.width_mul_excess_kernel_add (ψ := strip t ℓ h) (Cp j) (by profile) (by rw [mass_strip long.le]; linarith [show 0 < ℓ * (θ / N) by positivity])
    grw [Q.reductionRankModulo_le_excess x _ (F.K (C j)), Cs]; rw [mass_strip long.le] at h₂; linear_combination h₁ + (θ - h) * m * h₂
  have first := F.width_mul_excess_kernel_add c (profile_strip pos.le) (s.mass_add_mass_strip_le_width (ξ := t))
  rw [mass_strip long.le, excess_of_ge₂ (F.K_add_le_left c (by profile)), ← Q.reductionRankModulo_of_ge _ _ u a (F.K_add_le_left c (by profile))] at first
  obtain ⟨J, hJ⟩ : ∃ J, J = F.width / (ℓ * θ) * ∑ j ∈ .range N, Q.reductionRankModulo x ((h - θ / N) * m) (U ⊓ (F.K (C j)).pow ι) ((F.K (C (j + 1))).pow ι) := ⟨_, rfl⟩
  have total : F.jetsOver χ (strip ξ ℓ θ) U ⊥ = F.width / (ℓ * θ) * ∑ j ∈ .range N, exc (U ⊓ (F.K (C j)).pow ι) ((F.K (C (j + 1))).pow ι) := by
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (anti _), jetsOver, bot_sup_eq, mass_strip long.le]
    rw [Finset.sum_range_sub' fun j => rk (U ⊓ (F.K (C j)).pow ι), C0, CN, inf_eq_left.2 l]; ring
  have J₀ : 0 ≤ J := hJ ▸ mul_nonneg (by positivity) (Finset.sum_nonneg (by simp))
  have J₁ : J ≤ Nat.card ι := by
    grw [← F.jetsOver_le_card (A := ⊥) c (profile_strip s.thick.le) (s.wide_strip (ξ := ξ)) l, total, hJ]; gcongr; apply reductionRankModulo_le_excess
  have J₂ : F.jetsOver χ (strip ξ ℓ θ) U ⊥ ≤ J + F.layerLoss x τ χ (strip ξ ℓ θ) N U := by
    simp only [total, hJ, layerLoss, mass_strip long.le, ← mul_add, ← Finset.sum_add_distrib, smul_strip, C, Nat.cast_succ]
    gcongr; grw [← Q.loss_anti _ _ b]; simp [loss]
  grw [J₂, ← Q.reductionRankModulo_mono_depth _ _ (show (θ - h) * m ≤ θ * m by nlinarith), add_le_add_iff_right]
  obtain ⟨I, hI⟩ : ∃ I, I = F.width / (ℓ * h) * Q.reductionRankModulo x ((θ - h) * m) U ((F.K (χ + strip t ℓ h)).pow ι) := ⟨_, rfl⟩
  have I₀ : 0 ≤ I := hI ▸ mul_nonneg (by positivity) (by simp)
  rw [← hI]; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)] at hI hJ
  have ex : exp (sideOf ℓ) ≤ 1 + 2 * ε := by
    linarith [le_abs_self (exp (sideOf ℓ) - 1), abs_of_pos (sideOf_pos long) ▸ abs_exp_sub_one_le (x := sideOf ℓ) (by rw [abs_of_pos (sideOf_pos long)]; linarith)]
  have fin : (θ - h) * Nat.card ι * h + (h - θ / N) * J * θ ≤ (θ - h) * I * h + Nat.card ι * exp (sideOf ℓ) * θ * h := by
    apply le_of_mul_le_mul_left _ (show 0 < m * Q.unit x * ℓ by positivity)
    linear_combination F.width * key + Q.unit x * Nat.card ι * piece + m * Q.unit x * ((h - θ / N) * hJ - (θ - h) * (hI + Nat.card ι * first))
  apply le_of_mul_le_mul_left _ (show 0 < θ * h by positivity)
  linear_combination fin + J * θ * η + Nat.card ι * θ * h * ex + Nat.card ι * h * thin + h * h * I₀ + ε * h * θ * J₁

variable (l' : V ≤ (F.K χ).pow ι)
include l'

theorem Scales.lower (X) {Y : L.Sub ι} (y : (F.K (χ + strip t ℓ h)).pow ι ≤ Y) : F.jetsOver χ (strip ξ ℓ θ) (U ⊔ V) ⊥ ≤
    F.width / (ℓ * h) * (Q.reductionRankModulo x (θ * exp (min ξ.1 t.1)) X Y + exc U X + exc V Y + exc Y ((F.K (χ + strip t ℓ h)).pow ι) + Q.loss x τ U V) +
      4 * Nat.card ι * ε + F.layerLoss x τ χ (strip ξ ℓ θ) N (U ⊔ V) := by
  have := F.width_pos; have := s.long; have := s.pos
  have k : τ ≤ θ * exp (min ξ.1 t.1) := by nlinarith [s.two_le, exp_pos (min ξ.1 t.1)]
  grw [s.far_image u e z d (sup_le l l'), Q.reductionRankModulo_triangle _ _ _ Y, reductionRankModulo_sup_le, Q.reductionRankModulo_le_excess _ _ V, Q.reductionRankModulo_le_excess _ _ Y,
    Q.reductionRankModulo_triangle _ _ U X, Q.reductionRankModulo_le_excess _ _ U, Q.loss_anti _ _ k]
  apply le_of_eq; ring

omit l' in
theorem Scales.upper (V X) {Y : L.Sub ι} (y : (F.K (χ + strip t ℓ h)).pow ι ≤ Y) :
    F.width / (ℓ * h) * Q.reductionRankModulo x (θ * exp (min ξ.1 t.1)) X Y + F.jetsOver χ (strip ξ ℓ θ) U ⊥ ≤ F.jetsOver χ (strip ξ ℓ θ) U V +
      F.width / (ℓ * h) * (exc U X + exc V Y + exc X ((F.K (χ + strip t ℓ h)).pow ι) + Q.loss x τ V ((F.K (χ + strip ξ ℓ θ)).pow ι)) +
      5 * Nat.card ι * ε + F.layerLoss x τ χ (strip ξ ℓ θ) N (U ⊓ (V ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι)) := by
  have := F.width_pos; have := s.long; have := s.pos; have := s.thick; have := s.two_le; have m := exp_pos (min ξ.1 t.1)
  have h₁ := s.far_image u e z d (U := U ⊓ (V ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι)) (inf_le_of_left_le l)
  have h₂ := Q.reductionRankModulo_le_add_depth (x := x) ((F.K (χ + strip ξ ℓ θ)).pow ι) ((F.K (χ + strip t ℓ h)).pow ι) (θ := (θ - h) * exp (min ξ.1 t.1))
    (θ' := θ * exp (min ξ.1 t.1)) (by nlinarith) (by positivity)
  grw [Q.reductionRankModulo_pow x ((θ - h) * _), F.reductionRankModulo_strips u e s.profile s.pos.le (by linarith), ← sub_mul, sub_sub_cancel, abs_of_pos (by positivity),
    mul_div_mul_right _ _ m.ne', mul_le_mul_of_nonneg_right ((div_le_iff₀ s.thick).2 s.thin) (exc_nonneg ..)] at h₂
  have h₃ := F.jetsOver_le_card (ι := ι) (A := ⊥) s.profile (profile_strip s.pos.le) (s.mass_add_mass_strip_le_width (ξ := t))
    (pow_mono (F.K_add_le_left s.profile (profile_strip (ξ := ξ) (ℓ := ℓ) s.thick.le)))
  simp only [jetsOver, bot_sup_eq, mass_strip s.long.le] at h₁ h₃ ⊢
  generalize (F.K (χ + strip ξ ℓ θ)).pow ι = Ψ, (F.K (χ + strip t ℓ h)).pow ι = K at *
  have h₄ := Q.reductionRankModulo_four x (θ * exp (min ξ.1 t.1)) X Y (U ⊓ (V ⊔ Ψ)) K
  grw [Q.reductionRankModulo_le_excess _ _ X K, Q.reductionRankModulo_mono _ _ inf_le_left (le_refl X), Q.reductionRankModulo_le_excess _ _ U X, Q.reductionRankModulo_mono _ _ inf_le_right (le_refl Y), reductionRankModulo_sup_le,
    Q.reductionRankModulo_le_excess _ _ V, Q.reductionRankModulo_of_le _ _ y, Q.reductionRankModulo_mono _ _ (le_refl Ψ) y, h₂, Q.loss_anti _ _ (show τ ≤ θ * exp (min ξ.1 t.1) by nlinarith)] at h₄
  have h₅ : exc U Ψ = exc U (V ⊔ Ψ) + exc (U ⊓ (V ⊔ Ψ)) Ψ := by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc]
  have := s.ε_pos
  linear_combination h₁ + F.width / (ℓ * h) * h₄ + ε * h₃ + F.width / (ℓ * θ) * h₅

omit u e z d l l' in
theorem Scales.layer (a : On F.sitesᶜ A) (t) : ∃ X, X = (F.K (χ + strip t ℓ h)).pow ι ⊔ A ⊓ (F.K χ).pow ι ∧
    F.width / (ℓ * h) * exc X ((F.K (χ + strip t ℓ h)).pow ι) = rk A ∧ (∀ U ≤ (F.K χ).pow ι, F.width / (ℓ * h) * exc U X = F.jetsOver χ (strip t ℓ h) U A) ∧
    ∀ B x θ, On F.sitesᶜ B → F.width / (ℓ * h) * Q.reductionRankModulo x θ X ((F.K (χ + strip t ℓ h)).pow ι ⊔ B ⊓ (F.K χ).pow ι) = Q.reductionRankModulo x θ A B := by
  have k := F.K_add_le_left s.profile (profile_strip (ξ := t) (ℓ := ℓ) s.pos.le)
  have r : F.width / (ℓ * h) * (rk (F.K χ) - rk (F.K (χ + strip t ℓ h))) = 1 := by
    rw [← excess_of_ge₂ k, div_mul_eq_mul_div, F.width_mul_excess_kernel_add s.profile (profile_strip s.pos.le) s.mass_add_mass_strip_le_width, mass_strip s.long.le,
      div_self (mul_pos s.long s.pos).ne']
  refine ⟨_, rfl, ?_, fun U l => ?_, fun B x θ b => ?_⟩
  · rw [excess_of_ge₂ le_sup_left, rk_layer_pow (F.indep_K a _) (F.indep_K a _) k, rk_pow]; linear_combination rk A * r
  · rw [jetsOver, mass_strip s.long.le, ← sup_inf_assoc_of_le _ (pow_mono k), excess_eq_rank_sub_rank_inf₂, inf_left_comm, inf_eq_left.2 l, excess_eq_rank_sub_rank_inf₂, inf_comm, sup_comm]; ring
  · rw [Q.reductionRankModulo_layer x θ a b (F.on_K _) (F.on_K _) k, ← mul_assoc, r, one_mul]

variable (a : On F.sitesᶜ A) (b : On F.sitesᶜ B)
include a b

theorem Scales.jets_le : F.jetsOver χ (strip ξ ℓ θ) U V ≤ Q.reductionRankModulo x (θ * exp (min ξ.1 t.1)) A B + (rk B - F.jetsOver χ (strip ξ ℓ θ) V ⊥) +
    F.jetsOver χ (strip t ℓ h) U A + F.jetsOver χ (strip t ℓ h) V B + 4 * Nat.card ι * ε +
    (F.width / (ℓ * h) * Q.loss x τ U V + F.layerLoss x τ χ (strip ξ ℓ θ) N (U ⊔ V)) := by
  obtain ⟨X, -, -, h₁, h₂⟩ := s.layer a t
  obtain ⟨Y, y, h₃, h₄, -⟩ := s.layer b t
  have := s.lower u e z d l l' X (Y := Y) (y ▸ le_sup_left)
  rw [jetsOver_sup] at this; linarith [h₁ U l, h₄ V l', y ▸ h₂ B x (θ * exp (min ξ.1 t.1)) b]

theorem Scales.le_jets : Q.reductionRankModulo x (θ * exp (min ξ.1 t.1)) A B ≤ F.jetsOver χ (strip ξ ℓ θ) U V + (rk A - F.jetsOver χ (strip ξ ℓ θ) U ⊥) +
    F.jetsOver χ (strip t ℓ h) U A + F.jetsOver χ (strip t ℓ h) V B + 5 * Nat.card ι * ε +
    (F.width / (ℓ * h) * Q.loss x τ V ((F.K (χ + strip ξ ℓ θ)).pow ι) + F.layerLoss x τ χ (strip ξ ℓ θ) N (U ⊓ (V ⊔ (F.K (χ + strip ξ ℓ θ)).pow ι))) := by
  obtain ⟨X, -, h₃, h₁, h₂⟩ := s.layer a t
  obtain ⟨Y, y, -, h₄, -⟩ := s.layer b t
  linarith [s.upper u e z d l V X (Y := Y) (y ▸ le_sup_left), h₁ U l, h₄ V l', y ▸ h₂ B x (θ * exp (min ξ.1 t.1)) b]

end RankTwoForms.Square.Factor
