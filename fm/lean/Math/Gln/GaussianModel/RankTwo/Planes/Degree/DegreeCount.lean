import Gln.GaussianModel.RankTwo.Planes.Degree.Defs
import Gln.GaussianModel.RankTwo.Planes.Degree.ZerosAndPoles

noncomputable section
namespace RankTwoForms.Planes.Degree
open GaussianFoundations Maass Finset Filter Real
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {S : Set Site} {a c ε θ : ℝ} {n m k : ℕ} {Z Z' : Finset ℤ} {V : L.Div}
  {X : ℤ → L.Sub Unit} {Y Y' : L.Sub Unit} {p : RayPrime}

variable (W) in
def Agrees (X : ℤ → L.Sub Unit) (Z : Finset ℤ) (θ ε : ℝ) : Prop := ∃ C, ∀ᶠ ζ : ℕ in atTop, ∃ V : Z → L.Div, Pairwise (fun t u => V t ⊓ V u = 0) ∧
  ∀ t, Modulus W (V t) ∧ Divides W (V t) θ (ζ - t) ∧ θ * (log ζ - C) ≤ ddeg (V t) ∧ distAt (V t) (X t) (X ζ) ≤ ε

variable (W) in
structure Takes (p : RayPrime) (θ ε : ℝ) (m : ℕ) (X : ℤ → L.Sub Unit) (Z : Finset ℤ) (Y : L.Sub Unit) : Prop where
  card : #Z = m
  distinct : (Z : Set ℤ).Pairwise fun t u => ¬(p : ℤ) ∣ t - u
  near : ∀ t ∈ Z, distAt (power W p θ) (X t) Y ≤ ε

namespace Jets
section
variable (J : Jets W S a n k)

def space (X : ℤ → L.Sub Unit) (Z : Finset ℤ) : L.Sub (Fin n) := Z.inf fun t => (J.long t).preimage ((X t).pow _)

theorem le_rk_space (r : ∀ t, rk (X t) = 1 / 2) : n ≤ rk (J.space X Z) + #Z * ((k + 1) / 2) := by
  have := rk_le_rk_add_excess (Z.inf fun t => (J.long t).preimage ⊤) (J.space X Z)
  grw [space, exc_finsetInf_le_sum₂, sum_le_sum fun t _ => Lin.Map.excess_preimage_le₄ ..] at this
  simp [excess_of_ge₂, r] at this
  rw [space]; linarith

theorem rk_le {K} (h : ∃ᶠ ζ in atTop, rk ((J.short ζ).image K) ≤ c) : rk K ≤ n * c := by
  obtain ⟨Z, s, e⟩ := (Nat.frequently_atTop_iff_infinite.1 h).exists_subset_card_eq n
  calc rk K = exc K (Z.inf fun ζ => (J.short ζ).ker) := by
        rw [← excess_bot₂]; congr; exact (eq_bot_iff.2 fun x m => by simpa using J.injective e.ge (by simpa using m)).symm
    _ ≤ exc (Z.inf fun _ => K) (Z.inf fun ζ => (J.short ζ).ker) := excess_mono₃ le_inf_const le_rfl
    _ ≤ _ := by simpa [e] using (exc_finsetInf_le_sum₂ ..).trans (sum_le_sum fun ζ m => (Lin.Map.rk_image ..).ge.trans (s m))

end
variable (J : Jets W S a (m * k) (k + 1))

theorem exc_red_power_space_le (o : 0 < θ) (T : Takes W p θ ε m X Z Y) (s : On S Y) (y : rk Y = 1 / 2) (r : ∀ t, rk (X t) = 1 / 2) :
    exc ((red (power W p θ) Y).pow _) (red (power W p θ) (J.space X Z)) ≤ m * ((k + 2) * ε + 1) := by
  have h := J.interpolate X o (by rw [T.card]; gcongr; omega) T.distinct s
  have := J.le_rk_space (Z := Z) r
  grw [sum_le_sum T.near] at h
  rw [excess_swap₂]
  simp [T.card, y, space] at h this ⊢; linarith

theorem eventually_exc_image_space_le (o : 0 < a) (e : 0 < ε) (m0 : 0 < m) (z : #Z = m) (b : ∀ t, Bdl (X t)) (s : ∀ t, On S (X t)) :
    Agrees W X Z ((k + 1 : ℕ) * a) ε → ∀ᶠ ζ : ℕ in atTop, ∀ A, Bdl A → dist A (X ζ) ≤ ε → ht A ≤ ε * m * a * log ζ → exc ((J.short ζ).image (J.space X Z)) A ≤ (2 * k + 4) * ε := by
  rintro ⟨C, H⟩
  have T := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [H, eventually_gt_atTop 1, (T.const_mul_atTop (r := ε * m * a) (by positivity)).eventually_ge_atTop
    (ht (J.space X Z) + m * a * (k * log 2 + (k + 1) * |C|))] with ζ ⟨V, dis, H⟩ big large A bdl near low
  have h := zeros_le_poles (J.mor ζ) (K := J.space X Z) ?_ (fun t => ?_) dis (Bdl.finsetInf fun t _ => Bdl.relPreimage (J.bdl t) (Bdl.pow (b t))) bdl
  · have r := (excess_le_rk₂ ((J.short ζ).image (J.space X Z)) A).trans (rk_le_one _)
    generalize exc ((J.short ζ).image (J.space X Z)) A = ρ at *
    by_contra! lt
    have ρ0 : 0 ≤ ρ - 2 * ε := by nlinarith [k.cast_nonneg (α := ℝ)]
    have l : 0 < log ζ := log_pos (mod_cast big)
    have zeros t : exc ((red (V t) (J.short ζ).graph).relImage (red (V t) (J.space X Z))) (red (V t) A) ≤ 2 * ε := by
      obtain ⟨v, d, -, n⟩ := H t
      grw [space, inf_le t.2, J.taylor v d (s t), excess_le_dist₂, ← distAt_eq v.1, distAt_triangle v.1 _ (X ζ), n, distAt_le_dist v.1, dist_comm, near]
      linarith
    replace h := (sum_le_sum fun t _ => mul_le_mul (H t).2.2.1 (sub_le_sub_left (zeros t) ρ) ρ0 (H t).1.pos.le).trans h
    simp only [sum_const, card_univ, Fintype.card_coe, z, nsmul_eq_mul, map_smul, smul_eq_mul, W.degree_infty] at h
    have x : C * (ρ - 2 * ε) ≤ |C| := by nlinarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ m * a * (k + 1))
    have := mul_lt_mul_of_pos_left lt (by positivity : 0 < m * a * log ζ)
    have := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ m * a * k * log 2)
    push_cast [Function.comp] at h large; linarith
  all_goals have l : 0 ≤ (m * k : ℕ) * a * (log ζ + log 2) := by positivity
  · exact fun z => mul_nonneg l (W.infty_nonneg z)
  · ext z
    have d : min (W.infty.1 z) ((V t).1 z) = 0 := congr($(infty_inf (H t).1).1 z)
    change min (_ * W.infty.1 z) ((V t).1 z) = 0
    obtain ⟨e, h⟩ | ⟨e, h⟩ := min_eq_iff.1 d <;> rw [e] at h ⊢
    exacts [by simpa, min_eq_right (mul_nonneg l h)]

include J in
theorem distAt_le (o : 0 < a) (e : 0 < ε) (m0 : 0 < m) (θ0 : 0 < θ) (v : PosDiv (power W p θ)) (b : ∀ t, Bdl (X t)) (s : ∀ t, On S (X t))
    (r : ∀ t, rk (X t) = 1 / 2) (T : Takes W p θ ε m X Z Y) (T' : Takes W p θ ε m X Z' Y') (y : On S Y ∧ rk Y = 1 / 2) (y' : On S Y' ∧ rk Y' = 1 / 2)
    (g : Agrees W X Z ((k + 1 : ℕ) * a) ε) (g' : Agrees W X Z' ((k + 1 : ℕ) * a) ε)
    (H : ∃ᶠ ζ : ℕ in atTop, ∃ A, Bdl A ∧ dist A (X ζ) ≤ ε ∧ ht A ≤ ε * m * a * log ζ) :
    k * distAt (power W p θ) Y Y' ≤ 4 + 8 * (k + 2) ^ 2 * ε := by
  have up : rk (J.space X Z ⊔ J.space X Z') ≤ (m * k : ℕ) * (1 / 2 + (4 * k + 9) * ε) := J.rk_le <| H.mp <| by
    filter_upwards [J.eventually_exc_image_space_le o e m0 T.card b s g, J.eventually_exc_image_space_le o e m0 T'.card b s g'] with ζ h h' ⟨A, b, n, l⟩
    grw [rk_le_rk_add_excess _ A, Lin.Map.image_sup, excess_sup_le₂, h A b n l, h' A b n l, rk_le_rk_add_excess A (X ζ), excess_le_dist₂, n, r]
    linarith
  have := rk_le_rk_add_excess ((red (power W p θ) Y).pow _ ⊔ (red (power W p θ) Y').pow _) (red _ (J.space X Z) ⊔ red _ (J.space X Z'))
  grw [excess_sup_sup, J.exc_red_power_space_le θ0 T y.1 y.2 r, J.exc_red_power_space_le θ0 T' y'.1 y'.2 r, Lax.sup_le, Spec.rk_eq, up, rk_sup_eq_dist] at this
  simp [y.2, y'.2, ← distAt_eq v] at this
  refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ (by positivity)
  linarith [show 0 ≤ m * (10 * k + 24) * ε by positivity]

end Jets
end RankTwoForms.Planes.Degree
