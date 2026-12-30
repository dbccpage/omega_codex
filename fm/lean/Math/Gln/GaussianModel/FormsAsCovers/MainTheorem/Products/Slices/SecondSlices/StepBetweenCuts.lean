import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.SliceMinimisers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.SmallKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.ApproximateSummand

namespace FormsAsCovers.Summit.Products.Lat.Second

open Grand.Limit Stage Finset Flight

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g : Point}
  {I J Y Z : W.Part} {q a b k : ℕ} {Λ l s e κ κ' M C ζ δ : ℝ}

local notation "𝐟" => Dir.by Dir.two 1

namespace IsFirst

variable [fits : Δ.Fits 𝒟] {one : 1 ≤ M} (h : IsFirst Δ 𝒟 g q Λ l I J s (e / M)) (r : Δ.Ranges 𝒟 q C l κ) (y : IsCut Δ 𝒟 g q (θ one l) κ I J Y (3 * e))

include h r y

theorem lasts (le : b ≤ 2 * q) : 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) Y) ⊤ (5 * e / M) :=
  have t := taut_scale (e' := 4 * e / M) (h.step y (h.cut_right one) y.upper le) le_rfl (by rw [mul_div_cancel₀ _ (by positivity), one_mul])
  ((t.lasts r.first.1 le_rfl).trans (h.first b le) t.right t.le le_top).mono (le_of_eq (by ring))

theorem kernel_le (size : s < k * ζ) (le : a ≤ q) :
    𝒟.kernel (g + grid q a 0 0) 𝐟 (𝒟.span (grid q a 0 0) Y) ⊤ ≤ C * (2 * C ^ 2 * ζ + (2 * (C ^ 2 + 1) * (k + 2) + 1) * (8 * e)) + e := by
  have e0 := (h.taut_zero one).nonneg
  have Cp := r.nonneg.1
  have ζp : 0 < ζ := pos_of_mul_pos_right (((excess_nonneg₃ ..).trans (h.len_le fits.fine)).trans_lt size) k.cast_nonneg
  refine (kernel_trans (𝒟.span_mono _ y.upper) ..).trans (add_le_add ?_ ((h.second a le).trans (div_le_self e0 one)))
  obtain ⟨j, few, embeds⟩ := r.embeds a le
  have t := h.step y (h.cut_right one) y.upper (Nat.zero_le _)
  have t' := h.step y (h.cut_right one) y.upper le_rfl
  have top := h.first 0 (Nat.zero_le _)
  simp only [end_two r.pos, grid_nil, add_zero, y.isDef.span_zero fits.fine, h.right.span_zero fits.fine] at t t' top
  have slope : (4 * (d + 1) : ℝ)⁻¹ ≤ (3 * (d + 1) : ℝ)⁻¹ := by gcongr; norm_num
  have key := sum_kernel_le (Δ := Δ) (one := one) (g := g) (Y := fun | 0 => Y | 1 => J | _ => ⊤) (N := 1) (u := fun _ => 4 * e) (e := 8 * e) (l := l) (κ := κ) embeds
    (div_le_one_of_le₀ (mod_cast le) (by simp)) (sq_nonneg C) (by linarith [r.first.2, mul_le_mul_of_nonneg_left r.second.1 Cp])
    (monotone_nat_of_le_succ fun | 0 => y.upper | _ + 1 => le_top) (fun | 0 => y.isDef | 1 => h.right | _ + 2 => .top h.left.has) rfl
    (fun | 0, _ => t.lasts r.first.1 slope | 1, _ => show 𝒟.Lasts _ _ g J ⊤ _ from fun N n a b => by
          linarith [top n a b, div_le_self e0 one, mul_le_mul_of_nonneg_right slope (excess_nonneg₃ g N J)])
    (by simp; linarith) (((excess_mono₂ le_rfl y.lower g).trans (h.len_le fits.fine)).trans_lt size)
    fun | 0, _ => ⟨fun N n a b => (y.least ⟨n, y.lower.trans a, b⟩).trans (by linarith), t, t'⟩
  rw [sum_range_one] at key
  rw [grid_one]
  exact key.trans (mul_le_mul_of_nonneg_right few (by positivity))

end IsFirst

def bulk (d : ℕ) (C : ℝ) : ℝ := 2 * (|C| + 1) ^ 2 * ((4 * d + 8) * (2 * (|C| + 1) ^ 2))

theorem one_le_double (C : ℝ) : 1 ≤ 2 * (|C| + 1) ^ 2 := by nlinarith [abs_nonneg C]

theorem one_le_bulk (d C) : 1 ≤ bulk d C :=
  one_le_mul_of_one_le_of_one_le (one_le_double C) (one_le_mul_of_one_le_of_one_le (by linarith [d.cast_nonneg (α := ℝ)]) (one_le_double C))

theorem middle_le {x c D i y} {t : ℚ≥0} (h : 𝒟.IsReg x c D) (eq : x.i = i) (fine : 𝒟.IsFine) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (le : I ≤ J) (l : t ≤ 1) (first : exc g J I ≤ y)
    (last : exc (g + i.by 1) (𝒟.span (i.by 1) J) (𝒟.span (i.by 1) I) ≤ y) (shut : 𝒟.kernel g (i.by 1) J ⊤ ≤ y) :
    exc (g + i.by t) (𝒟.span (i.by t) J) (𝒟.span (i.by t) I) ≤ 2 * (|c 1| + 1) ^ 2 * y := by
  subst eq; exact reg_le h fine le_rfl a b le l first last shut

theorem row_le {c D} (reg : 𝒟.IsReg F.second c D) (fine : 𝒟.IsFine) (y : 𝒟.Def g Y) (z : 𝒟.Def g Z) (le : Y ≤ Z) (k : b ≤ 2 * q)
    (shut : 𝒟.kernel (g + grid q 0 0 0) 𝐟 (𝒟.span (grid q 0 0 0) Z) ⊤ ≤ e) : letI o := grid q 0 b 0
    exc (g + o) (𝒟.span o Z) (𝒟.span o Y) ≤ 2 * (|c 1| + 1) ^ 2 * (exc g Z Y + exc (g + 𝐟) (𝒟.span 𝐟 Z) (𝒟.span 𝐟 Y) + e) := by
  have e0 := (𝒟.kernel_nonneg ..).trans shut
  have u := excess_nonneg₃ g Z Y
  have v := excess_nonneg₃ (g + 𝐟) (𝒟.span 𝐟 Z) (𝒟.span 𝐟 Y)
  rw [grid_nil, add_zero, z.span_zero fine] at shut
  rw [grid_two]
  exact middle_le (i := .two) reg rfl fine y z le (div_le_one_of_le₀ (mod_cast k) (by simp)) (le_add_of_le_of_nonneg (le_add_of_nonneg_right v) e0)
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left u) e0) (le_add_of_nonneg_of_le (add_nonneg u v) shut)

variable (F) in
theorem exists_ready (Cp : 0 ≤ C) (pos : 0 < δ) : ∃ γ > 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g q Λ l I J s M κ κ' Y Z e} {one : 1 ≤ M},
    0 < s → l ≤ 2 * (d + 1 : ℝ) → IsFirst Δ 𝒟 g q Λ l I J s (γ * s / M) → Δ.Ranges 𝒟 q C l κ → Δ.Ranges 𝒟 q C l κ' →
      IsCut Δ 𝒟 g q (θ one l) κ I J Y (3 * (γ * s)) → IsCut Δ 𝒟 g q (θ one l) κ' I J Z (3 * (γ * s)) → Y ≤ Z → κ ≤ κ' → (κ' - κ) * exc g Z Y + δ * s ≤ e →
        Δ.Ready 𝒟 g q M l κ Y Z (bulk d (Δ.C 1) * (exc g Z Y + exc (g + 𝐟) (𝒟.span 𝐟 Z) (𝒟.span 𝐟 Y) + δ * s)) e := by
  obtain ⟨ζ, ζp, small⟩ := exists_pos_mul_lt (half_pos pos) (C * (2 * C ^ 2))
  obtain ⟨k, big⟩ := exists_lt_nsmul ζp 1
  obtain ⟨γ, γp, tiny⟩ := exists_pos_mul_lt (half_pos pos) (C * (2 * (C ^ 2 + 1) * (k + 2) + 1) * 8 + 5)
  refine ⟨γ, γp, ?_⟩
  intro W 𝒟 Δ fits g q Λ l I J s M κ κ' Y Z e one sp slope h r r' y z le more room
  replace tiny := mul_lt_mul_of_pos_right tiny sp
  have e0 := mul_pos γp sp
  have five : 5 * (γ * s) ≤ δ * s := by
    linarith [mul_pos pos sp, show 0 ≤ C * (2 * (C ^ 2 + 1) * (k + 2) + 1) * 8 * γ * s by positivity]
  have mesh := mul_nonneg (sub_nonneg.2 more) (excess_nonneg₃ g Z Y)
  have second {κ Y} (r : Δ.Ranges 𝒟 q C l κ) (y : IsCut Δ 𝒟 g q (θ one l) κ I J Y (3 * (γ * s))) a (le : a ≤ q) :=
    (h.kernel_le (k := k) (ζ := ζ * s) r y (by rw [nsmul_eq_mul] at big; nlinarith) le).trans (c := δ * s) (by linarith [mul_lt_mul_of_pos_right small sp])
  have shut {κ Y} (r : Δ.Ranges 𝒟 q C l κ) (y : IsCut Δ 𝒟 g q (θ one l) κ I J Y (3 * (γ * s))) : 𝒟.HasSmallQuotientKernels g q Y (e / M) e :=
    ⟨y.isDef, fun b _ => (h.lasts r y (by omega)).mono (by gcongr; linarith), fun a k => (second r y a k).trans (by linarith)⟩
  refine ⟨one, shut r y, shut r' z, fun a la b lb => ?_, Taut.tight (w := (θ one l).both κ) ⟨y.isDef, z.isDef, le,
    fun N n a b => (y.least ⟨n, y.lower.trans a, b.trans z.upper⟩).trans (by linarith), ?_⟩,
    fun b k => (taut_scale (h.step y z le k) le_rfl (by rw [mul_div_cancel₀ _ (by positivity)]; linarith)).isTight⟩
  · have t := h.step y z le lb
    have first := row_le r.reg fits.fine y.isDef z.isDef le lb (second r' z 0 (Nat.zero_le _))
    have last := tight_grow t.isTight t.left t.right le_rfl t.le
    have top := (inv_mul_le_iff₀ (by positivity)).1 (((h.lasts r' z lb).kernel_le fits.fine nofun t.right (.top t.right.has) le_top (by positivity)).trans
      ((div_le_self (by positivity) one).trans five))
    have u := add_nonneg (excess_nonneg₃ g Z Y) (excess_nonneg₃ (g + 𝐟) (𝒟.span 𝐟 Z) (𝒟.span 𝐟 Y))
    have large := (le_add_of_nonneg_left (a := δ * s) u).trans (le_mul_of_one_le_left (by positivity) (one_le_double (Δ.C 1)))
    have same {N} (n : 𝒟.Def g N) := same_spans fits.fine n ((add_comm ..).trans (grid_add q a b)) rfl
    rw [← (same z.isDef).exc (same y.isDef), ← grid_add q a b, add_comm (grid q a 0 0), ← add_assoc, grid_one, bulk, mul_assoc (2 * _), mul_assoc (_ + 8)]
    generalize 2 * (|Δ.C 1| + 1) ^ 2 * (_ + δ * s) = x at first large ⊢
    have xp := (mul_pos pos sp).le.trans large
    have dp := mul_nonneg d.cast_nonneg xp
    exact middle_le (i := .one) (y := (4 * d + 8) * x) fits.reg rfl fits.fine t.left t.right t.le (div_le_one_of_le₀ (mod_cast la) (by simp)) (by linarith)
      (by linarith [mul_le_mul slope first (excess_nonneg₃ ..) (by positivity)]) (by linarith [mul_le_mul_of_nonneg_left large d.cast_nonneg])
  · have v κ := both_sub (Δ := Δ) (w := θ one l) (κ := κ) y.isDef le
    linarith [v κ, v κ', z.least y.1]

end FormsAsCovers.Summit.Products.Lat.Second
