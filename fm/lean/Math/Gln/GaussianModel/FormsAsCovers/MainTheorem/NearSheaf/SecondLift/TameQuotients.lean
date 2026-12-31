import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RowBounds

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Model Model.Over Products Products.Lat

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a u : Deg H} {θ r B : ℝ}

def coker (M : Y.Mod H) (a b : Deg H) (s : Y.Ring) : ℝ := dim M b - Model.reach M a b s

def Cokernels (M : Y.Mod H) (a v : Deg H) (r : ℝ) : Prop := ∀ s ∈ Y.all.sec v, IsUnit s → coker M a (a + v) s ≤ r

theorem convex_of (c : IsConvex a.1) (k : IsConvex u.1) (p : 0 ≤ θ) {b : Deg H} (e : b = a + θ • u := by module) : IsConvex b.1 := e ▸ Divisors.add_mem c (Divisors.smul_mem p k)

variable (X H) in
set_option maxHeartbeats 1000000 in
theorem exists_cokernels (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {Y : X.Over} (E : Y.Sheaf H) {a u : Deg H} {θ r B : ℝ}, IsConvex u.1 → IsConvex (a - u).1 → IsConvex (K • u - a).1 → θ ∈ Set.Ioc 0 1 → 0 ≤ r →
    (∀ b : Deg H, IsConvex b.1 → IsConvex ((K + 1) • u - b).1 → dim E.M b ≤ B) → Over.Kernels E.M u (θ • u) r → Cokernels E.M a (θ • u) (C * (r + θ * B)) := by
  obtain ⟨C, pos, upper⟩ := exists_upper (H := H) d one_half_pos (K + 1)
  refine ⟨(C + 1) * (d + 4), by positivity, fun {Y} E a u θ r B cu ca ck ⟨z, l⟩ r0 bound ker s mem unit => ?_⟩
  have zero : IsConvex (0 : Deg H).1 := (convex P).Convex.zero_mem
  have B0 := dim_nonneg.trans (bound a (convex_of ca cu zero_le_one) (convex_of ck cu zero_le_one))
  obtain big | small := le_total (1 / 4) θ
  · grw [coker, ← reach_nonneg, bound _ (convex_of (θ := 1 + θ) ca cu (by positivity)) (convex_of ck cu (sub_nonneg.2 l)), ← pos.le, ← big, ← r0, ← d.cast_nonneg (α := ℝ)]; linarith
  obtain ⟨m, low, high⟩ : ∃ m : ℕ, 1 / 4 ≤ m * θ ∧ m * θ ≤ 1 / 2 := ⟨⌈1 / 4 / θ⌉₊, (div_le_iff₀ z).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ z.ne']; linarith⟩
  let row (j : ℕ) : Deg H := (1 / 2 + j * θ) • u
  have below {j} (k : j ≤ m) : 0 ≤ 1 / 2 - j * θ := sub_nonneg.2 (by grw [k, high])
  have step (j) (k : j ∈ range m) : coker E.M a (a + θ • u) s ≤ C * ((d + 1) * r + (dim E.M (row (j + 1)) - dim E.M (row j))) := by
    have := E.plain.space
    have e (a) : xs ⊤ (E.M.act (a + θ • u - θ • u) (a + θ • u) (Y.all.of (θ • u) s)).hom.range = coker E.M a (a + θ • u) s := by
      rw [add_sub_cancel_right, coker, ← Model.coker_eq (E.finite _), add_sub_cancel_left]; rfl
    have next : row (j + 1) = row j + θ • u := by simp only [row]; module
    replace k := below (mem_range_le k)
    have x := upper (h := u) (a := row j + θ • u) (b := a + θ • u) E.regular cu (convex_of (θ := (j + 1) * θ) zero cu (by positivity) (by simp only [row]; module))
      (convex_of ck cu (sub_nonneg.2 l)) (convex_of ca cu k (by simp only [row]; module))
      (N := fun b => (E.M.act (b - θ • u) b (Y.all.of (θ • u) s)).hom.range) (by
        rintro b c x comm _ ⟨v, rfl⟩
        exact ⟨_, ((Shifted.central E.M (c - b) ⟨x, Subring.mem_center_iff.2 (comm · |>.symm)⟩).comm (a := b - θ • u) (a' := c - θ • u) (by abel) (add_sub_cancel b c) _ v).symm⟩)
    have y := ker.lower (a := row j) E.regular (E.finite _) (E.finite _) (Divisors.smul_mem (by positivity) cu) (convex_of zero cu k (by simp only [row]; module)) s mem unit
    rw [e, e] at x
    exact x.trans (mul_le_mul_of_nonneg_left (by rw [coker, next]; linarith only [y]) pos)
  have sum := card_nsmul_le_sum _ _ _ step
  grw [← mul_sum, sum_add_distrib, sum_range_sub (dim E.M <| row ·), ← dim_nonneg (a := row 0),
    bound (row m) (Divisors.smul_mem (by positivity) cu) (convex_of (a := K • u - a + (a - u)) (θ := 1 + (1 / 2 - m * θ)) (Divisors.add_mem ck ca) cu (by linarith)
      (by simp only [row]; module)), sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, show B - 0 ≤ m * (4 * (θ * B)) by nlinarith only [low, B0], ← mul_add, mul_left_comm] at sum
  grw [le_of_mul_le_mul_left sum (by nlinarith only [low, z]), mul_assoc (C + 1), mul_add (d + 4 : ℝ)]
  gcongr <;> simp

theorem kernels_of_cokernels (E : Y.Sheaf H) (c : IsConvex u.1) (z : 0 < θ) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, Cokernels E.M (u + t • u) (θ • u) r) :
    Over.Kernels E.M u (θ • u) ((d + 1) * (r + θ * dim E.M u)) := fun s mem unit => by
  let row (j : ℕ) := u + (j * θ) • u
  have step (j) (k : j ∈ range ⌈1 / θ⌉₊) := sub_le_iff_le_add'.2 <| Over.Kernels.lower (b := row j) (r := r + (dim E.M (row j) - dim E.M (row (j + 1)))) (fun s m v => by
    have := h (j * θ) ⟨by positivity, (le_div_iff₀ z).1 (Nat.lt_ceil.1 (mem_range.1 k)).le⟩ s m v
    rw [show row (j + 1) = row j + θ • u by simp only [row]; module]; unfold coker at this; linarith only [this])
    E.regular (E.finite _) (E.finite _) c (by rw [add_sub_cancel_left]; exact Divisors.smul_mem (by positivity) c) s mem unit
  have sum := card_nsmul_le_sum _ _ _ step
  have low := (div_le_iff₀ z).1 (Nat.le_ceil (1 / θ))
  grw [← mul_sum, sum_add_distrib, sum_range_sub' (dim E.M <| row ·), ← dim_nonneg (a := row ⌈1 / θ⌉₊), sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    show row 0 = u by simp [row], show dim E.M u - 0 ≤ ⌈1 / θ⌉₊ * (θ * dim E.M u) by nlinarith only [low, dim_nonneg (M := E.M) (a := u)], ← mul_add, mul_left_comm] at sum
  exact sub_le_iff_le_add'.1 (le_of_mul_le_mul_left sum (by nlinarith only [low, z]))

variable {F : Lat.Frame ι X H} (E : Stage F)

abbrev sheafAt (n) : (E.Y n).Sheaf H := ⟨E.M n, E.isTame.plain n, E.isTame.regular n, (E.isTame.regular n).thick ((E.isTame.plain n).isOver · |>.finite) (E.isTame.thick n)⟩

theorem exists_bound (K : ℝ) : ∃ B > 0, ∀ᶠ n in F.𝒰, ∀ b : Deg H, IsConvex b.1 → IsConvex (K • F.deg 1 n - b).1 → dim (E.M n) b ≤ B * E.unit n := by
  obtain ⟨⟨C, p, h⟩, B, k⟩ := And.intro (E.exists_term_le 1 K) (E.bounded (F.below_deg 1))
  exact ⟨C * B ⊔ 1, by simp, k.mono fun n k b x y => (div_le_iff₀ (E.pos n)).1 (by grw [← Stage.term_top (fun _ => b), h _ x y, k, ← le_sup_left])⟩

theorem exists_rate (K : ℝ) : ∃ m ≥ (0 : ℝ), ∃ κ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ n in F.𝒰, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Over.Kernels (E.M n) (F.deg 1 n) (θ • F.deg 1 n) (m * θ ^ κ * E.unit n) ∧
    ∀ a : Deg H, IsConvex (a - F.deg 1 n).1 → IsConvex (K • F.deg 1 n - a).1 → Cokernels (E.M n) a (θ • F.deg 1 n) (m * θ ^ κ * E.unit n) := by
  obtain ⟨⟨C, p, h⟩, ⟨B, q, bound⟩, m, κ, z, k⟩ := And.intro (exists_cokernels X H K) (And.intro (exists_bound E (K + 1)) E.isTame.tame)
  refine ⟨|m| + C * (|m| + B), by positivity, κ ⊓ 1, by simpa, (bound.and k).mono fun n ⟨bound, k⟩ θ o => ?_⟩
  have := o.1; have := E.pos n
  replace k := (k θ o).mono (r' := |m| * θ ^ (κ ⊓ 1) * E.unit n) (by grw [← Real.rpow_le_rpow_of_exponent_ge o.1 o.2 (inf_le_left (a := κ)), ← le_abs_self])
  refine ⟨k.mono (by gcongr; simp; positivity), fun a x y s u v => (h (sheafAt E n) (F.convex_deg 1 n) x y o (by positivity) bound k s u v).trans ?_⟩
  grw [← le_add_of_nonneg_left (abs_nonneg m), show θ * (B * E.unit n) ≤ θ ^ (κ ⊓ 1) * (B * E.unit n) by grw [← Real.self_le_rpow_of_le_one o.1.le o.2 inf_le_right]]
  exact le_of_eq (by ring)

theorem isTame_of {Y : ι → X.Over} (N : ∀ n, (Y n).Sheaf H) {κ : Type} [Fintype κ] {t : κ → Point} (face : ∀ i, t i .slow = 0)
    (le : ∀ g n, dim (N n).M (F.deg g n) ≤ ∑ i, dim (E.M n) (F.deg (g + t i) n))
    (tame : ∃ m : ℝ, ∃ κ > (0 : ℝ), ∀ᶠ n in F.𝒰, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, Over.Kernels (N n).M (F.deg 1 n) (θ • F.deg 1 n) (m * θ ^ κ * E.unit n)) : F.IsTame E.unit (N · |>.M) := by
  replace le (g n) : dim (N n).M (F.deg g n) / E.unit n ≤ ∑ i, Stage.term (F.deg (g + t i)) (⊤ : E.Sub) ⊥ n := by
    simp only [Stage.term_top, ← sum_div]; exact div_le_div_of_nonneg_right (le g n) (E.pos n).le
  choose B h using fun i => E.bounded (F.below_deg (1 + t i))
  exact ⟨(N · |>.plain), (N · |>.regular), fun n ε p => (eventually_mem_nhdsWithin.and ((N n).eventually_kernels (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 p)).exists,
    ⟨∑ i, B i, (eventually_all.2 h).mono fun n h => (div_le_iff₀ (E.pos n)).1 ((le 1 n).trans (sum_le_sum fun i _ => h i ⊤ ⊥))⟩, tame,
    squeeze_zero (fun n => div_nonneg dim_nonneg (E.pos n).le) (le _) (by simpa using tendsto_finsetSum univ fun i _ => E.null_face (g := Function.update (1 : Point) .slow 0 + t i) (by simp [face]))⟩

theorem isTame_quotient {Y : ι → X.Over} (N : ∀ n, (Y n).Sheaf H) {κ : Type} [Fintype κ] {t : κ → Point} (face : ∀ i, t i .slow = 0)
    (le : ∀ n a, dim (N n).M a ≤ ∑ i, dim (E.M n) (a + F.deg (t i) n))
    (h : ∀ n a v r, (∀ i, Cokernels (E.M n) (a + F.deg (t i) n) v r) → Cokernels (N n).M a v (Fintype.card κ * r)) : F.IsTame E.unit (N · |>.M) := by
  refine isTame_of E N face (fun g n => by simpa only [F.deg_add] using le n _) ?_
  obtain ⟨K, l⟩ := Finite.exists_le fun p : κ × Dir => (t p.1 p.2 : ℝ)
  obtain ⟨⟨m, p, e, o, k⟩, B, q, bound⟩ := And.intro (exists_rate E (K + 2)) (exists_bound E (K + 2))
  refine ⟨(d + 1) * (Fintype.card κ * (m + B)), e, o.1, (k.and bound).mono fun n ⟨k, bound⟩ θ i => ?_⟩
  have up (i) := F.convex_sub (g := t i) (e := 1) (s := 1) (t := K) (by simpa using (l ⟨i, ·⟩)) n
  have u := F.convex_deg 1 n; have := E.pos n; have := i.1
  refine (kernels_of_cokernels (N n) u i.1 fun s b => h n _ _ _ fun j => (k θ i).2 _ (convex_of (F.convex_deg (t j) n) u b.1) (convex_of (up j) u (sub_nonneg.2 b.2))).mono ?_
  grw [le, sum_le_card_nsmul _ _ _ fun j _ => bound _ (convex_of (F.convex_deg (t j) n) u zero_le_one) (convex_of (up j) u zero_le_one), nsmul_eq_mul, card_univ,
    mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one i.1.le i.2 o.2) (by positivity)]
  exact le_of_eq (by ring)

theorem isTame_double [NeZero d] {n₀} (D : ∀ n, Double n₀ (sheafAt E n)) (above : ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ F.deg 1 n) : F.IsTame E.unit (D · |>.F.M) := by
  have same (g n) : dim (D n).F.M (F.deg g n) = dim (E.M n) (F.deg g n) :=
    ((D n).F.hilbert_eq (F.convex_deg g n)).symm.trans ((D n).hilbert ▸ (sheafAt E n).hilbert_eq (F.convex_deg g n))
  refine isTame_of E (D · |>.F) (t := fun _ : Unit => 0) (fun _ => rfl) (by simp [same]) ?_
  obtain ⟨⟨m, p, e, o, k⟩, B, q, bound⟩ := And.intro (exists_rate E 1) (exists_bound E 2)
  refine ⟨2 * B + (d + 1) * (6 * m + 3 ^ d * B), e / 3, div_pos o.1 three_pos, (k.and bound).mono fun n ⟨k, bound⟩ θ i => ?_⟩
  obtain ⟨τ, z, l, rfl⟩ : ∃ τ > (0 : ℝ), τ ≤ 1 ∧ τ ^ 3 = θ :=
    ⟨_, Real.rpow_pos_of_pos i.1 _, Real.rpow_le_one i.1.le i.2 (by simp), Real.rpow_inv_natCast_pow (n := 3) i.1.le three_ne_zero⟩
  rw [← Real.rpow_natCast_mul z.le, show (3 : ℕ) * (e / 3) = e by push_cast; ring]
  have u := F.convex_deg 1 n; have pos := E.pos n
  have zero : IsConvex (0 : Deg H).1 := (convex P).Convex.zero_mem
  have size := bound _ u (convex_of zero u zero_le_one)
  have root := Real.self_le_rpow_of_le_one z.le l o.2
  obtain big | small := le_total (1 / 2) τ
  · exact fun s _ _ => le_add_of_nonneg_of_le reach_nonneg (by grw [same, size, ← root, ← big, ← le_add_of_nonneg_right (by positivity)]; linarith)
  have two : τ + τ ^ 3 ≤ 2 * τ := by linarith [pow_le_of_le_one z.le l three_ne_zero]
  have thin {θ : ℝ} (i : θ ∈ Set.Ioc 0 1) : Over.thin (E.M n) (F.deg 1 n) (θ • F.deg 1 n) ≤ 2 * (m * θ ^ e * E.unit n) := Real.iSup_le (fun s => by
    have := (k θ i).2 (F.deg 1 n) (convex_of zero u le_rfl) (convex_of zero u le_rfl) s s.2.1 s.2.2
    rw [loss_eq ((sheafAt E n).finite _) ((sheafAt E n).finite _)]; unfold coker at this; linarith only [this, (k θ i).1 s s.2.1 s.2.2]) (by have := i.1; positivity)
  refine ((D n).kernels u u (above n) z l (mul_pos q pos) size (bound _ (convex_of (θ := τ + τ ^ 3) u u (by positivity) rfl)
    (convex_of (θ := 1 - (τ + τ ^ 3)) zero u (by linarith)))).mono ?_
  grw [thin ⟨z, l⟩, thin ⟨by positivity, by linarith⟩, Real.rpow_le_rpow (by positivity) two o.1.le, Real.mul_rpow zero_le_two z.le, Real.rpow_le_self_of_one_le one_le_two o.2,
    mul_le_mul_of_nonneg_left root (by positivity : (0 : ℝ) ≤ 3 ^ d), ← le_add_of_nonneg_left (by positivity : 0 ≤ 2 * B)]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Near.Second
