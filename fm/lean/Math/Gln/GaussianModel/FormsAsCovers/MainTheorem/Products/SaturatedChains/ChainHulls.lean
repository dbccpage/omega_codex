import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.Defs

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Finset Stage

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {g : Point}
  {I J I' J' : W.Part} {Y Z : ℕ → W.Part} {u : ℕ → ℝ} {γ τ μ e l : ℝ} {R : ℕ}

local notation "𝐞" => Dir.by Dir.one 1

namespace Stage

noncomputable def chainDistance (g : Point) (Y Z : ℕ → W.Part) (R : ℕ) : ℝ := ∑ n ∈ range R, exc g (Y (n + 1) ⊓ Z n) (Y n) + exc g (Z R) (Y R)

theorem excess_le_slip (g) (Y Z : ℕ → W.Part) (R) : exc g (Z R) (Y R) ≤ chainDistance g Y Z R := le_add_of_nonneg_left (sum_nonneg fun _ _ => excess_nonneg₃ ..)

variable (y : Monotone Y) (z : Monotone Z) (le : ∀ n, Y n ≤ Z n)
include y z le

theorem slip_succ_eq_add_excess (g R) : chainDistance g Y Z (R + 1) = chainDistance g Y Z R + exc g (Z (R + 1)) (Y (R + 1) ⊔ Z R) := by
  rw [chainDistance, chainDistance, sum_range_succ, excess_eq_size_sub_size_of_le (le_inf (y (R.le_add_right 1)) (le R)), excess_eq_size_sub_size_of_le (sup_le (le _) (z (R.le_add_right 1))), excess_eq_size_sub_size_of_le (le R), excess_eq_size_sub_size_of_le (le (R + 1))]
  linarith [size_mod g (Y (R + 1)) (Z R)]

theorem chainDistance_eq (g R) : chainDistance g Y Z R = exc g (Z 0) (Y 0) + ∑ n ∈ range R, exc g (Z (n + 1)) (Y (n + 1) ⊔ Z n) := by
  induction R with
  | zero => simp [chainDistance]
  | succ R ih => rw [slip_succ_eq_add_excess y z le, ih, sum_range_succ, add_assoc]

theorem chainDistance_le (top : Z (R + 1) ≤ Y (R + 1)) (g) : chainDistance g Y Z R ≤ ∑ n ∈ range (R + 1), exc g (Y (n + 1) ⊓ Z n) (Y n) := by
  have := slip_succ_eq_add_excess y z le g R
  rw [chainDistance, excess_eq_zero_of_le top] at this
  linarith [excess_nonneg₃ g (Z (R + 1)) (Y (R + 1) ⊔ Z R)]

theorem sum_skew_le (g R) : ∑ n ∈ range R, skew g (Y n) (Y (n + 1)) (Z n) (Z (n + 1)) ≤ 2 * chainDistance g Y Z R := by
  have := chainDistance_eq y z le g R
  simp only [skew, chainDistance, sum_add_distrib] at this ⊢
  linarith [excess_nonneg₃ g (Z R) (Y R), excess_nonneg₃ g (Z 0) (Y 0)]

end Stage

namespace Family

variable (𝒟) in
noncomputable def price (g : Point) (I : W.Part) : ℝ := 4 * (d + 1) * Part.size (𝒟.span 𝐞 I) (g + 𝐞) - Part.size I g

theorem price_spanFunctional_sub (𝒟 : Family W) (l : I ≤ J) (g) : 𝒟.price g J - 𝒟.price g I = 4 * (d + 1) * exc (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I) - exc g J I := by
  rw [price, price, excess_eq_size_sub_size_of_le l, excess_eq_size_sub_size_of_le (𝒟.span_mono _ l)]; ring

theorem NoLowSlopeAbove.exists_between (f : 𝒟.NoLowSlopeAbove g J γ) (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) (p : 0 < τ) :
    ∃ S, 𝒟.Def g S ∧ I ≤ S ∧ S ≤ J ∧ 𝒟.NoLowSlopeAbove g S (τ + γ) ∧ 𝒟.price g S ≤ 𝒟.price g I := by
  let s := 𝒟.price g '' {S | 𝒟.Def g S ∧ I ≤ S ∧ S ≤ J ∧ 𝒟.price g S ≤ 𝒟.price g I}
  have bdd : BddBelow s := ⟨𝒟.price g I - exc g J I, Set.forall_mem_image.2 fun S m => by
    linarith [𝒟.price_spanFunctional_sub m.2.1 g, excess_mono₂ m.2.2.1 (le_refl I) g, mul_nonneg d.cast_add_one_pos.le (excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 S) (𝒟.span 𝐞 I))]⟩
  obtain ⟨_, ⟨S, ⟨a, b, c, x⟩, rfl⟩, near⟩ := exists_lt_of_csInf_lt (s := s) ⟨_, I, ⟨h, le_rfl, l, le_rfl⟩, rfl⟩ (lt_add_of_pos_right _ p)
  refine ⟨S, a, b, c, fun N n m => ?_, x⟩
  have min : 𝒟.price g S ≤ 𝒟.price g (N ⊓ J) + τ := by
    obtain y | y := le_total (𝒟.price g (N ⊓ J)) (𝒟.price g I)
    · linarith [csInf_le bdd ⟨N ⊓ J, ⟨n.inf k, le_inf (b.trans m) l, inf_le_right, y⟩, rfl⟩]
    · linarith
  have top := f (n.sup k) le_sup_right
  have sub := 𝒟.price_spanFunctional_sub m g
  rw [span_sup, excess_sup_self₂, excess_sup_self₂, excess_eq_size_sub_size_inf, excess_eq_size_sub_size_inf] at top
  simp only [price] at min sub
  linarith [mul_le_mul_of_nonneg_left (size_mono (g + 𝐞) ((𝒟.span_mono 𝐞).map_inf_le N J)) d.cast_add_one_pos.le]

theorem Lasts.nonneg {i} (h : 𝒟.Lasts i μ g I J e) (a : 𝒟.Def g I) (l : I ≤ J) : 0 ≤ e := by simpa using h a le_rfl l

theorem Lasts.kernel_le {i} (h : 𝒟.Lasts i μ g I J e) (fine : 𝒟.IsFine) (n : i ≠ .slow) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (l : I ≤ J) (z : 0 ≤ μ) :
    μ * 𝒟.kernel g (i.by 1) I J ≤ e := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨K, k, x, y, c, s⟩ := a.exists_kernel (e := i.by 1) fine b l (by simp [n]) p
  linarith [h k x y, mul_nonneg z c.1]

theorem exists_firm_chain_slip_le (y : Monotone Y) (h : ∀ n, 𝒟.Def g (Y n)) (top : Y (R + 1) = ⊤) (lasts : ∀ n ≤ R, 𝒟.Lasts .one (3 * (d + 1))⁻¹ g (Y n) (Y (n + 1)) (u n))
    (sum : ∑ n ∈ range (R + 1), u n ≤ e) (p : 0 < τ) : ∃ Z : ℕ → W.Part, (∀ n, Y n ≤ Z n) ∧ Monotone Z ∧ (∀ n, 𝒟.Def g (Z n) ∧ 𝒟.NoLowSlopeAbove g (Z n) τ) ∧
      chainDistance g Y Z R ≤ 12 * (d + 1) * e ∧ chainDistance (g + 𝐞) (fun n => 𝒟.span 𝐞 (Y n)) (fun n => 𝒟.span 𝐞 (Z n)) R ≤ 3 * e := by
  obtain ⟨Z, first, good, next⟩ : ∃ Z : ℕ → W.Part, 𝒟.price g (Z 0) ≤ 𝒟.price g (Y 0) ∧ (∀ n, Y n ≤ Z n ∧ 𝒟.Def g (Z n) ∧ 𝒟.NoLowSlopeAbove g (Z n) τ) ∧
      ∀ n, Z n ≤ Z (n + 1) ∧ 𝒟.price g (Z (n + 1)) ≤ 𝒟.price g (Y (n + 1) ⊔ Z n) := by
    choose! S a b _ f c using fun I (k : 𝒟.Def g I) => firm_top_zero.exists_between k (.top k.has) le_top p
    rw [add_zero] at f
    let Z (n : ℕ) : W.Part := n.rec (S (Y 0)) fun n I => S (Y (n + 1) ⊔ I)
    have good n : Y n ≤ Z n ∧ 𝒟.Def g (Z n) ∧ 𝒟.NoLowSlopeAbove g (Z n) τ := by
      induction n with
      | zero => exact ⟨b _ (h 0), a _ (h 0), f _ (h 0)⟩
      | succ n ih => have k := (h (n + 1)).sup ih.2.1; exact ⟨le_sup_left.trans (b _ k), a _ k, f _ k⟩
    exact ⟨Z, c _ (h 0), good, fun n => have k := (h (n + 1)).sup (good n).2.1; ⟨le_sup_right.trans (b _ k), c _ k⟩⟩
  have le n := (good n).1
  have z := monotone_nat_of_le_succ fun n => (next n).1
  have s := 𝒟.span_mono 𝐞
  have last : Z (R + 1) ≤ Y (R + 1) := top ▸ le_top
  let k₀ n := exc g (Y (n + 1) ⊓ Z n) (Y n)
  let k₁ n := exc (g + 𝐞) (𝒟.span 𝐞 (Y (n + 1)) ⊓ 𝒟.span 𝐞 (Z n)) (𝒟.span 𝐞 (Y n))
  have c : (0 : ℝ) < d + 1 := d.cast_add_one_pos
  have low : ∑ n ∈ range (R + 1), k₀ n ≤ 3 * (d + 1) * (∑ n ∈ range (R + 1), k₁ n + e) := by
    grw [← sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun n m => (inv_mul_le_iff₀ (by positivity)).1 ?_
    exact (lasts n (mem_range_succ_iff.1 m) ((h _).inf (good n).2.1) (le_inf (y n.le_succ) (le n)) inf_le_left).trans (add_le_add_left (excess_mono₂ (s.map_inf_le ..) le_rfl _) _)
  have gain m : 4 * (d + 1) * ∑ n ∈ range m, k₁ n - ∑ n ∈ range m, k₀ n ≤ 𝒟.price g (Y m) - 𝒟.price g (Z m) := by
    induction m with
    | zero => simpa using first
    | succ n ih =>
      have a : k₀ n = _ := excess_eq_size_sub_size_of_le (le_inf (y (n.le_add_right 1)) (le n)) g
      have b : k₁ n = _ := excess_eq_size_sub_size_of_le (le_inf (s (y (n.le_add_right 1))) (s (le n))) (g + 𝐞)
      have x := (next n).2
      simp only [sum_range_succ, a, b, price, span_sup] at ih x ⊢
      linarith [size_mod g (Y (n + 1)) (Z n), congrArg ((d + 1 : ℝ) * ·) (size_mod (g + 𝐞) (𝒟.span 𝐞 (Y (n + 1))) (𝒟.span 𝐞 (Z n)))]
  replace gain := gain (R + 1)
  rw [last.antisymm (le _)] at gain
  have one : ∑ n ∈ range (R + 1), k₁ n ≤ 3 * e := le_of_mul_le_mul_left (by linarith) c
  exact ⟨Z, le, z, fun n => (good n).2, (chainDistance_le y z le last g).trans (low.trans (by linarith [mul_le_mul_of_nonneg_left one c.le])),
    (chainDistance_le (s.comp y) (s.comp z) (fun n => s (le n)) (s last) _).trans one⟩

end Family

variable [NeZero d]

namespace Deform

variable {Δ : Deform F} [Δ.Fits 𝒟]

theorem IsTight.quotient (t : Δ.IsTight 𝒟 l g I J e) (z : 0 ≤ l) (j : 𝒟.Def g J) (a : 𝒟.Def g I') (b : 𝒟.Def g J') (ij : I ≤ J) (ii : I ≤ I') (jj : J ≤ J') (le : I' ≤ J') :
    Δ.IsTight 𝒟 l g I' J' (4 * (e + exc (g + 𝐞) (𝒟.span 𝐞 J') (𝒟.span 𝐞 J ⊔ 𝒟.span 𝐞 I')) -
      (Δ.φ 𝒟 g J' - l * Part.size J' g - (Δ.φ 𝒟 g I' - l * Part.size I' g))) := by
  have key {N} (n : 𝒟.Def g N) (x : I' ≤ N) (y : N ≤ J') : Δ.φ 𝒟 g J' - l * Part.size J' g ≤
      Δ.φ 𝒟 g N - l * Part.size N g + 2 * (e + exc (g + 𝐞) (𝒟.span 𝐞 J') (𝒟.span 𝐞 J ⊔ 𝒟.span 𝐞 I')) := by
    have m := le_inf ij (ii.trans x)
    have mod : Δ.φ 𝒟 g (J ⊔ N) + Δ.φ 𝒟 g (J ⊓ N) ≤ Δ.φ 𝒟 g J + Δ.φ 𝒟 g N := Row.φ_mod (L := Δ.At 𝒟 g) ⟨J, j⟩ ⟨N, n⟩
    have least := t.least (j.inf n) m inf_le_left
    have top := t.top
    rw [excess_eq_size_sub_size_of_le m] at least; rw [excess_eq_size_sub_size_of_le ij] at top; rw [← Family.span_sup]
    linarith [Δ.φ_sub_le (j.sup n) b, excess_mono₂ (le_refl (𝒟.span 𝐞 J')) (𝒟.span_mono 𝐞 (sup_le_sup_left x J)) (g + 𝐞), congrArg (l * ·) (size_mod g J N),
      mul_le_mul_of_nonneg_left (size_mono g (sup_le jj y)) z]
  refine ⟨fun N n x y => ?_, ?_⟩
  · rw [excess_eq_size_sub_size_of_le x]; linarith [key n x y, key b le le_rfl]
  · rw [excess_eq_size_sub_size_of_le le]; linarith [key a le_rfl le]

theorem exists_tight (y : Monotone Y) (z : Monotone Z) (le : ∀ n, Y n ≤ Z n) (h : ∀ n, 𝒟.Def g (Y n)) (k : ∀ n, 𝒟.Def g (Z n)) (p : 0 ≤ l)
    (t : ∀ n < R, Δ.IsTight 𝒟 l g (Y n) (Y (n + 1)) (u n)) : ∃ v : ℕ → ℝ, (∀ n < R, Δ.IsTight 𝒟 l g (Z n) (Z (n + 1)) (v n)) ∧
      ∑ n ∈ range R, v n ≤ 5 * ∑ n ∈ range R, u n + l * chainDistance g Y Z R + 4 * chainDistance (g + 𝐞) (fun n => 𝒟.span 𝐞 (Y n)) (fun n => 𝒟.span 𝐞 (Z n)) R := by
  refine ⟨_, fun n m => (t n m).quotient p (h _) (k _) (k _) (y n.le_succ) (le _) (le _) (z n.le_succ), ?_⟩
  have s := 𝒟.span_mono 𝐞
  have all : 0 ≤ ∑ n ∈ range R, (Δ.φ 𝒟 g (Y (n + 1)) - l * Part.size (Y (n + 1)) g - (Δ.φ 𝒟 g (Y n) - l * Part.size (Y n) g) + u n) := sum_nonneg fun n m => by
    have := (t n (mem_range.1 m)).least (h _) (y (n.le_add_right 1)) le_rfl
    rw [excess_eq_size_sub_size_of_le (y (n.le_add_right 1))] at this; linarith
  rw [sum_add_distrib, sum_range_sub fun n => Δ.φ 𝒟 g (Y n) - l * Part.size (Y n) g] at all
  rw [sum_sub_distrib, sum_range_sub fun n => Δ.φ 𝒟 g (Z n) - l * Part.size (Z n) g, ← mul_sum, sum_add_distrib,
    chainDistance_eq (Y := fun n => 𝒟.span 𝐞 (Y n)) (Z := fun n => 𝒟.span 𝐞 (Z n)) (s.comp y) (s.comp z) fun n => s (le n)]
  have pos n := excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 (Z n)) (𝒟.span 𝐞 (Y n))
  have last := excess_le_slip g Y Z R
  rw [excess_eq_size_sub_size_of_le (le R)] at last
  linarith [mul_le_mul_of_nonneg_left last p, Δ.φ_sub_le (h 0) (k 0), Δ.le_φ_sub (h R) (k R) (le R), pos 0, pos R, mul_le_mul_of_nonneg_left (size_mono g (le 0)) p]

end Deform

theorem exists_hulls (U : Setup F) : ∃ C : ℝ, ∀ {W : Stage F} {𝒟 : Family W} [U.Fits 𝒟] {g R} {Y : ℕ → W.Part} {u : ℕ → ℝ} {e}, Monotone Y → (∀ n, 𝒟.Def g (Y n)) → Y (R + 1) = ⊤ →
    (∀ n ≤ R, 𝒟.Lasts .one (3 * (d + 1))⁻¹ g (Y n) (Y (n + 1)) (u n)) → ∑ n ∈ range (R + 1), u n < e → ∀ τ > 0,
    ∃ Z, Y ≤ Z ∧ Monotone Z ∧ (∀ n, 𝒟.Def g (Z n) ∧ 𝒟.NoLowSlopeAbove g (Z n) τ) ∧
      (∀ t ≤ 1, letI S := 𝒟.span (Dir.one.by t); ∑ n ∈ range R, skew (g + Dir.one.by t) (S (Y n)) (S (Y (n + 1))) (S (Z n)) (S (Z (n + 1))) ≤ C * e) ∧
      ∀ ⦃Δ : Deform F⦄ ⦃v : ℕ → ℝ⦄, Δ.toSetup = U → ∀ l ∈ Set.Icc (0 : ℝ) (3 * (d + 1)), (∀ n < R, Δ.IsTight 𝒟 l g (Y n) (Y (n + 1)) (v n)) → ∑ n ∈ range R, v n ≤ e →
        ∃ v : ℕ → ℝ, ∑ n ∈ range R, v n ≤ C * e ∧ ∀ n < R, Δ.IsTight 𝒟 l g (Z n) (Z (n + 1)) (v n) := by
  refine ⟨max (|U.C 1| * (24 * (d + 1) + 6 + |U.C 1| * (3 * (d + 1) + 2))) (17 + 36 * (d + 1) ^ 2), fun {W 𝒟} fits g R Y u e y h top lasts sum τ p => ?_⟩
  have fine := fits.fine
  have e0 : 0 < e := (sum_nonneg fun n m => (lasts n (mem_range_succ_iff.1 m)).nonneg (h n) (y n.le_succ)).trans_lt sum
  obtain ⟨σ, q, small⟩ := exists_pos_mul_lt e0 R
  obtain ⟨Z, le, z, good, first, last⟩ := Family.exists_firm_chain_slip_le y h top lasts sum.le (lt_min p q)
  have k n := (good n).1
  refine ⟨Z, le, z, fun n => ⟨k n, (good n).2.mono (min_le_left ..)⟩, fun t one => le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) e0.le), ?_⟩
  · obtain ⟨reg⟩ := fits.reg.reg one_pos le_rfl
    have s := 𝒟.span_mono 𝐞
    have a : ∑ n ∈ range R, reg.irr g t (Y n) (Y (n + 1)) ≤ |U.C 1| * (3 * (d + 1) * e) := by
      have := reg.chain R one y h
      rw [← top, ← sum_range_succ fun n => 𝒟.kernel g 𝐞 (Y n) (Y (n + 1))] at this
      refine this.trans (mul_le_mul (le_abs_self _) ?_ (sum_nonneg fun _ _ => Family.kernel_nonneg ..) (abs_nonneg _))
      grw [← sum.le, mul_sum]
      exact sum_le_sum fun n m => (inv_mul_le_iff₀ (by positivity)).1 ((lasts n (mem_range_succ_iff.1 m)).kernel_le fine nofun (h _) (h _) (y n.le_succ) (by positivity))
    have b : ∑ n ∈ range R, reg.irr g t (Z n) (Z (n + 1)) ≤ |U.C 1| * (2 * e) := by
      have lack n := (((good n).2.lack_le fine (k n))).trans (min_le_right ..)
      refine (sum_le_card_nsmul _ _ _ fun n _ => (reg.irr_le (k _) (k _) (z n.le_succ) one).trans
        (mul_le_mul_of_nonneg_left (add_le_add (lack _) (lack _)) (abs_nonneg _))).trans ?_
      rw [card_range, nsmul_eq_mul]; linarith [mul_le_mul_of_nonneg_left small.le (abs_nonneg (U.C 1))]
    have step n := (reg.compare rfl (fine.scalar (.one W)) (h n) (h (n + 1)) ((add_zero g).symm ▸ k n) ((add_zero g).symm ▸ k (n + 1)) (y n.le_succ) (z n.le_succ)
      ((Scalar.map_le ..).trans (le _)) ((Scalar.map_le ..).trans (le _)) one).trans <| mul_le_mul_of_nonneg_right (le_abs_self _) <|
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)) (add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..))) (reg.nonneg ..)) (reg.nonneg ..)
    simp only [Family.defect_one, add_zero, fun n => (h n).span_zero fine, fun n => (k n).span_zero fine] at step
    refine (sum_le_sum fun n _ => step n).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, mul_assoc]
    have := sum_skew_le (Y := fun n => 𝒟.span 𝐞 (Y n)) (Z := fun n => 𝒟.span 𝐞 (Z n)) (s.comp y) (s.comp z) (fun n => s (le n)) (g + 𝐞) R
    exact mul_le_mul_of_nonneg_left (by linarith [sum_skew_le y z le g R]) (abs_nonneg _)
  · rintro Δ v rfl l ⟨l0, l1⟩ tight total
    obtain ⟨w, tight, bound⟩ := Deform.exists_tight y z le h k l0 tight
    refine ⟨w, le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) e0.le), tight⟩
    grw [bound, total, first, last, l1]; linarith

end FormsAsCovers.Summit.Products.Lat
