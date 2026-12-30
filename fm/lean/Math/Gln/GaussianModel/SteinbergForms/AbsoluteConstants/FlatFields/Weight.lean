import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

structure Ratio where
  val : ℝ
  half_le : 2⁻¹ ≤ val
  lt_one : val < 1

theorem Ratio.pos (q : Ratio) : 0 < q.val := lt_of_lt_of_le (by simp) q.half_le

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] (q : Ratio) {W X Y Z : K.Mod ι} {Y' Z' : K.Mod κ} {c : ℝ}

def wt (Y Z : K.Mod ι) : ℝ := ∑' n : ℤ, q.val ^ n * len Y (Z ⊔ ball n)

def Ratio.unit : ℝ := ∑' n : ℤ, q.val ^ n * max (n : ℝ) 0

theorem Ratio.summable (m : ℤ) : Summable fun n : ℤ => q.val ^ n * max (n - m : ℝ) 0 := by
  have p := q.pos
  rw [← (Equiv.addRight m).summable_iff]
  refine .of_nat_of_neg ?_ (by simp [Function.comp_def])
  convert (summable_pow_mul_geometric_of_norm_lt_one 1 (r := q.val) (by simpa [abs_of_pos p] using q.lt_one)).mul_right (q.val ^ m) using 2 with n
  simp [zpow_add₀ p.ne']; ring

theorem Ratio.unit_pos : 0 < q.unit := by
  have := q.pos
  exact Summable.tsum_pos (by simpa using q.summable 0) (fun _ => by positivity) 1 (by simpa)

theorem summable_wt (Y Z : K.Mod ι) (w : Y ≲ ball 0 := by within) : Summable fun n : ℤ => q.val ^ n * len Y (Z ⊔ ball n) := by
  obtain ⟨s, l⟩ := within_ball_iff.1 w
  replace l := l.trans (ball_le_ball (Int.floor_le s))
  have := q.pos
  refine ((q.summable ⌊s⌋).mul_right (Nat.card ι : ℝ)).of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (len_nonneg ..)) fun n => ?_
  rw [mul_assoc]; gcongr
  refine len_le_mul_card (le_max_right ..) (le_sup_of_le_right ?_)
  grw [l, twist_ball]; exact ball_le_ball (by linarith [le_max_left (n - ⌊s⌋ : ℝ) 0])

theorem wt_nonneg (Y Z : K.Mod ι) : 0 ≤ wt q Y Z := tsum_nonneg fun _ => mul_nonneg (zpow_pos q.pos _).le (len_nonneg ..)

variable {q}

theorem wt_eq_of_len (m : ℤ) (h : ∀ n : ℝ, len Y (Z ⊔ ball (m + n)) = c * len Y' (Z' ⊔ ball n)) : wt q Y Z = q.val ^ m * c * wt q Y' Z' := by
  rw [wt, ← (Equiv.addLeft m).tsum_eq, wt, ← tsum_mul_left]; congr 1 with n
  simp [h, zpow_add₀ q.pos.ne']; ring

theorem wt_le_of_len (h : ∀ n : ℝ, len Y (Z ⊔ ball n) ≤ len Y' (Z' ⊔ ball n)) (w : Y ≲ ball 0 := by within) (w' : Y' ≲ ball 0 := by within) :
    wt q Y Z ≤ wt q Y' Z' :=
  (summable_wt q Y Z).tsum_le_tsum (fun _ => mul_le_mul_of_nonneg_left (h _) (zpow_pos q.pos _).le) (summable_wt q Y' Z')

theorem wt_of_le (h : Y ≤ Z) : wt q Y Z = 0 := by simp [wt, len_of_le (le_sup_of_le_left h)]

theorem wt_mono (h : W ≤ Y) (h' : Z ≤ X) (w : Y ≲ ball 0 := by within) : wt q W X ≤ wt q Y Z :=
  wt_le_of_len fun n => len_mono h (sup_le_sup_right h' _)

variable (q)

theorem wt_sup (X Y Z : K.Mod ι) (v : X ≲ ball 0 := by within) (w : Y ≲ ball 0 := by within) : wt q (X ⊔ Y) Z = wt q X (Y ⊔ Z) + wt q Y Z := by
  rw [wt, wt, wt, ← (summable_wt q X _).tsum_add (summable_wt q Y Z)]; congr 1 with n
  rw [len_sup_eq X Y (Z ⊔ ball n), sup_assoc, mul_add]

theorem wt_twist (m : ℤ) (Y Z : K.Mod ι) (w : Y ≲ ball 0 := by within) : wt q (twist m Y) (twist m Z) = q.val ^ m * wt q Y Z :=
  (wt_eq_of_len (c := 1) (Y' := Y) (Z' := Z) m fun n => by rw [one_mul, ← len_twist m Y (Z ⊔ ball n)]; simp).trans (by simp)

theorem wt_move (g) (Y Z : K.Mod ι) : wt q (move g Y) (move g Z) = wt q Y Z := by
  simp only [wt, ← len_move g Y, Hom.map_sup, move_ball]

theorem wt_map_le (f : Mat ι κ) (Y Z : K.Mod ι) (w : Y ≲ ball 0 := by within) : wt q (Y.map f) (Z.map f) ≤ wt q Y Z :=
  wt_le_of_len fun n => by
    rw [len_map f Y _]; exact len_mono_right _ (map_le_iff.1 (by grw [Lin.Sub.map_sup, map_ball_le]))

theorem wt_prod (Y Z : K.Mod ι) (Y' Z' : K.Mod κ) (v : Y ≲ ball 0 := by within) (w : Y' ≲ ball 0 := by within) :
    wt q (Y.prod Y') (Z.prod Z') = wt q Y Z + wt q Y' Z' := by
  rw [wt, wt, wt, ← (summable_wt q Y Z).tsum_add (summable_wt q Y' Z')]; congr 1 with n
  rw [← mul_add, ← len_prod Y _ Y' _, ← ball_prod, Lin.Sub.prod_sup]

theorem wt_pow (I J : K.Mod Unit) (w : I ≲ ball 0 := by within) : wt q (I.pow ι) (J.pow ι) = Nat.card ι * wt q I J :=
  (wt_eq_of_len (c := Nat.card ι) (Y' := I) (Z' := J) 0 fun n => by rw [← len_pow I (J ⊔ ball n)]; simp [Lin.Sub.pow_sup]).trans (by simp)

theorem wt_target {S : Set Site} {I J : K.Mod Unit} {A : K.Sub Unit} (i : Lies S I) (j : Lies S J) (a : On Sᶜ A) (w : I ≲ ball 0 := by within) :
    wt q I (J ⊔ sub A) = (1 - rk A) * wt q I J := by
  refine (wt_eq_of_len (c := 1 - rk A) (Y' := I) (Z' := J) 0 fun n => ?_).trans (by simp)
  have e := len_smul_left I (J ⊔ ball n) (ball 0 ⊔ sub A)
  have f := lat_sup_sub ⊤ A
  rw [lat_top] at f
  rw [f, smul_sup_eq, smul_sup_eq, len_sup_of_le (le_sup_of_le_right (by simp))] at e
  simpa [exc, sup_right_comm, mul_comm] using e

theorem wt_lat_le (B : K.Sub ι) {A : K.Sub ι} (l : lat A ≤ Z) : wt q (lat B) Z ≤ q.unit * exc B A := by
  rw [Ratio.unit, ← tsum_mul_right]
  refine (summable_wt q (lat B) Z).tsum_le_tsum (fun n => ?_) (.mul_right _ (by simpa using q.summable 0))
  have := q.pos
  rw [mul_assoc]; gcongr
  simpa using len_le_mul_excess (A := A) (Y := lat B) (Z := Z ⊔ ball n) (le_max_right (n : ℝ) 0)
    (le_sup_of_le_right (by grw [lat_le_ball, twist_ball]; exact ball_le_ball (by simp))) (le_sup_of_le_left (by grw [lat_inf_sub, inf_le_right, l]))

theorem wt_ball : wt q (ball 0 : K.Mod Unit) ⊥ = q.unit := by
  rw [wt, Ratio.unit]; congr 1 with n; congr 1
  obtain l | l := le_total (n : ℝ) 0
  · rw [bot_sup_eq, len_of_le (ball_le_ball l), max_eq_right l]
  · rw [bot_sup_eq, len_ball_ball l, max_eq_left l]; simp

theorem wt_smul_le {H : Set Site} (c : H.Countable) {I : K.Mod Unit} {P : K.Sub Unit} (i : Lies H I) (o : On H P) (y : Lies Hᶜ Y) (z : Lies Hᶜ Z)
    {m : ℤ} (l : Y ≤ ball (m + 1)) (v : I ≲ ball 0) (w : Y ≲ Z) :
    wt q (I • Y) (I • Z ⊔ sub (P.pow ι)) ≤ q.val ^ m * len Y Z * ((1 - q.val) * wt q I (sub P)) := by
  have key (n : ℝ) : len (I • Y) (I • Z ⊔ sub (P.pow ι) ⊔ ball n) ≤
      len Y Z * (len (twist m I) (sub P ⊔ ball n) - len (twist (m + 1 : ℤ) I) (sub P ⊔ ball n)) := by
    obtain ⟨G, le, gen, r, a⟩ : ∃ G ≤ I, I ≤ sub P ⊔ ball (n - (m + 1)) ⊔ G ∧ rk (span G) = gens I (sub P ⊔ ball (n - (m + 1))) ∧ Apart G (Y.prod Z) := by
      obtain ⟨G, le, gen, r⟩ := exists_generators I (sub P ⊔ ball (n - (m + 1)))
      obtain ⟨T, cT, t⟩ := exists_lies G
      obtain ⟨A, s, cA, a⟩ := Lies.exists_countable ((Lies Hᶜ).prod y z)
      obtain ⟨g, f, d⟩ := exists_perm_disjoint c cT cA (Set.subset_compl_iff_disjoint_right.1 s)
      exact ⟨move g G, Lies.fixed i f ▸ (move g).mono le, by simpa [Lies.fixed i f, On.fixed o f] using (move g).mono gen, by simpa using r,
        Lies.apart (Lies.image t g) a d.symm⟩
    have ⟨gy, gz⟩ : Apart G Y ∧ Apart G Z := have ⟨S, a, b⟩ := a; ⟨⟨S, a, (Lies.summands b).1⟩, S, a, (Lies.summands b).2⟩
    have first : I • Y ≤ G • Y ⊔ (sub (P.pow ι) ⊔ ball n) := by
      refine (smul_le_left gen).trans ?_
      rw [sup_smul_eq, sup_smul_eq, sup_comm, ball_smul, sub_smul_eq]
      exact sup_le_sup_left (sup_le_sup (sub.mono inf_le_right) (by simpa using (twist (n - (m + 1))).mono l)) _
    have wi : G • Y ≲ G • Z := Within.smul .rfl w
    have mono : G • Z ≤ I • Z := smul_le_left le
    have second : len (I • Y) (I • Z ⊔ sub (P.pow ι) ⊔ ball n) ≤ len (G • Y) (G • Z) :=
      (len_mono first (by order) (wi.sup_sup .rfl)).trans (len_sup_right _ _ (sub (P.pow ι) ⊔ ball n) wi)
    grw [second, len_smul_right G Y Z, mul_comm]
    refine mul_le_mul_of_nonneg_left ((fibreRank_le G).trans ?_) (len_nonneg ..)
    have t : twist 1 (twist m I) = twist (m + 1 : ℤ) I := by simp [add_comm]
    have := le_len_sup_twist (twist m I) (sub P ⊔ ball n) zero_le_one
    rw [len_eq_of_le_left (twist_le (twist m I) zero_le_one) (sub P ⊔ ball n), t, add_sub_cancel_right, r, ← gens_twist (m + 1 : ℤ), sup_comm (twist _ I)]
    simpa [add_comm] using this
  have := hasSum_le (fun n : ℤ => (mul_le_mul_of_nonneg_left (key n) (zpow_pos q.pos n).le).trans_eq (by ring))
    (summable_wt q (I • Y) _ ((smul_within v).trans (within_ball l 0))).hasSum
    (((summable_wt q (twist m I) (sub P)).hasSum.sub (summable_wt q (twist (m + 1 : ℤ) I) (sub P)).hasSum).mul_left (len Y Z))
  have e (m : ℤ) := twist_sub m P ▸ wt_twist q m I (sub P)
  refine this.trans_eq (show len Y Z * (wt q _ _ - wt q _ _) = _ by rw [e, e, zpow_add_one₀ q.pos.ne']; ring)

end SteinbergForms.Absolute.Flat
