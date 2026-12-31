import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.MixedBezout
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.Weights.LawOfLargeNumbersSample

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset MeasureTheory
open ValuedField hiding move
open scoped Classical

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : K.Mod Unit} {Θ : ℝ}

theorem len_ball_modulo (z : 0 ≤ Θ) (B : K.Sub Unit) : len (ball 0) (modulo Θ B) = Θ * (1 - rk B) := by
  have k := len_twist_eq_fibreRank (lat ⊤ ⊔ sub B) z
  rw [lat_sup_sub, len_sup_of_le (by simp)] at k
  simpa [exc] using k

theorem len_modulo_le (z : 0 ≤ Θ) (h : Y ≤ ball 0) (B C : K.Sub Unit) : len Y (modulo Θ C) ≤ len Y (modulo Θ B) + Θ * dist B C := by
  have e : ball 0 ⊓ modulo Θ B = ball Θ ⊔ lat B := by rw [inf_comm, sup_inf_assoc_of_le _ (ball_le_ball z), lat]
  rw [← len_inf_of_le (Z := modulo Θ B) h, inf_comm, e, modulo]
  grw [len_triangle Y (ball Θ ⊔ lat B) (ball Θ ⊔ sub C), sup_comm _ (lat B), len_sup_of_le le_sup_left,
    len_le_mul_excess (Y := lat B) (A := C) z (le_sup_of_le_left (by grw [lat_le_ball]; simp)) (inf_le_of_right_le le_sup_right), span_lat, excess_le_dist₂]

theorem abs_len_modulo (z : 0 ≤ Θ) (h : Y ≤ ball 0) (B C : K.Sub Unit) : |len Y (modulo Θ B) - len Y (modulo Θ C)| ≤ Θ * dist B C := by
  have := len_modulo_le z h B C; have := len_modulo_le z h C B; grind [dist_comm]

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ Λ' : Levels W} {A : F.Pt → F.K.Sub Unit}
  {σ Θ δ : ℝ} {n : ℕ} {Y : F.K.Mod Unit}

theorem abs_sum_sub_le (l) {B : Slope F → F.K.Sub Unit} {S T : Finset (Slope F)} (p : 0 < n) (z : 0 ≤ Θ) (o : ∀ c, On Λ.sitesᶜ (B c)) (r : ∀ c, rk (B c) = 1 - σ)
    (h : Y ≤ ball 0) (y : Lies Λ.sitesᶜ Y) (s : #S = n ∧ (S : Set (Slope F)).Pairwise Slope.Apart) (t : #T = n ∧ (T : Set (Slope F)).Pairwise Slope.Apart) :
    |∑ c ∈ S, len Y (modulo Θ (B c)) - ∑ c ∈ T, len Y (modulo Θ (B c))| ≤ 2 * n * (total Λ l (2 * n) Θ (1 / 2) B (S ∪ T) - σ * Θ / 2) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have pn : (0 : ℝ) < n := by positivity
  let X := line F Λ l (2 * n)
  rw [← line_sites F Λ l (2 * n)] at o y
  have w (c) : ball 0 ≲ modulo Θ (B c) := ball_within le_sup_left _
  have i (c) := lies_modulo Θ (o c)
  have k := X.length_add_le (n := n) (S := S ∪ T) i w (lies_ball _ 0) .rfl h
  rw [show X.length n (ball 0) (fun c => modulo Θ (B c)) (S ∪ T) = total Λ l (2 * n) Θ (1 / 2) B (S ∪ T) by
    simp only [Line.length, ← modulo_sup, X, line_P, line_E, total, van, lat, Nat.cast_mul, Nat.cast_ofNat, div_mul_cancel_right₀ pn.ne', one_div]] at k
  have e (c) : len (ball 0) (Y ⊔ modulo Θ (B c)) = σ * Θ - len Y (modulo Θ (B c)) := by
    have := len_eq_of_le_left h _ (w c); rw [len_ball_modulo z, r] at this; linarith
  have {U V : Finset _} (u : #U = n ∧ (U : Set (Slope F)).Pairwise Slope.Apart) (v : #V = n ∧ (V : Set (Slope F)).Pairwise Slope.Apart) (a : U ⊆ S ∪ T) (b : V ⊆ S ∪ T) :
      ∑ c ∈ U, len Y (modulo Θ (B c)) - ∑ c ∈ V, len Y (modulo Θ (B c)) ≤ 2 * n * (total Λ l (2 * n) Θ (1 / 2) B (S ∪ T) - σ * Θ / 2) := by
    have a := X.sum_le_length i w y h.within (by simpa [X] using u.2) (by simp [X]; omega) a
    have b := X.sum_le_length (fun c => (Lies _).sup y (i c)) (fun c => (w c).trans_le le_sup_right) (lies_ball _ 0) .rfl (by simpa [X] using v.2) (by simp [X]; omega) b
    rw [u.1] at a; rw [v.1] at b
    grw [← k, ← a, ← b]
    simp [e, X, v.1]; field_simp; linarith
  exact abs_sub_le_iff.2 ⟨this s t subset_union_left subset_union_right, this t s subset_union_right subset_union_left⟩

variable (F) in
def collisionPt (g : G) (k : ℕ) : F.Pt := fun i => (g * fricke, -(intEmb (F.p i).gen * k))

theorem IsKernel.collisionPt_eq (h : IsKernel A) {g} (u : Usual g) (k) : A (collisionPt F g k) = A (cross (basis g) (.ofRat (rowOf g)) (.ofRat (columnOf g k))) :=
  h.dir_eq_cross (k := fun _ => k) u.row (Slope.apart_ofRat (columnOf_ne_rowOf u.row (u.column _)))
    (.of_forall fun _ => by rw [Slope.ofRat_val, emb_columnOf, mul_div_cancel₀ _ (by simpa using intEmb_ne (u.column k))])

theorem IsKernel.collisionPt_eq_lower (h : IsKernel A) (g k) : A (collisionPt F g k) = A fun _ => (g * slide (k : Adele) * fricke, 0) :=
  (h.congr <| .of_forall fun i => ⟨.upper (-((F.p i).gen * k)), by
    simp only [far_B, collisionPt, ofInt_upper, mul_assoc, dil_mul_upper, mul_right_inj]
    simp only [← mul_assoc, mul_left_inj]; simp [fricke_mul_upper, ← mul_assoc], by simp [collisionPt]⟩).symm

theorem IsKernel.continuous (h : IsKernel A) (z : F.Pt) : Continuous fun g : G => A fun i => (g * (z i).1, (z i).2) := by
  refine Metric.continuous_iff'.2 fun b η e => ?_
  obtain ⟨δ, d, k⟩ := h.near _ (half_pos e)
  filter_upwards [(continuous_move.tendsto _ |>.comp (tendsto_id.mul_const b⁻¹)).eventually_le_const (u := δ) (by simpa)] with c l
  simpa only [mul_assoc, inv_mul_cancel_left] using (k (fun _ => c * b⁻¹) (fun i => (b * (z i).1, (z i).2)) (.of_forall fun _ => l)).trans_lt (half_lt_self e)

variable (A Θ Y) in
def meanLen (b : G) : ℝ := F.slope fun y => F.slope fun x => len Y (modulo Θ (A (cross b (.ofNat y) (.ofNat x))))

theorem bdd_len_modulo (h : Y ≤ ball 0) : Bdd fun B : F.K.Sub Unit => len Y (modulo Θ B) :=
  .of_le (g := fun _ => |Θ|) (fun _ => len_nonneg ..) fun _ => len_le_abs h le_sup_left

theorem meanLen_mem (h : Y ≤ ball 0) (b) : meanLen A Θ Y b ∈ Set.Icc 0 |Θ| :=
  Weight.mem_Icc _ fun _ => Weight.mem_Icc _ fun _ => ⟨len_nonneg .., len_le_abs h le_sup_left⟩

theorem IsKernel.continuous_meanLen (k : IsKernel A) (z : 0 < Θ) (h : Y ≤ ball 0) : Continuous (meanLen A Θ Y) :=
  Metric.continuous_iff'.2 fun b η e => (k.eventually_near b (η := η / 2 / Θ) (by positivity)).mono fun c l =>
    lt_of_le_of_lt (Weight.abs_sub_le_const _ fun y => Weight.abs_sub_le_const _ fun x => by grw [abs_len_modulo z.le h, l]; field_simp; rfl) (half_lt_self e)

theorem exponents_off (k : IsKernel A) (o : ∀ z, On Λ.sitesᶜ (A z)) (o' : ∀ z, On Λ'.sitesᶜ (A z)) (r : ∀ z, rk (A z) = 1 - σ) (long : LongRows Λ' A σ)
    (mixed : Mixed Λ A σ) (z : 0 < Θ) (d : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ᶠ R in atTop, ∀ Y ≤ ball 0, Lies Λ.sitesᶜ Y → Lies Λ'.sitesᶜ Y →
      Congruence.Rows.Small R δ fun g => |(∑ j ∈ range m, len Y (modulo Θ (A (collisionPt F g j)))) / m - meanLen A Θ Y (basis g)| := by
  have d' : 0 < δ / 10 := by positivity
  obtain ⟨M', a⟩ := (long Θ z _ d').exists
  obtain ⟨M, b⟩ := (mixed Θ z _ d').exists
  obtain ⟨n, hn, e, s, h⟩ := ((eventually_gt_atTop 0).and b).exists
  filter_upwards [(tendsto_id.const_mul_atTop' two_pos).eventually a, eventually_gt_atTop 0] with m ⟨e', s', h'⟩ hm
  filter_upwards [((s.add s').const_mul zero_le_two).small_of_sum_le n |Θ| (δ' := δ / 2) (by linarith)] with R few Y l y y'
  have pm : (0 : ℝ) < m := by positivity
  have pn : (0 : ℝ) < n := by positivity
  obtain ⟨v, hv⟩ : ∃ v : _ → ℝ, ∀ B, len Y (modulo Θ B) = v B := ⟨_, fun _ => rfl⟩
  have bv : Bdd v := by simpa only [hv] using bdd_len_modulo (Θ := Θ) l
  have cv : Continuous v := (LipschitzWith.of_dist_le' (K := Θ) fun B C => by simpa only [hv] using! abs_len_modulo z.le l B C).continuous
  let ρ (g : G) := F.slope fun x => v (A (cross (basis g) (.ofRat (rowOf g)) (.ofNat x)))
  let f (g : G) := (∑ j ∈ range m, v (A (collisionPt F g j))) / m - meanLen A Θ Y (basis g)
  have row {g} (u : Usual g) : |ρ g - (∑ j ∈ range m, v (A (collisionPt F g j))) / m| ≤ 2 * e' g := by
    have := ((F.slope.pow m).abs_sub_le (f := fun x => ∑ j, v (A (cross (basis g) (.ofRat (rowOf g)) (.ofNat (x j)))))
      (g := fun _ => ∑ j ∈ range m, v (A (collisionPt F g j)))).trans (Weight.mono_ae _ (g := fun _ => m * (2 * e' g))
        ((ae_spread (insert (.ofRat (rowOf g)) (columnsOf m g)) m).mono fun x hx => ?_))
    · rw [F.slope.pow_sum fun x => v (A (cross (basis g) (.ofRat (rowOf g)) (.ofNat x)))] at this
      rw [sub_div' pm.ne', abs_div, abs_of_pos pm, div_le_iff₀' pm, mul_comm]; simpa using this
    have := abs_sum_sub_le (low F M') (B := fun x => A (cross (basis g) (.ofRat (rowOf g)) x)) hm z.le (fun _ => o' _) (fun _ => r _) l y' ⟨hx.card, hx.pairwise⟩
      ⟨u.card m, pairwise_ofRat ..⟩
    simp only [hx.sum, u.sum, ← k.collisionPt_eq u, hv] at this
    grw [this, show total _ _ (2 * m) .. ≤ _ from h' g u.row _ (by grw [card_union_le, hx.card, u.card]; simp; omega) (hx.union (subset_insert ..) (pairwise_ofRat ..))
      (forall_mem_union.2 ⟨fun x j => hx.forall_apart x j _ (by simp), u.apart m⟩) (1 / 2) (by norm_num)]
    linarith
  have sum (l' : Lattices.Lat) (T : Finset G) (u : ∀ g ∈ T, ↑g = l' ∧ Usual g) (c : #T = n) (i : Set.InjOn rowOf T) : |∑ g ∈ T, f g| ≤ ∑ g ∈ T, 2 * (e g + e' g) := by
    have i : Set.InjOn (fun g => Slope.ofRat (F := F) (rowOf g)) T := fun _ a _ b e => i a b (not_not.1 fun n => (Slope.apart_ofRat n).ne e)
    have := ((F.slope.pow (2 * n)).abs_sub_le (f := fun y => F.slope fun x => ∑ j : Fin n, v (A (cross (basis l') (.ofNat (y (j.castLE (le_double _)))) (.ofNat x))))
      (g := fun _ => F.slope fun x => ∑ g ∈ T, v (A (cross (basis l') (.ofRat (rowOf g)) (.ofNat x))))).trans (Weight.mono_ae _ (g := fun y => F.slope fun x => 2 * n *
        (total Λ (high F M) (2 * n) Θ (1 / 2) (fun c => A (cross (basis l') c (.ofNat x))) (sampled y ∪ rowsOf T) - σ * Θ / 2))
        ((ae_spread ∅ _).mono fun t ht => (Weight.abs_sub_le _).trans (Weight.mono _ fun x => ?_)))
    · simp only [Weight.map_sum, Weight.const_mul, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul,
        F.slope.pow_eval fun y => F.slope fun x => v (A (cross (basis l') (.ofNat y) (.ofNat x)))] at this
      grw [h l' T (fun g j => (u g j).1) c] at this
      rw [sum_congr (s₁ := T) (g := ρ) rfl fun g j => by rw [← (u g j).1]] at this
      have b := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := T) fun g j => row (u g j).2)
      rw [sum_congr (f := f) rfl fun g j => by unfold f; rw [(u g j).1]]
      simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, c, card_univ, Fintype.card_fin, meanLen, hv, add_sub_cancel_left, mul_assoc,
        mul_div_cancel₀ _ pn.ne', abs_le] at this b ⊢
      constructor <;> linarith [this.1, this.2, b.1, b.2]
    have ht := ht.comp (Fin.castLE_injective (show n ≤ 2 * n by omega))
    have := abs_sum_sub_le (high F M) (B := fun c => A (cross (basis l') c (.ofNat x))) hn z.le (fun _ => o _) (fun _ => r _) l y ⟨ht.card, ht.pairwise⟩
      ⟨(card_image_of_injOn i).trans c, pairwise_ofRat ..⟩
    simp only [ht.sum, sum_image i, hv] at this
    exact this.trans (by gcongr _ * (?_ - _); exact total_mono (union_subset_union_left (by simp [subset_iff])))
  have mf : Measurable f := ((continuous_finsetSum _ fun j _ => cv.comp (k.continuous fun _ => (_, _))).div_const _).measurable.sub
    ((k.continuous_meanLen z l).measurable.comp (f := fun g : G => basis g) (by fun_prop))
  have bf (g) : |f g| ≤ |Θ| := abs_sub_le_of_nonneg_of_le (div_nonneg (sum_nonneg fun _ _ => hv _ ▸ len_nonneg ..) pm.le)
    ((div_le_iff₀' pm).2 (by simpa using sum_le_sum (s := range m) fun j _ => (hv (A (collisionPt F g j))).ge.trans (len_le_abs l le_sup_left)))
    (meanLen_mem l _).1 (meanLen_mem l _).2
  simpa only [hv, add_halves, posPart_neg, posPart_add_negPart] using (few f mf (fun g => le_of_abs_le (bf g)) (fun l T u c i => le_of_abs_le (sum l T u c i)) hn).add
    (few (-f ·) mf.neg (fun g => (neg_le_abs _).trans (bf g)) (fun l T u c i => by simpa only [sum_neg_distrib] using (neg_le_abs _).trans (sum l T u c i)) hn)

end RankTwoForms.Integers.Dense
