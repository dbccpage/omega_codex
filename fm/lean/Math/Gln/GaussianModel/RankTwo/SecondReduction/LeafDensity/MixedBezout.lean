import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LevelLine
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Hartogs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SmallErrors

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset
open ValuedField hiding move
open scoped Classical

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ Λ' : Levels W} {A : F.Pt → F.K.Sub Unit}
  {σ Θ v : ℝ} {M n : ℕ} {l : F.I → ℝ} {B : Slope F → F.K.Sub Unit} {S : Finset (Slope F)}

theorem le_double (n : ℕ) : n ≤ 2 * n := by omega

theorem ball_le_van : ball Θ ≤ van Λ l n Θ B S := Finset.le_inf fun _ _ => le_sup_left

theorem len_le_abs {K : Lin} [Tensor K] [ValuedField K] {Y Z : K.Mod Unit} (h : Y ≤ ball 0) (k : ball Θ ≤ Z) : len Y Z ≤ |Θ| := by
  simpa using len_le_mul_card (Y := Y) (Z := Z) (abs_nonneg Θ) (by grw [h, ← k, twist_ball, ← le_abs_self, add_zero])

theorem total_le_abs : total Λ l n Θ v B S ≤ |Θ| := len_le_abs (lat_le_ball _) ball_le_van

theorem total_mono {T} (h : S ⊆ T) : total Λ l n Θ v B S ≤ total Λ l n Θ v B T := len_mono_right _ (inf_mono h) ((lat_within_ball ..).trans_le ball_le_van)

theorem bdd_len_van {P : Type*} {Y : P → F.K.Mod Unit} (h : ∀ z, Y z ≤ ball 0) (B : P → _) (S : P → _) : Bdd fun z => len (Y z) (van Λ l n Θ (B z) (S z)) :=
  .of_le (g := fun _ => |Θ|) (fun _ => len_nonneg ..) fun z => len_le_abs (h z) ball_le_van

@[fun_prop] theorem bdd_total {P : Type*} (B : P → Slope F → _) (S : P → _) : Bdd fun z => total Λ l n Θ v (B z) (S z) := bdd_len_van (fun _ => lat_le_ball _) ..

theorem RowBezout.extra_le [NeZero n] {b y e k} {T : Finset (Slope F)} (h : RowBezout Λ A σ M n Θ b y e) (z : 0 ≤ Θ) (o : ∀ z, On Λ.sitesᶜ (A z))
    (r : ∀ z, rk (A z) = 1 - σ) {U : Finset (Slope F)} (u : #U ≤ 2 * n) (d : (U : Set (Slope F)).Pairwise Slope.Apart) (a : ∀ x ∈ U, x.Apart y) (s : S ⊆ U) (t : T ⊆ U)
    (c : #S = k) (le : k ≤ n) : (line F Λ (low F M) n).extra Θ (fun x => A (cross b y x)) k S T ≤ n * e := by
  have i := union_subset s t
  have p := (line F Λ (low F M) n).le_size (A := fun x => A (cross b y x)) (S := S) z (by simp [o]) (fun _ => r _) (by simpa using d.mono s) (by simpa [c])
  have q := (line F Λ (low F M) n).size_union Θ (fun x => A (cross b y x)) k S T
  have := mul_le_mul_of_nonneg_left (h _ ((card_le_card i).trans u) (d.mono i) (fun x m => a x (i m)) (k / n)
    ⟨by positivity, div_le_one_of_le₀ (mod_cast le) (by simp)⟩) n.cast_nonneg
  rw [← line_size, q, mul_add, mul_left_comm, mul_div_cancel₀ _ (NeZero.ne _)] at this
  rw [c] at p; linarith

def columnsOf (m : ℕ) (g : G) : Finset (Slope F) := (range m).image fun k => .ofRat (columnOf g k)

theorem Usual.injective {g} (h : Usual g) : Function.Injective fun k => Slope.ofRat (F := F) (columnOf g k) :=
  Function.injective_iff_pairwise_ne.2 fun _ _ n => (Slope.apart_ofRat ((columnOf_injOn g).ne (h.column _) (h.column _) n)).ne

theorem Usual.card {g} (h : Usual g) (m) : #(columnsOf (F := F) m g) = m := by simp [columnsOf, card_image_of_injective _ h.injective]

theorem Usual.sum {g} (h : Usual g) (m) (f : Slope F → ℝ) : ∑ x ∈ columnsOf m g, f x = ∑ k ∈ range m, f (.ofRat (columnOf g k)) := sum_image h.injective.injOn

theorem Usual.apart {g} (h : Usual g) (m) : ∀ x ∈ columnsOf (F := F) m g, x.Apart (.ofRat (rowOf g)) :=
  forall_mem_image.2 fun _ _ => Slope.apart_ofRat (columnOf_ne_rowOf h.row (h.column _))

theorem pairwise_ofRat {α : Type} (T : Finset α) (f : α → Fld) : (T.image fun k => Slope.ofRat (F := F) (f k) : Set (Slope F)).Pairwise Slope.Apart := by
  rw [coe_image]; rintro _ ⟨j, -, rfl⟩ _ ⟨k, -, rfl⟩ n; exact Slope.apart_ofRat (by grind)

theorem Spread.union {y : Fin n → F.I → ℕ} {T} (h : Spread S y) (s : T ⊆ S) (d : (T : Set (Slope F)).Pairwise Slope.Apart) :
    ((sampled y ∪ T : Finset _) : Set (Slope F)).Pairwise Slope.Apart := by
  rw [coe_union]; exact Set.pairwise_union.2 ⟨h.pairwise, d, fun a i b j _ => have := h.forall_apart a i b (s j); ⟨this, this.symm⟩⟩

theorem mixed (o : ∀ z, On Λ.sitesᶜ (A z)) (o' : ∀ z, On Λ'.sitesᶜ (A z)) (d : Disjoint Λ'.sites Λ.sites) (r : ∀ z, rk (A z) = 1 - σ)
    (long : LongRows Λ' A σ) (random : RandomRows Λ' A σ) (columns : LongColumns Λ A σ) : Mixed Λ A σ := by
  intro Θ hΘ δ hδ
  obtain ⟨η, rfl⟩ : ∃ η, δ = 12 * η := ⟨δ / 12, by ring⟩
  have hη : 0 < η := by linarith
  have two : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  obtain ⟨M', a, b⟩ := ((long Θ hΘ η hη).and (random Θ hΘ η hη)).exists
  obtain ⟨m, hm, ⟨eL, sL, hL⟩, eR, bR, sR, hR⟩ := ((eventually_gt_atTop 0).and (two.eventually (a.and b))).exists
  filter_upwards [(eventually_all_finset (range m)).2 fun k _ => columns k Θ hΘ η hη] with M h
  filter_upwards [two.eventually ((eventually_all_finset _).2 h), eventually_ge_atTop 2] with n h hn
  choose! eC sC hC using h
  have : NeZero (2 * m) := ⟨by omega⟩; have : NeZero (2 * n) := ⟨by omega⟩
  have pm : (0 : ℝ) < m := by positivity
  have pn : (0 : ℝ) < n := by positivity
  have sE : Small η fun g => (m : ℝ)⁻¹ * ∑ k ∈ range m, eC k g := by simpa [pm.ne'] using (Small.sum _ sC).const_mul (inv_pos.2 pm).le
  obtain ⟨E, sE, hE⟩ : ∃ E, Small η E ∧ ∀ g, ∑ k ∈ range m, eC k g = m * E g := ⟨_, sE, by simp [pm.ne']⟩
  have s := ((sR.const_mul (c := 8) (by simp)).add (sE.const_mul zero_le_two)).add sL
  refine ⟨_, (s.add ((small_special (δ := η / (n * Θ)) (by positivity)).const_mul (c := n * Θ) (by positivity))).mono (by field_simp; norm_num), fun l T hT cT => ?_⟩
  have z : 0 ≤ σ := by have := r fun _ => (1, 0); linarith [rk_le_one (A fun _ => (1, 0))]
  by_cases! u : ∃ g ∈ T, ¬Usual g
  · obtain ⟨g, i, u⟩ := u
    refine (Weight.le_const _ fun _ => Weight.le_const _ fun _ => total_le_abs).trans (le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀' pn).2 ?_))
    exact le_trans (by simpa [u, abs_of_pos hΘ] using s.nonneg g) (single_le_sum (fun g _ => add_nonneg (s.nonneg g) (by positivity)) i)
  obtain ⟨g₀, i₀, least⟩ := exists_le_of_sum_le (s := T) (f := E) (g := fun _ => (∑ g ∈ T, E g) / n) (card_pos.1 (by omega)) (by simp [cT, mul_div_cancel₀ _ pn.ne'])
  let Q : Quadric F.K _ _ := ⟨line F Λ' (low F M') (2 * m), line F Λ (high F M) (2 * n), fun x y => A (cross (basis l) y x), Θ, by simpa, by simp [o'], by simp [o]⟩
  let t (x R) := total Λ (high F M) (2 * n) Θ (1 / 2) (fun c => A (cross (basis l) c x)) R
  let x (g k) (y : Fin (2 * n) → F.I → ℕ) := letI V := van Λ (high F M) (2 * n) Θ fun c => A (cross (basis l) c (.ofRat (columnOf g k)))
    len (lat (Grid.polys F Λ (high F M) (3 / 4)) ⊓ V (sampled y)) (V {.ofRat (rowOf g)})
  have bx (g k) : Bdd (x g k) := bdd_len_van (fun _ => inf_le_of_left_le (lat_le_ball _)) ..
  let U : Finset (Slope F) := rowsOf T ∪ T.biUnion (columnsOf m)
  have key (y : Fin (2 * n) → _) (hy : Spread U y) (c : Fin (2 * m) → _) (hc : Spread (U ∪ sampled y) c) :
      ∑ j : Fin m, 2 * n * t (.ofNat (c (j.castLE (le_double _)))) (sampled y ∪ rowsOf T) ≤
        ∑ k ∈ range m, 2 * n * t (.ofRat (columnOf g₀ k)) (sampled y) + ∑ j, 2 * m * eR l (y j) +
          ∑ g ∈ T, ((∑ j, 2 * m * eR l (y j)) / (n / 2 : ℕ) + ∑ k ∈ range m, 2 * n * x g k y + 2 * m * eL g) := by
    have hc' := hc.comp (Fin.castLE_injective (show m ≤ 2 * m by omega))
    have sub : (sampled fun j : Fin m => c (j.castLE (le_double _))) ⊆ sampled c := by simp [subset_iff]
    have cU {g} (i : g ∈ T) : columnsOf m g ⊆ U := (subset_biUnion_of_mem _ i).trans subset_union_right
    have rU {g} (i : g ∈ T) : .ofRat (rowOf g) ∈ U := mem_union_left _ (mem_image_of_mem _ i)
    have row {g a e S S' k} (i : g ∈ T) (h : RowBezout Λ' A σ M' (2 * m) Θ (basis l) a e) (v : a ∈ U ∪ sampled y) (w : ∀ x ∈ columnsOf m g, x.Apart a) :=
      h.extra_le (S := S) (T := S') (k := k) hΘ.le o' r (U := sampled c ∪ columnsOf m g) (by grw [card_union_le, hc.card, (u g i).card]; omega)
        (hc.union ((cU i).trans subset_union_left) (pairwise_ofRat ..)) (forall_mem_union.2 ⟨fun x j => hc.forall_apart x j a v, w⟩)
    have old {g S S' k} (i : g ∈ T) (j) := row (S := S) (S' := S') (k := k) i (hR l (y j)) (by simp) fun x h => (hy.apart j x (cU i h)).symm
    have := Q.sum_size_le (v := n) (w := n / 2) _ (sampled c) (sampled y) (columnsOf m g₀) T (fun g => .ofRat (rowOf g)) (columnsOf m)
      (fun g i => by simpa only [Q, line_apart, line_N, hc'.card, (u g i).card] using ⟨pairwise_ofRat .., by omega, fun x j => (hy.forall_apart x j _ (rU i)).symm⟩)
      sub (by simpa [Q] using hc'.pairwise) (hc'.card.ge.trans' hm) (by simp [Q, hc'.card]; omega) (by omega) (by omega) (by simp [Q]; omega)
    have size (x R) : Q.Y.size Q.Θ (Q.A x) n R = 2 * n * t x R := by simp [Q, t, div_mul_cancel_right₀ pn.ne']
    simp only [size, hc'.card, hc'.sum, hy.sum, (u g₀ i₀).sum] at this
    push_cast at row old
    refine this.trans ?_
    gcongr _ + ∑ j, ?_ + ∑ g ∈ T, ((∑ j, ?_) / _ + ?_ + ?_) with j _ g i j
    · exact old i₀ j subset_union_right subset_union_left ((u g₀ i₀).card m) (by omega)
    · exact old i j subset_union_left subset_union_right (by rw [hc.card, (u g i).card, two_mul]) (by rw [(u g i).card, two_mul])
    · rw [(u g i).sum]; gcongr with k
      simp only [Q, Line.extra, line_van, line_ε, div_inv_eq_mul, mul_comm (len ..), Nat.cast_mul, Nat.cast_ofNat, line_P, x]
      refine mul_le_mul_of_nonneg_left (len_mono_left (inf_le_inf_right _ (lat_mono (polys_mono _ _ _ ?_))) _ ?_) (by positivity)
      · push_cast; grw [Nat.cast_div_le]; field_simp; norm_num
      · exact (within_ball (inf_le_of_left_le (lat_le_ball _)) _).trans_le ball_le_van
    · exact row i (hT g i ▸ hL g (u g i).row) (mem_union_left _ (rU i)) ((u g i).apart m) subset_union_right (sub.trans subset_union_left) ((u g i).card m) (by omega)
  have := (F.slope.pow (2 * n)).mono_ae ((ae_spread U _).mono fun y hy => (F.slope.pow (2 * m)).mono_ae ((ae_spread _ _).mono (key y hy)) (by unfold t; fun_prop))
    (by unfold t; fun_prop) (by unfold t; fun_prop)
  have one (R) (j : Fin (2 * m)) := F.slope.pow_eval (fun x => t (.ofNat x) R) j
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add, Weight.map_sum, Weight.const_mul, Weight.div_const, Weight.pow_eval, one] at this
  have first (k) (j : k ∈ range m) : (F.slope.pow (2 * n) fun y => t (.ofRat (columnOf g₀ k)) (sampled y)) ≤ σ * Θ / 2 + eC k g₀ := by
    simpa only [hT g₀ i₀] using (hC k j g₀ (u _ i₀).row ((u _ i₀).column _)).1
  have second (g) (i : g ∈ T) : ∑ k ∈ range m, 2 * n * F.slope.pow (2 * n) (x g k) ≤ m * E g := hE g ▸ sum_le_sum fun k j => by
    simpa only [hT g i, Nat.cast_mul, Nat.cast_ofNat] using (hC k j g (u _ i).row ((u _ i).column _)).2
  have zR : 0 ≤ F.slope (eR l) := hT g₀ i₀ ▸ sR.nonneg g₀
  simp only [sum_add_distrib] at this
  grw [sum_le_sum second, ← mul_sum (range m), sum_le_sum first, sum_add_distrib, hE, least,
    ← show (n : ℝ) / 3 ≤ (n / 2 : ℕ) from (div_le_iff₀ three_pos).2 (mod_cast by omega)] at this
  rw [sum_congr rfl fun g i => by rw [hT g i, ite_eq_right (not_not.2 (u g i))]]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, card_range, cT, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, t] at this ⊢
  have zE := sum_nonneg (s := T) fun g _ => sE.nonneg g
  generalize F.slope.pow (2 * n) _ = X at this ⊢
  field_simp at this ⊢; linarith

end RankTwoForms.Integers.Dense
