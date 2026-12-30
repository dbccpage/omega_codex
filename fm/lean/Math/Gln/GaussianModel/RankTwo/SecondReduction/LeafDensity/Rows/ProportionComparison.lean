import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RowComparison
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Exponents
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.Colengths

noncomputable section
namespace RankTwoForms.Integers.Dense.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Finset ValuedField Lin.Sub
open Lattices hiding move
open Component.JetRanks (plane Mesh Avoids Bounded Full along)
open scoped Classical
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {A : F.Pt → F.K.Sub Unit} {σ d δ Θ : ℝ}
  {m n M N : ℕ} {κ : Type} [Finite κ] {S U V : Finset (Slope F)} [NeZero N]

theorem gens_le_total (l) {B : Slope F → F.K.Sub Unit} (z : 0 ≤ Θ) (o : ∀ c, On Λ.sitesᶜ (B c)) (r : ∀ c, rk (B c) = 1 - σ) (u : U ⊆ S) (c : #U = N)
    (a : (U : Set (Slope F)).Pairwise Slope.Apart) :
    gens (lat (Grid.polys F Λ l (1 / 2))) (van Λ l (2 * N) Θ B S) ≤ total Λ l (2 * N) (1 + Θ) (1 / 2) B S - σ * Θ / 2 := by
  have p : (0 : ℝ) < N := mod_cast NeZero.pos N
  have k := (line F Λ l (2 * N)).le_size (S := U) z (by simpa using o) r (by simpa) (by simp; omega)
  rw [line_size, c, Nat.cast_mul, div_mul_cancel_right₀ p.ne', Nat.cast_two, ← one_div] at k
  grw [total_mono u] at k
  have e : twist 1 (van Λ l (2 * N) Θ B S) = van Λ l (2 * N) (1 + Θ) B S := by simp [van]
  have w (Θ) : ball 0 ≲ van Λ l (2 * N) Θ B S := ball_within ball_le_van _
  have := w Θ; have := w (1 + Θ)
  grw [← gens_twist 1, ← one_mul (gens ..), le_len_sup_twist _ _ zero_le_one, total, len_eq_of_le_left (twist_le _ zero_le_one) (van ..), ← e,
    len_twist 1 (lat (Grid.polys F Λ l (1 / 2))) (van Λ l (2 * N) Θ B S), sup_comm]
  rw [total] at k; nlinarith

variable [Countable F.I] {P : F.Polys} (dis : Disjoint P.low.sites Λ.sites) [NeZero m] [NeZero n]

omit [Countable F.I] [NeZero m] in
theorem apart_coordinate {y} {c : Fin m → Slope F} (a : Pairwise fun j k => (c j).Apart (c k)) (b : ∀ j, (c j).Apart y) : Apart fun j => coordinate y (c j) := fun j k h => by
  filter_upwards [(a h.symm).isUnit, (b j).isUnit, (b k).isUnit] with i a b d
  simp only [coordinate]; rw [Ring.inverse_sub_inverse (by simp [b, d])]; simp [a, b, d]

variable (h : IsPlain (P.low.sites ∪ Λ.sites) A σ)

variable (A n κ) in
def Pair.cut (x : Pair F d (P.low.sites ∪ Λ.sites)) (b : G) (c : Fin m → Slope F) (y : Slope F) : ℝ :=
  x.colen (relations (n / m) κ (fun j => coordinate y (c j)) (fun j => A (cross b y (c j))) P) / n

include dis h

section
variable (x : Pair F d (P.low.sites ∪ Λ.sites)) [NeZero M] (b : G) {c : Fin m → Slope F} (one : δ ≤ 1) (thin : M / (2 * N : ℕ) < δ * (n / m))
  (fit : 2 * n ≤ Nat.card κ) (rows : (S : Set (Slope F)).Pairwise Slope.Apart) (cols : Pairwise fun j k => (c j).Apart (c k)) (apart : ∀ j, ∀ y ∈ S, (c j).Apart y)
include fit cols apart

omit dis in
theorem excess_top_relations {y} (k : y ∈ S) : exc ⊤ (relations (n / m) κ (fun j => coordinate y (c j)) (fun j => A (cross b y (c j))) P) = n * σ := by
  have e : m * (n / m : ℝ) = n := mul_div_cancel₀ _ (NeZero.ne _)
  rw [corank_relations (apart_coordinate cols (apart · y k)) (by simp [NeZero.pos]) (e.trans_le (Nat.cast_le.2 (by omega))) (fun _ => On.mono (h.off _) (by simp))
    fun _ => h.rk_eq _, e]

include one thin rows

theorem Pair.sum_cut_le_gens {s t : Finset S} (card : #s = #t) (wide : #t * M + 2 * N * Nat.card κ < N * M) :
    ∑ y ∈ s, x.cut A n κ b c y + #t * σ ≤ ∑ y ∈ t, x.cut A n κ b c y + 2 * N * (1 + δ) *
      ((∑ j, gens (lat (Grid.polys F Λ (high F M) (1 / 2))) (van Λ (high F M) (2 * N) (d + d + n) (fun y => A (cross b y (c j))) S)) / m) := by
  have pN := NeZero.pos N; have pn := NeZero.pos n; have pm := NeZero.pos m; have p := x.pos; have pd := p.trans_le x.short
  have cancel : m * (n / m : ℝ) = n := mul_div_cancel₀ _ (NeZero.ne _)
  let G : Mesh (plane M P dis) S (Fin m) (2 * N) (n / m) := ⟨fun j => -.gen (F.p j.1), (·.1.num ·.1), fun k j => (c k).num j.1, fun y j => A (cross b y (c j))⟩
  have : G.Good := ⟨by positivity, .of_forall fun _ => (Grid.LocalRingAtPrime.associated_gen _).neg_left, fun y z n => along (rows y.2 z.2 (Subtype.coe_ne_coe.2 n)).isUnit, fun _ _ n => along (cols n).isUnit,
    fun y j => along (apart j y y.2).isUnit, fun _ _ => h.off _⟩
  have rel (y : S) : (G.disc y).rel κ = _ := rel_disc (k := fun j => coordinate y.1 (c j)) (B := fun j => A (cross b y.1 (c j))) dis M (by positivity)
  have lattice {Y : F.K.Mod Unit} (o : Lies (P.low.sites ∪ Λ.sites)ᶜ Y) (u : Y ≤ ball 0) (v : ball d ≤ Y) : Avoids (plane M P dis).all Y ∧ Bounded Y ∧ Full Y :=
    ⟨⟨o⟩, ⟨u.within⟩, ⟨ball_within v _⟩⟩
  obtain ⟨_, _, _⟩ := lattice x.lies.1 x.int (x.deep.trans x.le)
  obtain ⟨_, _, _⟩ := lattice x.lies.2 (x.le.trans x.int) x.deep
  have column (j : Fin m) : G.column (ball 0) (d + d + n) G.y univ j = van Λ (high F M) (2 * N) (d + d + n) (fun y => A (cross b y (c j))) S := by
    rw [van, ← S.inf_attach]
    exact inf_congr rfl fun y _ => by simp only [G, Component.JetRanks.plane_zeros, zeros_num, twist_ball, add_zero]
  have key := (G.exceeds (ball 0) (κ := κ) (s := univ) (s₂ := t) (ε' := (1 + δ) * (n / m)) (Θ := d + d + n) (v := 1 / 2) (subset_univ _) le_rfl
    (by simp only [Component.JetRanks.plane_unit]; linarith) (by grw [← fit, one, div_le_self n.cast_nonneg (Nat.one_le_cast.2 pm)]; norm_num) (by positivity)
    (by rw [Component.JetRanks.plane_unit]; rify at wide ⊢; field_simp; linarith) one_half_lt_one.le (add_sub_cancel ..).ge).sum_len_le (k := d) x.int
    (by simpa using x.deep.trans x.le) x.le x.kill p.le (by simp [cancel]; omega) (by simpa [cancel] using x.short) (subset_univ s) (by rw [card])
  have e (y) : len (x.M.pow κ) (x.Y.pow κ ⊔ sub (relations (n / m) κ (fun j => coordinate y (c j)) (fun j => A (cross b y (c j))) P)) = x.cut A n κ b c y * n * x.θ := by
    rw [cut, colen]; field_simp
  simp only [rel, e, fun y : S => excess_top_relations h b fit cols apart y.2, column, ← sum_mul, sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_ball_eq, twist_zero,
    Component.JetRanks.plane_polys _ _ _ one_half_pos.le] at key
  generalize d + d + n = Θ at key ⊢
  field_simp at key ⊢; linarith

theorem Pair.sum_cut_le (wide : 2 * Nat.card κ < δ * M) (many : 1 ≤ δ * N) (u : U ⊆ S ∧ #U = N) (v : V ⊆ S ∧ #V = N) :
    ∑ y ∈ U, x.cut A n κ b c y - ∑ y ∈ V, x.cut A n κ b c y ≤ 2 * N *
      ((∑ j, total Λ (high F M) (2 * N) (1 + (d + d + n)) (1 / 2) (fun y => A (cross b y (c j))) S) / m - σ * (1 + (d + d + n)) / 2 + 3 * δ) := by
  have pN : (0 : ℝ) < N := mod_cast NeZero.pos N
  have pd := x.pos.trans_le x.short; have pδ := pos_of_mul_pos_left (one_pos.trans_le many) pN.le
  obtain ⟨K, lo, hi⟩ : ∃ K : ℕ, (1 - δ) * N < K + 1 ∧ K ≤ (1 - δ) * N := ⟨_, Nat.lt_floor_add_one _, Nat.floor_le (by nlinarith)⟩
  have part {U} (u : U ⊆ S ∧ #U = N) : ∃ s : Finset S, #s = K ∧ ∑ y ∈ U, x.cut A n κ b c y - ∑ y ∈ s, x.cut A n κ b c y ∈ Set.Icc 0 (N - K : ℝ) := by
    obtain ⟨s, l, k⟩ := U.exists_subset_card_eq (n := K) (by rify [u.2]; linarith)
    refine ⟨s.subtype _, by rw [card_subtype, filter_true_of_mem (l.trans u.1), k], ?_⟩
    rw [sum_subtype_of_mem _ (l.trans u.1), ← sum_sdiff_eq_sub l]
    exact ⟨sum_nonneg fun _ _ => div_nonneg (x.colen_mem _).1 n.cast_nonneg, (sum_le_sum fun y k => div_le_one_of_le₀ ((x.colen_mem _).2.trans
      (by grw [excess_top_relations h b fit cols apart (u.1 (sdiff_subset k)), h.mem.2, mul_one])) n.cast_nonneg).trans (by rw [sum_sdiff_eq_sub l]; simp [k, u.2])⟩
  obtain ⟨⟨s, cs, -, hs⟩, t, rfl, ht, -⟩ := And.intro (part u) (part v)
  have key := x.sum_cut_le_gens dis h b one thin fit rows cols apart cs (by rify; linear_combination (M : ℝ) * hi + mul_lt_mul_of_pos_left wide pN)
  have a := sum_le_sum (s := univ) fun j _ => gens_le_total (Λ := Λ) (Θ := d + d + n) (high F M) (by positivity) (fun y => On.mono (h.off (cross b y (c j))) (by simp))
    (fun _ => h.rk_eq _) u.1 u.2 (rows.mono u.1)
  rw [mul_add, add_mul] at key
  nth_grw 1 [a] at key
  grw [gens_le_rk, rk_le_one] at key
  simp only [sum_sub_distrib, sub_div, Fin.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (NeZero.ne (m : ℝ))] at key
  linarith [mul_le_mul_of_nonneg_left h.mem.2 (show (0 : ℝ) ≤ N - #t by linarith)]

end

omit [NeZero m] [NeZero n] in
theorem Pair.exists_cut_eq (x : Pair F d (P.low.sites ∪ Λ.sites)) (b) {c : Fin m → Slope F} {γ y} (r : Starts γ y) (cols : Pairwise fun j k => (c j).Apart (c k))
    (apart : ∀ j, (c j).Apart y) : ∃ k : Fin m → Int F, Apart k ∧ x.cut A n κ b c y = x.share A n κ k fun i => b * ofInt (γ i) := by
  have u := r.isUnit
  refine ⟨fun j => direction γ y (c j), fun _ _ n => (u.and (apart_coordinate cols apart n)).mono fun _ h => by simpa only [direction, add_sub_add_right_eq_sub, mul_sub] using h.1.mul h.2, ?_⟩
  simp only [cut, share, r.eq_cross h.1 b (apart _)]
  exact congrArg (· / _) (x.colen_affine dis (by positivity) (fun _ => On.mono (h.off _) (by simp)) _ _ u fun _ => .of_forall fun _ => rfl)

theorem eventually_small (mixed : Mixed Λ A σ) (pd : 0 < d) (p : 0 < δ) (one : δ ≤ 1) (fit : 2 * n ≤ Nat.card κ) : ∀ᶠ R in atTop,
    ∀ (x : Pair F d (P.low.sites ∪ Λ.sites)) (E : Error F δ 1) ℓ, Steady ℓ → (∀ b, ℓ b ∈ Set.Icc 0 1) →
      (∀ (k : Fin m → Int F) b, Apart k → |x.share A n κ k b - ℓ b| ≤ E.val b) →
      Congruence.Rows.Small R (21 * δ) fun g => |(ℓ fun _ => g * fricke) - F.slope fun y => ℓ fun i => rowBasis g (y i)| := by
  have big := tendsto_natCast_atTop_atTop.const_mul_atTop p
  have pn := NeZero.pos n; have pm := NeZero.pos m
  obtain ⟨M, hM, wide, k⟩ := ((eventually_gt_atTop 0).and ((big.eventually_gt_atTop (2 * Nat.card κ)).and (mixed (1 + (d + d + n)) (by positivity) δ p))).exists
  obtain ⟨N, hN, thin, many, e, small, k⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).comp
    (tendsto_id.const_mul_atTop' two_pos)).eventually_lt_const (show 0 < δ * (n / m) by positivity)).and ((big.eventually_ge_atTop 1).and k))).exists
  have := NeZero.of_pos hM; have := NeZero.of_pos hN
  filter_upwards [((small.add ((Small.const p.le).const_mul zero_le_three)).const_mul zero_le_two).small_of_sum_le N 1 (δ' := 9 * δ) (by linarith),
    eventually_small_line F one_pos (lt_add_of_pos_right δ p)] with R few line x E ℓ steady mem near
  have line := (E.steady.small_leaf E.nonneg E.le R).add (line _ E.steady E.mem (E.le _ isLaw_random))
  let f (g : G) := (ℓ fun _ => g * fricke) - F.slope fun y => ℓ fun i => rowBasis g (y i)
  let u (g : G) := (E.val fun _ => g * fricke) + F.slope fun y => E.val fun i => rowBasis g (y i)
  have mf : Measurable f := steady.continuous.measurable.sub (steady.measurable_line.comp measurable_mk)
  have sign {s t : ℝ} (h : |s| = 1) : s * t ≤ |t| := by simpa [h] using le_abs_self (s * t)
  suffices ∀ s : ℝ, |s| = 1 → Congruence.Rows.Small R (9 * δ) fun g => (s * f g - u g)⁺ from
    ((((this 1 abs_one).add (this (-1) (by simp))).add line).of_le (fun _ => abs_nonneg _) (fun g => by change _ ≤ _ + u g; grind [posPart_def]) mf.abs).mono (by linarith)
  refine fun s hs => few _ ((mf.const_mul s).sub line.measurable) (fun g => (sub_le_self _ (line.nonneg g)).trans ((sign hs).trans
    (abs_sub_le_of_nonneg_of_le (mem _).1 (mem _).2 (F.slope.mem_Icc fun _ => mem _).1 (F.slope.mem_Icc fun _ => mem _).2))) (fun l T usual card inj => ?_) hN
  have inj : Set.InjOn (fun g => Slope.ofRat (F := F) (rowOf g)) T := fun _ a _ b e => inj a b (not_not.1 fun n => (Slope.apart_ofRat n).ne e)
  let v (y : F.I → ℕ) := (s * ℓ fun i => rowBasis l (y i)) + E.val fun i => rowBasis l (y i)
  have bv : Bdd v := ((Bdd.const s).mul (steady.bdd.comp _)).add (E.steady.bdd.comp _)
  have le : N ≤ 2 * N := by omega
  let t (y : Fin (2 * N) → _) (c) := total Λ (high F M) (2 * N) (1 + (d + d + n)) (1 / 2) (fun y => A (cross (basis l) y (.ofNat c))) (sampled y ∪ rowsOf T)
  have key := (F.slope.pow (2 * N)).mono_ae (f := fun y => F.slope.pow m fun _ => ∑ g ∈ T, ((s * ℓ fun _ => g * fricke) - E.val fun _ => g * fricke) - ∑ j : Fin N, v (y (j.castLE le)))
    (g := fun y => F.slope.pow m fun c => 2 * N * ((∑ j, t y (c j)) / m - σ * (1 + (d + d + n)) / 2 + 3 * δ))
    ((ae_spread (rowsOf T) _).mono fun y hy => Weight.mono_ae _ ((ae_spread (sampled y ∪ rowsOf T) m).mono fun c hc => ?_))
  · simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.const_mul, Weight.map_sub, Weight.map_add, Weight.div_const, Weight.map_sum, Weight.pow_eval,
      Fin.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (NeZero.ne (m : ℝ))] at key
    grw [k l T (fun g j => (usual g j).1) card] at key
    rw [sum_congr (f := fun g => s * f g - u g) rfl fun g j => by unfold f u; rw [(usual g j).1]]
    simp only [v, Weight.map_add, Weight.const_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card, nsmul_eq_mul] at key ⊢
    linarith [mul_div_cancel₀ (∑ g ∈ T, e g) (NeZero.ne (N : ℝ))]
  have hz := hy.comp (Fin.castLE_injective le)
  have main {U V} := x.sum_cut_le (N := N) (U := U) (V := V) dis h (basis l) one thin fit (hy.union subset_rfl (pairwise_ofRat ..)) hc.1 hc.2 wide many
  have a : rowsOf T ⊆ sampled y ∪ rowsOf T ∧ #(rowsOf (F := F) T) = N := ⟨subset_union_right, (card_image_of_injOn inj).trans card⟩
  have b : (sampled fun j : Fin N => y (j.castLE le)) ⊆ sampled y ∪ rowsOf T ∧ _ := ⟨by simp [subset_iff], hz.card⟩
  have row {γ z} (r : Starts γ z) (k : z ∈ sampled y ∪ rowsOf T) :
      |s * x.cut A n κ (basis l) (fun j => .ofNat (c j)) z - s * ℓ fun i => basis l * ofInt (γ i)| ≤ E.val fun i => basis l * ofInt (γ i) := by
    obtain ⟨k, a, e⟩ := x.exists_cut_eq (n := n) (κ := κ) dis h (basis l) r hc.1 (hc.2 · z k)
    simpa [← mul_sub, hs, e] using near k _ a
  refine le_trans ?_ ((sign hs).trans (abs_sub_le_iff.2 ⟨main a b, main b a⟩))
  rw [mul_sub, hz.sum, rowsOf, sum_image inj, mul_sum, mul_sum]
  gcongr with g j i
  · have := (abs_sub_le_iff.1 (row (starts_long (usual g j).2.row) (a.1 (mem_image_of_mem _ j)))).2
    simpa [← (usual g j).1, ← mul_assoc, add_comm] using this
  · exact sub_le_iff_le_add'.1 (le_of_abs_le (row (starts_random _) (by simp)))

end RankTwoForms.Integers.Dense.Rows
