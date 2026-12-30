import Gln.GaussianModel.TensorProducts.Cycles.PoincareSeries
import Gln.GaussianModel.TensorProducts.Cycles.Cells

namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Theory Real Filter Finset GaussianTensorProducts.Cycle
open GaussianTensorProducts.Hodge (Width)

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B α w W : ι → ℝ} {k : I} {F : ι → GL (Fin (r k)) 𝔸 → ℂ}

theorem Cuspidal.vanishes {N : ℕ} (e : Cuspidal R N α F) (b : Bounded R B) (hw : Width R w) (hW : Width R W) :
    ∀ᶠ Q in wide R, ∀ (𝒯 : Theory R P) y x E ϑ U, 𝒯.Ready (fun _ => chain k) Q y → 𝒯.Weighs (fun _ => chain k) B α x E F →
    (𝒯.Vertical fun i p => y i p - x i p) → 𝒯.Under α ϑ → 𝒯.Centred α ϑ → (∀ i, N ∈ 𝒯.levels (fun _ => chain k) i) →
    𝒯.Slim U → (∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ ϑ i p) → (∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, weight (F i) (chain k p) ≠ 0 →
      U i p ≤ Hodge.after (chain k p) (x i p) (w i) - Hodge.after (chain k p) (x i p) (W i) + δ i * majorant p) →
    𝒯.NullOff (fun i => {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q i ∧ 0 < zp q p}) fun i => cut (U i) * test (r k) (fun p => weight (F i) (chain k p)) (x i) (E i) := by
  have := Factors.neZero P k
  by_cases zero : ι → N ≠ 0
  swap; · exact .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ l => (zero (l · |>.1)).elim
  have half : Width R fun i => w i / 2 := hw.mul (Width.of_one_le (.const 2) fun _ => one_le_two).symm
  obtain ⟨K, bK, k1, k2, k3⟩ := (wide_bounded.and <| (wide_ge (.const 1)).and <| (wide_ge (Bounded.self.big.mul half.inv)).and <|
    wide_ge ((Bounded.const 2).mul (Hodge.bounded_scale (n := r k) b))).exists
  obtain ⟨H, bH, expand⟩ := e K bK
  obtain ⟨e, main⟩ := series_off P k
  obtain ⟨L, bL, l1, l2, l3⟩ := (wide_bounded.and <| (wide_ge ((Bounded.const 4).mul bK)).and <| (wide_ge (R := R) (K := fun i => r k * (B i * 3) + 1) (by bounded)).and <|
    wide_ge (K := fun i => 8 * r k ^ 2 * (N * big (H i)) ^ e * 3) (by bounded)).exists
  have k0 (i) := one_pos.trans_le (k1 i)
  have l0 (i) : 0 < L i := by linarith [l1 i, k0 i]
  have radius := (Width.of_one_le bL fun i => by linarith [l1 i, k1 i]).symm
  have four (i) : 4 * (L i)⁻¹ ≤ (K i)⁻¹ := by have := k0 i; grw [← l1 i]; simp [field]
  obtain ⟨net, card, size, cover⟩ := Ages.exists_cells (n := r k) bK ((Bounded.const 2).mul bL) fun i => mul_pos two_pos (l0 i)
  obtain ⟨s, hs⟩ : ∃ s : ι → Finset _, ∀ i u, u ∈ s i ↔ u ∈ net i ∧ (K i)⁻¹ ≤ ‖u‖ := ⟨fun i => {u ∈ net i | (K i)⁻¹ ≤ ‖u‖}, by simp⟩
  replace card : Bounded R fun i => (#(s i) : ℝ) := card.of_nonneg (by simp) fun i => mod_cast card_le_card fun u m => ((hs i u).1 m).1
  have mem (t : Σ i, s i) := ((hs _ _).1 t.2.2).symm.imp_right (size _ _)
  have far (t : Σ i, s i) : (L t.1)⁻¹ < ‖t.2.1‖ := by linarith [four t.1, mem t, radius.pos t.1]
  obtain ⟨V, series, last, δ₁, d1, close⟩ := expand (Σ i, s i) (·.1) (·.2) (fun t => (L t.1)⁻¹) (fun t => ⟨radius.pos _, four _, mem t⟩) (radius.inv.comp _)
  obtain ⟨B', main, b', le⟩ := (((tendsto_wide Sigma.fst).eventually (main series (bH.comp _) (.const _) fun t => ⟨zero t.1, by simp⟩)).and
    (wide_bounded.and (wide_ge b))).exists
  have room {w} (h : Width R w) := wide_ge ((Bounded.self.big.mul h.bounded).add (.const 1))
  filter_upwards [(tendsto_wide Sigma.fst).eventually main, exists_ends (P := P) (r k) b', room radius.symm, room hw, room half,
    wide_ge (R := R) (K := fun i => (N * big (H i)) ^ e) (by bounded)] with Q main ends q1 q2 q3 q4 𝒯 y x E ϑ U ready weighs vert under centred level slim below ⟨δ, d, horo⟩
  obtain ⟨u, E', su, ends⟩ := ends 𝒯 _ y α ready
  obtain ⟨large, null⟩ := weighs.enlarge ends le ((su.vertical.sub vert).congr (by intros; ring))
  have isCut := ready.isCut.sub su
  have same {i p h} (m : p ∈ 𝒯.good i) (a : At (chain k p) h) (z : F i h ≠ 0) : Reaches (B i) (chain k p) (position h) ∧
      x i p = finish (chain k p) (position h) ∧ y i p - u i p = finish (chain k p) (position h) :=
    have reach := (weighs.height i).reaches (isCut.sharp.pos i p m).choose_spec a z
    have near := (weighs.weights.short z).trans (by norm_num : _ ≤ (1 / 3 : ℝ))
    ⟨reach, (weighs.eq i p m _ near reach).1, (ends.eq i p m _ near (reach.mono (le i))).1⟩
  have probes : (𝒯.terms s).Probes (fun _ => chain k) (Q ·.1) fun t => pair (L t.1)⁻¹ t.2.1 :=
    probes_pair_of_sharp_of_width (isCut.comp Sigma.fst).sharp ⟨(radius.pos ·.1), radius.bounded.comp _, radius.inv.comp _⟩ ((bK.comp Sigma.fst).of_le (mem · |>.2)) (q1 ·.1)
  have pos (t : Σ i, s i) (p : P) : 0 ≤ Window.after (chain k p) (y t.1 p - u t.1 p) (pair (L t.1)⁻¹ t.2.1) :=
    Window.after_nonneg' (integral_pair (radius.pos t.1) (far t)) fun _ => pair_nonneg (radius.pos t.1)
  let A (i v p) := min (U i p) (Window.after (chain k p) (y i p - u i p) (pair (L i)⁻¹ v))
  have sA : (𝒯.terms s).Slim fun t => A t.1 t.2 := ((slim.comp fun t : Σ i, s i => t.1).min_good (good_after (isCut.comp Sigma.fst) probes) fun t p _ => pos t p :)
  have cells := main (𝒯.terms s) _ _ _ _ (fun t => {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q t.1 ∧ 0 < zp q p}) 0 _ (ready.reindex _) (large.reindex _)
    (by simpa only [sub_sub_cancel] using (su.comp Sigma.fst).vertical)
    ⟨sA, fun t p m σ a z => le_trans (by gcongr; exact min_le_of_left_le (below _ p m)) (under.le t.1 p m σ a z)⟩
    (fun t p m z => centred t.1 p m ((lt_min_iff.1 z).1.trans_le (below _ p m))) (level ·.1)
    (fun t p g m z l _ no => by
      obtain ⟨q, prime, d, pos⟩ := exists_prime_of_level (isCut.sharp.pos t.1 p g).choose_spec z no
      exact ⟨q, prime, (Nat.cast_le.2 (Nat.le_of_dvd z.bot_lt d)).trans (l.trans (q4 _)), by simpa using pos⟩)
    (.inr ⟨rfl, _, bounded_gauge probes, fun t => ⟨level_pair.dvd, fun h j z e => ⟨(last t h j z e).2, fun ξ o => (of_pair (radius.pos _) o).2.imp fun a ⟨one, l⟩ => ⟨one, by
      have : ‖a • t.2.1 - a • real (h⁻¹.1 j)‖ ≤ 2 * (L t.1)⁻¹ := by
        grw [← smul_sub, norm_zsmul_le, Int.norm_eq_abs, ← Int.cast_abs, one, Int.cast_one, one_mul, norm_sub_rev]; exact (last t h j z e).1
      have z := big_pos (H t.1)
      grw [(norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add l this)]
      linarith [mul_inv_le_one_of_le₀ (l3 t.1) (l0 _).le]⟩⟩, fun _ _ => min_le_right ..⟩⟩)
    ⟨δ₁, d1, fun t p m z h a => by
      simpa using close t h fun ne =>
        let ⟨_, _, _, small, e⟩ := weighs.height _ ne
        let ⟨_, x, y⟩ := exists_of_after (radius.pos _) (far t) (lt_min_iff.1 z).2
        exists_covector a (isCut.sharp.pos _ p m).choose_spec e small ((same m a ne).2.2 ▸ x) y (by
          simp only [← mul_assoc, mul_inv_lt_iff₀ (l0 _)]; linarith [l2 t.1])⟩
  have late {w} (h : Width R w) (l) := (good_after isCut (h.isBoundedTestFamily_bell l)).const_mul (h.inv.pow (r k))
  obtain ⟨C, δ₂, bC, d2, bound⟩ := ((late half q3).sub (late hw q2)).size
  obtain ⟨ε, small, hε⟩ : ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, ε i = |δ i + exp (-big (R i) ^ 2) * (C i + δ₂ i)| :=
    ⟨_, (d.add ((Hodge.negligible_bell fun _ => le_rfl).mul_bounded (bC.add d2.bounded))).abs, fun _ => rfl⟩
  have ε0 (i) (p : P) : 0 ≤ ε i * majorant p := mul_nonneg (hε i ▸ abs_nonneg _) (majorant_pos p).le
  have idle : 𝒯.IsNegligibleAtGoodPlaces fun i p => ε i * majorant p := ⟨ε, small, fun i p _ => (abs_of_nonneg (ε0 i p)).le⟩
  have sV := slim.min ((Slim.sum_finset card sA).add ⟨.good_of_isNegligibleAtGoodPlaces idle, .below_of_isNegligibleAtGoodPlaces idle, fun i p _ => ε0 i p⟩)
  have isTest := (large.isTest under fun i p m => (isCut.sharp.pos i p m).elim fun q z => Factors.obeys k (chain_fibreAt k p q ▸ z)).mono sV (fun _ => .test ..)
    fun i p m => min_le_of_left_le (below i p m)
  have off := isTest.off_sum (U := A) (S := fun i => {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q i ∧ 0 < zp q p}) card sA (by simpa only [pow_zero, mul_one] using cells)
    ((Below.refl.add (.below_of_isNegligibleAtGoodPlaces idle)).of_le fun i p m => (abs_of_nonneg (sV.nonneg i p m)).trans_le (min_le_right ..))
  refine (off.add ((((Lives.layer slim sV).mul (large.label.lives_test isCut.good (r k))).null fun i p m ⟨ne, z, _⟩ => ne (min_eq_left ?_).symm).add
    ((null 0).mul_left (.cut slim))).off).congr fun i => by ring
  by_cases! full : ∃ v ∈ s i, A i v p = U i p
  · obtain ⟨v, h, e⟩ := full
    exact le_add_of_le_of_nonneg (e.ge.trans (single_le_sum (f := (A i · p)) (fun v h => sA.nonneg ⟨i, v, h⟩ p m) h)) (ε0 i p)
  rw [sum_congr rfl fun v h => show A i v p = _ from (min_choice ..).resolve_left (full v h)]
  obtain ⟨h, a, ne⟩ := exists_of_weight_ne_zero z
  obtain ⟨reach, e1, e2⟩ := same m a ne
  obtain ⟨J, -, one, clean⟩ := isCut.clean
  have := after_le_sum (s := s i) (K := K i) (off_of_level isCut.sharp (level i) m).sharp (clean i p m) (inv_pos.2 (one_pos.trans_le (one i))) (radius.pos i)
    (hw.pos i) (hW.pos i) (fun v h => far ⟨i, v, h⟩) (fun l mem z short => (cover i l short).imp fun v ⟨a, near⟩ => ⟨(hs i v).2 ⟨a, by
      have long := lt_of_not_ge (mt (reach.thick.mono le_rfl ((sub_le_self _ reach.dwell_pos.le).trans e2.ge) l mem) z)
      have two := inv_anti₀ (mul_pos two_pos (one_pos.trans_le Hodge.one_le_scale)) (k3 i)
      have : 2 * ‖l - v‖ ≤ (L i)⁻¹ := by rw [← one_div, le_div_iff₀ (l0 i)]; linarith
      rw [mul_inv] at two
      linarith [norm_sub_norm_le l v, four i, radius.pos i]⟩, by rwa [inv_inv]⟩) (exp_pos _).le
    (by rw [exp_neg, one_div]; gcongr; nlinarith [add_one_le_exp (big (R i) ^ 2), one_le_big (R i)]) fun ξ l => half.symm.tail_le i ((k2 i).trans l)
  have tail := mul_le_mul_of_nonneg_left (le_of_abs_le (bound i p m)) (exp_pos (-big (R i) ^ 2)).le
  have horo := horo i p m z
  rw [e1, ← e2] at horo
  simp only [inv_pow, abs_of_pos (majorant_pos p)] at tail
  change _ * (Hodge.after _ _ _ - Hodge.after _ _ _) ≤ _ at tail
  linarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hε i).ge) (majorant_pos p).le]

end GaussianTensorProducts
