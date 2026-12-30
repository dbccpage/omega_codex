import Gln.Reciprocity.FontaineMazur.Traces.Readings.SampleReadingsNoises
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.ShearOrder
import Gln.Reciprocity.FontaineMazur.Traces.Pairing
import Gln.Reciprocity.FontaineMazur.Traces.Hashing

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace Pointwise

namespace FontaineMazurTheory.Traces

namespace Points

variable (P : Points) {V α β γ σ : Type} [AddCommGroup V] [Finite V] [AddCommGroup α] [Finite γ]
  [Fintype σ] {Z : V → α} {W : V → β} {s : Set γ}

theorem move_shear_info_sq_le (hZ : IsUniform Z) (hW : IsUniform W) {T : V → V} (g : β → α)
    (d : (σ → γ) → α) (h : ∀ x y, ∃ c, (∀ i, c i ∈ s) ∧ Z (x + T y) = Z x + g (W y) + d c) :
    P.move (shear T) (P.sum (P.info Z) (P.info W)) ^ 2 ≤ 4 * (Fintype.card σ * log s.ncard) := by
  choose c mem h using h
  rw [← Boxes.move_inv, move, ← P.info_prodMap hZ hW, relabel_info, ← log_ncard_pi]
  refine (P.dist_info_sq_le ((hZ.prodMap hW).comp_equiv (shear T)) (hZ.prodMap hW)
    (fun x => c x.1 x.2) fun x y (e : c x.1 x.2 = c y.1 y.2) => ?_).trans ?_
  · simp only [shear_apply, Prod.mk.injEq, h, e]
    exact and_congr_left fun e => by simp [e]
  · exact mul_le_mul_of_nonneg_left
      (logRange_le_log_ncard (Set.toFinite _) fun x i _ => mem x.1 x.2 i) zero_le_four

theorem isBox_info {θ : ℝ} (nonneg : 0 ≤ θ) (le_one : θ ≤ 1) (hZ : IsUniform Z) (d : (σ → γ) → α)
    (h : ∀ x y, ∃ c, (∀ i, c i ∈ s) ∧ Z (x + y) = Z x + Z y + d c)
    (few : 4 * (Fintype.card σ * log s.ncard) ≤ (θ * ‖P.whole V‖) ^ 2) : P.IsBox θ (P.info Z) := by
  have root {t : ℝ} (le : t ^ 2 ≤ 4 * (Fintype.card σ * log s.ncard)) : t ≤ θ * ‖P.whole V‖ :=
    le_of_sq_le_sq (le.trans few) (mul_nonneg nonneg (EuclideanCone.norm_nonneg _))
  refine .of_le_one nonneg le_one ?_ (root (P.move_shear_info_sq_le hZ hZ id d h)) ?_ ?_
  · rw [← P.info_const (0 : α)]
    exact root (P.move_shear_info_sq_le (isUniform_const _) hZ 0 0 fun x y =>
      (h x y).imp fun c hc => ⟨hc.1, by simp⟩)
  · rw [← P.info_id]
    exact root (P.move_shear_info_sq_le hZ isUniform_id Z d h)
  · rw [P.inner_whole, P.mass_info_eq_norm_sq, sub_self, abs_zero]
    positivity

end Points

namespace Digits

variable {ℓ n : ℕ} {V σ : Type} [AddCommGroup V] [Module (ZMod (ℓ ^ n)) V] [Fintype σ]
  {f : σ → V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)} {F : σ → V} (S S' : Digits ℓ n)

theorem exists_kept_add (h : IsDual f F) {K : Set (ZMod (ℓ ^ n))} (x y : V) {z : σ → ZMod (ℓ ^ n)}
    (hz : ∀ i, z i ∈ K) : ∃ c : σ → ZMod (ℓ ^ n), (∀ i, c i ∈ S.carries K) ∧
    S.kept f F (x + y + ∑ i, z i • F i) = S.kept f F x + S.kept f F y + ∑ i, c i • F i := by
  refine ⟨_, fun i => S.top_add_add_sub_mem (f i x) (f i y) (hz i), ?_⟩
  simp only [kept, top, map_add, h.apply_sum, sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]
  abel

theorem card_le_exp_neg_spread [NeZero ℓ] [Finite V] {f' : V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)} {F' : V}
    (h : IsDual (fun _ : Unit => f') fun _ => F') (e : V →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)) (x : V) :
    letI W := S'.kept (fun _ : Unit => f') fun _ => F'
    Nat.card {y // W y = W x ∧ S.top (e y) = S.top (e x)} ≤
      exp (-S.spread (e F') S') * Nat.card {y // W y = W x} := by
  set W := S'.kept (fun _ : Unit => f') fun _ => F'
  have few : {y | W y = W x ∧ S.top (e y) = S.top (e x)}.ncard ≤
      {z ∈ S'.diff | e F' * z ∈ S.diff}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun y => S'.low (f' y) - S'.low (f' x)) (fun y hy => ?_)
      fun y hy y' hy' same => (S'.isFrame_kept h).eq y y' (hy.1.trans hy'.1.symm)
        (funext fun _ => sub_left_injective same)
    have kept : e y - S'.low (f' y) * e F' = e x - S'.low (f' x) * e F' := by
      simpa [W, kept] using congrArg e hy.1
    have top : e y - S.low (e y) = e x - S.low (e x) := hy.2
    exact ⟨S'.sub_mem_diff (S'.low_mem _) (S'.low_mem _), _, S.low_mem (e y), _, S.low_mem (e x),
      by linear_combination kept - top⟩
  have many : Nat.card S'.set ≤ Nat.card {y // W y = W x} := by
    refine Nat.card_le_card_of_surjective (fun y => ⟨_, S'.low_mem (f' y.1)⟩) fun s => ?_
    obtain ⟨y, same, low⟩ := (S'.isFrame_kept h).exists_pair x (s.1 • F')
    refine ⟨⟨y, same⟩, Subtype.ext ?_⟩
    simpa [show f' F' = 1 from h.self (), S'.low_of_mem s.2] using congrFun low ()
  have := NeZero.pos ℓ
  grw [← many, card_set, spread, neg_sub, exp_sub, ← log_pow, exp_log (x := ℓ ^ S'.k) (by positivity),
    Nat.cast_pow, div_mul_cancel₀ _ (by positivity), ← le_exp_log]
  exact Nat.cast_le.2 few

end Digits

namespace Rep

variable (R : Rep) {n : ℕ} {σ : Type} [Fintype σ] (S S' : Digits R.ℓ n) {𝒞 : σ → R.Copy}

theorem noise_move_shear_sum_sq_le (P : Points) (h : Injective 𝒞) (g : R.Γ) (a : ZMod (R.ℓ ^ n)) :
    P.move (shear (a • ·)) (P.sum (P.noise (R.kept S 𝒞 g)) (P.noise (R.kept S' 𝒞 g))) ^ 2 ≤
      4 * (Fintype.card σ * S.carry (a • S'.diff)) := by
  have hZ := R.isUniform_kept S h g
  have hW := R.isUniform_kept S' h g
  rw [Points.move, ← P.noise_infoSubWhole_prodMap hZ hW, Points.noise, P.relabel_coneAdd, P.relabel_neg,
    P.dist_coneAdd_neg, P.info_prodMap hZ hW, ← Points.move, Digits.carry]
  refine P.move_shear_info_sq_le hZ hW (fun y => R.kept S 𝒞 g (a • y))
    (fun c => ∑ i, c i • R.vec n (𝒞 i) g) fun x y => ?_
  obtain ⟨z, hz, split⟩ : ∃ z : σ → ZMod (R.ℓ ^ n), (∀ i, z i ∈ S'.diff) ∧
      R.kept S' 𝒞 g y = y - ∑ i, z i • R.vec n (𝒞 i) g :=
    ⟨_, fun i => S'.mem_diff_of_mem (S'.low_mem _), rfl⟩
  have : x + a • y = x + a • R.kept S' 𝒞 g y + ∑ i, (a • z i) • R.vec n (𝒞 i) g := by
    simp only [split, smul_assoc, ← smul_sum, smul_sub, add_assoc, sub_add_cancel]
  rw [this]
  exact S.exists_kept_add (R.isDual_kept h g) _ _ fun i => Set.smul_mem_smul_set (hz i)

theorem isBox_info_reading_and_info_kept (P : Points) {θ : ℝ} (nonneg : 0 ≤ θ) (le_one : θ ≤ 1)
    (few : 4 * (Fintype.card σ * S.carry S.diff) ≤ (θ * ‖P.whole (R.Sample n)‖) ^ 2) (h : Injective 𝒞)
    (g : R.Γ) : P.IsBox θ (P.info (R.reading S 𝒞 g)) ∧ P.IsBox θ (P.info (R.kept S 𝒞 g)) := by
  rw [Digits.carry] at few
  refine ⟨P.isBox_info nonneg le_one (R.isUniform_sampleReading S h g) id (fun x y => ?_) few,
    P.isBox_info nonneg le_one (R.isUniform_kept S h g) (fun c => ∑ i, c i • R.vec n (𝒞 i) g)
      (fun x y => ?_) few⟩
  · refine ⟨_, fun i => S.top_add_add_sub_mem (R.read n (𝒞 i) g x) (R.read n (𝒞 i) g y)
      S.zero_mem_diff, funext fun i => ?_⟩
    simp [sampleReading_apply, sub_sub]
  · simpa [kept] using S.exists_kept_add (R.isDual_kept h g) x y fun _ => S.zero_mem_diff

theorem inner_le_neg_spread (P : Points) (c : R.Copy) (g : R.Γ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ⟪P.info (R.reading S (fun _ : Unit => c) 1), P.noise (R.kept S' (fun _ : Unit => c) g)⟫ ≤
      -S.spread (R.trMod n g) S' + Hash.error R.ℓ S.logCardTops Λ := by
  have one := injective_of_subsingleton fun _ : Unit => c
  obtain ⟨e, -, card⟩ := R.card_sample n
  rw [← info_top_read, ← R.logRange_top_read S c 1]
  refine P.noise_inner_info_infoSubWhole_le R.prime.1 card (R.isUniform_top_read S c 1) (R.isUniform_kept S' one g)
    hΛ fun x => ?_
  have := S.card_le_exp_neg_spread S' (R.isDual_kept one g) (R.read n c 1) x
  rw [read_vec, if_pos rfl, mul_one] at this
  exact this

variable {S S'} in
theorem spread_le_rel (M : Model) {p : ℕ} (v : M.Place p) {δ θ : ℝ} {g : R.Γ}
    {B B₀ B' : M.Point (R.Sample n)} (pos : 0 < θ) (le_one : θ ≤ 1) (large : 1 ≤ θ ^ 2 * n)
    (carry : 4 * S.carry S.diff ≤ θ ^ 4 * ‖M.whole (R.Sample n)‖ ^ 2)
    (carry' : 4 * S'.carry S'.diff ≤ θ ^ 4 * ‖M.whole (R.Sample n)‖ ^ 2)
    (hB : M.IsBox (θ ^ 2) B) (hB₀ : M.IsBox (θ ^ 2) B₀) (hB' : M.IsBox (θ ^ 2) B')
    (seen : ∀ c, M.rel (M.info (R.reading S (fun _ : Unit => c) 1)) B ≤
      θ ^ 2 * ‖M.whole (R.Sample n)‖ ^ 2)
    (unseen : ∀ c, M.rel B₀ (M.info (R.kept S' (fun _ : Unit => c) 1)) ≤
      θ ^ 2 * ‖M.whole (R.Sample n)‖ ^ 2)
    (near : (M.atDepth v δ).dis B' (M.relabel (R.left n g) B₀) ≤ θ * ‖M.whole (R.Sample n)‖) :
    S.spread (R.trMod n g) S' ≤ M.rel B B' + 1000 * θ * ‖M.whole (R.Sample n)‖ ^ 2 := by
  have θθ : θ ^ 2 ≤ θ := by nlinarith
  have wide : θ ^ 2 ≤ 10 * θ := by linarith
  have I0 := EuclideanCone.norm_nonneg (M.whole (R.Sample n))
  have one (c : R.Copy) := injective_of_subsingleton fun _ : Unit => c
  have add (x y : R.Sample n) : R.left n g (x + y) = R.left n g x + R.left n g y :=
    map_add (R.translate n g 1) x y
  have hy := (R.isBox_info_reading_and_info_kept S M.toPoints (sq_nonneg θ) (θθ.trans le_one)
    (by rw [Fintype.card_unit, Nat.cast_one]; linarith) (one (R.copy g)) 1).1
  have hw := (R.isBox_info_reading_and_info_kept S' M.toPoints (sq_nonneg θ) (θθ.trans le_one)
    (by rw [Fintype.card_unit, Nat.cast_one]; linarith) (one 1) 1).2
  have left := Points.rel_mono_left (hy.mono wide) (hB.mono wide) (hB'.mono wide)
    (Points.below_of_rel_le pos.le hy hB (seen _))
  have right := (M.atDepth v δ).rel_anti_right (hy.mono wide) ((hB₀.mono wide).relabel _ add)
    ((hw.mono wide).relabel _ add)
    (((Points.below_of_rel_le pos.le hB₀ hw (unseen _)).relabel _ add).atPlace _)
  have spread := R.inner_le_neg_spread S S' M.toPoints (R.copy g) g ((one_le_inv₀ pos).2 le_one)
  simp only [Points.Pairing.rel, relabel_left_kept, mul_one, M.inner_whole,
    M.pair_eq_inner v δ (M.height_info _) (M.height_info _)] at right
  rw [M.noise_inner_infoSubWhole_right] at spread
  rw [Points.rel, M.inner_whole] at left
  generalize M.info (R.reading S (fun _ : Unit => R.copy g) 1) = y at hy left right spread
  have moved := (abs_le.1 (((M.atDepth v δ).abs_pair_sub_le_norm_mul_pairingDist y ..).trans
    (mul_le_mul hy.norm_le near (Points.Pairing.inducedDist_nonneg ..) (by positivity)))).2
  have error : Hash.error R.ℓ S.logCardTops θ⁻¹ ≤ 17 * θ * ‖M.whole (R.Sample n)‖ ^ 2 := by
    have half := R.half_le_log_ℓ
    have inv : θ⁻¹ ≤ θ * n := by rw [inv_le_iff_one_le_mul₀ pos]; linarith
    have := ((one_le_inv₀ pos).2 le_one).trans inv
    grw [Hash.error, div_inv_eq_mul, S.logCardTops_le, ← R.le_norm_whole_sq, inv]
    nlinarith
  linarith [(M.atDepth v δ).inner_le_pair y B', show 0 ≤ θ * ‖M.whole (R.Sample n)‖ ^ 2 by positivity]

end Rep

end FontaineMazurTheory.Traces
