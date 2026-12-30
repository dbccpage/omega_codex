import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SlidingSubmodules
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelIdealRational

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points hiding Separates
open scoped NNReal
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] [ValuedField K] {I P Γ : Type} [Group Γ] {T : Set Site} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {𝒯 : Y.Toric Γ}
  {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {F : Framed Y V pt} {𝓐 : FunctionFieldWithConstants K Y.Pt} {A : Set Y.Pt} {e f : Y.Pt → Bop K}
  {b b' B w : Fin 2 → ℝ} {a c r θ τ ε : ℝ} {α β : Fin 2 → Fin n → ℝ≥0}

variable (𝒯) in
abbrev tile (B β a) := (Y.act (std n B - zeros β) (std n B) 1).act (above (ray 𝒯 0) _ (-a))

variable (𝒯) in
abbrev floor (B r a) := above (ray 𝒯 r) (std n B) 0 ⊓ above (ray 𝒯 0) _ a

theorem tile_le (p : 0 ≤ r) (d : 0 ≤ deg (std n B - zeros β)) (l : a ≤ (ray 𝒯 r).height (zeros β)) : tile 𝒯 B β a ≤ floor 𝒯 B r (-a) :=
  le_inf ((act_mono _ (above_le_ray 𝒯 (sub_mem (std_toric B) zeros_toric) d p (by simpa))).trans ((act_above _ (sub_zeros_le _ _)).trans_le inf_le_right))
    ((act_above _ (sub_zeros_le _ _)).trans_le inf_le_right)

variable (h : IsLabel 𝒯 A e b c)
include h

theorem lower {x : ℝ} (k : IsLabel 𝒯 A f b' θ) (p : 0 ≤ r) (x0 : 0 ≤ x) (xr : x * r = θ) (le : zeros α ≤ zeros β) (wide : ∀ k, n * x ≤ deg (std n B - zeros α) k)
    (level : (ray 𝒯 r).height (zeros α) = a) : (Y.act (std n B - zeros β) _ 1).act (above (ray 𝒯 0) _ (-a) ⊓ productValuationModule (ray 𝒯 0) _ (std n b) e (c - a)) ≤
      above (ray 𝒯 r) _ 0 ⊓ productValuationModule (ray 𝒯 r) _ (std n b') f θ ⊔ floor 𝒯 B r (c - a) := by
  have := h.pos
  have inc := sub_zeros_le (std n B) α
  have l := sub_le_sub_left le (std n B)
  have d : 0 ≤ deg (std n B - zeros α) := fun k => le_trans (by simp; positivity) (wide k)
  have := (twist (-a)).mono (h.runge (xr ▸ k) (sub_mem (std_toric B) zeros_toric) p x0 wide (t := a + θ) (by simp [level, xr]))
  simp only [Hom.map_inf, Hom.map_sup, twist_above, twist_vanishingModule, add_zero, neg_add_cancel_left, neg_add_eq_sub a c] at this
  replace := (le_inf this inf_le_left).trans (sup_inf_assoc_of_le _ (above_mono _ (by linarith))).le
  rw [← act_act l inc]
  refine (act_mono _ (le_trans (le_inf (by grw [inf_le_left, act_above _ l, inf_le_right]) (by grw [inf_le_right, act_one_vanishingModule_le _ h.form l])) this)).trans ?_
  rw [act_sup, sup_comm]
  exact sup_le_sup (le_inf ((act_mono _ inf_le_right).trans ((tile_le p d level.ge).trans inf_le_left)) (by grw [inf_le_left, act_one_vanishingModule_le _ k.form inc]))
    (neg_sub a c ▸ tile_le p d (by linarith))

theorem upper {s : Finset I} {γ : I → Fin 2 → Fin n → ℝ≥0} (k : IsLabel 𝒯 A f b' θ) (p : 0 ≤ r) (m : τ ∈ Set.Icc 0 1) (q : τ * θ = c) (w0 : 0 ≤ w) (narrow : deg (std n B - zeros β) = w)
    (level : (ray 𝒯 r).height (zeros β) = a) (far : ∀ j ∈ s, ∃ k l, β k l + (w + b) k ≤ γ j k l) :
    tile 𝒯 B β a ⊓ (above (ray 𝒯 r) _ 0 ⊓ productValuationModule (ray 𝒯 r) _ (std n b') f θ ⊔ (floor 𝒯 B r (c - a) ⊔ s.sup fun j => tile 𝒯 B (γ j) a)) ≤
      productValuationModule (ray 𝒯 0) _ (std n b) e (c - τ * (c + r * ∑ k, (w + b) k) - a) := by
  classical
  have := h.pos
  have U (β) : tile 𝒯 B β a ≤ _ := (act_above _ (sub_zeros_le _ _)).le
  rw [← act_inf_preact]
  refine (act_mono _ ?_).trans (act_one_vanishingModule_le _ h.form (sub_zeros_le _ _))
  refine le_trans (le_inf (inf_le_left.trans (Cover.Points.above_le _)) (act_le_iff.1 ?_)) ((direct (t := (1 - τ) * (c - a)) (graded_deep 𝒯 fun _ => τ * r) h.form
    (s := s.image γ) (Finset.forall_mem_image.2 fun j m => by rw [map_add, narrow, Filling.Divisor.deg_std]; exact far j m)).trans
      (inf_le_inf_left _ (preact_mono _ (above_le_above 𝒯 (by rw [map_add, narrow, Filling.Divisor.deg_std]; exact add_nonneg w0 h.nonneg) ?_))))
  · have : floor 𝒯 B r (c - a) ⊔ s.sup (fun j => tile 𝒯 B (γ j) a) ≤ above (ray 𝒯 0) _ (-a) :=
      sup_le (inf_le_right.trans (above_mono _ (by linarith))) (Finset.sup_le fun j _ => (U _).trans inf_le_right)
    grw [act_inf_preact, show Lin.Map.act _ _ ≤ _ from (U β).trans inf_le_right, ← inf_sup_assoc_of_le _ this, inf_comm, ← sup_assoc, Finset.sup_image]
    exact sup_le_sup (h.circles k p m q) (Finset.sup_le fun j m => (U _).trans (inf_le_left.trans (sub.mono (Finset.le_sup (f := fun j => Y.part (std n B) (zeros (γ j))) m))))
  rw [map_add deg, narrow, Filling.Divisor.deg_std, ← Finset.sum_mul, sub_zero, max_eq_left (mul_nonneg m.1 p)]
  simp only [map_add, map_sub, Cover.Points.height_std, ← level, height_zeros]; linarith

variable (F T e b c w) in
def Caught (ε : ℝ) : Prop := ∃ B, ∃ D ∈ toric n, deg D = w ∧ D ≤ std n B ∧ ∃ X X', Slides T F X X' ∧ X ≤ ball 0 ∧ X' ≤ lat (Y.frame _) ∧
  dep c ((Y.act D (std n B) 1).act (lat (Y.frame D) ⊓ productValuationModule Y.gauss D (std n b) e c)) X + len X' (productValuationModule Y.gauss _ (std n b) e c) ≤ ε

variable (pure : Untrapped F 𝓐) (off : Disjoint Y.sites T) (w0 : ∀ k, 0 < w k)
include pure off w0

set_option maxHeartbeats 400000 in
theorem grid {x : ℝ≥0} {N Q : ℕ} [NeZero Q] [NeZero N] (k : IsLabel 𝒯 A f b' (Q * c)) (p : 0 ≤ r) (xr : x * r = Q * c) (far : ∀ k, (w + 1 + b) k ≤ x)
    (eB : ∀ k, B k = w k + n * x * (N + 1)) {S S'} (s : Slides T F S S') (m : S ∈ Set.Icc (above (ray 𝒯 r) _ (Q * c)) (above (ray 𝒯 r) (std n B) 0))
    (m' : S' ∈ Set.Icc (above (ray 𝒯 r) _ (Q * c)) (above (ray 𝒯 r) _ 0)) :
    let Z B := above (ray 𝒯 r) (std n B) 0 ⊓ productValuationModule (ray 𝒯 r) _ (std n b') f (Q * c)
    (len S (Z _) + len (Z _) S + (len S' (Z _) + len (Z _) S')) / (N ^ (2 * (n - 1)) * Q) + (c + r * ∑ k, (w + 1 + b) k) / Q * rk (Y.frame (std n (w + 1))) ≤ ε →
      Caught T F e b w c ε := by
  intro Z small
  obtain ⟨I, _, α, κ, card, bd, lev, sep⟩ := Cover.Points.exists_grid (n := n) x N Q
  have : Nonempty I := Fintype.card_pos_iff.1 (card ▸ NeZero.pos _)
  have Q0 : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  have c0 := h.pos
  have w1 : 0 ≤ w + 1 := fun k => (add_pos (w0 k) one_pos).le
  have bd' (i k) : ∑ l, (α i k l : ℝ) ≤ n * (x * N) := mod_cast (bd i k).2
  let β (i k) := α i k + Pi.single 0 (n * (x * N) - ∑ l, α i k l + n * x)
  have ht (i) {β : Fin 2 → Fin n → ℝ≥0} (e : ∀ k, ∀ l ≠ 0, β k l = α i k l) : (ray 𝒯 r).height (zeros β) = κ i * c := by
    have : ∑ k, ∑ l, (α i k l : ℝ) = x * (κ i / Q) := by simpa using congr(($(lev i) : ℝ))
    rw [height_zeros, Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl (g := fun l => (α i k l : ℝ)) fun l _ => by split <;> simp [*], this]
    field_simp; linear_combination κ i * xr
  have level (i) := @ht i (β i) (by simp +contextual [β])
  have narrow (i) : deg (std n B - zeros (β i)) = w := funext fun k => by simp [deg_zeros, β, Finset.sum_add_distrib, NNReal.coe_sub (bd i k).2, eB]; ring
  have next (i) : std n B - zeros (β i) + std n 1 = std n (B + 1) - zeros (β i) := by rw [map_add]; abel
  have narrow' (i) : deg (std n (B + 1) - zeros (β i)) = w + 1 := by rw [← next, map_add, narrow, Filling.Divisor.deg_std]
  have wi {B S} (m : S ∈ Set.Icc (above (ray 𝒯 r) _ (Q * c)) (above (ray 𝒯 r) (std n B) 0)) : S ≲ Z B ∧ Z B ≲ S :=
    ⟨(above_within ..).mono m.2 (le_inf (above_mono _ k.pos.le) (k.above_le p)), (above_within ..).mono inf_le_left m.1⟩
  obtain ⟨⟨w₁, w₂⟩, w₃, w₄⟩ := And.intro (wi m) (wi m')
  obtain ⟨i, t, same, near⟩ := exists_layer (w₂.prod w₃) (w₁.prod w₄) (L := fun j => (floor 𝒯 B r (c - j * c)).prod (floor 𝒯 (B + 1) r (c - j * c)))
    (U := fun i => (tile 𝒯 B (β i) (κ i * c)).prod (tile 𝒯 (B + 1) (β i) (κ i * c))) (κ := κ) (fun _ _ l => by dsimp only [floor]; gcongr) fun i => by
      rw [show c - ↑(κ i + 1) * c = -(κ i * c) by push_cast; ring]
      exact Lin.Sub.prod_mono (tile_le p (narrow i ▸ (w0 · |>.le)) (level i).ge) (tile_le p (narrow' i ▸ w1) (level i).ge)
  set a := κ i * c
  let L (B) := floor 𝒯 B r (c - a) ⊔ t.sup fun j => tile 𝒯 B (β j) a
  replace near : len (tile 𝒯 B (β i) a ⊓ (Z B ⊔ L B)) (S ⊔ L B) + len (tile 𝒯 _ (β i) a ⊓ (S' ⊔ L _)) (Z _ ⊔ L _) ≤
      (len S (Z _) + len (Z _) S + (len S' (Z _) + len (Z _) S')) / Fintype.card I := by
    have e : (t.sup fun j => (tile 𝒯 B (β j) a).prod (tile 𝒯 (B + 1) (β j) a)) = .prod (t.sup fun j => tile 𝒯 B (β j) a) (t.sup fun j => tile 𝒯 (B + 1) (β j) a) :=
      t.cons_induction (by simp) fun _ _ _ h => by simp only [Finset.sup_cons, h, ← Lin.Sub.prod_sup]
    rw [Finset.sup_congr rfl fun j m => by rw [(same j m).2], e] at near
    replace near := (le_add_of_nonneg_right (len_nonneg ..)).trans near
    simp only [← Lin.Sub.prod_sup, ← Lin.Sub.prod_inf] at near
    rw [len_prod _ _ _ _ (inf_le_right.trans_within (w₂.sup_sup .rfl)) (inf_le_right.trans_within (w₃.sup_sup .rfl)), len_prod _ _ _ _ w₂ w₃, len_prod _ _ _ _ w₁ w₄] at near
    exact near.trans_eq (by ring)
  have tor (B j) : std n B - zeros (β j) ∈ toric n := sub_mem (std_toric B) zeros_toric
  have eq (B j) : tile 𝒯 B (β j) a = twist (-a) (img Y (std n B - zeros (β j)) _ 1) := by rw [tile, ray_zero, above_gauss (tor B j), act_twist, img_eq (.one (sub_zeros_le _ _))]
  have top (B M) : twist a (tile 𝒯 B (β i) a ⊓ M) ≤ lat (Y.frame _) := by grw [inf_le_left, eq]; simpa using (ToricFrameIntegralForm.one (tor B i) (std_toric B) (sub_zeros_le _ _)).le_lat
  have amp (j) : (std n B - zeros (β j)).Ample := fun k => narrow j ▸ w0 k
  have wide : (std n B).Ample := fun k => (amp i k).trans_le (Filling.Divisor.deg_le (sub_zeros_le _ _) k)
  have sl (j) : Slides T F (tile 𝒯 B (β j) a) (tile 𝒯 _ (β j) a) := by rw [eq, eq]; exact (Slides.piece pure off (tor B j) (amp j) (sub_zeros_le _ _) (next j)).twist _
  have sL : Slides T F (L B) (L _) := Finset.cons_induction (motive := fun t => Slides T F (_ ⊔ t.sup _) (_ ⊔ t.sup _))
    (by simpa using (Slides.above pure off 𝒯 wide p 0).inf (.above pure off 𝒯 wide le_rfl _)) (fun j _ _ h => by
      convert (sl j).sup h using 1 <;> rw [Finset.sup_cons, sup_left_comm]) t
  refine ⟨B, _, tor B i, narrow i, sub_zeros_le _ _, _, _, ((sl i).inf (s.sup sL)).twist a, (top ..).trans (lat_le_ball _), top .., le_trans ?_ small⟩
  rw [card] at near; push_cast at near
  grw [← near, add_assoc]
  apply add_le_add
  · have lo := le_inf (act_mono _ inf_le_left) (lower h (B := B) (β := β i) k p x.2 xr
      (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finsupp.single_mono (NNReal.coe_le_coe.2 le_self_add))
      (fun k => by simp [deg_zeros, eB]; linarith [bd' i k, w0 k]) (ht i fun _ _ _ => rfl))
    have v : tile 𝒯 B (β i) a ⊓ (Z B ⊔ L B) ≲ tile 𝒯 B (β i) a ⊓ (S ⊔ L B) := .inf_inf .rfl (w₂.sup_sup .rfl)
    rw [← len_inf_of_le inf_le_left, inf_comm (S ⊔ _), ← len_twist a _ _ v]
    refine len_mono (inf_le_left.trans (le_trans ?_ ((twist a).mono (lo.trans (inf_le_inf_left _ (sup_le_sup_left le_sup_left _)))))) le_sup_right ((within_twist_iff.2 (twist_within_iff.2 v)))
    rw [← act_twist, Hom.map_inf, twist_above, twist_vanishingModule, ray_zero, above_gauss (tor B i), add_neg_cancel, add_sub_cancel, twist_zero]
  have hi := upper h (s := t) (γ := β) (τ := (Q : ℝ)⁻¹) k p ⟨by positivity, Nat.cast_inv_le_one _⟩ (by field_simp) w1 (narrow' i) (level i) fun j m =>
    let ⟨k, l, o, u⟩ := sep i j (same j m).1 (same j m).2; ⟨k, l, by grw [far]; simpa [β, o] using NNReal.coe_le_coe.2 u⟩
  rw [inv_mul_eq_div] at hi
  have z : 0 ≤ (c + r * ∑ k, (w + 1 + b) k) / Q := div_nonneg (add_nonneg c0.le (mul_nonneg p (Finset.sum_nonneg fun k _ => add_nonneg w1 h.nonneg k))) Q0.le
  generalize (c + r * ∑ k, (w + 1 + b) k) / Q = δ at hi z ⊢
  set X := tile 𝒯 _ (β i) a ⊓ (S' ⊔ L _)
  have U : X ≤ _ := inf_le_left.trans_eq (act_above _ (sub_zeros_le _ _))
  have v (t) : X ≲ productValuationModule (ray 𝒯 0) _ (std n b) e t := (above_within ..).mono (U.trans inf_le_right) (h.above_le le_rfl)
  rw [← ray_zero 𝒯, len_twist_left _ _ _ (v _), twist_vanishingModule, len_eq_of_le_right X (productValuationModule_anti _ (show c - δ - a ≤ -a + c by linarith)) (v _)]
  refine add_le_add ((len_mono_right _ hi (.inf_inf .rfl (w₃.sup_sup .rfl))).trans_eq (len_congr_right (by rw [← inf_assoc, inf_of_le_left (show X ≤ _ from inf_le_left)])))
    ((len_le_mul_rk z (by grw [inf_le_right, twist_vanishingModule]; exact productValuationModule_anti _ (by linarith))).trans ?_)
  grw [span_le_iff.2 (inf_le_left.trans (U.trans inf_le_left)), ← (Frames.Acts.one (sub_zeros_le _ _)).image_frame, Y.gauss.rk_image_one (sub_zeros_le _ _) le_rfl,
    Cover.Points.rk_frame_le (E := std n (w + 1)) zero_le_one (by rw [narrow']; simp), one_pow, one_mul]

theorem caught {k : SubField K} {φ : Y.Pt → SitedFieldEmbedding Ω K} (a : Recognised 𝒯 A k φ) (p : 0 < ε)
    (s : ∀ l m, Cover.Points.Separates k (1 / 2) l m → ∃ U ∈ l, ∃ U' ∈ m, ∀ r ≥ 0, ∀ θ > 0, ∀ ε > 0, ∀ᶠ w in atTop, ∃ X X', Slides T F X X' ∧
      IsPeak (ray 𝒯 r) (φ ⁻¹' U) (φ ⁻¹' U') θ ε (std n w) X ∧ IsPeak (ray 𝒯 r) (φ ⁻¹' U) (φ ⁻¹' U') θ ε _ X') : Caught T F e b w c ε := by
  have c0 := h.pos
  have W : 0 ≤ ∑ k, (w + 1 + b) k := Finset.sum_nonneg fun k _ => add_nonneg (add_pos (w0 k) one_pos).le (h.nonneg k)
  obtain ⟨x, small, x0, far⟩ := (((tendsto_id.const_div_atTop (c * (c + ∑ k, (w + 1 + b) k) * rk (Y.frame (std n (w + 1))))).eventually_le_const (half_pos p)).and
    ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop ((w + 1 + b) k)))).exists
  let E := std n fun k => 2 * (w k + 1 + n * (x + c) * 2)
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt (half_pos p) (12 * c * rk (Y.frame E))
  obtain ⟨l, m, sep, a⟩ := a δ δ0
  obtain ⟨U, u, U', u', peak⟩ := s l m sep
  obtain ⟨r, ⟨u, u'⟩, r1⟩ := ((a U u U' u').and_eventually (eventually_ge_atTop 1)).exists
  have r0 := one_pos.trans_le r1
  obtain ⟨Q, Q0, lo, hi⟩ : ∃ Q : ℕ, Q ≠ 0 ∧ x ≤ Q * c / r ∧ Q * c / r ≤ x + c := ⟨⌈x * r / c⌉₊, by positivity, by grw [← Nat.le_ceil]; field_simp; rfl, by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; nlinarith⟩
  obtain ⟨y, ey⟩ : ∃ y : ℝ≥0, Q * c / r = y := ⟨⟨_, x0.le.trans lo⟩, rfl⟩
  rw [ey] at lo hi
  have y0 := x0.trans_le lo
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  obtain ⟨N, ⟨⟨X, X', sl, peak, peak'⟩, wide⟩, N0⟩ := (((tendsto_atTop.2 fun z => eventually_all.2 fun k => (tendsto_atTop_add_const_left _ (w k)
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos n0 y0))).eventually_ge_atTop (z k) :
      Tendsto (fun (N : ℕ) k => w k + n * y * (N + 1)) atTop atTop).eventually
        ((peak r r0.le (Q * c) (by positivity) (Q * c * δ) (by positivity)).and (eventually_ge_atTop (Q • b)))).and (eventually_ne_atTop 0)).exists
  have := NeZero.mk Q0
  have := NeZero.mk N0
  have N1 : (1 : ℝ) ≤ N := mod_cast NeZero.one_le
  refine grid h pure off w0 (N := N) (h.pow Q0) r0.le (by rw [← ey]; field_simp) (fun k => (far k).trans lo) (fun _ => rfl)
    (sl.sup (.above pure off 𝒯 (fun k => by have := w0 k; simp only [Filling.Divisor.deg_std]; positivity) r0.le _)) ⟨le_sup_right, sup_le peak.1 (above_mono _ (by positivity))⟩
    ⟨le_sup_right, sup_le peak'.1 (above_mono _ (by positivity))⟩ ((add_le_add (le_trans ?_ tiny.le) (le_trans ?_ small)).trans_eq (add_halves ε))
  · refine (div_le_div_of_nonneg_right (add_le_add ((h.pow Q0).len_peak r0.le peak u u') ((h.pow Q0).len_peak r0.le peak' u u')) (by positivity)).trans ?_
    have le (B) (l : ∀ k, B k ≤ w k + n * y * (N + 1) + 1) := Cover.Points.rk_frame_le (Y := Y) (D := std n B + std n (Q • b)) (E := E) N.cast_nonneg fun k => by
      have := wide k
      simp only [E, map_add, Filling.Divisor.deg_std, Pi.add_apply, Pi.smul_apply _ (fun _ => _ * _), smul_eq_mul] at this ⊢
      grw [this, l, ← hi]; nlinarith [mul_pos n0 y0, w0 k]
    grw [le _ (by simp), le _ (by simp)]; field_simp; linarith
  have := rk_nonneg (Y.frame (std n (w + 1)))
  rw [mul_div_right_comm, id]; gcongr ?_ * _
  grw [lo, ← ey]; field_simp; nlinarith

end SteinbergForms.Canonical.Labels
