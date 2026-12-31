import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.SchwarzLemma

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}
  {A : Leaf.Annulus} {W : Walls m} {D F : Divisor (m + 1)} {P : Outline} {q n : ℕ} {T : Set Site} {e : Bop K} {S : L.Fun}
open Make Stage
open Cells (apart above)

theorem inner_union {μ} {Y V : Set (Pt (m + 1))} : A.Inner μ W Y → A.Inner μ W V → A.Inner μ W (Y ∪ V)
  | ⟨a, _, p, h⟩, ⟨b, _, q, k⟩ => ⟨a.union b, _, lt_min p q, union_subset (h.trans (A.zone_mono le_rfl inf_le_left)) (k.trans (A.zone_mono le_rfl inf_le_right))⟩

theorem exists_margins {x : Fin 2 → ℝ} (px : ∀ k, 0 < x k) (m n : ℕ) (c : ℝ) : ∃ ε > 0, 3 * ε ≤ 1 / (n + 1 : ℝ) ∧ 2 * ε * c ≤ 1 / (n + 1) ∧ ∃ s ∈ Ioo 0 1,
    (1 - ε / 2) * (1 + s) ^ (2 * m + 1) ≤ (1 - s) ^ (2 * m + 1) ∧ ∃ w ∈ Ioo 0 1,
      ∀ k : Leaf.Side, Sum.elim (x · + w * (m + 1)) (fun _ => 1 + w) k + w ≤ (1 - w) * ((1 + s) • Sum.elim x 1 : Leaf.Side → ℝ) k := by
  have small (f : ℝ → ℝ) (c) (l : f 0 < c) (h : Continuous f) : ∀ᶠ t in 𝓝[>] 0, f t ≤ c := nhdsWithin_le_nhds ((h.tendsto 0).eventually_le_const l)
  obtain ⟨ε, ε₁, ε₂, pε : 0 < ε⟩ := ((small (3 * ·) (1 / (n + 1)) (by simp; positivity) (by fun_prop)).and
    ((small (2 * · * c) (1 / (n + 1)) (by simp; positivity) (by fun_prop)).and self_mem_nhdsWithin)).exists
  obtain ⟨s, s₁, ps, ls⟩ := ((small (fun s => (1 - ε / 2) * (1 + s) ^ (2 * m + 1) - (1 - s) ^ (2 * m + 1)) 0 (by simpa) (by fun_prop)).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨w, w₁, w₂, pw⟩ := ((eventually_all.2 fun k => small (fun w => x k + w * (m + 1) + w - (1 - w) * ((1 + s) * x k)) 0 (by nlinarith [px k]) (by fun_prop)).and
    ((small (fun w => 1 + w + w - (1 - w) * (1 + s)) 0 (by simpa) (by fun_prop)).and (Ioo_mem_nhdsGT one_pos))).exists
  exact ⟨ε, pε, ε₁, ε₂, s, ⟨ps, ls⟩, sub_nonpos.1 s₁, w, pw, Sum.rec (sub_nonpos.1 <| w₁ ·) fun _ => by simpa using w₂⟩

theorem exists_list [m.AtLeastTwo] (b : Back L) (A : Leaf.Annulus) (W : Walls m) [Fence W] (n : ℕ) : ∀ᶠ N in atTop, ∀ P : Outline, P.area.centre ∈ A.set (1 / (n + 1)) →
    ∀ᶠ q in atTop, ∃ᶠ X in lists L {P.frameCircle q}, X.unit = listUnit L ∧ ∀ j, X.leaves j ⊆ b.home ∧ ∀ z ∈ X.piece j,
      (z ∈ region A W N ∧ z.base ∈ P.disc q) ∧ ∀ D ∈ poles W, low z D = 0 := by
  obtain ⟨R, lR, lists⟩ := exists_lists (L := L) A b.subset b.isOpen b.nonempty
  filter_upwards [eventually_ge_atTop n, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (sub_pos.2 lR)] with N ln lR P c
  have c₀ := set_anti A (Nat.one_div_pos_of_nat (n := n)).le c
  filter_upwards [eventually_holds c, eventually_holds c₀] with q h h₀ none
  obtain ⟨U, hU, r, pr, all⟩ := none.and ((eventually_zone (W := W) (μ := 1 / (n + 1)) (A := A) (by simpa using h)).and (eventually_circle A))
  obtain ⟨X, ⟨unit, fine, entry⟩, all⟩ := ((lists {P.frameCircle q} (by simp) (fun _ i => Finset.mem_singleton.1 i ▸ ⟨h₀, c₀⟩) U hU r pr).and_eventually all).exists
  obtain ⟨none, zone, base⟩ := all fun j => ⟨(fine j).1.trans (inter_subset_inter_left _ (subset_univ _)), (fine j).2⟩
  exact none ⟨unit, fun j => ⟨(fine j).1.trans inter_subset_left, fun z i => ⟨⟨⟨A.zone_mono (by gcongr) (by simp [inv_le_one₀]) (zone j z i).1, by linarith [entry j z i]⟩,
    P.mem_disc.2 (base j z i).1.le⟩, (zone j z i).2⟩⟩⟩

set_option maxHeartbeats 600000 in
variable (A) in
theorem eventually_onDiscs (two : 2 ≤ m) (b : Back L) {W₀ : Walls m} [Fence W₀] {D₀} (hD : D₀ ∈ poles W₀) (ample : D₀.Ample) {B : ℝ} (pB : 0 ≤ B) (n : ℕ) :
    ∃ N ≥ n, ∀ᶠ f in fractions A b (low · (B • border m) - B), ∀ (W) [Fence W], ∀ D ∈ poles W, D.deg = D₀.deg →
      (∀ z ∈ region A W₀ N, z ∈ region A W N ∧ low z D = low z D₀) → OnDiscs L A W D (D + B • border m) n (b.home ×ˢ region A W₀ n) (B + 4) f := by
  have : m.AtLeastTwo := ⟨two⟩
  have pκ := listUnit_pos L
  obtain ⟨x, ex⟩ : ∃ x, (D₀ + B • border m).deg = x := ⟨_, rfl⟩
  have px : ∀ k : Leaf.Side, 0 < Sum.elim x 1 k := Sum.rec (fun k => by have : 0 < D₀.deg k := ample k; simp [← ex]; positivity) (by simp)
  obtain ⟨v, pv, vol⟩ : ∃ v > 0, ∀ c : Leaf.Rim, c.volume m (Sum.elim x 1) = v := ⟨_, volume_pos px ⟨0, 1, one_pos⟩, fun _ => rfl⟩
  obtain ⟨ε, pε, ε₁, ε₂, s, ⟨ps, ls⟩, s₁, w, pw, thick⟩ := exists_margins (x := x) (px <| .inl ·) m n (listUnit L * (2 ^ (2 * m + 1) * v))
  have pd (k) : 0 < ((1 + s) • Sum.elim x 1 : Leaf.Side → ℝ) k := mul_pos (by positivity) (px k)
  have eΔ : (D₀ + B • border m + w • border m).deg = (x · + w * (m + 1)) := by rw [_root_.map_add, ex]; ext; simp
  obtain ⟨A₀, eA⟩ : ∃ A₀ : Leaf.Annulus, A₀.set 0 = A.set (1 / (n + 1)) := ⟨shrink A (1 / (n + 1)), by simp⟩
  obtain ⟨Y₃, h₃, near⟩ := exists_within (interior_region (A := A) (W := W₀) n)
  obtain ⟨n₁, s₃, ln, lists⟩ := (h₃.eventually.and ((eventually_ge_atTop n).and (exists_list b A W₀ n))).exists
  obtain ⟨Ω, big, hΩ, spread⟩ := eventually_spreads two b A₀ hD (eΔ ▸ fun k => (add_pos (px (.inl k)) (mul_pos pw.1 m.cast_add_one_pos)).le) pw pε pd (eΔ ▸ thick)
    (interior_region (A := A) n₁) (near.mono fun _ h z i => (h z i).imp fun _ => .imp_left (subset_trans · s₃)) (n + (B + 1) + 3)
  obtain ⟨N, sub, lN⟩ := ((interior_above hΩ Nat.one_div_pos_of_nat eA.le).eventually.and (eventually_ge_atTop n)).exists
  refine ⟨N, lN, fractions_of (interior_region n₁) (μ := 1 / (n + 1)) Nat.one_div_pos_of_nat fun ν Y lν sY hY R => ?_⟩
  filter_upwards [spread (sub_pos.2 lν) (by simp [eA]) hY, eventually_err pε, eventually_err one_pos, eventually_read hY (mild_low (border_smul_mem B) (-1)) one_pos]
    with t ⟨core, cores, spread'⟩ ⟨⟨_, lε⟩, _⟩ ⟨_, ⟨pl, _⟩, one⟩ read a makes W _ D hD' dg same P centre
  filter_upwards [spread' P (eA.ge centre), lists P centre, eventually_holds (P := P) (A := P.area) (μ := 1) (P.mem_set.2 (by simp)),
    P.tendsto_pw_rim_depth.eventually (eventually_disc A₀ 0)] with q H list holds tiny
  obtain ⟨X, ⟨unit, hX⟩, diag, rack, frame⟩ := Frequently.exists <| list.and_eventually <| H.and <| (eventually_rack pd pκ).and <|
    eventually_frame (d := (1 + s) • Sum.elim x 1) (d' := (1 - s) • Sum.elim x 1) (β := .single (P.frameCircle q) 1) two one_pos (A := P.area) (by simpa using holds) (widen_mem hD' B)
      (fun c l => (l.not_ge (Finsupp.single_nonneg.2 zero_le_one c)).elim) (fun k => ⟨mul_pos (sub_pos.2 ls) (px k), mul_lt_mul_of_pos_right (by linarith only [ps]) (px k)⟩)
      (fun k i => (mul_lt_of_lt_one_left (px k) (sub_lt_self _ ps)).trans_eq (by
        obtain k | c := k; · simp [← ex, dg]
        obtain rfl : c = P.frameCircle q := by simpa [Leaf.sides] using i
        simp)) one_pos (-(P.frameCircle q).depth)
  clear spread spread' H lists list
  have mem (j z i) := ((hX j).2 z i).1; have flat (j z i) := ((hX j).2 z i).2
  replace same {z} (i : z ∈ above A₀ Ω) := same z (sub i)
  have mem' (j z) (i : z ∈ X.piece j) : z ∈ {z ∈ above A₀ Ω | z.base ∈ P.area.set 1} :=
    ⟨⟨big (mem j z i).1, tiny _ (eA.ge centre) _ (P.mem_disc.1 (mem j z i).2)⟩, set_anti _ (le_add_of_le_of_nonneg one_le_two q.cast_nonneg) (mem j z i).2⟩
  have inner : P.area.Inner 1 W {z ∈ above A₀ Ω | z.base ∈ P.area.set 1} := ⟨hΩ.1.subset fun _ i => i.1.1, 1 / (N + 1), Nat.one_div_pos_of_nat, fun z i => ⟨i.2, (same i.1).1.1.2⟩⟩
  refine ⟨_, t.quality, (listUnit L * (2 ^ (2 * m + 1) * v))⁻¹, by positivity, inner, product_of_room makes fun {T₀ T e S} sT s₀ s₂ cT room pe oe ⟨re, le⟩ hS V θ hV => ?_⟩
  have total : listUnit L * e.rank * ∑ c ∈ {P.frameCircle q}, c.volume m ((1 + s) • Sum.elim x 1) ≤ listUnit L * (2 ^ (2 * m + 1) * v) * e.rank := by
    grw [Finset.sum_singleton, volume_smul, vol, mul_right_comm, show 1 + s ≤ 2 by linarith only [ls]]
  obtain ⟨J⟩ := rack unit _ _ e s₀ s₂ cT room pe oe (total.trans (by grw [le]; exact mul_inv_le_one))
  have rank := J.rank_sum; rw [unit] at rank
  obtain ⟨χ, oχ, cχ, sχ, lχ, count⟩ := frame J _ (max (θ + (B + 3)) t.quality) (ε / 2 * (∑ j, J.block j).rank)
    (by have := volume_pos (m := m) pd (P.frameCircle q); rw [rank, Finset.sum_singleton]; positivity) cT (inner_union hV inner) fun j =>
    have i := (X.point_mem j).2
    ⟨.inr (mem' j _ i), by rw [depthSum_single_circle, P.rise_eq (mem j _ i).2, _root_.map_add, (same (mem' j _ i).1).2, ← _root_.map_add, flat j _ i _ (widen_mem hD B)]; simp⟩
  replace lχ : χ.IsBoundedByPow univ _ fun z => Leaf.pw (low z (D + B • border m) - P.rise q z - 1) := lχ.weaken fun z _ => Leaf.negPower_anti (by rw [depthSum_single_circle]; linarith only [])
  replace diag := @diag (fun j z i => sY (region_coords (mem j z i).1)) (fun j => ⟨(hX j).1, mem j⟩) _ _ _ _ J sT
    ⟨hS.on, hS.cut, hS.isSection, hS.le.weaken fun z i => by simp [(same i.1).2]⟩
    ⟨oχ, cχ, sχ.mono subset_union_right le_sup_right, (lχ.onto subset_union_right).weaken fun z i => by simp [(same i.1).2]⟩
  obtain ⟨y, k, dy, dk, rk, H⟩ := Spreads.acts (θ := n + (B + 1)) (mem := fun j z i => sY (region_coords (mem j z i).1))
    (fun a b c d e f g x => (diag a b c d e f g x).of_le .rfl .rfl (by linarith only [one])) cores pε.le lε.le sT hS.on oχ
    (J.deep_read hS.le fun j z i => ⟨mem' j z i, by simp [(same (mem' j z i).1).2, flat j z i _ hD, P.rise_eq (mem j z i).2]⟩) (by
      simp only [rank, unit, Finset.sum_singleton, volume_smul, vol] at count ⊢
      linarith only [count, (J.read χ).count_mono pl.le, mul_le_mul_of_nonneg_left s₁ (mul_pos (mul_pos pκ re) pv).le])
    (fun φ ripe j => (read ripe _).mono (by simp [flat j _ (X.point_mem j).2 _ border_mem])) (makes.scale (δ := B + 1) (by positivity) fun _ => by linarith only [])
  replace dy := dy.mul (θ := -(B + 3)) (.power_inv (B + 1)) (by linarith only [one])
  refine ⟨op (y * (power K (B + 1))⁻¹.1) • χ, k, ⟨by rw [_root_.map_smul, cχ], (sχ.mono subset_union_left le_sup_left).smul (deep_iff_nnnorm_le_power.1 (dy.mono (by linarith only []))),
    Limit.le_smul (lχ.onto subset_union_left) dy fun _ _ => by linarith only []⟩, dk, by grw [rk, rank, total, ← mul_assoc, ε₂, one_div_mul_eq_div], fun x i => ?_⟩
  obtain ⟨c, ⟨oc, dc, rc⟩, H⟩ := H (x.1, ⟨x.2, sY (region_coords (region_mono ln i.2))⟩)
  refine ⟨c, ⟨oc.mono (compl_subset_compl.2 sT), dc, rc.trans ε₁⟩, Limit.low_unscale (c := B + 1) (t := n + (B + 1)) ?_ (by simp)⟩
  have sites := R.sites.trans R.subset
  have left {c : Bop K} (o : c.On R.allᶜ) := hS.on.left_eq (o.mono (compl_subset_compl.2 (union_subset sT sites)))
  rw [← _root_.map_smul]
  convert H using 2
  · simp only [_root_.map_smul, left (makes.off x), left ((Bop.on_power ..).mul (makes.off _)), smul_sub, smul_smul, ← op_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [((Bop.on_power ∅ _).central (a x * k)).eq, mul_assoc]
  · simp only [i.1, i.2, and_true, ofPred_mem_eq]

end SteinbergForms.Filling.Stokes
