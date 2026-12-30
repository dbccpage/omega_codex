import Gln.GaussianModel.SteinbergForms.Leaf.Lists.NefGridWeight
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Basic
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Main

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Set Grids MulOpposite
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open Filling (Divisor)
open Filling.Cells (deep_iff_power)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {v : Vertex m} {V : Finset Rim} {d d' : Side → ℝ} {A : Annulus} {μ η : ℝ}
  {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {D : Divisor (m + 1)} {β : Rim →₀ ℝ} {Y U : Set (Pt (m + 1))} {w : Pt (m + 1) → ℝ≥0}

private theorem exists_inverse {x u : Bop K} {t ε : ℝ} (h : Shrinks x (t * ε)) (p : 0 < t) (k : Deep (t + t) u) : ∃ y, Deep (-t) y ∧ ((x + u) * y - 1).rank ≤ ε := by
  obtain ⟨x', e, a, -, i, r, eq⟩ := h.exists_proj p
  replace a := (deep_zero_iff.2 a).mul (θ := -t) (.power_inv t)
  replace eq : x * (x' * (power K t)⁻¹.1) = e := by rw [← mul_assoc, eq, ((on_power ∅ t).central e).eq, Units.mul_inv_cancel_right]
  generalize x' * _ = z at a eq
  have l : ‖-(u * z)‖ < 1 := (deep_iff_power.1 (k.mul (θ := t) a).neg).trans_lt (powNeg_lt_one_iff.2 p)
  obtain ⟨y, -, q, -, -, d⟩ := (1 - -(u * z)).exists_right_inverse t
  replace d : ‖1 - (1 - -(u * z)) * y‖₊ < 1 := (deep_iff_power.1 ((d.sub (q.compl.deep.mul (k.mul (θ := t) a))).of_eq (by noncomm_ring))).trans_lt (powNeg_lt_one_iff.2 p)
  have f : (1 - -(u * z)) * y = 1 := by_contra fun n =>
    (mul_lt_of_lt_one_left (nnnorm_pos.2 (sub_ne_zero.2 (Ne.symm n))) d).not_ge ((congrArg _ q.compl.idem).ge.trans (nnnorm_mul_le ..))
  refine ⟨z * y, a.mul (t := 0) (deep_zero_iff.2 (not_lt.1 fun n => ?_)), ?_⟩
  · refine (nn_add_lt (r := ‖y‖₊) (a := (1 : Bop K)) (by simpa) ((nnnorm_mul_le _ y).trans_lt (mul_lt_of_lt_one_left (one_pos.trans n) l))).ne ?_
    rw [← f, one_sub_mul, sub_add_cancel]
  · grw [show (x + u) * (z * y) - 1 = -((1 - e) * y) by nth_rw 1 [← f, ← eq]; noncomm_ring, rank_neg, rank_mul_le_left, rank_one_sub i]; linarith

namespace Listing
variable (X : L.Listing v V)

theorem special_outside (j) : Special {z | z ∈ X.piece j → ∃ i, pw (X.depth ((X.node j).2.1.1 i)) ≤ (X.node j).dist i z} := fun Y y => by
  classical
  choose t c a using fun i => special_ge X.toGrid ((X.node j).side i) (i, (X.node j).2.2 i) (X.depth ((X.node j).2.1.1 i)) Y y
  choose s f using fun k => L.exists_moves (X.affinoid k).bounded y.bounded
  refine ⟨Finset.univ.biUnion t ∪ {p ∈ Finset.univ.sigma s | Disjoint (L.toSL p.2 • X.piece p.1) (X.piece j)}.image fun p => Y ∩ L.toSL p.2 • X.piece p.1,
    fun z ⟨i, h⟩ => ?_, Finset.forall_mem_union.2 ⟨fun U i => ?_, Finset.forall_mem_image.2 fun p i =>
      ⟨y.inter ((X.affinoid _).smul _), fun z k => ⟨k.1, fun n => (disjoint_left.1 (Finset.mem_filter.1 i).2 k.2 n).elim⟩⟩⟩⟩
  · by_cases! k : ∃ i, pw (X.depth ((X.node j).2.1.1 i)) ≤ (X.node j).dist i z
    · exact k.elim fun a k => (c a ⟨i, k⟩).imp fun _ => .imp_left fun k => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, by simp, k⟩)
    obtain ⟨g, o⟩ := L.nonempty_window
    obtain ⟨⟨γ, j'⟩, ⟨e, a, b⟩, -⟩ := X.unique _ g (y.bounded.log_ne i) fun i => (k i).le
    replace b : z ∈ L.toSL γ⁻¹ • X.piece j' := ⟨_, b, by simp⟩
    replace f := f j' γ⁻¹ g o z i ⟨_, X.leaves_subset _ a, by simp⟩ b
    obtain e | d := X.eq_or_disjoint (j' := j') (L.toSL γ⁻¹) e.symm
    · rw [e] at b; obtain ⟨i, l⟩ := h b; exact ((k i).not_ge l).elim
    exact ⟨Y ∩ L.toSL γ⁻¹ • X.piece j', Finset.mem_union_right _ (Finset.mem_image.2
      ⟨⟨j', γ⁻¹⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, f⟩, d⟩, rfl⟩), i, b⟩
  · obtain ⟨k, -, i⟩ := Finset.mem_biUnion.1 i
    exact (a k U i).imp_right fun h z i => ⟨(h i).1, fun _ => ⟨k, (h i).2⟩⟩

theorem exists_section (two : 2 ≤ m) (q : 0 < μ) (sides : ∀ k, ∃ l, (k, l) ∈ W) (nef : ∀ r > 0, IsPeriod (A.zone 0 W r) w ∧ Above (A.zone 0 W r) w)
    (y : A.Inner μ W Y) (sub : ∀ j, X.piece j ⊆ Y) {φ : X.J → L.Fun} (an : ∀ j, (φ j).Analytic (X.piece j))
    (edge : ∀ j, (φ j).IsBoundedByPow univ {z ∈ X.piece j | ∃ i, pw (X.depth ((X.node j).2.1.1 i)) ≤ (X.node j).dist i z} w) {C : ℝ≥0}
    (le : ∀ j, (φ j).IsBoundedByPow univ (X.piece j) (C * v.bound D β ·)) (low : ∀ z ∈ Y, w z ≤ C * v.bound D β z) (θ) {ε} (p : 0 < ε) :
    ∃ (x : Bop K) (S : L.Fun), Shrinks x ε ∧ S.IsSection Y θ ∧ S.IsBoundedByPow univ Y (C * v.bound D β ·) ∧ ∀ j, (S - op x • φ j).IsBoundedByPow (X.leaves j) (X.piece j) w := by
  classical
  obtain ⟨b, r, o, zone⟩ := y
  choose ψ eq out _ near using fun j => Fun.LocallyNear.exists_cut (U := A.zone 0 W (r / 2)) ((an j).subset inter_subset_right).near.locally (X.affinoid j).bounded
    (fun Y y => ⟨{Y ∩ X.piece j}, by simp [y.inter (X.affinoid j)]⟩) (X.special_outside j) (fun z _ => (em (z ∈ X.piece j)).imp_right fun n h => (n h).elim)
    ((edge j).subset fun z h => ⟨h.1.2, h.2 h.1.2⟩)
  obtain ⟨x, S, shr, sec, series⟩ := hartogs (by omega) (half_pos o) (half_lt_self o) q sides (nef _ (half_pos o)).1 (nef _ (half_pos o)).2
    (φ := ∑ j, L.only (X.leaves j) (ψ j)) ⟨Y, b, .sum fun j _ => ((out j).only (X.measurable j)).subset (compl_subset_compl.2 (sub j))⟩
    (.sum fun j _ => (near j).only (X.measurable j)) b zone θ p
  obtain ⟨t, h, one⟩ := (series.and (eventually_ge_atTop {1})).exists
  simp only [map_smul, ← Finset.smul_sum, map_sum, ← Finset.sum_product'] at h
  refine ⟨x, S, shr, sec, ?_, fun j => (h.mono (subset_univ _) (sub j) fun _ _ => le_rfl).tri ?_⟩
  · refine sub_add_cancel S _ ▸ (h.mono (subset_univ _) .rfl low).add (.integral (.sum fun ⟨γ, j⟩ _ => ?_) shr.norm_le)
    have := (sub_add_cancel (ψ j) _ ▸ ((eq j).of_zero .rfl .rfl).add (le j)).mono (w := (X.piece j).indicator (C * v.bound D β ·)) (Z' := univ) (subset_univ _) .rfl (by simp +contextual)
    refine ((((this.union ((out j).of_zero .rfl .rfl)).only (X.measurable j)).act γ).mono (by simp) (by simp) fun z i => ?_)
    exact (indicator_le_self ..).trans (by rw [bound_smul v (b.log_ne i)])
  rw [← smul_sub, ← Finset.add_sum_erase _ _ (show (1, j) ∈ t ×ˢ Finset.univ by simpa using one), add_sub_right_comm]
  refine .integral (.add ?_ (.sum fun ⟨γ, k⟩ n => ?_)) shr.norm_le
  · rw [act_one, ← inter_self (X.leaves j), ← Fun.le_only (X.measurable j), inter_self, map_sub, Module.End.one_apply, ← Module.End.mul_apply,
      ← only_inter (X.measurable j) (X.measurable j), inter_self, ← map_sub]
    exact ((eq j).of_zero (subset_univ _) .rfl).only (X.measurable j)
  by_cases! i : ∀ z ∈ X.piece j, (L.toSL γ)⁻¹ • z ∉ X.piece k
  · exact Fun.IsBoundedByPow.of_zero (((out k).only (X.measurable k)).act γ) (by simp) fun z h => mem_smul_set_iff_inv_smul_mem.2 (i z h)
  obtain ⟨z, a, c⟩ := i
  have o := X.mem_class a
  refine Fun.IsBoundedByPow.of_zero (Fun.IsBoundedByPow.act (w := 0) (Z := (X.leaves k)ᶜ) (Y := univ) ((Fun.le_only (X.measurable k)).2 (by simpa using .empty_left)) γ)
    (fun g h => mem_smul_set_iff_inv_smul_mem.2 fun h' => Finset.ne_of_mem_erase n ?_) (by simp)
  simpa using (X.unique _ g o.1 (X.dist_le j z a)).unique (y₁ := (γ⁻¹, k)) (y₂ := (1, j))
    ⟨Grid.Node.unique o ⟨o.1, by simpa only [Grid.Node.dist_smul _ o.1] using (X.mem_class c).2⟩, by simpa, by simpa⟩ (by simp [a, h])

end Listing

theorem eventually_onto (two : 2 ≤ m) (q : 0 < μ) (hV : ∀ c ∈ V, A.Holds μ c) (hW : HasPoles W D) (nef : ∀ c, β c < 0 → A.Misses c)
    (le : ∀ k, d' k ∈ Set.Ioo 0 (d k)) (thin : ∀ k ∈ sides V, d' k < Sum.elim (Divisor.deg D) β k) (o : 0 < η) :
    ∀ᶠ X in L.long v V, ∀ {T e π} (R : X.Jets d T e π), Orth π → ∃ p : X.J → Bop K,
      (∀ j, IsProj (p j) ∧ π j * p j = p j ∧ p j * π j = p j ∧ (p j).rank * (X.rim j).volume m d = (π j).rank * (X.rim j).volume m d') ∧
      ∀ Y, A.Inner μ W Y → ∀ θ, ∀ ε > 0, ∃ S : L.Fun, L.left e S = S ∧ S.IsSection Y θ ∧ S.IsBoundedByPow .univ Y (pw (-η) * v.bound D β ·) ∧
        ∀ j h, v.bound D β (X.point j).2 = pw h → (p j * (R j).read S - (power K h).1 * p j).rank ≤ ε := by
  classical
  obtain ⟨W', hW, n, inner⟩ : ∃ W', HasPoles W' D ∧ (∀ l ∈ W', l.2 ≠ 0) ∧ ∀ Y, A.Inner μ W Y → A.Inner μ W' Y := by
    refine ⟨W.image fun l : Fin 2 × (Fin (m + 1) → ℚ_[ℓ]) => (l.1, if l.2 = 0 then 1 else l.2), ⟨fun k => (hW.sides k).elim fun _ i => ⟨_, Finset.mem_image_of_mem _ i⟩,
      fun l i => Finset.mem_image.2 ⟨_, hW.mem l i, by simp [l.ne_zero]⟩⟩, Finset.forall_mem_image.2 fun l _ => by dsimp; split <;> simp [*],
      fun Y ⟨b, r, p, s⟩ => ⟨b, r, p, fun z i => ⟨(s i).1, Finset.forall_mem_image.2 fun l j => ?_⟩⟩⟩
    have := (s i).2 l j
    split_ifs with e; exacts [by simp [e, wall_zero, p.ne'] at this, this]
  obtain ⟨r, r₀, zone⟩ := (V.eventually_all.2 fun c i => margin_zone v (hV c i) q n).exists_gt
  obtain ⟨h, value⟩ := eventually_bound (L := L) (v := v) (V := V) D β
  obtain ⟨s, s₁, deg⟩ := ((sides V).eventually_all.2 fun k i => (tendsto_id.const_mul _).eventually_le_const ((mul_one _).trans_lt (thin k i))).exists_gt
  obtain ⟨t, t₀, range⟩ := ((sides V).eventually_all.2 fun k _ => (tendsto_id.mul_const (d k)).eventually_le_const ((zero_mul _).trans_lt (le k).1)).exists_gt
  have s₀ := one_pos.trans s₁
  obtain ⟨δ, δ₀, δ₁, δ₂, δ₃⟩ := ((eventually_le_nhds t₀).and <| ((tendsto_id.const_mul (s + 2)).eventually_le_const ((mul_zero _).trans_lt o)).and <|
    (tendsto_id.const_mul (s + 3)).eventually_le_const ((mul_zero _).trans_lt (mul_pos (sub_pos.2 s₁) t₀))).exists_gt
  dsimp at δ₂ δ₃ deg range
  filter_upwards [value, (tendsto_loss d).eventually_le_const δ₀, eventually_generic (p := fun _ z => z ∈ A.zone μ W' r) fun c i =>
    (generic_set v (hV c i)).and (mem_of_superset (generic_le (zone c i)) fun _ => And.right)] with X value loss mem T e π R orth
  have := X.count_pos
  choose φ p proj left right rank read an grow cauchy using fun j => (R j).exists_lift (d' := fun i => d' ((X.node j).side i) / X.count)
    fun i => ⟨div_pos (le _).1 (by positivity), by gcongr; exact (le _).2⟩
  refine ⟨p, fun j => ⟨proj j, left j, right j, by simpa [-Fintype.prod_option, Grid.Node.prod_side, ← mul_div_assoc, this.ne'] using! rank j⟩, fun Y y θ ε ε₀ => ?_⟩
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty X.J; · exact ⟨0, by simp, .zero, .zero, isEmptyElim⟩
  obtain ⟨he, oe⟩ := (R j).scale
  have u := inner_union (inner Y y) (inner_iUnion fun j => ⟨(X.affinoid j).bounded, r, r₀, mem j⟩)
  have sub (j) : X.piece j ⊆ Y ∪ ⋃ j, X.piece j := subset_union_of_subset_right (subset_iUnion ..) _
  have one {z} (i : z ∈ Y ∪ ⋃ j, X.piece j) : X.size d' z ≤ 1 := Finset.sup_le fun _ _ => Finset.prod_le_one fun k s => Finset.prod_le_one fun _ _ =>
    NNReal.rpow_le_one (X.dist_le_one (u.1.log_ne i) k s _) (div_nonneg (le k).1.le (by simp))
  have size {j z} (i : z ∈ X.piece j) := Grid.Node.size_eq (X.mem_class i) d'
  replace grow (j) : (op ((power K (h (X.rim j))).1 * p j) • φ j).IsBoundedByPow univ (X.piece j) (pw (-δ) * v.bound D β ·) := ((grow j).smul _).mono (subset_univ _) .rfl fun z i => by
    grw [deep_iff_power.1 ((Deep.power _).mul (proj j).deep (add_zero _).ge), ← size i, one (sub j i), value j z i, loss]; simp [mul_comm, ← negPower_zero, ← pw_add, δ₀.le, add_comm]
  obtain ⟨x, S, shr, sec, all, near⟩ := X.exists_section (D := D) (β := β) (C := pw (δ - η)) (w := fun z => pw (-((s + 1) * δ)) * (v.bound D β z * max (pw t) (X.size d' z) ^ s)) two q hW.sides
    (fun r p => ⟨.mul (.const _) (period_size X.toGrid hW nef p s₀ (fun k i => ⟨(mul_pos (le k).1 s₀).le, deg k i⟩) _),
      .mul (.const (negPower_pos _)) ((above_bound v hW p).mul ⟨pw t ^ s, NNReal.rpow_pos (negPower_pos t), fun _ _ => NNReal.rpow_le_rpow le_sup_left s₀.le⟩)⟩) u sub (fun j => (an j).smul _)
    (fun j => (grow j).mono (subset_univ _) (sep_subset ..) fun z ⟨i, k, l⟩ => by
      have : pw δ ≤ X.size d' z := size i ▸ Finset.le_sup_of_le (Finset.mem_univ k) (by
        obtain ⟨a, b⟩ := le ((X.node j).side k)
        grw [← l, negPower_rpow, negPower_le_negPower, ← loss, b, ← le_div_iff₀ (div_pos (a.trans b) (by positivity)), X.depth_lt fun k => (le k).1.trans (le k).2])
      grw [← le_max_right, ← this, negPower_rpow, mul_left_comm, ← pw_add]; ring_nf; rfl)
    (fun j => (grow j).mono (subset_univ _) .rfl fun _ _ => by gcongr; nlinarith)
    (fun z i => by grw [max_le (negPower_le_one.2 t₀.le) (one i), NNReal.one_rpow, mul_one]; gcongr; linarith) (|θ| + t + δ + δ + ∑ j, |h (X.rim j)|) (mul_pos δ₀ ε₀)
  let U (j) := (power K (h (X.rim j)))⁻¹.1 * (p j * (R j).read (S - op x • op ((power K (h (X.rim j))).1 * p j) • φ j))
  obtain ⟨y, dy, inv⟩ := exists_inverse (u := ∑ j, p j * U j) shr δ₀ <| .sum fun j _ => (proj j).deep.mul <| (Deep.power_inv _).mul (θ := δ + δ) <| deep_iff_power.2 <|
    cauchy j _ (h (X.rim j) + t + δ + δ) t (loss.trans δ₁) (fun i => by grw [one_mul, ← mul_div_assoc, range _ ((X.node j).side_mem i)])
      (((sec.near _ (sub j) (X.affinoid j)).mono .rfl fun _ _ => negPower_anti (by
        grw [← Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ j), ← le_abs_self (h _)]; linarith [abs_nonneg θ])).sub (((an j).smul _).smul _).near)
      ((near j).mono inter_subset_left (sep_subset ..) fun z i => by
        rw [max_eq_left (size i.1 ▸ Finset.sup_le fun k _ => i.2 k), value j z i.1, negPower_rpow, ← pw_add, ← pw_add, negPower_le_negPower]; linarith)
  refine ⟨L.left e (op y • S), by rw [← Module.End.mul_apply, ← left_mul oe oe, he.idem], .left (θ := θ) ?_ oe (deep_iff_power.1 he.deep.mono),
    ((all.smul y).left oe).mono (subset_univ _) subset_union_left fun z _ => ?_, fun j a eq => le_trans ?_ ((rank_mul_le_right ((power K a).1 * p j) _).trans inv)⟩
  · exact (sec.mono (θ' := θ + δ) subset_union_left (by grw [← le_abs_self θ, ← Finset.sum_nonneg fun _ _ => abs_nonneg _]; linarith)).smul (deep_iff_power.1 dy.mono)
  · grw [deep_iff_power.1 he.deep, deep_iff_power.1 dy]; simp only [← mul_assoc, ← pw_add]; ring_nf; rfl
  obtain rfl := pw_strictAnti.injective ((value j _ (X.point_mem j).2).symm.trans eq)
  have : p j * ∑ k, p k * U k = p j * U j := by
    rw [Finset.mul_sum, Fintype.sum_eq_single j fun k n => by rw [← right j, ← left k, ← mul_assoc, mul_assoc (p j), ← mul_assoc (π j), orth.mul n.symm]; simp, ← mul_assoc, (proj j).idem]
  have c := (on_power ∅ (h (X.rim j))).central (K := K)
  replace : (power K (h (X.rim j))).1 * p j * (x + ∑ k, p k * U k) = p j * (R j).read S := by
    rw [mul_add, mul_assoc _ _ (∑ _, _), this, (c _).left_comm, Units.mul_inv_cancel_left, ← mul_assoc, (proj j).idem]
    simp [mul_sub, ← mul_assoc, read, (c (p j)).eq, (proj j).idem]
  rw [mul_sub, ← mul_assoc, this, (R j).read_scale]; simp [mul_assoc]

end SteinbergForms.Leaf.Setting
