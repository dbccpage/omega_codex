import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

theorem Bop.exists_mul_mul_eq {e e' : Bop K} {S : Set Site} (c : S.Countable) (o : e.On Sᶜ) (o' : e'.On Sᶜ) (i : e * e = e) (l : ‖e‖ ≤ 1)
    (l' : ‖e'‖ ≤ 1) (r : e.rank = e'.rank) : ∃ u v : Bop K, u.On Sᶜ ∧ v.On Sᶜ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ u * e * v = e' := by
  have small : e'.lattice ≤ ball 0 := norm_le_one_iff.1 l'
  obtain ⟨a, -, m⟩ := exists_act_lat (A := e.val.range) (M := e'.lattice) (bot_unique ((core.mono small).trans (by simp))) (by simpa [lattice])
  obtain ⟨p, p₀, p₁, p₂⟩ := exists_proj_act (ball 0) e.val.range
  have k : (a * p).act (ball 0) = e'.lattice := (act_comp ..).trans (by rw [p₂, ← m, lat, inf_comm])
  have int {f : K.Map Unit Unit} (d : Divisible 0 f) : ∃ u : Bop K, ‖u‖ ≤ 1 ∧ u.val = f := ⟨mk f ⟨0, d⟩, norm_le_one_iff.2 d, rfl⟩
  obtain ⟨u, nu, vu⟩ := int (k.trans_le small)
  obtain ⟨q, nq, vq⟩ := int (p₂.trans_le inf_le_left)
  have f : p * (e.val * p) = p := Lin.Map.ext fun x => by
    obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (p₀ x)
    rw [Lin.Map.mul_apply, Lin.Map.mul_apply, p₁ _ (by simp), ← h, ← Lin.Map.mul_apply, ← map_mul, i]
  obtain ⟨v, n, h⟩ := (lattice_le_iff (a := e') (b := u * e * q)).1 (by rw [← k, lattice, map_mul, map_mul, vu, vq, mul_assoc, mul_assoc, f])
  obtain ⟨g, fix, off⟩ := exists_perm_off c (fun b => cond b e e') (Bool.forall_bool.2 ⟨o', o⟩) fun b => cond b u (q * v)
  simp only [Bool.forall_bool, Bool.cond_false, Bool.cond_true] at fix off
  refine ⟨_, _, off.2, off.1, by rwa [norm_perm], by grw [norm_perm, norm_mul_le, nq, n, one_mul], ?_⟩
  simpa only [smul_mul', fix.1, fix.2, mul_assoc] using congrArg (g • ·) h.symm

end SteinbergRankThree

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {Y Y' Z Z' : Set H} {u v : Bop K} {τ : σ → P → ℝ≥0}

namespace Cuts
variable {L : Cuts K P H}

variable (L) in
structure Between (Y Y' : Set H) (u : Bop K) : Prop where
  off : L.Off u
  norm_le : ‖u‖ ≤ 1
  mul_cut : u * L.cut Y = u
  cut_mul : L.cut Y' * u = u
  measurable : MeasurableSet Y'

namespace Between

theorem of_off (m : MeasurableSet Y) (m' : MeasurableSet Y') (o : L.Off u) (l : ‖u‖ ≤ 1) : L.Between Y Y' (L.cut Y' * u * L.cut Y) :=
  ⟨((L.off_cut _).mul o).mul (L.off_cut _), by grw [norm_mul_le, norm_mul_le, L.norm_cut, L.norm_cut, l, one_mul, one_mul],
    by rw [mul_assoc, ← L.cut_inter m m, Set.inter_self], by rw [← mul_assoc, ← mul_assoc, ← L.cut_inter m' m', Set.inter_self], m'⟩

theorem mono (h : L.Between Y Y' u) (m : MeasurableSet Y) (m' : MeasurableSet Y') (n : MeasurableSet Z) (n' : MeasurableSet Z') (l : Y ⊆ Z)
    (l' : Y' ⊆ Z') : L.Between Z Z' u :=
  ⟨h.off, h.norm_le, by rw [← h.mul_cut, mul_assoc, ← L.cut_inter m n, Set.inter_eq_left.2 l],
    by rw [← h.cut_mul, ← mul_assoc, ← L.cut_inter n' m', Set.inter_eq_right.2 l'], n'⟩

protected theorem sum [Fintype ι] (m : MeasurableSet Y') {u : ι → Bop K} (h : ∀ k, L.Between Y Y' (u k)) : L.Between Y Y' (∑ k, u k) :=
  Finset.sum_induction _ _ (fun _ _ a b => ⟨a.off.add b.off, (IsUltrametricDist.norm_add_le_max ..).trans (max_le a.2 b.2),
    by rw [add_mul, a.3, b.3], by rw [mul_add, a.4, b.4], m⟩) ⟨.zero, by simp, by simp, by simp, m⟩ fun k _ => h k

theorem only_left (h : L.Between Y Y' u) (s) : L.only Y' (L.left u s) = L.left u s := by
  rw [only, ← Module.End.mul_apply, ← (L.off_cut _).left_mul h.off, h.cut_mul]

theorem left_only (h : L.Between Y Y' u) (s) : L.left u (L.only Y s) = L.left u s := by
  rw [only, ← Module.End.mul_apply, ← h.off.left_mul (L.off_cut _), h.mul_cut]

theorem app_left (h : L.Between Y Y' u) {A} (a : IsOper A) (s) : L.app A (L.left u s) = L.left u (L.app A s) :=
  congr($((h.off.commute_app a).eq.symm) s)

protected theorem le [OpensMeasurableSpace H] (h : L.Between Y Y' u) {s} (l : L.Le s fun i _ => τ i) : L.Le (L.left u s) fun i _ => τ i :=
  ⟨by rw [← h.only_left, only_only .univ h.measurable, Set.univ_inter], l.out.imp fun _ k => .of_fine fun R => .of_forall fun Z => by
    convert (k R .univ τ .univ (by simp)).left ((L.off_cut Z.set).mul h.off) (by grw [norm_mul_le, L.norm_cut, h.norm_le, one_mul]) with z
    rw [← only_apply .univ, l.only_univ, only_apply, h.off.left_apply, mul_assoc]⟩

end Between

variable (L) in
theorem exists_between (m : MeasurableSet Y) (m' : MeasurableSet Y') (e : volume.real (Y ∩ L.window) = volume.real (Y' ∩ L.window)) :
    ∃ u v, L.Between Y Y' u ∧ L.Between Y' Y v ∧ u * v = L.cut Y' := by
  have o (Z) : (L.cut Z).On (L.chart.sites : Set Site)ᶜ := On.compl (L.on_cut Z) L.disjoint.symm
  have i {Z} (m : MeasurableSet Z) : L.cut Z * L.cut Z = L.cut Z := by rw [← L.cut_inter m m, Set.inter_self]
  obtain ⟨u, v, a, b, c, d, h⟩ := Bop.exists_mul_mul_eq L.chart.sites.countable_toSet (o Y) (o Y') (i m) (L.norm_cut _) (L.norm_cut _)
    (tendsto_nhds_unique (L.rank_cut m) (e ▸ L.rank_cut m'))
  refine ⟨_, _, .of_off m m' (.of_on a disjoint_compl_left) c, .of_off m' m (.of_on b disjoint_compl_left) d, ?_⟩
  trans L.cut Y' * (u * (L.cut Y * L.cut Y) * v) * L.cut Y'
  · simp only [mul_assoc]
  · rw [i m, h, i m', i m']

variable (L) in
theorem exists_between_parts [Fintype ι] {A B : ι → Set H} (a : ∀ k, MeasurableSet (A k)) (b : ∀ k, MeasurableSet (B k))
    (d : Pairwise (Disjoint on A)) (d' : Pairwise (Disjoint on B)) (l : ∀ k, A k ⊆ Y) (c : ⋃ k, B k = Y)
    (e : ∀ k, volume.real (A k ∩ L.window) = volume.real (B k ∩ L.window)) : ∃ u v, L.Between Y Y u ∧ L.Between Y Y v ∧
      (∀ s, L.left u (L.left v s) = L.only Y s) ∧
      ∀ Z s, MeasurableSet Z → (∀ k, (Z ∩ B k).Nonempty → L.only (A k) s = 0) → L.only Z (L.left u s) = 0 := by
  choose u v x y h using fun k => L.exists_between (a k) (b k) (e k)
  have m : MeasurableSet Y := c ▸ .iUnion b
  have l' (k) : B k ⊆ Y := c ▸ Set.subset_iUnion ..
  have x' := Between.sum m fun k => (x k).mono (a k) (b k) m m (l k) (l' k)
  have y' := Between.sum m fun k => (y k).mono (b k) (a k) m m (l' k) (l k)
  have zero : L.cut ∅ = 0 := by simpa using L.cut_union .empty .empty (by simp)
  refine ⟨_, _, x', y', fun s => Jets.Fun.ext fun z => ?_, fun Z s m k => Jets.Fun.ext fun z => ?_⟩
  · have : L.only Y = ∑ k, L.only (B k) := by simpa [c] using L.only_biUnion (F := .univ) (fun k _ => b k) (d'.set_pairwise _)
    rw [x'.off.left_apply, y'.off.left_apply, ← mul_assoc, Finset.sum_mul_sum, Finset.sum_mul, this, LinearMap.sum_apply, Jets.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_eq_single k, h, only_apply]
    intro n ne
    rw [← (x k).mul_cut, ← (y n).cut_mul, mul_assoc, ← mul_assoc (L.cut _), ← L.cut_inter (a k) (a n), (d ne.symm).inter_eq, zero, zero_mul, mul_zero]
  rw [only_apply, x'.off.left_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  obtain e | e := (Z ∩ B n).eq_empty_or_nonempty
  · rw [← (x n).cut_mul, mul_assoc, ← mul_assoc, ← L.cut_inter m (b n), e, zero, zero_mul]
  · rw [← (x n).mul_cut, mul_assoc, ← only_apply (A n), k n e]; simp

end Cuts

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [X : IsLamination P Γ H] {j : Cocycle σ P Γ}

theorem Label.eventually_bdd_series (L : Label K P Γ H) {τ : σ → H → P → ℝ≥0} (d : j.Decays τ) (g : H) (R c) : ∀ᶠ Y in (𝓝 g).smallSets,
    MeasurableSet Y → ∀ t φ, L.only Y φ = φ → (L.Le φ fun i g z => size t i * τ i g z) → L.Bdd R (t + c) (L.only Y (L.series j φ) - φ : L.Fun) := by
  classical
  lamination_instances P Γ H
  have far (γ : Γ) : ∀ᶠ Y in (𝓝 g).smallSets, γ ≠ 1 → Y ∩ γ • Y = ∅ := eventually_imp_distrib_left.2 fun n => by
    obtain ⟨U, V, u, v, d⟩ := t2_separation_nhds (mt X.free n : γ • g ≠ g)
    refine eventually_smallSets.2 ⟨_, inter_mem ((continuous_const_smul γ).continuousAt u) v, fun Y l => (d.symm.mono ?_ ?_).inter_eq⟩
    exacts [fun _ m => (l m).2, Set.image_subset_iff.2 fun _ m => (l m).1]
  filter_upwards [(eventually_cofinite.1 (d.small R c L.bounded)).eventually_all.2 fun γ _ => far γ] with Y far m t φ e l
  have w : IsWeight fun i g z => size t i * τ i g z := by have := d.1; ordinary
  have h := ((decays_of_le l (d.mono w t (by simp))).hasSum.map _ (continuous_only Y)).update 1 0
  rw [comp_apply, act_one, l.only_univ, e, zero_sub, neg_add_eq_sub] at h
  rw [← h.tsum_eq]
  refine tsum_mem (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (L.ball_mem_nhds R _))) fun γ => ?_
  obtain rfl | n := eq_or_ne γ 1
  · rw [update_self]; exact zero_mem _
  rw [update_of_ne n, comp_apply]
  by_cases k : Y ∩ γ • Y = ∅
  · rw [← e, act_only _ m, only_only m (L.measurable_smul m γ), k, only_empty]; exact zero_mem _
  refine ((le_act (ρ' := fun i g z => if γ⁻¹ • g ∈ L.window then size t i * j.translate γ τ i g z else 0) l w fun _ => .of_forall
    (by simp +contextual [Cocycle.translate, mul_left_comm])).only m fun _ => .of_forall fun _ _ _ _ _ => le_rfl).bdd
    ((not_not.1 fun h => k (far γ h n)).mono fun i h g x z r => ?_)
  split_ifs with y
  · grw [h g (subset_closure x) (subset_closure y) z r, size_add]
  · exact zero_le

end SteinbergRankThree.Lam
