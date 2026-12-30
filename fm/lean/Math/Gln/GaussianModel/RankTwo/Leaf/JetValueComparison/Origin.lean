import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.RotationAtom

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open Angle (spot mesh)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H : Heights 𝓛.toFunctions} {X T : Sys 𝓛} {δ w ρ η : ℝ} {d : ℕ} {S : Set Site}

theorem tendsto_cast : Tendsto (fun ε : ℚ => (ε : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := (Rat.continuous_coe_real.tendsto' 0 0 (by simp)).inf (by simp)

theorem eventually_atTop_of_eventually_stage {p : Stage H → Prop} (h : ∀ᶠ x in late H, p x) : ∀ᶠ v in atTop, ∀ᶠ ε : ℚ in 𝓝[>] 0, ∃ a b, ∀ y, p ⟨y, v, ε, a, b⟩ := by
  filter_upwards [eventually_curry_iff.1 (eventually_comap.1 h), eventually_gt_atTop 0] with v h l
  filter_upwards [tendsto_cast h, tendsto_cast (Ioc_mem_nhdsGT (half_pos (Nat.cast_pos.2 l)))] with ε h e
  exact ⟨e.1, by linarith [e.2], fun _ => h _ rfl⟩

theorem excess_le_of_gap {φ ψ : View H → Angle} (h : ∀ᶠ x in late H, x.gap X X (φ x.toView) ≤ η) (k : ∀ᶠ x in late H, x.gap X X (ψ x.toView) ≤ η)
    (p : 0 < η) (y) : (X.rot (φ y)).excess X (ψ y) ≤ 3 * η := by
  obtain ⟨x, rfl, h, k, e, s⟩ : ∃ x : Stage H, x.toView = y ∧ x.gap X X (φ x.toView) ≤ η ∧ x.gap X X (ψ x.toView) ≤ η ∧ (x.ε : ℝ) ≤ 1 ∧ (3 * X.size + 1) / x.cut ≤ η :=
    have ⟨_, h⟩ := (eventually_atTop_of_eventually_stage (h.and (k.and ((eventually_thin H one_pos).and (eventually_div H (3 * X.size + 1) p))))).exists
    have ⟨_, a, b, h⟩ := h.exists
    ⟨⟨y, _, _, a, b⟩, rfl, h y⟩
  generalize φ _ = φ, ψ _ = ψ at *
  have a := x.le_miss X ((X.rot φ).inf (X.rot ψ)) x.cut_pos x.cut_le 0
  grw [x.miss_inf _ _ _ x.cut_pos, x.miss_rot, x.miss_rot, zero_add, zero_add, Sys.rot_size, Sys.rot_size] at a
  rw [tendsto_nhds_unique (Sys.tendsto_excess ..) (((X.isFn.tendsto.comp (tendsto_add (φ, 0))).sub ((X.rot φ).inf (X.rot ψ)).isFn.tendsto).congr
    fun _ => (excess_eq_rank_sub_rank_inf₂ ((X.rot φ).fn _) _).symm)]
  simp only [Stage.gap, div_le_iff₀ x.cut_pos] at h k s
  exact le_of_mul_le_mul_left (by linarith) x.cut_pos

variable (H) [LabelClaim] [Complete F] [IsRich F]

namespace Label
variable (h : Label S d δ T) (o : ∀ z, On S (X.fn z)) (s : X.Slow d w) (n : ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ ρ → dist (X.fn (z + (θ, 0))) (X.fn z) ≤ w)
include h o s n

theorem gap_piece_le : ∀ᶠ x in late H, ∀ φ, x.gap (T.piece d X) X φ ≤ 2 * w * (1 / d + 11 * (d * δ)) + 5 * (d * δ) + x.far d T ρ φ := by
  have p := s.nonneg
  filter_upwards [h.mass H, h.follows H o s, eventually_div H (X.sup T).size h.error] with x mass follows size φ
  have one (χ ψ) : x.gap (T.piece d X) ((X.rot (-χ)).sup T) ψ ≤
      x.gap (T.piece d X) (X.sup T) ψ + (w + if ρ ≤ ‖χ‖ then 1 else 0) * x.gap (T.part d) T ψ := by
    have o (z) : On (𝒜.sites ∪ Sᶜ)ᶜ (X.fn z) := by simpa using On.inter (X.off z) (o z)
    simp only [Stage.gap, ← mul_div_assoc, ← add_div, Stage.miss, ← Weight.const_mul, ← Weight.map_add]
    refine div_le_div_of_nonneg_right (mean.mono fun θ => x.lack_le_mul inf_le_left Set.subset_union_left (h.on_part ..) (fun _ => On.inr (h.on_fn _)) o
      (fun _ => o _) (n.mono fun z n => ?_)) x.cut_pos.le
    split
    · exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simpa))
    · grw [excess_le_dist₂, dist_comm, add_zero]; exact n _ (by rw [norm_neg]; linarith)
  have main (ψ) : x.gap (T.piece d X) X φ ≤ ∑ j ∈ range d, (x.gap (T.piece d X) (X.sup T) (ψ + spot d j) +
      (w + if ρ ≤ ‖ψ + spot d j - φ‖ then 1 else 0) * x.gap (T.part d) T (ψ + spot d j) + δ) + δ := by
    have := x.gap_le_add (T.piece d X) (.all (range d) fun j => ((X.rot (-(ψ + spot d j - φ))).sup T).rot (spot d j)) (X.rot (φ - ψ)) (c := δ)
      (h.exhausts.mono fun z l => by
        have e (j) : z + (j, 0) + (-(ψ + j - φ), 0) = z + (φ - ψ, 0) := by ext <;> simp; abel
        have k (I : Finset ℕ) : (I.inf fun j => X.fn (z + (φ - ψ, 0)) ⊔ T.fn (z + arc d j)) = (I.inf fun j => T.fn (z + arc d j)) ⊔ X.fn (z + (φ - ψ, 0)) := by
          have := h.on_fn
          induction I using Finset.cons_induction with
          | empty => simp
          | cons i I _ ih => rw [inf_cons, inf_cons, ih, ← pow_unit (X.fn _), inf_sup_pow (by sites) (by sites), sup_comm]
        simp only [Sys.all_fn, Sys.rot_fn, Sys.sup_fn, e]
        simp only [← arc_eq]
        grw [k, excess_sup_le₂, excess_self₃, excess_le_rk₂, l, add_zero]) ψ
    grw [x.gap_rot, add_sub_cancel, x.gap_all] at this
    exact this.trans (add_le_add (sum_le_sum fun j _ => add_le_add ((x.gap_rot ..).trans_le (one ..)) size) le_rfl)
  have := mean.const_le main
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum, Weight.map_add, Weight.const_mul, mean_sum (x.continuous_gap _ _), Weight.const,
    Weight.IsMean.mass_eq, sum_const, card_range, nsmul_eq_mul] at this
  unfold Stage.far
  linarith [mul_le_mul_of_nonneg_left mass p, h.le_mul, mul_nonneg p (h.error.le.trans h.le_mul)]

theorem gap_le : ∀ᶠ x in late H, ∀ φ, x.gap X X φ ≤ d * (2 * w * (1 / d + 11 * (d * δ)) + 8 * (d * δ) + x.far d T ρ φ) + 2 * δ := by
  filter_upwards [(range d).eventually_all.2 fun i _ => h.gap_piece_le H (X := X.rot (-spot d i)) (ρ := ρ) (fun _ => o _) (s.rot _)
      (((tendsto_add (-spot d i, 0)).eventually n).mono fun z h => by simpa [add_right_comm z] using h),
    eventually_gap_le H X (.any (range d) fun i => (T.piece d (X.rot (-spot d i))).rot (spot d i)) (h.cover.mono fun z => le_trans <| by
      have e := h.on_part_fn
      grw [← excess_inf_right_le ⊤ _ ((X.fn z).pow Unit), finsetSup_inf_pow (by sites), top_inf_eq, pow_unit]
      exact excess_mono₃ le_rfl (sup_mono_fun fun i _ => inf_le_inf_left _ (by simp [add_assoc, Prod.mk_zero_zero]))) h.error] with x a b φ
  grw [b, x.gap_any, sum_le_sum fun i m => le_of_eq_of_le (by rw [x.rot_gap, x.gap_rot, sub_eq_add_neg]) (a i m φ)]
  rw [sum_const, card_range, nsmul_eq_mul]; linarith

end Label

theorem exists_rotation (s : Finset (Sys 𝓛)) (p : 0 < η) : ∃ φ : View H → Angle, ∀ X ∈ s, ∀ᶠ x in late H, x.gap X X (φ x.toView) ≤ η := by
  have q : 0 < η / 4 := by positivity
  have (X : Sys 𝓛) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ ρ → dist (X.fn (z + (θ, 0))) (X.fn z) ≤ η / 4 :=
    have ⟨_, r, h⟩ := 𝓛.continuous X.isFn.choose_spec _ q
    mem_of_superset (Ioc_mem_nhdsGT r) fun _ m => h.mono fun _ h θ l => h θ (l.trans m.2)
  obtain ⟨ρ, near, r⟩ := ((s.eventually_all.2 fun X _ => this X).and self_mem_nhdsWithin).exists
  obtain ⟨d, ⟨R, c, atom⟩, slow, n⟩ := ((exists_atom H r q).and ((s.eventually_all.2 fun X _ => X.isFn.eventually_arc q).and (eventually_ge_atTop 3))).exists
  have : ∀ᶠ δ : ℝ in 𝓝 0, d * (2 * (η / 4) * (1 / d + 11 * (d * δ)) + 8 * (d * δ) + η / 4 / d) + 2 * δ < η :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; field_simp; norm_num)
  obtain ⟨δ, e, atom, small⟩ := (atom.and this).exists_gt
  choose S c' o using fun X : Sys 𝓛 => X.isFn.exists_on
  obtain ⟨T, size, l, f, j⟩ := exists_label 𝓛 (show 0 < d by omega) e (c.union (s.countable_toSet.biUnion fun X _ => c' X))
  have h : Label _ d δ T := ⟨l, n, e, size, f, j⟩
  refine (atom _ T Set.subset_union_left h).imp fun φ far X m => ?_
  filter_upwards [far, h.gap_le H (fun z => On.inr (On.mono (o X z) (Set.subset_biUnion_of_mem m))) (slow X m) (near X m)] with x a b
  grw [b, a, small]

theorem exists_origin : ∃ φ : View H → Angle, ∀ X, ∀ η > 0, ∀ᶠ x in late H, x.gap X X (φ x.toView) ≤ η := by
  classical
  choose φ h using fun k : Finset (Sys 𝓛) × ℕ => exists_rotation H k.1 (Nat.one_div_pos_of_nat (n := k.2))
  choose ψ _ c using fun y => isCompact_univ.exists_mapClusterPt (f := atTop) (u := (φ · y)) (by simp)
  refine ⟨ψ, fun X η p => ?_⟩
  have q : 0 < η / 5 := by positivity
  replace h : ∀ᶠ k in atTop, ∀ᶠ x in late H, x.gap X X (φ k x.toView) ≤ η / 5 := by
    rw [← prod_atTop_atTop_eq]
    exact ((eventually_ge_atTop {X}).prod_mk (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q)).mono fun k l =>
      (h k X (singleton_subset_iff.1 l.1)).mono fun _ h => h.trans l.2
  obtain ⟨k, a⟩ := h.exists
  refine a.mono fun x b => ?_
  have : (X.rot (φ k x.toView)).excess X (ψ x.toView) ≤ _ := (isClosed_le (Sys.continuous_excess ..) continuous_const).mem_of_mapClusterPt (c _)
    (h.mono fun _ h => excess_le_of_gap a h q x.toView)
  have := x.gap_le_add X (X.rot (φ k x.toView)) (X.rot (ψ x.toView)) ((Sys.tendsto_excess _ X _).eventually_le_const (this.trans_lt (lt_add_of_pos_right _ q))) 0
  simp only [x.gap_rot, zero_add] at this; linarith

def Aligned (O : ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), Origin V) : Prop :=
  ∀ X : Sys 𝓛, ∀ o > 0, ∀ η > 0, ∀ᶠ x in late H, x.O = O x.V → x.miss o X X 0 ≤ η

theorem exists_aligned (j : ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), V.Jensen H) : ∃ O, Aligned H @O := by
  obtain ⟨φ, h⟩ := exists_origin H
  let y {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K) : View H :=
    ⟨K, V, j V, _, fun t => (V.exists_over 0 t).choose_spec, .of atTop, Ultrafilter.of_le _⟩
  refine ⟨fun V => ⟨_, fun t => ((y V).O.over t).rotate (φ (y V)), _, (y V).O.le⟩, fun X o p η q => ?_⟩
  have k := eventually_comap.1 ((h X _ (div_pos q p)).and ((tendsto_cut H).eventually_ge_atTop o))
  refine (tendsto_comap.eventually k).mono fun x k e => ?_
  let x' : Stage H := {x with toView := y x.V}
  refine le_of_eq_of_le ?_ ((x'.miss_le X X p (k x' rfl).2 _).trans ((le_div_iff₀' p).1 (k x' rfl).1))
  simp only [Stage.miss, Stage.lack, e, Origin.short, add_zero]
  congr! 6 with θ t
  exact (x.V.regular_lenAt ((Functions.Fn.zeros _ x.pos).sup X.isFn.pow) _ _).value_map_rotate ((y x.V).O.over t).generic ..

end RankTwoForms.Leaf.JetValueComparison
