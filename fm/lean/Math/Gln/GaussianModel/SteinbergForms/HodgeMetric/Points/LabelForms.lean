import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.TubePlaces
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.GenericUnitSum
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.RungeIdeal
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeMean

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open Filling hiding pw
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open scoped NNReal MatrixGroups Pointwise

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} (Y : Filled Γ V out y) (J : Finset ℕ)

theorem eventually_base {y : Roots ℂ_[ℓ]} (o : Roots.log y ≠ 0) : ∀ᶠ x in 𝓝 y, ‖x‖ = ‖y‖ ∧ ‖Roots.log x‖ = ‖Roots.log y‖ := by
  filter_upwards [(tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually (eventually_leg one_pos 1 (nnnorm_pos.2 o)),
    Metric.ball_mem_nhds y (norm_pos_iff.2 (Roots.ne_of_log o))] with x a b
  exact ⟨Leaf.norm_eq_of_lt (mem_ball_iff_norm.1 b),
    Leaf.norm_eq_of_lt (by simpa using NNReal.coe_lt_coe.2 ((Roots.leg_unity _).ge.trans_lt (a Roots.unity (by simp))))⟩

theorem HasKind.eventually {j y} (h : HasKind j y) : ∀ᶠ x in 𝓝 y, HasKind j x := (eventually_base h.1).mono fun _ e =>
  ⟨by rw [← norm_ne_zero_iff, e.2]; exact norm_ne_zero_iff.2 h.1, by rw [Roots.size, e.1]; exact h.2⟩

theorem exists_le_kind (j) : ∃ c > 0, ∀ y, HasKind j y → c ≤ ‖y‖ :=
  let ⟨c, p, _, _, h⟩ := exists_annulus (div_pos (pow_pos Leaf.ell_gt_zero j) Leaf.ell_gt_zero) (ℓ ^ j * ℓ)
  ⟨c, p, fun y k => (h y (Set.Ioc_subset_Icc_self k.size)).1⟩

theorem incidence_eq_one {z : Shtuka Cl n} (o : Roots.log z.base ≠ 0) (h : ∀ k, ∀ i ≠ 0, coords z k i < 1) (j) : ‖z.incidence j‖₊ = 1 := by
  have e (i) : ‖Leaf.toC (z.period i) ^ ℓ ^ j * z.base.sharp (z.kernel i)‖₊ = coords z 0 i ^ ℓ ^ j * coords z 1 i := by
    simp [coords_first, coords_form o 1, Shtuka.form, Shtuka.side, Shtuka.vector]
  refine (incidence_le_one o j).antisymm (not_lt.1 fun l => (((incidence_iff o j (le_max_left ..)).1 (le_max_right ..)).trans_lt
    (max_lt (Roots.blur_lt_one (Roots.ne_of_log o)) l)).ne ((NormedField.valuation.map_sum_eq_of_lt (Finset.mem_univ 0) fun i m => ?_).trans ?_))
  all_goals simp only [NormedField.valuation_apply, e, coords_zero o (h _), one_pow, mul_one]
  exact (mul_le_of_le_one_left' (pow_le_one' (h 0 i (by simpa using m)).le _)).trans_lt (h 1 i (by simpa using m))

structure Tubular : Prop where
  big : (10 * n) ^ 6 ≤ ℓ
  nonempty : J.Nonempty
  kind : ∀ᶠ i in 𝒰, ∀ j ∈ J, HasKind j (Roots.up (y (out i)))
  outer : ∃ N : O → ℕ, Tendsto (fun i => N (out i)) 𝒰 atTop
  bumps : Y.Bumps
  lattice : IsLattice Γ.subtype
  faithful : ∀ γ ∈ Γ, γ.1 = 1 → γ = 1

structure Core (x : Y.Pt) : Prop where
  proper : Proper 𝒰 Y.disc (Y.pt x)
  coords (k) : Tendsto (fun i => coords (Y.pt x i).2 k 0) 𝒰 (𝓝 1)
  incidence : ∀ j ∈ J, Tendsto (fun i => ‖(Y.pt x i).2.incidence j‖₊) 𝒰 (𝓝 1)

structure At (x : Y.Pt) (w : G × SL(n, ℚ_[ℓ])) : Prop where
  leaf : Tendsto (fun i => (Y.pt x i).1) 𝒰 (𝓝 w.1)
  placed : ∀ᶠ i in 𝒰, Placed J (w.2⁻¹ • (Y.pt x i).2)

variable (Γ) in
def OfLabels {α : Type*} (f : G × SL(n, ℚ_[ℓ]) → α) : Prop := ∀ γ ∈ Γ, ∀ k ∈ level n J, ∀ w, f (γ * w * (1, k)) = f w

theorem tendsto_coords : ∀ᶠ x in Y.large, Proper 𝒰 Y.disc (Y.pt x) ∧ ∀ k j, Tendsto (fun i => coords (Y.pt x i).2 k j) 𝒰 (𝓝 (pw (Y.ord x (.coord k j)))) :=
  Y.mem_large.2 ⟨_, ∅, Set.countable_range (Function.uncurry Wall.coord), by simp, by simp, fun x p a _ => ⟨p, fun k j => by
    obtain ⟨δ, q, h⟩ := a (.coord k j) ⟨(k, j), rfl⟩
    refine (tendsto_const_nhds.nnrpow (Y.tendsto_ord p (by rintro _ rfl; exact ⟨δ, q, h⟩)) (.inl (by simp))).congr' (h.mono fun i h => NNReal.eq ?_)
    simpa [Wall.ord, Real.rpow_neg, Real.inv_rpow, abs_coord] using Real.rpow_logb Leaf.ell_gt_zero Leaf.ell_gt.ne' (NNReal.coe_pos.2 (q.trans_le h))⟩⟩

theorem ord_deep {r} (p : 0 ≤ r) : ∀ᶠ x in (deep Y.toric r).mean.ae, ∀ k i, Y.ord x (.coord k i) = if i = 0 then 0 else r k := by
  filter_upwards [(deep Y.toric r).ae_le Y.ord_coord, eventually_all.2 fun k => eventually_all.2 fun i => (deep Y.toric r).height_eq (.single (.coord k i) 1)] with x a b k i
  obtain ⟨⟨j, e⟩, l⟩ := a k
  replace b (i) : Y.ord x (.coord k i) + (deep Y.toric r).metric k x = if i = 0 then 0 else r k := by simpa [Pi.single_apply, Forms.weight] using b k i
  have : 0 ≤ if j = 0 then 0 else r k := ite_nonneg le_rfl (p k)
  linarith [b i, b j, (b 0).trans (ite_eq_left rfl), l ⟨0, rfl⟩]

variable {Y J} {x : Y.Pt} {w w' γ : G × SL(n, ℚ_[ℓ])}

theorem near_base (h : Proper 𝒰 Y.disc (Y.pt x)) {U : O → Roots ℂ_[ℓ] → Prop} (u : ∀ᶠ i in 𝒰, ∀ᶠ b in 𝓝 (Roots.up (y (out i))), U (out i) b) :
    ∀ᶠ i in 𝒰, U (out i) (Y.pt x i).2.base := by
  choose r p e using fun o => show ∃ r > 0, (∀ᶠ b in 𝓝 (Roots.up (y o)), U o b) → ∀ b ∈ Metric.ball (Roots.up (y o)) r, U o b from
    (em _).elim (fun h => (Metric.eventually_nhds_iff_ball.1 h).imp fun _ h => ⟨h.1, fun _ => h.2⟩) fun h => ⟨1, one_pos, (absurd · h)⟩
  filter_upwards [u, h.base, Y.disc_subset p] with i a b c using e _ a _ (c b)

variable [IsTopologicalGroup G]

theorem pt_move_fst (g i) : Y.pt (Y.toric.move (g, 1) x) i = ((Y.pt x i).1 * g, (Y.pt x i).2) := by
  rw [Y.pt_move]; congr 1; ext a b : 3; simp [Shtuka.entry_translate, Matrix.one_apply]

theorem Core.move (h : Core Y J x) (g) : Core Y J (Y.toric.move (g, 1) x) := by
  obtain ⟨⟨⟨C, c, m⟩, a, b⟩, d, e⟩ := h
  refine ⟨⟨⟨_, c.image (continuous_mul_const g), ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simpa only [pt_move_fst, (mul_left_injective g).mem_set_image]

theorem At.move (h : At Y J x w) (g) : At Y J (Y.toric.move (g, 1) x) (w * (g, 1)) :=
  ⟨by simpa [pt_move_fst] using h.1.mul_const g, by simpa [pt_move_fst] using h.2⟩

theorem OfLabels.closure {A : Set (G × SL(n, ℚ_[ℓ]))} (h : OfLabels Γ J (· ∈ A)) : OfLabels Γ J (· ∈ closure A) := fun γ a k b w =>
  congr(w ∈ $((((Homeomorph.mulLeft γ).trans (.mulRight (1, k))).preimage_closure A).trans (congrArg _ (Set.ext fun w => (h γ a k b w).to_iff))))

theorem OfLabels.interior {A : Set (G × SL(n, ℚ_[ℓ]))} (h : OfLabels Γ J (· ∈ A)) : OfLabels Γ J (· ∈ interior A) := fun γ a k b w =>
  congr(w ∈ $((((Homeomorph.mulLeft γ).trans (.mulRight (1, k))).preimage_interior A).trans (congrArg _ (Set.ext fun w => (h γ a k b w).to_iff))))

namespace Tubular

set_option linter.unusedSectionVars false

variable [T2Space G] [LocallyCompactSpace G] (h : Tubular Y J)
include h

theorem kind_base (p : Proper 𝒰 Y.disc (Y.pt x)) : ∀ᶠ i in 𝒰, ∀ j ∈ J, HasKind j (Y.pt x i).2.base :=
  near_base p (U := fun _ b => ∀ j ∈ J, HasKind j b) (h.kind.mono fun _ k => (eventually_all_finset J).2 fun j m => (k j m).eventually)

theorem core {r} (p : r = 0 ∨ ∀ k, 0 < r k) : ∀ᶠ x in (deep Y.toric r).mean.ae, Core Y J x := by
  have a := ((tendsto_coords Y).filter_mono (deep Y.toric r).ae_le).and (ord_deep Y (p.elim (·.ge) fun p k => (p k).le))
  refine Eventually.mp ?_ (a.mono fun x a => Core.mk a.1.1 fun k => by simpa [a.2] using a.1.2 k 0)
  obtain rfl | p := p
  · exact deep_zero Y.toric ▸ (eventually_all_finset J).2 fun j _ => (Y.incidence j).mono fun _ h => NNReal.tendsto_coe.1 (by exact h)
  refine a.mono fun x a j m => tendsto_const_nhds.congr' ?_
  have : ∀ᶠ i in 𝒰, ∀ k, ∀ l ≠ 0, coords (Y.pt x i).2 k l < 1 := by
    simpa only [eventually_all] using fun k l (o : l ≠ 0) => (a.1.2 k l).eventually_lt_const (u := 1) (by simp [a.2, o, p])
  filter_upwards [this, h.kind_base a.1.1] with i u v using (incidence_eq_one (v j m).1 u j).symm

theorem exists_at (c : Core Y J x) : ∃ w, At Y J x w := by
  obtain ⟨⟨C, k, m⟩, ⟨r, r1, b⟩, -⟩ := c.proper
  obtain ⟨g, -, t⟩ := k.ultrafilter_le_nhds' (𝒰.map fun i => (Y.pt x i).1) m
  obtain ⟨s, P⟩ := (((h.kind_base c.1).and ((eventually_all_finset J).2 fun j m => (c.incidence j m).eventually_const_le
    (Leaf.powNeg_lt_one_iff.2 (inv_pos.2 Leaf.ell_gt_zero)))).mono fun _ a => exists_placed h.big fun j m => mem_tube_iff.2 ⟨a.1 j m, a.2 j m⟩).choice
  obtain ⟨j, m⟩ := h.nonempty
  obtain ⟨d, d0, l⟩ := exists_le_kind j
  obtain ⟨S, k, e⟩ := exists_proper (n := n) (max_lt r1 radius_lt) d0
  obtain ⟨a, -, u⟩ := k.ultrafilter_le_nhds' (𝒰.map s) ((P.and (b.and (h.kind_base c.1))).mono fun i a =>
    e (s i) _ (l _ (a.2.2 j m)) (le_max_of_le_left a.2.1) (le_max_of_le_right (a.1.entry_le h.nonempty)))
  refine ⟨(g, a⁻¹), t, ?_⟩
  filter_upwards [P, ((Tendsto.inv u).const_mul a).eventually_mem ((isOpen_level (J := J)).mem_nhds (by simp))] with i P m
  simpa [mul_smul] using P.smul m

theorem apply_eq {α : Type*} {f : _ → α} (i : OfLabels Γ J f) (a : At Y J x w) (b : At Y J x w') : f w = f w' := by
  obtain ⟨_, u, v⟩ := (a.2.and b.2).exists
  rw [← i 1 (one_mem _) (w'.2⁻¹ * w.2) (u.mem_level h.big (by simpa [mul_smul])) w']
  congr 1; ext1 <;> simp [tendsto_nhds_unique a.1 b.1]

theorem eventually_free {C} (c : IsCompact C) (g : G) : ∀ᶠ Z in (𝓝 g).smallSets,
    IsCompact (closure Z) ∧ ∀ γ ∈ Γ, γ.2 ∈ C → ∀ u ∈ closure Z, γ.1 * u ∈ closure Z → γ = 1 := by
  obtain ⟨Q, q, m⟩ := exists_compact_mem_nhds g
  have := (h.lattice.finite ((q.mul q.inv).prod c)).eventually_all.2 fun γ _ => show ∀ᶠ p in 𝓝 g ×ˢ 𝓝 g, γ.1 ≠ 1 → γ.1.1 * p.1 / p.2 ≠ 1 from
    eventually_imp_distrib_left.2 fun o => ((tendsto_fst.const_mul _).div' tendsto_snd).eventually_ne (by simpa using mt (h.faithful _ γ.2) o)
  obtain ⟨U, u, e⟩ := eventually_prod_self_iff'.1 this
  obtain ⟨W, ⟨w, cl⟩, l⟩ := (closed_nhds_basis g).mem_iff.1 (inter_mem m u)
  refine eventually_smallSets.2 ⟨W, w, fun Z z => ?_⟩
  replace z := (closure_minimal z cl).trans l
  exact ⟨q.of_isClosed_subset isClosed_closure (z.trans Set.inter_subset_left), fun γ i k u a b => by_contra fun o =>
    e _ (z a).2 _ (z b).2 ⟨γ, i⟩ ⟨by simpa using Set.mul_mem_mul (z b).1 (Set.inv_mem_inv.2 (z a).1), k⟩ o (by simp)⟩

theorem eventually_forms (g : G) (s : SL(n, ℚ_[ℓ])) : ∀ᶠ Z in (𝓝 g).smallSets, IsOpen Z → ∀ {N : ℕ}, N ≠ 0 → ∀ {ξ : Shtuka Cl n → Cl},
    (∀ Y, Leaf.Analytic Y ξ) → (∀ z, ‖ξ z‖₊ ≤ 1) → ∃ a : (Fin 2 → Fin n) → Y.Pt → Bop V.K, (∀ p, Y.Integral (poles n J N) (a p)) ∧
      ∀ᶠ x in Y.large, Core Y J x → ∀ u t, Tendsto (fun i => (Y.pt x i).1) 𝒰 (𝓝 u) →
        (t ≤ (N / ℓ : ℝ) → (∀ γ ∈ Γ, γ.1 * u ∈ closure Z → ∀ᶠ i in 𝒰, Placed J (s⁻¹ • γ.2 • (Y.pt x i).2) → ‖ξ (γ.2 • (Y.pt x i).2)‖₊ ≤ pw t) →
          ∀ p, (a p x).lattice ≤ ball t) ∧
        (t < N / ℓ → ∀ γ ∈ Γ, γ.1 * u ∈ Z → (∀ᶠ i in 𝒰, Placed J (s⁻¹ • γ.2 • (Y.pt x i).2) ∧ pw t ≤ ‖ξ (γ.2 • (Y.pt x i).2)‖₊) → ∃ p, ball t ≤ (a p x).lattice) := by
  obtain ⟨M, top⟩ := h.outer
  obtain ⟨j, m⟩ := h.nonempty
  obtain ⟨d, d0, low⟩ := exists_le_kind j
  obtain ⟨R, R1, bd⟩ := exists_entry_le s.1 radius_lt
  replace bd {z : Shtuka Cl n} (l : ‖(s⁻¹ • z).entry‖ ≤ radius) : ‖z.entry‖ ≤ R := smul_inv_smul s z ▸ bd _ l
  obtain ⟨C, c, proper⟩ := exists_proper (n := n) R1 d0
  filter_upwards [h.eventually_free c g] with Z ⟨z, free⟩ o N N0 ξ ξa ξ1
  choose! k k0 f A ρ ρ0 B using fun o k => exists_bump h.big h.nonempty (y := y o) k s N0 ξa ξ1 (Nat.one_div_pos_of_nat (n := M o))
  have K (o) (h : ∀ j ∈ J, HasKind j (Roots.up (y o))) : max (k o : ℝ) 1 = k o := max_eq_left (mod_cast k0 o h)
  choose a int e using fun p => h.bumps (D := poles n J N) (c := N / ℓ) (f := (f · p)) (k := fun o => max (k o) 1) (div_pos (by positivity) Leaf.ell_gt_zero) (by simp) o z
    ⟨R, R1, eventually_map.2 <| h.kind.mono fun i κ => by
      obtain ⟨b, S, -⟩ := A _ κ p
      rw [K _ κ]
      exact ⟨⟨b.1, b.2, b.3, b.4, b.5, fun γ i u a z x b y => free γ i (proper _ z ((low _ (κ j m)).trans (S z x).1.ge) (bd (S z x).2.2) (bd (S _ y).2.2)) u a b⟩,
        fun z x => bd (S z x).2.2⟩⟩ (by simp only [poles, Filling.Divisor.deg_std]; exact Fin.forall_fin_two.2 ⟨by simp; positivity, by simp; positivity⟩)
  refine ⟨a, int, ?_⟩
  filter_upwards [eventually_all.2 e, tendsto_coords Y] with x e co c u t l
  have W : Y.weight x (poles n J N) = 0 := by
    have (k : Fin 2) := Leaf.pw_strictAnti.injective ((tendsto_nhds_unique (co.2 k 0) (c.coords k)).trans Leaf.negPower_zero.symm)
    simp only [poles, Divisor.std_apply, Forms.weight, map_sum, Finsupp.linearCombination_single, this, smul_zero, Finset.sum_const_zero]
  simp only [W, sub_zero] at e
  have inv : ∀ᶠ i in 𝒰, ∀ (γ : SL(n, ℚ_[ℓ])) t, (poles n J N).bound t (Y.pt x i).2 = (poles n J N).bound t (γ • (Y.pt x i).2) :=
    (h.kind_base c.1).mono fun i κ γ t => by
      simp only [Divisor.bound, poles, Divisor.std_apply, map_sum, Finsupp.linearCombination_single, Wall.ord, abs_coord, coords_smul (κ j m).1]
  refine ⟨fun le s p => (e p u t l).1 le fun γ i z => ?_, fun lt γ i z s => ?_⟩
  · filter_upwards [s γ i z, h.kind, inv] with i s κ inv
    rw [K _ κ, Real.rpow_natCast, inv γ.2]; exact (A _ κ p).2.2 _ t le s
  obtain ⟨p, q⟩ := frequently_exists.1 (Eventually.frequently (f := 𝓝[>] t) (p := fun t => ∃ p, ball t ≤ (a p x).lattice) <| by
    filter_upwards [Ioo_mem_nhdsGT lt] with τ ⟨lo, hi⟩
    obtain ⟨σ, σ₁, σ₂⟩ := exists_between lo
    refine (Ultrafilter.eventually_exists_iff.1 ?_).imp fun p => (e p u τ l).2 hi γ i z
    filter_upwards [s, h.kind, inv, near_base c.1 (U := fun o b => dist b (Roots.up (y o)) < ρ o) (h.kind.mono fun _ κ => Metric.ball_mem_nhds _ (ρ0 _ κ)),
      (tendsto_finsetProd .univ fun k _ => c.coords k).eventually_const_le (u := 2⁻¹) (by norm_num),
      (((tendsto_finsetProd J c.incidence).pow N).mul_const (pw t)).eventually_const_le (u := pw σ) (by simpa),
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top).eventually_le_const (sub_pos.2 σ₂)] with i s κ inv d co inc δ
    simpa only [K _ κ, Real.rpow_natCast, inv γ.2, sub_add_cancel] using B _ κ _ (τ - 1 / (M (out i) + 1)) (by simpa) s.1
      (by rwa [coords_smul (by simpa using (s.1 j m).1.1)]) (by simp only [Shtuka.incidence_sl_smul]; grw [← s.2, ← inc]; exact Leaf.negPower_anti (le_sub_comm.1 δ)))
  exact ⟨p, lead_eq_top.1 (isClosed_singleton.mem_of_frequently_of_tendsto (q.mono fun _ => lead_eq_top.2) (tendsto_lead _ t))⟩

theorem exists_label {A : Set (G × SL(n, ℚ_[ℓ]))} (i : OfLabels Γ J (· ∈ A)) (o : IsOpen A) {S : Set Site} (c : S.Countable) :
    ∃ e, Y.Integral (poles n J 1) e ∧ Off S e ∧ ∀ᶠ x in Y.large, Core Y J x → (e x).lattice ≤ ball 0 ∧
      ∀ w, At Y J x w → (w ∈ A → ball 0 ≤ (e x).lattice) ∧ (w ∉ closure A → (e x).lattice ≤ ball (ℓ : ℝ)⁻¹) := by
  choose Z z f using fun w : G × SL(n, ℚ_[ℓ]) => (nhds_basis_opens w.1).smallSets.eventually_iff.1 (h.eventually_forms w.1 w.2)
  choose a int f using fun w => f w (x := Z w ∩ (·, w.2) ⁻¹' A) Set.inter_subset_left ((z w).2.inter (o.preimage (by fun_prop)))
    one_ne_zero (fun Y => (Leaf.analytic Y).one_mem) (by simp)
  obtain ⟨Q, q, co⟩ := h.lattice.cocompact
  obtain ⟨t, cover⟩ := q.elim_finite_subcover (fun w => Z w ×ˢ ((w.2⁻¹ * ·) ⁻¹' level n J)) (fun w => (z w).2.prod (isOpen_level.preimage (by fun_prop)))
    fun w _ => Set.mem_iUnion.2 ⟨w, (z w).1, by simp⟩
  obtain ⟨e, m, k⟩ := exists_sum (t ×ˢ .univ) fun p => (int p.1 p.2).1
  obtain ⟨g, off⟩ := Y.exists_off c m
  refine ⟨g • e, .perm ⟨m, ((eventually_all_finset (t ×ˢ .univ)).2 fun p _ => (int p.1 p.2).lattice_le).mono fun x l => by
    simpa using (FilledFibreForms.norm_le_iff_ball (s := Y.weight x (poles n J 1)) (t := 0)).2 (by simpa using (k x).1 _ l)⟩ g, off, ?_⟩
  filter_upwards [(eventually_all_finset t).2 fun w _ => f w] with x f c
  simp only [Pi.smul_apply, Bop.lattice_perm, move_le_ball, ball_le_move]
  obtain ⟨w₀, at₀⟩ := h.exists_at c
  have l (p : _ × _) (m : p ∈ t ×ˢ .univ) := (f p.1 (Finset.mem_product.1 m).1 c _ 0 at₀.1).1 (by simp) (by simp) p.2
  refine ⟨(k x).1 0 l, fun w b => ⟨fun m => ?_, fun m => (k x).1 _ fun p s => (f p.1 (Finset.mem_product.1 s).1 c _ _ b.1).1 (by simp) (fun γ g z => ?_) _⟩⟩
  · obtain ⟨γ, q⟩ := co w
    obtain ⟨v, s, z, u⟩ := Set.mem_iUnion₂.1 (cover q)
    obtain ⟨p, e⟩ := (f v s c _ 0 b.1).2 (by simp [Leaf.ell_prime.pos]) γ γ.2
      ⟨z, Set.mem_of_eq_of_mem (s := A) (by ext1 <;> simp [mul_assoc]) ((i γ γ.2 _ (inv_mem u) w).mpr m)⟩ (b.2.mono fun _ P => by simpa [mul_smul] using P.smul u)
    exact (k x).2 l (v, p) (by simpa) e
  refine b.2.mono fun _ P R => (m ((i.closure γ g _ (R.mem_level h.big (k := w.2⁻¹ * γ.2⁻¹ * p.1.2) (by simpa [mul_smul])) w).mp ?_)).elim
  exact Set.mem_of_eq_of_mem (by ext1 <;> simp [mul_assoc]) (map_mem_closure (f := (·, p.1.2)) (by fun_prop) z fun _ => And.right)

end Tubular

end SteinbergForms.Cover.Points
