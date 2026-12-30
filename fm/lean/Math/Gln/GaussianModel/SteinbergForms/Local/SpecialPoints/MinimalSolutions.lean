import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.FixedPointPositions

noncomputable section

namespace SteinbergForms.Local.Choice
open GaussianFoundations.Galois RankTwoForms Filter Set Theta MeasureTheory Sheets
open GaussianFoundations (Lin Tensor World)
open Maass (Scale)
open scoped Topology MatrixGroups
open SteinbergForms.Leaf (Roots)
open SteinbergForms.Cover.Points (Pos)
open Matrix.SpecialLinearGroup (transvection transvection_coe toGL)

variable [Datum] [SteinbergRankThree.Datum] (c : Choice) {σ : Scale} {k K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {i o : Fin n}

theorem farCount_congr (T : Test k CM.Label Address) : ∀ᶠ u in 𝓝 1, ∀ B α, ∀ Y : _ → K.Sub Unit, c.farCount T (c.adele (B * u)) α Y = c.farCount T (c.adele B) α Y := by
  filter_upwards [eventually_all.2 fun b => (isOpen_integral.preimage (f := fun u => (c.mat (T.label b).1)⁻¹ * (u * c.mat (T.label b).1)) (by fun_prop)).mem_nhds (x := 1) (by simp)]
    with u m B α Y
  replace m (b) : (B * c.mat (T.label b).1)⁻¹ * (B * u * c.mat (T.label b).1) ∈ Local.integral n := by simpa [mul_assoc] using m b
  have e (b) : ‖(B * u * c.mat (T.label b).1).1.det‖ = ‖(B * c.mat (T.label b).1).1.det‖ := by
    rw [← mul_inv_cancel_left (B * c.mat (T.label b).1) (B * u * _), Units.val_mul, Matrix.det_mul, norm_mul, norm_det_integral (m b), mul_one]
  simp only [farCount_adele, e, (c.tame σ).farRank_congr _ _ _ m]

theorem tendsto_conj (ne : i ≠ o) (t : ℚ_[ℓ]) : Tendsto (fun j : ℕ => (stretch o (ℓ ^ j))⁻¹ * (toGL (transvection ne t) * stretch o (ℓ ^ j))) atTop (𝓝 1) := by
  have : Continuous fun t : ℚ_[ℓ] => toGL (transvection ne t) := Matrix.SpecialLinearGroup.continuous_toGL.comp
    (continuous_induced_rng.2 (continuous_const.add (continuous_matrix fun _ _ => continuous_id.if_const _ continuous_const)))
  refine ((this.tendsto' (t * 0) 1 (Units.ext (by simp [transvection_coe]))).comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).const_mul t)).congr fun j => ?_
  rw [eq_inv_mul_iff_mul_eq]; ext a b
  simp [val_stretch o (NeZero.ne _), transvection_coe, Matrix.single_apply, Matrix.one_apply, Function.update_apply]; grind

variable {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} {F : Fibre P} (off : Off (range F.pt) Roots.up) {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L}
  {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {e : Maass.PPoint N.field K} {φ : Z} {y : Sheet N e φ 𝒦} (lines : y.FromLines) (T : Test P.V.K CM.Label Address)

variable (F y) in
def _root_.SteinbergForms.Sheets.Sheet.IsMixed (W : P.V.K.Sub Unit) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (m : GaussianFoundations.Mat κ Unit) (Y X : _), N.field X ∧ W = (P.diag Y ⊓ y.leg F X).map m

theorem count_comp {k Ω : Lin} [Tensor k] [Tensor Ω] (T : Test k CM.Label Address) (j : SitedFieldEmbedding k Ω) (x : CM.Label → _) (ρ) : T.count j (x ∘ ρ) = (T.relabel ρ).count j x := (rfl)

theorem count_lower {k Ω : Lin} [Tensor k] [Tensor Ω] (T : Test k CM.Label Address) (j : SitedFieldEmbedding k Ω) (x η) : T.count j (lower η x) = (T.lower η).count j x := (rfl)

variable (mixed : ∀ a, y.IsMixed F (T.mark a))
include off lines mixed

theorem ae_le_unipotent (ne : i ≠ o) {η : ℝ} (small : η ∈ Ioc 0 (1 / 2)) : ∀ᵐ s : SL(n, ℚ_[ℓ]), ∀ t,
    T.count (.id _) (c.family P.V (fun _ => 1) (linePt o (toGL s) 1 <| F.pt ·)) ≤
      (T.reorder (T.loweredOrder η)).count (.id _) (c.family P.V (fun _ => 1) (linePt o (toGL (s * transvection ne t)) 1 <| F.pt ·)) := by
  choose κ _ m Y X mem eq using mixed
  let W (j : ℕ) (a) := (Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)
  filter_upwards [ae_all_iff.2 fun q : ℚ × ℚ × ℕ => c.ae_farCount volume o (T.reorder (T.loweredOrder q.1)) (W q.2.2) q.2.1] with s ae t
  simp only [SteinbergForms.Theta.Test.count, SitedFieldEmbedding.id_apply, eq]
  refine not_lt.1 fun l => ?_
  obtain ⟨r, a, b⟩ := exists_rat_btwn l
  obtain ⟨δ, p : δ < 0, up⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ((c.onLine_family o _ 1 off).graph_lt (T.reorder (T.loweredOrder η)) m Y lines mem a)
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (max_lt small.1 (add_lt_of_neg_right η p))
  rw [max_lt_iff] at lo
  obtain ⟨j, up, low, big, same⟩ := ((@up (q - η) ⟨by linarith, by linarith⟩).out.and (((c.onLine_family o _ 1 off).lt_graph' T m Y mem b q ⟨lo.1, hi.le.trans small.2⟩).and
    (((c.tendsto_modulus o (toGL s) 1).eventually (eventually_big T)).and ((tendsto_conj ne t).eventually (c.farCount_congr (K := K) (T.reorder (T.loweredOrder q))))))).exists
  specialize up (W j); specialize low (W j); specialize same (toGL s * stretch o (ℓ ^ j) * 1)
  rw [show (T.reorder (T.loweredOrder η)).loweredOrder (q - η) = T.loweredOrder q by ext; simp only [Test.loweredOrder]; ring] at up
  rw [show toGL s * stretch o (ℓ ^ j) * 1 * _ = toGL (s * transvection ne t) * stretch o (ℓ ^ j) * 1 by rw [map_mul]; group] at same
  simp only [W, dist_self, Finset.sum_const_zero, add_zero] at up low
  exact low.not_gt (ae (q, r, j) _ (big _ rfl) ⟨_, column_ne o _, (same ..).symm.trans_lt up⟩)

theorem ae_le {w : Pos c.𝔭} (cont : Continuous fun ν => (T.reorder ν).count (.id _) (c.fixed P.V o F.pt w)) {r} (l : T.count (.id _) (c.fixed P.V o F.pt w) < r) :
    ∀ᵐ z, T.count (.id _) (c.fixed P.V o F.pt z) ≤ r := by
  obtain ⟨⟨i, ne⟩, u, dense⟩ := And.intro (exists_ne o) (TopologicalSpace.exists_dense_seq c.𝔭.G)
  obtain ⟨η, small, l⟩ := (Eventually.and (Ioc_mem_nhdsGT one_half_pos) (nhdsWithin_le_nhds (((cont.tendsto T.order).comp
    (Continuous.tendsto' (f := fun η a => (T.lower η).loweredOrder η a - η) (by dsimp only [Test.loweredOrder]; fun_prop) 0 _ (by simp [Test.loweredOrder]))).eventually_lt_const l))).exists
  let ρ (g : c.𝔭.G) (l : CM.Label) := ((c.lift (g, 1)).1 * l.1, l.2)
  have eq (g s) : _ = _ ∘ ρ g := c.fixed_eq P.V o F.pt g s
  have cρ (l) : Continuous (ρ · l) := by fun_prop
  have le (g) : ∀ᵐ s : SL(n, ℚ_[ℓ]), ∀ t, (T.lower η).count (.id _) (c.fixed P.V o F.pt (g, s)) ≤
      ((T.lower η).reorder ((T.lower η).loweredOrder η)).count (.id _) (c.fixed P.V o F.pt (g, s * transvection ne t)) := by
    simp only [fixed_eq, count_comp]; generalize (c.lift (g, 1)).1 = g
    exact c.ae_le_unipotent off lines ((T.lower η).relabel fun l => (g * l.1, l.2)) mixed ne small
  clear_value ρ
  filter_upwards [c.ae_exists_transvection_orbit_mem_nhds ne (eventually_lt off ((T.lower η).reorder ((T.lower η).loweredOrder η)) small.1 ((count_lower ..).trans_lt l)),
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 (le <| u ·))]
    with ⟨g, s⟩ ⟨t, γ, near⟩ le
  refine le_of_forall_pos_le_add fun ε p => ?_
  have semi : Family.Semi (c.family P.V (fun _ => 1) fun m => linePt o (toGL s) 1 (F.pt m)) := (c.tame _).semi_family P.V _ (tame_fibre o _ 1 off) c.continuous_label
  replace eq (g) := eq g s
  clear * - eq semi near le dense cρ small p
  generalize c.family P.V _ _ = x at eq semi; generalize c.fixed P.V o F.pt = X at eq near le
  obtain ⟨j, a, b⟩ := dense.mem_nhds (x := g) (inter_mem ((by fun_prop : Continuous fun g => c.rat γ * ((g, s) * (1, transvection ne t))).tendsto g near)
    (Continuous.tendsto (Y := T.Param × T.Param) (f := fun h => ((T.relabel (ρ g)).param 0, (T.relabel (ρ h)).param η))
      (continuous_const.prodMk (.prodMk (continuous_pi fun b => (cρ (T.label b)).prodMk (continuous_const (y := (T.degree b).log)))
        (continuous_const (y := (T.order · - η))))) g (semi.count_le (.id _) (T.relabel (ρ g)) small.1 p)))
  replace a := a γ _ rfl
  rw [lower_zero, Prod.mk_mul_mk, mul_one] at a
  grw [← a, ← le j t, eq, eq, count_comp, count_comp]
  have : ((T.relabel (ρ g)).vary ((T.relabel (ρ g)).param 0)).count (.id _) x ≤ ((T.relabel (ρ (u j))).vary ((T.relabel (ρ (u j))).param η)).count (.id _) x + ε := b
  rwa [Test.count_param, Test.count_param, lower_zero, count_lower] at this

variable {s : SL(n, ℚ_[ℓ])} {V : GL (Fin n) GaussianFoundations.Motives.Qbar} (d : c.IsAlgebraicDirection (V.1 0) ((toGL s).1 · o))
include d

theorem fixed_near {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ ν in 𝓝 T.order, ∀ g, dist ((T.reorder ν).count (.id _) (c.fixed P.V o F.pt (g, s))) (T.count (.id _) (c.fixed P.V o F.pt (g, s))) ≤ ε := by
  choose κ _ m Y X mem eq using mixed
  filter_upwards [(T.near_order K _ _ p).mono fun _ h g (ρ : CM.Label → _) => h (x := c.adic K g V ∘ ρ) fun b => c.grows_adic K g V (T.degree_pos b) _] with ν h g
  simp only [SteinbergForms.Theta.Test.count, SitedFieldEmbedding.id_apply, eq, fixed_eq, config_comp] at h ⊢
  generalize (fun l : CM.Label => ((c.lift (g, 1)).1 * l.1, l.2)) = ρ
  have t (ν) := (c.onLine_family o _ 1 off).tendsto { T with order := ν, label b := ρ (T.label b) } m Y lines d mem
  exact le_of_tendsto' ((t ν).dist (t T.order)) fun _ => h ..

theorem ae_tendsto : ∀ᵐ z, Tendsto (fun w : Gamma D × c.𝔭.G => T.count (.id _) (c.fixed P.V o F.pt (w.2, s))) (comap (fun w => c.rat w.1 * (w.2, s)) (𝓝 z))
    (𝓝 (T.count (.id _) (c.fixed P.V o F.pt z))) := by
  have this (r : ℚ) : ∀ᵐ z, (∃ g, T.count (.id _) (c.fixed P.V o F.pt (g, s)) < r) → T.count (.id _) (c.fixed P.V o F.pt z) ≤ r := eventually_all.2 fun ⟨g, l⟩ =>
    c.ae_le off lines T mixed (continuous_iff_continuousAt.2 fun ν => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p =>
      (c.fixed_near off lines (T.reorder ν) mixed d p).mono fun _ h => h g) l
  filter_upwards [ae_all_iff.2 this] with z least
  refine tendsto_order.2 ⟨fun r l => let ⟨q, a, b⟩ := exists_rat_btwn l; .of_forall fun w => a.trans_le (not_lt.1 fun l => b.not_ge (least q ⟨_, l⟩)), fun r l => ?_⟩
  obtain ⟨t, a, b⟩ := exists_between l
  obtain ⟨η, p, near⟩ := ((Continuous.tendsto' (f := fun η a => T.order a - η) (by fun_prop) 0 _ (by simp)).eventually (c.fixed_near off lines T mixed d (sub_pos.2 b))).exists_lt
  filter_upwards [(eventually_lt (o := o) (z := z) (r := t) off T p (by rwa [lower_zero])).comap _] with w h
  linarith [(count_lower ..).symm.trans_lt (h w.1 (w.2, s) rfl), (abs_le.1 (near w.2)).1]

end SteinbergForms.Local.Choice
