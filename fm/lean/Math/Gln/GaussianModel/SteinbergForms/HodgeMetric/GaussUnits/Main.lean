import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.KernelLelongNumber
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.ApproximateUnitVanishing
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Tiles
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TameFibres

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub Cover
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open MeasureTheory (volume)
open scoped MatrixGroups Pointwise

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {G I O P : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {H : DimGroup} [MulAction H P]
  {S : Variety V.K H P} {pt : Y.Pt → P} {m s t δ : ℝ}

theorem len_narrow {a} (h : Y.gauss.Integral (wt n (t - s)) a) (o : Off Y.sites a) (l : δ ≤ s) (Z) :
    len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ)))) (ball 1 ⊔ sub Z) ≤
      len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n s)))) (twist 1 (lat (Y.frame (wt n t))) ⊔ sub Z) := by
  rw [map_sub] at h
  have x := Y.gauss.act_le_lattice h o
  have z := Y.gauss.act_le_lattice (a := 1) (integral_const (c := 1) (by simp) l) .one
  simp only [Y.gauss_lattice] at x z
  refine len_mono ?_ (sup_le_sup_right (by simp [twist_lat]) _) (by within [x])
  grw [← z, ← act_comp, ← Frames.Acts.act_mul ⟨h.1, o⟩ (.one (Atom.wt_le l)), mul_one]

theorem Level.keeps (lv : Level Y) {𝓕 g} (le : Y.gauss.mean ∈ 𝓕) (mem : Y.gauss.mean.map (Y.toric.move g) ∈ 𝓕) (h : g ∈ integral n G) : Keeps Y.toric 𝓕 g :=
  ⟨le, mem, fun _ => lv.length _ _ h, let ⟨_, k⟩ := lv.ord.exists; (eventually_map.1 (k g h)).mono fun _ => And.left⟩

variable (lv : Level Y) (cir : Circles Y) (tub : Tubular Y) (ber : Bernstein Y)
include lv cir tub ber

set_option maxHeartbeats 600000 in
theorem atom (F : Framed Y.toFibre S pt) {E : S.Ground} (slow : SlowKernels Y E pt) (act : G × SL(n, ℚ_[ℓ]) →* H) (op : (𝓝 1).map act = 𝓝 1)
    (move : ∀ g, ∀ᶠ y in Y.gauss.mean.ae, pt (Y.toric.move g y) = (act g)⁻¹ • pt y) {𝓕 : Set (Weight Y.Pt)} (le : Y.gauss.mean ∈ 𝓕)
    (mem : ∀ g, Y.gauss.mean.map (Y.toric.move g) ∈ 𝓕) (near : ∀ ψ, ∀ t > 0, HodgeMetricFramesVote.Approx Y.toFibre 𝓕 fun y => F.Z (wt n t) (pt y) ψ) (p : 0 < m) :
    ∃ g > 0, F.kernels.Atom g m := by
  classical
  have pos {B : Set H} (c : IsCompact B) (m : B ∈ 𝓝 1) : volume B ≠ 0 ∧ 0 < volume.real B :=
    have := (MeasureTheory.Measure.measure_pos_of_mem_nhds volume m).ne'; ⟨this, ENNReal.toReal_pos this c.measure_ne_top⟩
  obtain ⟨N, hN, int, main⟩ := share_le lv cir tub ber
  obtain ⟨C, hC, image, cC⟩ := local_compact_nhds (op ▸ image_mem_map hN)
  obtain ⟨U, hU, four⟩ := exists_nhds_one_split4 hC
  obtain ⟨W, hW, sym, cW⟩ := local_compact_nhds (inter_mem hU (inv_mem_nhds_one _ hU))
  replace four {u v w} (a : u ∈ W) (b : v ∈ W) (c : w ∈ W) : u⁻¹ * (v * w) ∈ C := by
    simpa [mul_assoc] using four (sym a).2 (sym b).1 (sym c).1 (mem_of_mem_nhds hU)
  have C0 := (pos cC hC).2; have W0 := (pos cW hW).2
  obtain ⟨c, c0, main⟩ := main _ (op.le hW)
  obtain ⟨ε, e, e₁, small⟩ := ((eventually_le_nhds (show (0 : ℝ) < 12⁻¹ by simp)).and (((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_lt_const
    (show 0 < m / 16 * (volume.real W / volume.real C) by positivity))).exists_gt
  obtain ⟨κ, k, 𝓣, zero, _, tiles⟩ := slow.tiles F e
  have one := Y.rk_frame_pos (Atom.ample_wt (n := n) one_pos); have := F.degree_pos
  obtain ⟨g, g0, tiny⟩ := exists_pos_mul_lt (show 0 < ε * ((ε * κ) ^ (2 * H.m) * rk (Y.frame (wt n 1))) by positivity) (3 * volume.real W * ((2 + 32 / m) * F.degree))
  suffices ∃ᶠ ψ : Cell H in (𝓝 1).smallSets.comap Cell.supp, ψ ≠ 0 ∧ ∀ s t, 0 < s → s < t → ∀ a, Tame.NearUnit Y.toFibre (t - s) (ε / 16) a → Off Y.sites a →
      ∀ᶠ τ in 𝓣, Y.gauss.mean.prob {y | len ((Y.act (wt n s) (wt n t) a).act (lat (Y.frame (wt n s))))
        (twist 1 (lat (Y.frame (wt n t))) ⊔ sub (F.Z _ (pt y) (τ • ψ))) < g * (F.degree * (τ • ψ).area)} ≤ m by
    have := frequently_iff_neBot.1 this
    refine ⟨g, g0, (Filter.curry _ 𝓣).map fun p : Cell H × ℝ => p.2 • p.1, Cell.tendsto_thin_iff.2 ⟨?_, fun M m δ p => ?_⟩,
      .map ((frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (((frequently_true_iff_neBot _).2 this).mono (by simp [‹𝓣.NeBot›])))) _,
      fun s t p l => ⟨_, show 0 < ε / 16 by positivity, fun a u o => eventually_inf_principal.2 (.of_forall fun ψ h => h.2 s t p l a u o)⟩⟩ <;>
      refine eventually_curry_iff.2 (eventually_inf_principal.2 ?_)
    · exact .of_forall fun ψ h => mem_of_superset (zero self_mem_nhdsWithin) fun τ (q : 0 < τ) => Cell.area_pos.1 (by have := Cell.area_pos.2 h.1; rw [Cell.area_smul]; positivity)
    refine (tendsto_comap.eventually (eventually_smallSets_subset.2 m)).mono fun ψ l _ => zero (nhdsWithin_le_nhds ?_)
    filter_upwards [eventually_all.2 fun i => ((by fun_prop : Continuous fun τ : ℝ => max τ 0 * ψ.peak i).tendsto' 0 0 (by simp)).eventually_le_const p] with τ h
    exact ⟨(Cell.supp_smul_subset ..).trans l, by rwa [Cell.peak_smul]⟩
  refine ((nhds_basis_opens (1 : H)).smallSets.comap _).frequently_iff.2 fun Q ⟨i, o⟩ => ?_
  obtain ⟨B, hB, sub, cB⟩ := local_compact_nhds (inter_mem hW (inv_mem_nhds_one _ (o.mem_nhds i)))
  have B0 := (pos cB hB).2
  obtain ⟨ψ, supp, area, M, hM, flat⟩ := exists_plateau cB B0 o (Set.inv_subset.2 fun _ m => (sub m).2)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ volume.real W / (2 * volume.real B) by positivity)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at ceil
  obtain ⟨T, hT, card, spread⟩ := exists_spread cB B0 cW (pos cW hW).1 ⌈volume.real W / (2 * volume.real B)⌉₊ (by linarith)
  have many : volume.real W ≤ T.card * (2 * volume.real B) := (div_le_iff₀ (by positivity)).1 (card ▸ Nat.le_ceil _)
  have few : T.card * ψ.area ≤ 3 * volume.real W := by
    grw [area, card]; linarith [MeasureTheory.measureReal_mono (μ := volume) (sub.trans Set.inter_subset_left) cW.measure_ne_top]
  choose u hu eq using fun l : T => image (show l.1 ∈ C by simpa using four (mem_of_mem_nhds hW) (hT l.2) (mem_of_mem_nhds hW))
  obtain ⟨A, w, hA, sum, dense⟩ := exists_sample act cC (pos cC hC).1 image hM
  have M1 := mem_of_mem_nhds hM
  refine ⟨ψ, supp, fun z => Cell.notMem_zero (z ▸ flat _ (Set.mul_mem_mul (Set.mul_mem_mul (mem_of_mem_nhds hB) M1) M1) _ M1 (fun _ => 2⁻¹)
    (fun _ => by simp) fun _ => two_inv_lt_one), fun s t s0 st a unit off => ?_⟩
  have t0 := s0.trans st
  have lim : Tendsto (· * κ) 𝓣 (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.mul_const k (tendsto_id.mono_left zero)
  filter_upwards [tiles M hM t t0, lim.eventually (main _ (op.le hM) A w hA sum), zero (Ioo_mem_nhdsGT (div_pos s0 (mul_pos e k)))] with τ ⟨β, hβ, con⟩ main ⟨q, narrow⟩
  replace narrow : ε * (τ * κ) ≤ s := by linarith [(lt_div_iff₀ (mul_pos e k)).1 narrow]
  by_contra! bad
  have T0 : (0 : ℝ) < T.card := pos_of_mul_pos_left (W0.trans_le many) (by positivity)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g * (F.degree * (τ ^ (2 * H.m) * (3 * volume.real W / T.card))) := ⟨_, rfl⟩
  let R := (Y.act _ (wt n t) a).act (lat (Y.frame (wt n (ε * (τ * κ)))))
  let low (y) (l : T) := len R (ball 2⁻¹ ⊔ Data.sub (F.Z _ (pt (Y.toric.move (u l) y)) (τ • ψ))) ≤ (2 + 32 / m) * γ
  have often (l) : m / 4 ≤ Y.gauss.mean.prob {y | low y l} := by
    refine (lv.keeps le (mem _) (int (hu l))).tails (A := fun y => F.Z (wt n t) (pt y) (τ • ψ)) (L := R) (γ := γ) (near _ t t0) Y.countable (fun y => F.on (wt n t) (pt y) _)
      ?_ p (by rw [hγ]; positivity) (bad.le.trans (Weight.prob_mono _ fun y h => ?_))
    · have := Y.gauss.act_le_lattice (map_sub (wt n) t _ ▸ widen unit.1 (sub_le_sub_left narrow t)) off
      simp only [Y.gauss_lattice] at this; exact this.trans (lat_le_ball _)
    rw [Set.mem_ofPred] at h ⊢; refine (len_narrow unit.1 off narrow _).trans (h.le.trans ?_)
    rw [hγ, Cell.area_smul, max_eq_left q.le]; gcongr; exact (le_div_iff₀' T0).2 few
  refine small.not_ge (le_trans ?_ (@main ε t (t - s) (fun y => F.Z (wt n t) (pt y) β) a T _ (fun y l => F.Z (wt n t) (pt (Y.toric.move (u l) y)) (τ • ψ))
    (fun l => {g | l.1⁻¹ * act g ∈ B * M}) (fun y => Finset.univ.filter (low y))
    (fun y => ∑ l, if low y l then volume.real B / 2 / volume.real C else 0) ⟨e, e₁⟩ con unit off (by linarith) (by fun_prop) (fun _ _ => F.le (wt n t) _ _)
    (fun l g i v j => ?_) (fun y => ?_) fun y v i => ?_))
  · simp only [Weight.map_sum, Weight.ite_const]
    grw [← Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (often l) (show 0 ≤ volume.real B / 2 / volume.real C by positivity), many]
    apply le_of_eq; simp; ring
  · filter_upwards [move (u l), move (g * v)] with y a b
    rw [a, b, F.Z_smul (Atom.ample_wt t0), F.Z_smul (Atom.ample_wt t0), eq]
    refine F.Z_anti (Atom.ample_wt t0) _ (Cell.le_def.2 fun x c m => ?_)
    rw [Cell.mem_about] at m
    simpa [q, mul_assoc] using flat _ (Set.mul_mem_mul i j) _ (hβ _ m).1 (fun i => c i / τ) (fun i => div_pos (Cell.pos m i) q) fun i => (div_lt_one q).2 ((hβ _ m).2 i)
  · have rank (δ) (p : 0 < δ) : rk (Y.frame (wt n δ)) = δ ^ (2 * H.m) * rk (Y.frame (wt n 1)) := by
      rw [F.rk_frame (Atom.ample_wt p), F.rk_frame (Atom.ample_wt one_pos), mul_left_comm, ← H.vol_smul]; simp only [← map_smul, smul_eq_mul, mul_one]
    refine (Finset.sum_le_card_nsmul _ _ _ fun l m => (Finset.mem_filter.1 m).2).trans_lt ?_
    rw [nsmul_eq_mul, hγ, rank _ (by positivity)]; grw [Finset.card_le_univ, Fintype.card_coe]
    convert mul_lt_mul_of_pos_left tiny (pow_pos q (2 * H.m)) using 1; exacts [by field_simp, by ring]
  let L := (Finset.univ.filter (low y)).map (.subtype _)
  have LT : L ⊆ T := Finset.forall_mem_map.2 fun l _ => l.2
  refine le_trans ?_ ((dense ((act v)⁻¹ • ⋃ l ∈ L, l • B) ?_ ((L.isCompact_biUnion fun l _ => cB.smul l).smul _).measurableSet).trans (Finset.sum_le_sum fun g _ => ?_))
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, show volume.real ((act v)⁻¹ • ⋃ l ∈ L, l • B) = volume.real (⋃ l ∈ L, l • B) from
      congrArg ENNReal.toReal (MeasureTheory.measure_smul ..)]
    have := spread L LT; rw [Finset.card_map] at this; gcongr; linarith
  · rintro _ ⟨_, h, rfl⟩
    obtain ⟨l, m, x, k, rfl⟩ := Set.mem_iUnion₂.1 h
    exact four i (hT (LT m)) (sub k).1
  split; swap; · positivity
  obtain ⟨_, ⟨_, h, rfl⟩, j⟩ := ‹∃ x ∈ _, _›
  obtain ⟨l, m, x, k, rfl⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨l, low, rfl⟩ := Finset.mem_map.1 m
  exact (ite_eq_left ⟨l, low, x, k, _, j, by simp [mul_assoc]⟩).ge

theorem atom_of_mapped [IsTopologicalGroup G] [SigmaCompactSpace G] {v : S.Var} (φ : Mapped Y.toric v) (all : v.frames = S.frames) (cont : Continuous φ.act)
    {E : S.Ground} (slow : SlowKernels Y E φ.pt) (F : Framed Y.toFibre S φ.pt) : ∀ m > 0, ∃ g > 0, F.kernels.Atom g m := fun _ =>
  have : SigmaCompactSpace (Matrix (Fin n) (Fin n) ℚ_[ℓ]) := inferInstanceAs (SigmaCompactSpace (_ → _ → _))
  have : SigmaCompactSpace SL(n, ℚ_[ℓ]) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.sigmaCompactSpace
  atom lv cir tub ber F slow φ.act (map_one φ.act ▸ (φ.act.isOpenMap_of_sigmaCompact φ.onto cont).map_nhds_eq cont.continuousAt) (φ.ae_move φ.chow.le) φ.chow.le
    (φ.map_mem φ.chow.le) fun ψ _ p => F.approx (fun _ => φ.isMean) (fun _ m => φ.chow.near ψ (all ▸ m)) (Atom.ample_wt p)

end SteinbergForms.Atom
