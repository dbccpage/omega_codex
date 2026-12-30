import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.PencilSection
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.NearlyGeneratingSublattice
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.Defs
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.RankDecay
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Surface Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {κ : I → ℝ}
  {R : I → Samp K P} {B V : Samp K P} {A D L a b c h t u v ε ζ η τ Θ Λ : ℝ}

theorem excess_inf_le_rk_mul_excess {K : Lin} [Tensor K] {S : Set Site} {N E J A B : K.Sub Unit} (j : On S J) (a : On S A) (b : On S B) (e : On Sᶜ E) (l : A ≤ N) :
    exc (J ⊓ E) (N ⊓ E ⊓ A ⊔ B) ≤ rk E * exc J (A ⊔ B) := by
  have := sup_inf_pow (X := A) (X' := B) (Q := E) (by sites) (by sites)
  rw [← excess_inf_indep (Y := J) (R := A ⊔ B) (M := E)]
  simp only [pow_unit] at this
  have k : (A ⊔ B) ⊓ E ≤ N ⊓ E ⊓ A ⊔ B := this ▸ sup_le_sup (by order) inf_le_left
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (by clear * - k; order)) _

theorem eventually_spans (frame : 𝓢.IsFrame 𝒰 R κ (u + t) A) (steady : ∀ i, (R i).Steady 𝓢.w) (fill : 𝓢.grids.swap.FillsRow V a τ η)
    (size : V.size = 1) (size' : B.size = 1) (rank : ∀ z, B.rank z = v) (lt : τ < Θ) (wear : (Θ + t) * Θ / (Θ - τ) / a < t / D + ε) (fine : η / a ≤ ε)
    (price : Λ < L) (dear : c ≤ ζ * L) (gap : c - b < (1 + ζ) * u) (depth : h ∈ Set.Ioc 0 1)
    (high : ∀ᶠ i in 𝒰, (R i * V).hull 𝓢.w (2 * D * (A * κ i)) ≤ (D + 1) * (A * κ i) * 𝓢.w (R i * V).rank)
    (rel : ∀ᶠ i in 𝒰, (R i * B).hull 𝓢.w (L * (A * κ i)) ≤ c * (A * κ i) * 𝓢.w (R i * B).rank)
    (complete : ∀ F μ, Probes 𝓢.w F μ t V D ε → ∀ θ ∈ Set.Ioc 0 1, b * μ * 𝓢.w (F * B).rank ≤ (F * B).hullAt 𝓢.w θ (Λ * μ))
    (v0 : 0 < v := by positivity) (u0 : 0 < u := by positivity) (t0 : 0 < t := by positivity) (a0 : 0 < a := by positivity) (Θ0 : 0 < Θ := by positivity)
    (ε0 : 0 < ε := by positivity) (Λ0 : 0 ≤ Λ := by positivity) (D0 : 0 ≤ D := by positivity) : ∀ᶠ i in 𝒰, Spans 𝓢.w (R i) B h ζ := by
  obtain ⟨T, cT, -, oB⟩ := exists_common_sites ⊤ B.kernel
  obtain ⟨N, S, cS, off, oN, le, rfl⟩ := Fam.exists_fresh R (S := fun _ => T) fun _ => cT
  have A0 := frame.flat.snd_pos; have L0 := Λ0.trans_lt price
  obtain ⟨γ, g0, g1, wear, gap⟩ := ((eventually_le_nhds ε0).and <| ((show Continuous fun γ => ((Θ + t) * Θ + γ + a * (2 * γ * Θ)) / (Θ - τ) / a by
    fun_prop).tendsto 0 |>.eventually_le_const (u := t / D + ε) (by simpa)).and <| (show Continuous fun γ => v * (c - b + 2 * Λ * γ) + γ * t by
    fun_prop).tendsto 0 |>.eventually_le_const (u := v * ((1 + ζ) * u)) (by simpa [v0])).exists_gt
  have o : N.IsSupportedOn fun i => S i ∪ T := oN.mono fun _ => Set.subset_union_left
  obtain ⟨E, Y, y, pos, oE, full, oY, det, cut⟩ := frame.exists_cut (γ := γ * t * A / 3) o (fun i => (cS i).union cT) (oN.mono off)
    (fun _ => Set.compl_subset_compl.2 Set.subset_union_right) u0 t0 Θ0 (by positivity)
  obtain ⟨s, ⟨-, newton⟩, s0, s1⟩ := (cut.and (Ioc_mem_nhdsGT (lt_min depth.1 Θ0))).exists
  obtain ⟨θ, ⟨flat, -⟩, θ0, θ1⟩ := (cut.and (Ioc_mem_nhdsGT (lt_min (mul_pos g0 s0) (half_pos s0)))).exists
  rw [le_min_iff] at s1 θ1
  have even := frame.flat.toEven.times pos o oE
  have hb : ∀ᶠ C in 𝓢.grids.swap.filter, ∀ ω r c, 𝓢.plane (C.pt ω r c) = 𝓢.base ω := eventually_map.2 (𝓢.plane_pt.mono fun _ h ω r c => h ω c r)
  have row := rowLen_le_share (m := Θ) (d := Θ + t) (φ := (Θ + t) * Θ + γ) hb even y (by positivity) (fun _ _ => ⟨_, le_rfl, det⟩) <| by
    grw [even.share_le_integral y (m := Θ) fun _ => Θ0.le]; simpa
  replace rank (z) : exc ⊤ (B.kernel z) = v := Samp.source_eq_top size' ▸ rank z
  have mul (X : Samp K P) : 𝓢.w (X * B).rank = 𝓢.w X.rank * v := by
    simp only [Samp.rank_mul', Samp.rank.eq_1 B, Samp.source_eq_top size', rank, Weight.mul_const]
  have oB' (i z) : On (S i)ᶜ (B.kernel z) := On.mono (oB z) (Set.subset_compl_comm.1 (off i))
  let J i := 𝓢.w.minimiser (L * (A * κ i)) (N.source i) fun z => N.kernel i z ⊔ B.kernel z
  have j (i) : J i ≤ N.source i := 𝓢.w.minimiser_le ..
  have oJ (i) : On (S i ∪ T) (J i) := have := frame.flat.unit_pos i
    𝓢.w.on_minimiser _ (o.source i) fun z => Class.sup _ (o.kernel i z) (On.inr (oB z))
  replace rel : ∀ᶠ i in 𝒰, exc (N.source i) (J i) + L * (A * κ i) * 𝓢.w.share (fun z => N.kernel i z ⊔ B.kernel z) (J i) ≤
      c * (A * κ i) * (𝓢.w (N.familySample i).rank * v) := rel.mono fun i h => by
    have := frame.flat.unit_pos i
    rwa [mul, ← Samp.samp_top_kernel size', Fam.familySample, sampledSystem_mul (oN.source i) (oN.kernel i) (Class.top _) (oB' i), 
      Samp.hull_sampled (A := fun z => N.kernel i z ⊔ B.kernel z) (Λ := L * (A * κ i)), inf_top_eq, ← (𝓢.w.isMinimiser (L * (A * κ i)) _ _).eq] at h
  clear_value J
  have jl : (fun i => lat (J i) ⊔ twist s (N.lat i)) ≤ N.lat := fun i => sup_le (lat_mono (j i)) (twist_le _ s0.le)
  replace newton := newton _ jl (fun i => by have := oJ i; have := o.lies i; sites) (s * A * v * (c - b + 2 * Λ * γ)) fun δ d0 => ?_
  · have : s - (1 + ζ) * s * v < 𝓢.share 𝒰 N (fun i => lat (J i) ⊔ twist s (N.lat i)) s := lt_of_mul_lt_mul_left (a := u * A)
      (by linear_combination newton + s * A * gap + (by positivity : 0 < γ * t * A * s / 3)) (by positivity)
    filter_upwards [rel, (frame.flat.tendsto_share (𝒰 := 𝒰) jl s).eventually_const_le this] with i rel large
    have := frame.flat.unit_pos i; have r0 := frame.flat.rank_pos i
    refine ⟨S i, _, ⊤, _, _, N.hasLim i, inferInstance, oN.source i, Class.top _, fun z => ⟨oN.kernel i z, oB' i z, le i z, le_top⟩, rfl,
      Samp.samp_top_kernel size', lat (J i), lat_mono (le_inf (j i) le_top), ?_, ?_⟩ <;> rw [mul]
    · have k := 𝓢.w.lenShare_vanish_le (m := fun _ => 1) (lat_le_ball (J i)) (fun z => N.kernel i z ⊔ B.kernel z) (fun _ => le_rfl) zero_le_one
      simp only [Weight.lenShare, vanish_ball, span_lat, one_mul] at k
      refine k.trans (le_of_mul_le_mul_left (a := L * (A * κ i)) ?_ (by positivity))
      linear_combination rel + exc_nonneg (N.source i) (J i) + A * κ i * (𝓢.w (N.familySample i).rank * v) * dear
    · have h0 := depth.1
      have d := bdd_len (lat (J i)) (vanish (N.lat i) (N.kernel i) fun _ => s) (N.withinAll i (lat_mono (j i)) _)
      refine (𝓢.w.mono (g := fun z => h / s * (s * 𝓢.w (N.familySample i).rank - len (lat (J i)) (vanish (N.lat i) (N.kernel i) (fun _ => s) z))) (fun z => ?_)
        (bdd_len _ _)).trans ?_
      · have e := Column.spans_add_vanishes (M := N.lat i) (lat_mono (j i)) (N.kernel i z) s0.le (N.lat_le_ball i).within
        rw [Fam.span_lat, frame.flat.excess_kernel_eq_weight_rank, sup_right_comm] at e
        rw [← e, vanish, add_sub_cancel_right, inf_top_eq, sup_right_comm]
        exact (len_mono_right (N.lat i) (sup_le_sup_left ((twist_lat h (N.source i)).trans_le inf_le_right) _) ⟨h, le_sup_right⟩).trans
          (Column.spans_mono _ _ s0 s1.1)
      · simp only [le_div_iff₀ r0, Weight.lenShare, MeasureTheory.SimpleFunc.const_apply, len_sup_of_le (twist_le_vanish_const ..)] at large
        rw [Weight.const_mul, Weight.map_sub]; grw [← large]; exact le_of_eq (by simp; field_simp; ring)
  filter_upwards [rel, high, flat, row] with i rel high flat row
  set M := N.source i ⊓ E i
  set x := 𝓢.w ((N.times E).familySample i).rank
  have hx : x = _ := rank_times pos o oE i
  have k0 := frame.flat.unit_pos i; have x0 : 0 < x := even.rank_pos i; have e0 := pos i
  have oM := (oN.mono off).times (E := E) fun i => On.mono (oE i) (Set.compl_subset_compl.2 Set.subset_union_right)
  have oA (z) : On Tᶜ ((N.times E).ker i z) := Class.inf _ (oM.source i) (oM.kernel i z)
  have same : sampledSystem₂ M ((N.times E).ker i) = (N.times E).familySample i := sampled_inf_kernel ..
  have rA (z) : exc M ((N.times E).ker i z) = x := by rw [← Samp.rank_sampledSystem, same, even.rank_eq]
  obtain ⟨X, sub, sp, oX, flat, gen⟩ := exists_flat_lack (w := 𝓢.w) (A := (N.times E).ker i) (Λ := t * A * κ i) (y i) (fun _ => inf_le_left) rA (oY i) oA
    (full i) θ0 (by positivity) x0.le g0.le θ1.1 (by linarith) <| le_of_eq_of_le (by ring) <| flat.trans_eq (𝓢.w.lenHull_congr fun z =>
      inf_vanish ((y i).trans (lat_le_sub M)) (lat_le_sub M)).symm
  have xb := (sub.trans (y i)).trans (lat_le_ball M)
  have xl (z) : (N.times E).ker i z ≤ span X := sp ▸ inf_le_left
  obtain ⟨e, oe⟩ := exists_basis_off (M := X) (E := M) (by simp [freeRk, core_eq_bot xb.within, sp, M]) cT oX (oM.source i)
  have iso : ((N.times E).familySample i).Iso (probe e ((N.times E).ker i)) := by convert iso_sample_span_testSystem (A := (N.times E).ker i) e xb; rw [sp, ← same]; rfl
  have low := complete (probe e ((N.times E).ker i)) (A * κ i) ⟨by positivity, iso.rank_eq ▸ even.rank_eq i, iso.rank_eq ▸ x0, ?_, ?_, ?_⟩ s
    ⟨s0, s1.1.trans depth.2⟩
  · have up := len_add_hullAt_le (w := 𝓢.w) (J := J i ⊓ E i) (Λ := Λ * (A * κ i)) e xb xl oe oX oA (by simpa using oB) rank (sub.trans (y i))
      (inf_le_inf_right _ (j i)) s0 (by positivity)
    have share : 𝓢.w.share (fun z => (N.times E).ker i z ⊔ B.kernel z) (J i ⊓ E i) ≤ rk (E i) * 𝓢.w.share (fun z => N.kernel i z ⊔ B.kernel z) (J i) :=
      (𝓢.w.mono fun z => excess_inf_le_rk_mul_excess (oJ i) (o.kernel i z) (On.inr (oB z)) (oE i) (le i z)).trans_eq (𝓢.w.const_mul ..)
    have k : X ⊔ (lat (J i ⊓ E i) ⊔ twist s (lat M)) ≤ (lat (J i) ⊔ twist s (N.lat i)) ⊓ lat (E i) ⊔ Y i := by
      have := twist_le (lat (E i)) s0.le
      simp only [M, lat_inf, Hom.map_inf, Fam.lat]; clear * - this sub; order
    have w : lat M ≲ X ⊔ (lat (J i ⊓ E i) ⊔ twist s (lat M)) := by within
    refine ⟨w.trans_le k, (len_mono_right _ k w).trans ?_⟩
    have := 𝓢.w.share_nonneg (fun z => N.kernel i z ⊔ B.kernel z) (J i)
    have corank : exc M (J i ⊓ E i) = rk (E i) * exc (N.source i) (J i) := by
      rw [← excess_inf_indep (Y := N.source i) (R := J i) (M := E i) (by sites [o.source i, oE i]) (by sites [oJ i, oE i]), GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
      congr 2; dsimp only [M]; order
    rw [Samp.samp_top_kernel size', Fam.times_source, corank] at up
    rw [mul, ← iso.rank_eq] at low
    grw [share, gen s le_rfl] at up
    linear_combination up + s * low + s * rk (E i) * rel + s * rk (E i) * (A * κ i) * mul_le_mul_of_nonneg_right price.le this +
      (by positivity : 0 ≤ δ * (κ i * x)) - s * c * A * κ i * v * hx
  · refine ((steady i).isSub (Samp.isSub_sampled_of_le inf_le_left) |>.iso iso).le_hull_fibre fun θ p => ?_
    rw [← iso.rank_eq, Samp.hullAt_sampled, Weight.hullAt_down, ← mul_assoc t]
    exact le_trans (by gcongr) (flat θ p)
  · refine (wears_testSystem_map_red e xb xl fill size (sp ▸ rA) x0.le (by positivity) a0 Θ0.le lt (row.mono fun C ⟨r, h⟩ => ⟨r, le_trans ?_ h⟩) (gen Θ s1.2)).mono wear fine
    have yb := (y i).trans (lat_le_ball M)
    have d {Z} (z : Z ≤ ball 0) : Bdd (C.rowLen ((N.times E).ker i) Z Θ r) := (Bdd.const _).mul (WithinEach.of_ball (fun _ => z) fun _ => C.ball_le_van).bdd
    exact Weight.mono _ (fun ω => mul_le_mul_of_nonneg_left (len_mono_left sub _ (C.within_van yb.within)) (div_pos C.γ.pos C.pos).le) (d xb) (d yb)
  · rw [← (iso.mul_right V).hull_eq 𝓢.w, ← (iso.mul_right V).rank_eq, N.times_eq_mul, o.familySample_mul (Fam.on_constantFactorSystem oE), Pi.mul_apply,
      mul_right_comm _ _ V, show (Fam.constantFactorSystem P E).familySample i = sampledSystem₂ (E i) fun _ => ⊥ from rfl, 
      Samp.IsSpectator.hull_mul (Λ := 2 * D * (A * κ i)) (Samp.isNonzeroSpace_sampled_bot _), Samp.rank_mul' (_ * V)]
    simp only [Samp.rank_sampledSystem, excess_bot₂, Samp.size_sampled, Weight.mul_const]
    linear_combination rk (E i) * high

end RankTwoForms.Leaf.Near
