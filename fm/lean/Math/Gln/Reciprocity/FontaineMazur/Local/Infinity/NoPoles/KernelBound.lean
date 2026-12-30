import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SmallKernel
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SumOverPlaces
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Splitting

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Scale Principle Set

theorem pair_onPlaces_anti {T : Sites K Λ} {𝒱 : Set T.Place} (band : IsBand 𝒱) {u t : ℝ} (pos : 0 ≤ t) {A : Type} [Finite A] [Nonempty A]
    (x y : G.points.Point A) : (onPlaces G T (u + t) 𝒱).pair x y ≤ (onPlaces G T u 𝒱).pair x y := by
  have deep u := smul_depth_pos (exp_pos u) band.depth_pos
  have := mul_pairing_le_pairing_smul (deep (u + t)).le x.filt y.filt (exp_nonneg (-t)) (by simpa)
  rw [smul_smul, ← exp_add, show -t + (u + t) = u by ring] at this
  rw [Ground.pairingAt_pair (deep _), Ground.pairingAt_pair (deep _)]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (size_pos (deep u)).le)
  simp only [size_smul, exp_add, exp_neg]; ring

theorem small_digits {I : Type} {S : Scale I} {m R : I → ℕ} (hm : S.Bounded fun i => m i) (hR : S.Small fun i => log (log (R i))) :
    S.Small fun i => log ((m i + (Nat.log 2 (R i) + 1) : ℕ) + 2) := by
  obtain ⟨f, small, le⟩ := (((mild_exp (hm.small_log fun _ => Nat.cast_nonneg _)).mono fun _ => le_exp_log _).add
    ((Lattice.mild_const (log 2)⁻¹).mul ((mild_exp hR).mono fun _ => le_exp_log _))).add (Lattice.mild_const 3)
  refine small.mono fun i => (log_le_iff_le_exp (by positivity)).2 (le_trans ?_ (le i))
  have := natLog_le_logb (R i) 2
  rw [logb, div_eq_inv_mul] at this
  push_cast at this ⊢; linarith

theorem exists_isEmpty_largeKernel [IsAlgClosed Ω] (twist : Poles.IsTwist V bad) (carries : T.CarriesInfinity) (F : ∀ σ, Effective V bad σ)
    (spans : ∃ᵐ v, T.IsRealPlace v ∧ ∀ σ, (F σ).Spans ((F σ).same.equiv v)) :
    ∃ 𝒱 A, Poles.IsBoundedBelowRealPlaces T 𝒱 ∧ IsEmpty (Poles.LargeKernel V bad (T.depth 𝒱) A) := by
  obtain ⟨𝒱, a, a0, realBand, real, splitting⟩ := exists_splitting F twist carries spans
  have band : IsBand 𝒱 := ⟨realBand.1, realBand.2⟩
  have vol := band.pos
  have P h := (splitting h).some
  have σ₀ := Classical.arbitrary (InfinitePlace B.E)
  obtain ⟨j₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((P 0).sum_eq ((P 0).part spans.exists.choose) σ₀).trans_ne one_ne_zero)
  have : Nonempty (Σ σ, (F σ).Index) := ⟨σ₀, j₀⟩
  obtain ⟨N, cells⟩ := eventually_cells F twist j₀
  replace real σ v (m : v ∈ (F σ).same.symm.equiv ⁻¹' 𝒱) : (F σ).tower.IsRealPlace v ∧ a⁻¹ ≤ (F σ).tower.archMass v := by simpa using real _ m σ
  obtain ⟨c, ⟨b, b0, cells⟩, graphs⟩ := (cells.and <| eventually_all.2 fun σ => eventually_all.2 fun j => ((F σ).weightZero j).eventually_hasGraphs
    (𝒱 := (F σ).same.symm.equiv ⁻¹' 𝒱) ⟨(F σ).same.symm.equiv.measurable band.1, by rwa [SamePlaces.real_preimage]⟩ (inv_pos.2 a0) fun v m =>
      (isSpread_of_isRealPlace (real σ v m).1 (MonoidHom.ker_le_comap ..)).mono (by linarith [(real σ v m).2, inv_pos.2 a0])).exists
  refine ⟨𝒱, 2 * N, realBand, ⟨fun Z => ?_⟩⟩
  let S₀ : Scale ℕ := .littleO atTop (fun i => Z.n i) (fun _ => Nat.cast_nonneg _) (tendsto_natCast_atTop_atTop.comp Z.top)
  let h i := Z.level i + Z.seed i + (Nat.log 2 (Z.R i) + 1)
  have small : S₀.Small fun i => log (log (Z.R i)) := Z.small
  have sh : S₀.Small fun i => log (h i + 2) := Z.bounded.elim fun k le => small_digits (S₀.bounded_of_le (k + k) fun i =>
    show _ ≤ _ * (Z.n i : ℝ) by norm_cast; linarith [le i]) small
  let e i := b * log (h i + 2) + 1
  have se : S₀.Small e := (sh.const_mul b).add S₀.small_one
  have size i (u : Poles.Ball (Z.seed i)) : ‖(Z.R i * u.val : ℂ)‖ ≤ 2 ^ h i := by
    norm_cast
    grw [u.val_lt.le, (Nat.lt_pow_succ_log_self one_lt_two (Z.R i)).le, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by simp only [h]; omega)
  have nh i : Z.level i ≤ h i := by simp only [h]; omega
  have ul i : Z.u i ≤ Z.u i + Z.n i * log 2 := le_add_of_nonneg_right (by positivity)
  have C i := (cells _ _ _ _ (nh i) (ul i)).some
  obtain ⟨_, _⟩ := moderate_registers Z (p := fun i => i) S₀.bounded_size
  have each σ k : S₀.Small fun i => ∑ j, lost T.toSites (Z.u i) (graph ((F σ).twist k) σ (Z.level i) ((C i).on σ)
      (sparseSeed (Z.seed i) (Z.R i) ((P (h i)).matrix j σ k))) (𝒱 ∩ (P (h i)).part ⁻¹' {j}) := by
    refine (graphs σ k (a := a) (fun i => (P (h i)).part.comp _ (F σ).same.symm.equiv.measurable)
      (fun i j => sparseSeed (Z.seed i) (Z.R i) ((P (h i)).matrix j σ k)) nh (fun i => ?_) ul sh se (fun i => (C i).isSpanningTraceSystem₂ σ k)
      (fun i j u p q => (norm_mul_le_of_le (size i u) ((P (h i)).le j σ k p q)).trans_eq (mul_comm ..)) fun i v m φ hφ => ?_).mono
      fun i => Finset.sum_le_sum fun j _ => ?_
    · grw [Nat.card_zmod, Nat.cast_pow, log_pow, log_le_sub_one_of_pos (by norm_num)]; norm_num; simp only [h]; omega
    · refine ⟨gal_eq_one (real σ v m).1 twist.complex hφ.1 ((F σ).sub_eq k ▸ hφ.2), fun u p q => ?_⟩
      rw [sparseSeed, Matrix.smul_mul, ← smul_sub]
      have near := (P (h i)).near ((F σ).same.equiv.symm v) m σ k
      rw [MeasurableEquiv.apply_symm_apply] at near
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (norm_mul_le_of_le (size i u) (near (show φ ∈ localSet _ from hφ.1) hφ.2 p q)).trans_eq (mul_div_cancel₀ _ (by positivity))
    · rw [lost, onPlaces, ← (F σ).same.symm.real_preimage, ← (F σ).same.symm.depth_preimage (𝒱 ∩ (P (h i)).part ⁻¹' {j})]; rfl
  let S := S₀.comap (Subtype.val : {i // 2 * e i ≤ Z.n i * log 2} → ℕ)
  have total i : ∑ j, volume.real (𝒱 ∩ (P (h i)).part ⁻¹' {j}) / volume.real 𝒱 = 1 := by
    rw [← Finset.sum_div, sum_fibres isAdditive_volume band, div_self vol.ne']
  let S' := S.mean (fun i j => volume.real (𝒱 ∩ (P (h i)).part ⁻¹' {j}) / volume.real 𝒱) (fun _ _ => by positivity) fun i => (total i).le
  have key := small_kernel (S := S') (p := fun x => x.1.1) Z le_rfl (S₀.bounded_size.comap _).mean (small.comap _).mean (se.comap _).mean
    (fun x => add_nonneg (mul_nonneg b0 (log_nonneg (by norm_cast; omega))) zero_le_one) (fun x => x.1.2) (fun x => C x.1) (fun x => (P (h x.1)).matrix x.2)
    (fun x => (P (h x.1)).sum_eq x.2) (fun x => onPlaces G T.toSites (Z.u x.1) (𝒱 ∩ (P (h x.1)).part ⁻¹' {x.2})) fun σ k =>
      Small.mean_of_sum ((((each σ k).const_mul (volume.real 𝒱)⁻¹).comap Subtype.val).mono fun i => by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by rw [div_eq_inv_mul, mul_assoc]; rfl)
      (small_of_nonpos fun x => neg_nonpos.2 (((C x.1).isSpanningTraceSystem₂ σ k).slack_nonneg ..))
  obtain ⟨g, sg, le⟩ := comap_small.1 key.sum_mul
  obtain ⟨i, hg, he, pos⟩ := ((sg (log 2 / 8) (by positivity)).and ((se (log 2 / 2) (by positivity)).and (Z.top.eventually_gt_atTop 0))).exists
  have upper := le ⟨i, by linarith⟩
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul] at upper
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at upper
  rw [sum_fibres (isAdditive_pair (Z.u i) (Z.test i) (Z.box i)) band, mul_div_cancel_left₀ _ vol.ne'] at upper
  have lower := (Z.large i).trans (pair_onPlaces_anti band (by positivity) ..)
  rw [← Finset.sum_mul] at lower
  have : 0 < Z.n i * log 2 := by positivity
  linarith

end FontaineMazurTheory.Local.Infinity.NoPoles
