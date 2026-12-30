import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.ValuedLimit
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.DenseOrbits
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Embedding
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {ι : Type} [Finite ι] {Λ r T : ℝ}

theorem smallLosses_of_finite {Ω : Lin} [Tensor Ω] [ValuedField Ω] {P : Type} [Finite P] (w : Weight P) [w.IsMean] (A : P → Ω.Sub ι) :
    w.MeanLossTendstoZero A := fun n C => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
  (eventually_all.2 fun y : Fin n → P => Metric.tendsto_nhds.1 (tendsto_excMod_atTop (.pi fun i => A (y i)) C) ε p).mono fun _ h =>
    mem_closedBall_zero_iff.2 ((w.pow n).abs_le_const fun y => (abs_sub_comm ..).trans_le (h y).le)

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}

namespace Setting

variable (𝓢) in
theorem liesOver_comp_baseChange (y) (g : Gt) : LiesOver (((𝓢.val y).comp (𝓢.ρ.toAction g).toPoint).comp 𝓢.old.toPoint) 𝓜.v ((g : 𝔾) • 𝓜.cm y) where
  const _ _ X Y a b := le_trans (by rw [← 𝓢.old.map_sup, 𝓢.old.rk_eq]) ((𝓢.liesOver y g).const (X := 𝓢.old X) (Y := 𝓢.old Y) (𝓢.toMap.const a) (𝓢.toMap.const b))
  rational := (𝓜.rational y).smul _
  eq _ f := 𝓢.pt_eq ▸ (𝓢.liesOver y g).eq (𝓢.frames_eq ▸ 𝓢.ext.mem f.mem) (𝓢.ext.fits f)

variable (𝓜) in
theorem _root_.SteinbergRankThree.Model.exists_values (A : 𝓜.Fn.Sub ι) : ∃ (Y : _) (X : CMPoint → K.Sub ι), 𝓜.v.Values A Y ∧ ∀ y, 𝓜.const (X y) = Y (𝓜.cm y) := by
  obtain ⟨_, -, o⟩ := exists_on A
  obtain ⟨Y, h, c, -⟩ := exists_const_values (𝓜.field_eq.ge trivial) o
  choose X e using fun y => show ∃ X, 𝓜.const X = Y (𝓜.cm y) by simpa using 𝓜.const_eq.le (c _ (𝓜.rational y))
  exact ⟨Y, X, h, e⟩

namespace Limit
variable (ℓ : 𝓢.Limit) (dense : 𝓢.v.DenseOrbits (Set.range G.toGt)) {N : K.Sub ι} {A : 𝓜.Fn.Sub ι}
include dense

theorem exists_generic (y) : ∃ l : Ultrafilter Gt, (∀ᶠ g in l, x.shift g ∈ ℓ.group) ∧ Tendsto (fun g : Gt => (g : 𝔾) • 𝓜.cm y) l 𝓜.S.generic := by
  obtain ⟨l, m, h⟩ := 𝓢.exists_translates dense (.of_over 𝓢.const_eq ⟨fun X => 𝓢.val_const y X⟩)
  have t := Gauss.tendsto_generic 𝓢.frames_eq 𝓢.field_eq (𝓢.liesOver y) fun ι _ X Y ε p =>
    ((h X Y).eventually_const_le (sub_lt_self _ p)).mono fun _ => sub_le_iff_le_add.1
  rw [𝓢.generic_eq] at t
  obtain ⟨C, c, k⟩ := ℓ.cocompact
  choose! k a b using k
  refine ⟨l.map fun g => (k g)⁻¹ * g, mem_of_superset (f := l.1) m b, tendsto_map'_iff.2 (tendsto_iff_eventually.2 fun p h => ?_)⟩
  filter_upwards [m, t.eventually (Surface.eventually_forall_smul (G := 𝔾) c.inv h)] with g m h
  simpa [mul_smul] using h (k g)⁻¹ (by simpa using a g m)

theorem exists_sample (p : 0 ≤ Λ) (h : r < rawHull 𝓜.const.range Λ (𝓜.const N) A) : ∃ (n : ℕ) (g : Fin n → Gt), 0 < n ∧ (∀ i, x.shift (g i) ∈ ℓ.group) ∧
    r < (Weight.uniform _).hull Λ (𝓢.const (x.old N)) fun i => 𝓢.ρ.toAction (g i) (𝓢.old A) := by
  let y := (Classical.arbitrary Special).point
  obtain ⟨l, m, t⟩ := ℓ.exists_generic dense y
  obtain ⟨Y, X, v, e⟩ := 𝓜.exists_values A
  have e (g : Gt) : Y ((g : 𝔾) • 𝓜.cm y) = 𝓜.const (X (g • y)) := by rw [e, ← 𝓜.cm.map_smul]
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 h) (1 + Λ)
  obtain ⟨n, a, b⟩ := ((eventually_gt_atTop 0).and
    ((((tendsto_const_div_atTop_nhds_zero_nat Λ).sqrt.const_mul 3).mul_const (rk N)).eventually_lt_const (u := ε) (by simpa))).exists
  obtain ⟨g, k, big⟩ := (ultrafilterLimitMean l).exists_hull_sample N (fun g => X (g • y))
    ((m.and (t.eventually (eventually_near v pos))).filter_mono (ae_ultrafilterLimitMean ..).le) a b
  have u : rawHull 𝓜.const.range Λ (𝓜.const N) A ≤ (ultrafilterLimitMean l).hull Λ N fun g => X (g • y) := Weight.le_hull _ fun J => by
    rw [Weight.share, ultrafilterLimitMean_eq (((𝓜.v.tendsto_excess₂ (𝓜.v.values_const (A := 𝓜.const J) (𝓜.const_eq.ge (by simp))) v).comp t).congr (by simp [e]))]
    simpa using rawHull_le (k := 𝓜.const.range) (N := 𝓜.const N) (A := A) (K := 𝓜.const J) p (by simp)
  refine ⟨n, g, a, fun i => (k i).1, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, a⟩⟩
  grw [← (Weight.uniform (Fin n)).hull_emb (σ := 𝓢.incl.comp x.old),
    Weight.hull_le_add_kernel _ (𝓢.incl.comp x.old N) _ fun i => 𝓢.val y (𝓢.ρ.toAction (g i) (𝓢.old A)),
    (Weight.uniform (Fin n)).le_const (c := ε) fun i => ?_] at big
  · grw [← Weight.hull_spec_le _ (𝓢.val y).toSpec, 𝓢.val_const]; simp only [SitedFieldEmbedding.comp_apply] at big; linarith
  refine (excess_le_dist₂ ..).trans (le_of_eq_of_le ?_ ((k i).2 _ _ (𝓢.liesOver_comp_baseChange y (g i))))
  simp [e, 𝓢.const_compatibility, 𝓢.ρ.const _ (𝓢.const_mem _), 𝓢.val_const]

variable {ℓ} in
theorem len_act {g} (m : x.shift g ∈ ℓ.group) {Y : x.L.Mod ι} (l : Y ≤ ball 0) (p : 0 < T) (A) :
    len (ℓ.point.scales.mod Y) (ball T ⊔ sub (ℓ.point.x (𝓢.ρ.toAction g A))) = len (ℓ.point.scales.mod Y) (ball T ⊔ sub (ℓ.point.x A)) := by
  obtain ⟨R, e⟩ := exists_image Y
  obtain rfl : (lat R).map .snd = Y := by rw [IsScalingEmbedding.lat_map_snd, e, inf_eq_left.2 l]
  have k (X) : len (ℓ.point.scales.mod ((lat R).map .snd)) (ball T ⊔ sub X) = len ((lat (ℓ.point.e R)).map .snd) ((lat X).map 1 ⊔ ball T) := by
    rw [← len_inf_of_le (W := ball 0) (by simpa using ℓ.point.scales.mod.mono l), sup_inf_assoc_of_le _ (by gcongr)]
    simp [sup_comm, ← lat.eq_1]
  have t {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A) : test T f (ℓ.point.x (𝓢.ρ.toAction g A)) = test T f (ℓ.point.x A) := by
    simpa using! test_act dense m (zpow_zero _).symm p f A
  rw [k, k, Tests.len_eq _ _ _ _ p, Tests.len_eq _ _ _ _ p, t, ← ℓ.point.const.eq, ← Lax.map_prod, ← Lax.map_prod, ← t _ (.prod _ A)]
  simp [𝓢.ρ.const _ (𝓢.const_mem _)]

theorem eventually_hull (l : A ≤ 𝓜.const N) (p : 0 ≤ Λ) (h : r < rawHull 𝓜.const.range Λ (𝓜.const N) A) : ∀ᶠ T in atTop,
    ∀ Y ∈ Set.Icc (twist T (lat (x.old N))) (lat (x.old N)), T * r ≤ len (lat (x.old N)) Y +
      Λ * len (ℓ.point.scales.mod Y) (twist T (lat (ℓ.point.e (x.old N))) ⊔ sub (ℓ.point.x (𝓢.old A))) := by
  obtain ⟨n, g, a, m, h⟩ := ℓ.exists_sample dense p h
  have : Nonempty (Fin n) := ⟨⟨0, a⟩⟩
  rw [← Weight.hull_emb _ (σ := ℓ.emb dense), show ℓ.emb dense _ = _ from ℓ.point.const.eq _] at h
  filter_upwards [eventually_gt_atTop 0,
    (Weight.tendsto_hullAt_atTop (smallLosses_of_finite _ _) Λ _).eventually_const_le h] with T pos h Y ⟨u, v⟩
  have i : ℓ.point.scales.mod Y ≤ lat (ℓ.point.e (x.old N)) := by simpa using ℓ.point.scales.mod.mono v
  have w : lat (x.old N) ≲ Y := ⟨T, u⟩
  have k {A} (l : A ≤ 𝓢.const (x.old N)) : len (ℓ.point.scales.mod Y) (twist T (lat (ℓ.point.e (x.old N))) ⊔ sub (ℓ.point.x A)) =
      len (ℓ.point.scales.mod Y) (ball T ⊔ sub (ℓ.point.x A)) := by
    rw [← len_inf_of_le (Z := ball T ⊔ _) (i.trans inf_le_left), sup_comm (ball T),
      sup_inf_assoc_of_le _ (sub.mono ((ℓ.point.x.mono l).trans_eq (ℓ.point.const.eq _)))]
    simp [lat, sup_comm, inf_comm]
  have l := (𝓢.old.mono l).trans_eq (𝓢.const_compatibility N)
  grw [Weight.hullAt, le_div_iff₀' pos, Weight.lenHull_le _ Λ _ i (by simpa using ℓ.point.scales.mod_within_iff.2 w)] at h
  refine h.trans_eq (congrArg₂ (· + Λ * ·) (by simpa using ℓ.point.scales.len_mod _ _ w) ?_)
  refine (congrArg (Weight.uniform (Fin n)) (funext fun i => ?_)).trans ((Weight.const ..).trans ((congrArg (· * _) (by simp)).trans (one_mul _)))
  rw [k l, ← len_act dense (m i) (v.trans (lat_le_ball _)) pos]
  exact k (((𝓢.ρ.toAction _).mono l).trans_eq (𝓢.ρ.const _ (𝓢.const_mem _)))

end Limit
end Setting
end SteinbergRankThree.Gauss
