import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Volumes.BundleProducts
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Volumes.Translates

namespace SteinbergRankThree.Surface.Var

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Power Filter Topology TopologicalSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {K : Set G} {ξ ξ' : v.variety.Cl} {c ε η : ℝ}

noncomputable def jointVolume (ξ ξ' : v.variety.Cl) (g : G) : ℝ := (ξ + v.shiftCl g ξ') ⬝ (ξ + v.shiftCl g ξ')

theorem jointVolume_eq (ξ ξ' : v.variety.Cl) (g : G) : jointVolume ξ ξ' g = ξ ⬝ ξ + ξ' ⬝ ξ' + 2 * (ξ ⬝ v.shiftCl g ξ') := by
  simp only [jointVolume, add_dot, dot_add, dot_shiftCl, dot_comm _ ξ]; ring

theorem eventually_forall_lt_jointVolume (ξ ξ' : v.variety.Cl) (e : 0 < ε) :
    ∀ᶠ x in 𝓝 (ξ, ξ'), ∀ g, jointVolume ξ ξ' g - ε < jointVolume x.1 x.2 g := by
  obtain ⟨C, h⟩ := v.exists_norm_shiftCl_le
  have le (g a b) : ‖a + v.shiftCl g b‖ ≤ ‖a‖ + |C| * ‖b‖ := by grw [norm_add_le, h, ← le_abs_self]
  let f (x : v.variety.Cl × v.variety.Cl) := (‖ξ + x.1‖ + |C| * ‖ξ' + x.2‖) * (‖ξ - x.1‖ + |C| * ‖ξ' - x.2‖)
  filter_upwards [(Continuous.tendsto' (f := f) (by fun_prop) (ξ, ξ') 0 (by simp [f])).eventually_lt_const e] with x lt g
  have : _ ≤ f x := le_of_abs_le ((abs_dot_le _ _).trans (mul_le_mul (le g _ _) (le g _ _) (norm_nonneg _) (by positivity)))
  rw [map_add, map_sub, add_add_add_comm, sub_add_sub_comm, dot_sub, add_dot, add_dot (_ + _), dot_comm (x.1 + _)] at this
  unfold jointVolume; linarith

theorem eventually_le_jointVolume (x : Nef ξ) (x' : Nef ξ') {g : G} (lt : c < jointVolume ξ ξ' g) : ∀ᶠ h in 𝓝 g, c ≤ jointVolume ξ ξ' h := by
  filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually
    (eventually_le_dot_shiftCl (ζ := v.shiftCl g ξ') x (Hom.nef _ x') _ (half_pos (sub_pos.2 lt)))] with h l
  have : (v.shiftCl (g⁻¹ * h)).comp (v.shiftCl g) = v.shiftCl h := ext_cls fun X f => by
    simp [← cls_shifted f, ← cls_shifted (finite_shifted f g), shifted_shifted (v := v) f.over]
  rw [← ContinuousLinearMap.comp_apply, this] at l
  rw [jointVolume_eq] at l ⊢; linarith

theorem eventually_full_of_grows {B B'} (b : Grows B ξ) (b' : Grows B' ξ') (k : IsCompact K) (c0 : 0 ≤ c) (e : 0 < ε) (w : 0 < η)
    (l : ∀ g ∈ K, c ≤ jointVolume ξ ξ' g) :
    ∀ᶠ n in atTop, ∀ᶠ t in atTop, ∀ u, u n = t → ∀ g ∈ K, Full v.variety (B u n * v.shifted g (B' u n)) (u n) η c ε := by
  obtain ⟨U, U', o, m, o', m', s⟩ := mem_nhds_prod_iff'.1 (eventually_forall_lt_jointVolume ξ ξ' e)
  filter_upwards [b.near (o.mem_nhds m), b'.near (o'.mem_nhds m')] with n h h'
  obtain ⟨N, N0, ⟨X, x, m, h⟩, X', x', m', h'⟩ := ((eventually_gt_atTop 0).and (h.and h')).exists
  have lim (ζ : v.variety.Cl) := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := N⁻¹) (s := .Iio N⁻¹))).smul_const ζ
  obtain ⟨a, ⟨m, m'⟩, a0, lt⟩ := ((((lim _).eventually_mem (o.mem_nhds m)).and ((lim _).eventually_mem (o'.mem_nhds m'))).and
    (Ioo_mem_nhdsLT (inv_pos.2 N0))).exists
  filter_upwards [eventually_full_shifted x x' k a0.le a0.le c0 e w fun g i => (sub_le_sub_right (l g i) _).trans_lt (s (Set.mk_mem_prod m m') g),
    eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop 1] with t full t0 (gap : 1 ≤ _ * t)
  rintro u rfl g i
  have le : N * ⌈a * u n⌉₊ ≤ u n := (le_inv_mul_iff₀ N0).1 (by linarith [Nat.ceil_lt_add_one (mul_pos a0 t0).le])
  filter_upwards [full g i _ _ (Nat.le_ceil _) (Nat.le_ceil _), v.variety.pad_over (mul_pos w t0)] with p full o
  refine full.trans (le_trans ?_ ((level_le_of_covers ((h u _ le).mul_right (finite_shifted (b'.finite u n) g).over) t0 c0 o).trans_eq (by simp)))
  have := o.2
  simp only [Power.level, ← mul_assoc]
  exact div_le_div_of_nonneg_right (hull_mul_shifted_le (v := v) (h' u _ le) (b'.finite u n).over (x'.over.pow _) (o.1.mul (x.over.pow _)) g
    (by positivity)) (by positivity)

structure HasVolumes (𝓕 : Family v.variety) (L L' : ℕ → Sys Ω) (ξ ξ' : v.variety.Cl) : Prop where
  left : 𝓕.Over L
  right : 𝓕.Over L'
  out {g : ℕ → G} {g₀ c} : Tendsto g 𝓕.𝒰 (𝓝 g₀) → 0 ≤ c → c ≤ jointVolume ξ ξ' g₀ → c ≤ 𝓕.hull (fun n => L n * v.shifted (g n) (L' n)) c

theorem eventually_hasVolumes {I : Type} [Countable I] {B : I → (ℕ → ℝ) → ℕ → Sys Ω} {ξ : I → v.variety.Cl} (b : ∀ i, Grows (B i) (ξ i)) :
    ∀ᶠ u in atTop, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → ∀ i j, HasVolumes 𝓕 (B i u) (B j u) (ξ i) (ξ j) := by
  let J := {x : (I × I) × countableBasis G × ℚ // IsCompact (closure x.2.1.1) ∧ (0 : ℝ) ≤ x.2.2 ∧
    ∀ g ∈ closure x.2.1.1, x.2.2 ≤ jointVolume (ξ x.1.1) (ξ x.1.2) g}
  have pos (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  filter_upwards [eventually_fast fun x : J × ℕ => eventually_full_of_grows (b _) (b _) x.1.2.1 x.1.2.2.1 (pos x.2) (pos x.2) x.1.2.2.2]
  rintro _ h 𝓕 rfl i j
  have f (i n) := (b i).finite 𝓕.unit n
  refine ⟨.of_forall (f i · |>.over), .of_forall (f j · |>.over), fun {g g₀ c} t c0 l => le_of_forall_rat_lt_imp_le fun q lt => ?_⟩
  have o (n) := ((f i n).mul (finite_shifted (f j n) (g n))).over
  obtain z | z := le_total (q : ℝ) 0
  · exact z.trans (Family.hull_nonneg (.of_forall o) c0)
  obtain ⟨K, m, sub, k⟩ := local_compact_nhds (eventually_le_jointVolume (b i).nef (b j).nef (lt.trans_le l))
  obtain ⟨s, basic, m, le⟩ := (isBasis_countableBasis G).mem_nhds_iff.1 m
  refine (Power.le_hull (.of_forall o) z fun a => ?_).trans (Family.hull_mono (.of_forall o) z lt.le)
  filter_upwards [h (⟨((i, j), ⟨s, basic⟩, q), k.closure_of_subset le, z, fun _ m => sub (closure_minimal le k.isClosed m)⟩, a) |> 𝓕.le_atTop,
    t ((isOpen_of_mem_countableBasis basic).mem_nhds m)] with n h m
  exact (h _ (subset_closure m)).le (o n) (𝓕.unit_pos n) (pos a) z

theorem eventually_hasVolumes_pow {I : Type} [Countable I] {ξ ξ' : I → v.variety.Cl} (L : ∀ i, Approx (ξ i)) (L' : ∀ i, Approx (ξ' i)) :
    ∀ᶠ u in atTop, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → ∀ (i j) (a b a' b' : ℕ), HasVolumes 𝓕 ((L i).bundle u ^ a * (L' i).bundle u ^ b)
      ((L j).bundle u ^ a' * (L' j).bundle u ^ b') ((a : ℝ) • ξ i + (b : ℝ) • ξ' i) ((a' : ℝ) • ξ j + (b' : ℝ) • ξ' j) :=
  (eventually_hasVolumes fun x : I × ℕ × ℕ => ((L x.1).grows.pow x.2.1).mul ((L' x.1).grows.pow x.2.2)).mono
    fun _ h 𝓕 e i j a b a' b' => h 𝓕 e (i, a, b) (j, a', b')

namespace HasVolumes

variable {𝓕 : Family v.variety} {L L' : ℕ → Sys Ω}

theorem le_hull (h : HasVolumes 𝓕 L L' ξ ξ') (k : IsCompact K) (c0 : 0 ≤ c) (l : ∀ g ∈ K, c ≤ jointVolume ξ ξ' g) {g : ℕ → G}
    (m : ∀ᶠ n in 𝓕.𝒰, g n ∈ K) : c ≤ 𝓕.hull (fun n => L n * v.shifted (g n) (L' n)) c :=
  let ⟨_, i, t⟩ := k.ultrafilter_le_nhds' (𝓕.𝒰.map g) m
  h.out t c0 (l _ i)

theorem le_hull_left (h : HasVolumes 𝓕 L 1 ξ 0) (c0 : 0 ≤ c) (l : c ≤ ξ ⬝ ξ) : c ≤ 𝓕.hull L c := by
  simpa [shifted] using h.out (g₀ := 1) tendsto_const_nhds c0 (by simpa [jointVolume])

end HasVolumes

end SteinbergRankThree.Surface.Var
