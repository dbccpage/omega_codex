import Gln.GaussianModel.MaassForms.Variety.StableHull.MultiplicityBound

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K V Z T : ∀ n, Sys (Ω n)} {a : ι → ℝ} {κ : I → ℝ} {c ε σ Λ Λ' D : ℝ} {i : ι}

open Stable

section
variable [DecidableEq ι] {s : Finset ι}

theorem hullOver_univ (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hullOver .univ X Λ = 𝓕.hull X Λ := by
  have : Nonempty {a : ι → ℝ // ∀ i, 0 < a i} := ⟨1, fun _ => one_pos⟩
  have t : Tendsto (fun (δ : ℝ) (_ : ι) => δ) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p
  refine (ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun a => hullOver_le_hullAt x a.2 l) fun c h => ?_).symm
  obtain ⟨δ, p, h⟩ := (t.eventually (eventually_mem_nhdsWithin.and ((tendsto_hullAt_univ x l).eventually_lt_const h))).exists
  exact ⟨⟨_, p⟩, h⟩

theorem Pad.hullOver_le_sub (T : 𝓕.Pad) (x : 𝓕.Over X) (l : 0 ≤ Λ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (T.sys n * X n) ∧ (T.sys n * X n).size - (K n).size ≤ c * T.unit s n * (T.sys n * X n).rank)
    (share : Tendsto (fun n => (K n).rank / (T.sys n * X n).rank) 𝓕.𝒰 (𝓝 σ)) : 𝓕.hullOver s X Λ ≤ σ * 𝓕.hullOver s K Λ + c :=
  T.isPad.hullOver_le_sub x l k share

theorem Stable.hullIn_mul_pad (T : 𝓕.Pad) (m : i ∈ s) (x : 𝓕.Over X) (v : 𝓕.Box V (Pi.single i D)) (h) (l : 0 ≤ Λ) :
    𝓕.hullIn (T.sys * (X * V)) (T.unit s) ((T.width i + D) * Λ) = (T.width i + D) * 𝓕.hullIn ((T.mul v h).sys * X) ((T.mul v h).unit (s.erase i)) Λ := by
  have p : 0 < T.width i + D := by simpa using (T.mul v h).width_pos i
  rw [funext fun n => (T.unit_mul m v h n).trans (mul_comm ..), hullIn_unit ((Pad.over _).mul x) (T.unit_pos s) p l, mul_div_cancel₀ _ p.ne',
    mul_comm Λ, mul_comm X, ← mul_assoc]
  rfl

theorem mul_hullOver_erase_le (m : i ∈ s) (x : 𝓕.Over X) (v : 𝓕.Box V (Pi.single i D)) (l : 0 ≤ Λ) :
    D * 𝓕.hullOver (s.erase i) X Λ ≤ 𝓕.hullOver s (X * V) (D * Λ) := by
  have d : 0 ≤ D := by simpa using v.even.nonneg i
  have o := x.mul v.even.over
  have t := (tendsto_hullOver s o (mul_nonneg d l)).add ((tendsto_width_free m).mul_const Λ)
  rw [zero_mul, add_zero] at t
  refine ge_of_tendsto t ((eventually_absorbed_sys_mul s v.even.over).mono fun T h => ?_)
  have w := T.width_pos i
  linear_combination (T.width i + D) * (T.mul v h).hullOver_le (s.erase i) x l - hullIn_mul_pad T m x v h l +
    T.width i * hullOver_nonneg (s := s.erase i) x l +
    hullIn_le_add (T.over.mul o) (T.unit_pos s) (mul_nonneg d l) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left w.le) l)

theorem eventually_hullOver_le (m : i ∈ s) (x : 𝓕.Over X) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ D in atTop, ∀ V, 𝓕.Box V (Pi.single i D) → 𝓕.hullOver s (X * V) (D * Λ) ≤ D * (𝓕.hullOver (s.erase i) X Λ + ε) := by
  filter_upwards [eventually_exists_mul_box_single m ((tendsto_hullOver _ x l).eventually_le_const (lt_add_of_pos_right _ e)), eventually_ge_atTop 0] with D h d V v
  have o := x.mul v.even.over
  have t := ((tendsto_width_free (𝓕 := 𝓕) m).add_const D).mul_const (𝓕.hullOver (s.erase i) X Λ + ε)
  rw [zero_add] at t
  refine ge_of_tendsto t ((h V v).mono fun T ⟨h, le⟩ => ?_)
  have w := T.width_pos i
  linear_combination T.hullOver_le s o (mul_nonneg d l) + hullIn_mul_pad T m x v h l + (T.width i + D) * le +
    hullIn_mono (T.over.mul o) (T.unit_pos s) (mul_nonneg d l) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left w.le) l)

theorem Incl.hullOver_eq (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Even Y a) (l : ∏ i ∈ s, a i ≤ Λ) : 𝓕.hullOver s X Λ = 𝓕.dimOver s X := by
  have l0 := (Finset.prod_nonneg fun i _ => y.nonneg i).trans l
  refine dimOver_eq x l0 fun Λ' l' => le_of_forall_pos_le_add fun ε e => ?_
  have : 𝓕.hullOver s X Λ' ≤ 𝓕.hullOver s X (Λ + ε) := le_of_tendsto_of_tendsto (tendsto_hullOver s x l') (tendsto_hullOver s x (by positivity))
    ((h.late x y (lt_add_of_le_of_pos l e)).mono fun T h => (hullIn_mono (T.over.mul x) (T.unit_pos s) l' (le_max_left ..)).trans_eq (h _ (le_max_right ..)))
  linear_combination this + hullOver_le_add (s := s) x l0 (le_add_of_nonneg_right e.le)

theorem hullOver_empty (x : 𝓕.Rational X) (l : 0 ≤ Λ) : 𝓕.hullOver ∅ X Λ = min 1 Λ := by
  simpa [Box.one.hullOver_eq l] using hullOver_mul_eq (s := ∅) .one x (by simp) l

end

open scoped Classical

theorem IsPad.hull_le (t : 𝓕.IsPad T κ a) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hullIn (T * X) κ Λ := by
  simpa [hullOver_univ x l] using t.hullOver_le .univ x l

theorem IsPad.hull_le_sub (t : 𝓕.IsPad T κ a) (x : 𝓕.Over X) (l : 0 ≤ Λ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (T n * X n) ∧ (T n * X n).size - (K n).size ≤ c * κ n * (T n * X n).rank)
    (share : Tendsto (fun n => (K n).rank / (T n * X n).rank) 𝓕.𝒰 (𝓝 σ)) : 𝓕.hull X Λ ≤ σ * 𝓕.hull K Λ + c := by
  have h := t.hullOver_le_sub (s := .univ) (c := c) x l (by simpa only [Finset.compl_univ, Finset.prod_empty, mul_one] using k) share
  rw [hullOver_univ x l] at h
  obtain z | y := Ultrafilter.eventually_or.1 (piece_of_sub (t.box.even.over.mul x) (k.mono fun _ h => h.1) share).alt
  · simpa [tendsto_nhds_unique (share.congr' z) tendsto_const_nhds] using h
  · rwa [hullOver_univ y l] at h

theorem hull_le_hullAt (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hullAt X a Λ := hullOver_univ x l ▸ hullOver_le_hullAt x p l

theorem tendsto_hullAt (x : 𝓕.Over X) (l : 0 ≤ Λ) : Tendsto (𝓕.hullAt X · Λ) (𝓝[{a | ∀ i, 0 < a i}] 0) (𝓝 (𝓕.hull X Λ)) :=
  hullOver_univ x l ▸ tendsto_hullAt_univ x l

theorem hull_nonneg (x : 𝓕.Over X) (l : 0 ≤ Λ) : 0 ≤ 𝓕.hull X Λ := hullOver_univ x l ▸ hullOver_nonneg x l
theorem price_hull_le_parameter₂ (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ Λ := hullOver_univ x l ▸ price_hullOver_le_of_nonneg x l

theorem hull_mono (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.hull X Λ ≤ 𝓕.hull X Λ' :=
  hullOver_univ x l ▸ hullOver_univ x (l.trans l') ▸ hullOver_mono x l l'

theorem concaveOn_hull (x : 𝓕.Over X) : ConcaveOn ℝ (.Ici 0) (𝓕.hull X) := (concaveOn_hullOver x).congr fun _ => hullOver_univ x

theorem Covers.hull_le (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) : 𝓕.hull Y Λ ≤ 𝓕.hull X Λ :=
  hullOver_univ x l ▸ hullOver_univ y l ▸ h.hullOver_le x y l

theorem hull_mul_le (x : 𝓕.Over X) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ δ > 0, ∀ Z, 𝓕.Rational Z → (∀ i, 𝓕.deg Z i ≤ δ) → 𝓕.hull (X * Z) Λ ≤ 𝓕.hull X Λ + ε :=
  (hullOver_mul_le .univ x l e).imp fun _ => .imp_right fun h Z z d => hullOver_univ x l ▸ hullOver_univ (x.mul z.over) l ▸ h Z z fun i _ => d i

theorem Incl.hull_eq (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Even Y a) (l : ∏ i, a i ≤ Λ) : 𝓕.hull X Λ = 𝓕.dim X := by
  simpa [dim, dimOver, hullOver_univ x, (Finset.prod_nonneg fun i _ => y.nonneg i).trans l] using h.hullOver_eq x y l

theorem Box.hull_eq (v : 𝓕.Box V a) (l : 0 ≤ Λ) : 𝓕.hull V Λ = min (∏ i, a i) Λ := hullOver_univ v.even.over l ▸ v.hullOver_eq l

end
end Maass.Varieties
