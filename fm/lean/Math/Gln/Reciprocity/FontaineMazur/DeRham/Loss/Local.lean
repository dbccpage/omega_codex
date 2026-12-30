import Gln.Reciprocity.FontaineMazur.DeRham.Loss.JetLatticeFlags
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.ColengthDirectSum
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.ContactOnLine
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Defs

noncomputable section

open Filter Topology Set MeasureTheory Polynomial NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Bundle
open RealFiltration (const)
open Fintype (card)
open scoped BigOperators RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Jet

variable {α β Γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype Γ] [Nonempty Γ] {Λ : DepthSpace}
  {G : Ground Λ} {F : Type} [Field F] [NumberField F] {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V)
  {𝔭 : HeightOneSpectrum (𝓞 F)} {R R' t : ℝ} {c c' Δ Δ' : ℕ} {u v : RealFiltration G.Sub}
  {y y' : α → RealFiltration G.Sub}

section Weights

theorem translate_mem {a b a' b' : ℝ} (h : u ∈ Icc (const a) (const b)) (ha : a' ≤ a + t) (hb : b + t ≤ b') :
    u.translate t ∈ Icc (const a') (const b') :=
  ⟨RealFiltration.const_le_iff.2 fun s _ => RealFiltration.const_le_iff.1 h.1 (s - t) (by linarith),
    RealFiltration.le_const_iff.2 fun s _ => RealFiltration.le_const_iff.1 h.2 (s - t) (by linarith)⟩

theorem lowered_mem {a : ℝ} (h : u.IsBounded a) (le : a ≤ t) : u.translate (-t) ∈ Icc (const (-(2 * t))) (const 0) :=
  translate_mem h (by linarith) (by linarith)

theorem const_mem (h : t ∈ Icc 0 R) : (const (-t) : RealFiltration G.Sub) ∈ Icc (const (-R)) (const 0) :=
  ⟨Pairing.const_mono (neg_le_neg h.2), Pairing.const_mono (neg_nonpos.2 h.1)⟩

theorem mean_translate_eq (u : RealFiltration G.Sub) (t : ℝ) : (u.translate t).mean = u.mean + t := by
  rw [u.mean_translate, show CompleteMetricLattice.mass G.Sub = 1 from G.dim_eq, mul_one]

theorem mean_const_eq (t : ℝ) : (const t : RealFiltration G.Sub).mean = t := (mean_translate_eq 0 t).trans (by simp)

open EuclideanCone in
theorem norm_translate_sq (u : RealFiltration G.Sub) (t : ℝ) : ‖u.translate t‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * u.mean + t ^ 2 := by
  rw [← inner_self, RealFiltration.inner_translate, inner_comm, RealFiltration.inner_translate, inner_self, mean_translate_eq]
  ring

open EuclideanCone in
theorem norm_sq_sub_mem (hu : const (-R) ≤ u) (le : u ≤ v) (hv : v ≤ const 0) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 ∈ Icc 0 (2 * R * (v.mean - u.mean)) := by
  have h₁ := monotone_inner_sub le hu
  have h₂ := monotone_inner_sub le le
  have h₃ := monotone_inner_sub le hv
  simp only [inner_comm (const _ : RealFiltration G.Sub), RealFiltration.inner_const_right, inner_self, inner_comm v u] at h₁ h₂ h₃
  constructor <;> linarith

omit [Nonempty α] in
theorem expect_norm_sq_sub_mem (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) (hy' : ∀ a, y' a ∈ Icc (const (-R)) (const 0))
    (le : y ≤ y') : (𝔼 a, ‖y a‖ ^ 2) - 𝔼 a, ‖y' a‖ ^ 2 ∈ Icc 0 (2 * R * 𝔼 a, ((y' a).mean - (y a).mean)) := by
  have one (a) := norm_sq_sub_mem (hy a).1 (le a) (hy' a).2
  rw [← Finset.expect_sub_distrib, Finset.mul_expect]
  exact ⟨Finset.expect_nonneg fun a _ => (one a).1, Finset.expect_le_expect fun a _ => (one a).2⟩

theorem isTame_of_nonpos {f : (α → RealFiltration G.Sub) → ℝ} {C : ℝ} (nonneg : 0 ≤ C)
    (translate : ∀ {a : ℝ} {y : α → RealFiltration G.Sub}, (∀ i, (y i).IsBounded a) → ∀ t, f (fun i => (y i).translate t) = f y)
    (bound : ∀ {R : ℝ} {y y' : α → RealFiltration G.Sub}, 0 < R → (∀ a, y a ∈ Icc (const (-R)) (const 0)) →
      (∀ a, y' a ∈ Icc (const (-R)) (const 0)) → y ≤ y' → |f y' - f y| ≤ C * (R * 𝔼 a, ((y' a).mean - (y a).mean))) :
    IsTame (2 * C) f := by
  refine ⟨by positivity, fun {a y y'} ha hy hy' le => ?_⟩
  rcases ha.eq_or_lt with rfl | pos
  · obtain rfl : y = y' := le.antisymm fun i => (hy' i).2.trans (by simpa using (hy i).1)
    simp
  · have := bound (by positivity) (fun i => lowered_mem (hy i) le_rfl) (fun i => lowered_mem (hy' i) le_rfl)
      fun i => RealFiltration.translate_le_translate (le i) le_rfl
    simp only [translate hy, translate hy', mean_translate_eq, add_sub_add_right_eq_sub] at this
    linarith

end Weights

theorem coker_marked_sub_mem {Y Y' : G.Lat} {d : ℝ} (pos : 0 < R) (hY : Y ≤ Y') (hY' : Y' ≤ G.o) (near : -((d * R) • V 𝔭) +ᵥ Y' ≤ Y)
    (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) (hy' : ∀ a, y' a ∈ Icc (const (-R)) (const 0)) (le : y ≤ y') :
    R * (coker Y (marked (coord Φ R) y) - coker Y (marked (coord Φ R) y') -
      (coker Y' (marked (coord Φ R) y) - coker Y' (marked (coord Φ R) y'))) / size (V 𝔭) ∈
      Icc 0 (d * (R * 𝔼 a, ((y' a).mean - (y a).mean))) := by
  obtain ⟨h₁, h₂⟩ := coker_sub_mem hY hY' near (marked_mono (coord Φ R) le)
  have unit := size_pos (place_pos V 𝔭)
  refine ⟨by positivity, (div_le_iff₀ unit).2 ((mul_le_mul_of_nonneg_left h₂ pos.le).trans_eq ?_)⟩
  rw [size_smul, Finset.expect_sub_distrib]
  linear_combination d * R * size (V 𝔭) * ((isCoord Φ pos).val_marked hy' - (isCoord Φ pos).val_marked hy)

theorem coker_marked_zero (pos : 0 < R) {Y : G.Lat} (le : Y ≤ G.o) :
    coker Y (marked (coord (α := α) Φ R) fun _ => const (-0)) = 0 := by
  rw [(isCoord Φ pos).marked_const, (isCoord Φ pos).top, TopHomClass.map_top, coker_top le]

namespace IsSystem

variable {Y : ℕ → Submodule (𝓞 F) (α → (𝓞 F)[X])} (hY : IsSystem 𝔭.asIdeal c Δ Y)
include hY

theorem fits (pos : 0 < R) : Fits 𝔭 R fun h => Y (order R h) :=
  ⟨fun _ => sup_eq_left.1 (hY.sup_orderSupportSubmodule le_rfl), _, _, (rate_order pos.le).mul c, fun _ => hY.bounded _⟩

theorem fits_copies (β : Type) (pos : 0 < R) : Fits 𝔭 R fun h => copies β (Y (order R h)) :=
  ⟨fun h => le_iInf fun b _ hf => (hY.fits pos).high h fun a j hj => hf (b, a) j hj, _, _, (rate_order pos.le).mul c,
    fun _ => le_iInf fun _ => smul_top_le_comap (hY.bounded _) _⟩

theorem colen_of_le (pos : 0 < R) (le : R ≤ R') (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) :
    colen Φ 𝔭 R' Y y = colen Φ 𝔭 R Y y := by
  have pos' := pos.trans_le le
  have eq (h) := hY.sup_orderSupportSubmodule (order_mono pos.le le h)
  have fit := (hY.fits pos').mono fun h => le_sup_left.trans (eq h).le
  have key := coker_comap Φ pos pos' fit (fun _ => .id) (hY.fits pos).high id id (.const 0) (fun _ _ => by simp) fun a => (hy a).2
  rw [coker_marked_zero Φ pos' (fit.lat_le_o Φ)] at key
  simp only [id, neg_zero, RealFiltration.translate_zero, Submodule.comap_id, add_zero] at key
  rw [colen, ← coker_cut (((isCoord Φ pos').marked_const R).ge.trans (marked_mono _ (y' := y) fun a => (hy a).1)),
    ← (hY.fits pos').lattice_slab_sup_eq_cut Φ pos' (rate_order pos.le)]
  simp only [sup_comm (orderSupportSubmodule _ _ _), eq, key, colen]
  field_simp

theorem colen_translate' (pos : 0 < R) (ht : 0 ≤ t) (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) :
    colen Φ 𝔭 (R + t) Y (fun a => (y a).translate (-t)) =
      colen Φ 𝔭 R Y y - size (V 𝔭) * Δ * t * (𝔼 a, (y a).mean) + colen Φ 𝔭 (R + t) Y fun _ => const (-t) := by
  have pos' : 0 < R + t := by positivity
  have hk : Rate (fun h => order (R + t) h - order R h) t := by
    simpa only [add_sub_cancel_left, max_eq_left ht] using (rate_order pos'.le).sub (rate_order pos.le)
  choose φ comap flags using fun h => hY.shift (order R h) (order (R + t) h - order R h)
  simp only [Nat.add_sub_cancel' (order_mono pos.le (le_add_of_nonneg_right ht) _)] at comap flags
  have key := coker_comap Φ pos pos' (hY.fits pos') φ (fun h => le_sup_right.trans (comap h).ge) id id hk
    (fun _ _ => by simp only [preimage_id, flags]) fun a => (hy a).2
  simp only [id, comap] at key
  rw [(hY.fits pos).lat_smul Φ (hk.mul Δ), coker_twist ((hY.fits pos).lat_le_o Φ) (smul_nonneg (by positivity) (V.nonneg 𝔭)),
    size_smul] at key
  rw [colen, key, colen, colen, eq_sub_of_add_eq' ((isCoord Φ pos).val_marked hy).symm]
  field_simp
  ring

theorem colen_sub_mem (pos : 0 < R) (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) (hy' : ∀ a, y' a ∈ Icc (const (-R)) (const 0))
    (le : y ≤ y') : colen Φ 𝔭 R Y y / size (V 𝔭) - colen Φ 𝔭 R Y y' / size (V 𝔭) ∈
      Icc 0 (c * (R * 𝔼 a, ((y' a).mean - (y a).mean))) := by
  have near := (fits_top (R := R)).twist_le Φ ((rate_order pos.le).mul c) fun h => hY.bounded (order R h)
  rw [lat_top] at near
  simpa only [coker_o, sub_zero, mul_sub, sub_div, colen] using
    coker_marked_sub_mem Φ pos ((hY.fits pos).lat_le_o Φ) le_rfl near hy hy' le

theorem colen_const (pos : 0 < R) (ht : t ∈ Icc 0 R) : colen Φ 𝔭 R Y (fun _ => const (-t)) = size (V 𝔭) * (Δ / 2) * t ^ 2 := by
  have unit := size_pos (place_pos V 𝔭)
  have zero {R} (pos : 0 < R) : colen Φ 𝔭 R Y (fun _ => const (-0)) = 0 := by
    rw [colen, coker_marked_zero Φ pos ((hY.fits pos).lat_le_o Φ), mul_zero]
  rcases ht.1.eq_or_lt with rfl | lt
  · rw [zero pos]; ring
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ, ∀ t, e t = colen Φ 𝔭 t Y (fun _ => const (-t)) / size (V 𝔭) / t ^ 2 - Δ / 2 := ⟨_, fun _ => rfl⟩
  have double {t} (pos : 0 < t) : e (t + t) = e t / 2 := by
    have mem (_ : α) := const_mem (G := G) ⟨pos.le, le_rfl⟩
    have := hY.colen_translate' Φ pos pos.le mem
    rw [hY.colen_of_le Φ pos (le_add_of_nonneg_right pos.le) mem, mean_const_eq, Fintype.expect_const,
      show (const (-t) : RealFiltration G.Sub).translate (-t) = const (-(t + t)) by
        rw [neg_add]; exact RealFiltration.translate_translate ..] at this
    rw [he, he, this]
    field_simp
    ring
  have small (n : ℕ) : ∀ t > 0, |e t| ≤ (c + Δ) * (1 / 2) ^ n := by
    induction n with
    | zero =>
      intro t pos
      have mem := const_mem (G := G) ⟨le_rfl, pos.le⟩
      obtain ⟨h₁, h₂⟩ := hY.colen_sub_mem Φ pos (fun _ => const_mem ⟨pos.le, le_rfl⟩) (fun _ => mem) fun _ => mem.1
      simp only [zero pos, zero_div, sub_zero, mean_const_eq, Fintype.expect_const] at h₁ h₂
      have h₁ := div_nonneg h₁ (sq_nonneg t)
      have h₂ := (div_le_iff₀ (by positivity : 0 < t ^ 2)).2 (h₂.trans_eq (by ring : _ = (c : ℝ) * t ^ 2))
      rw [he, abs_le]
      constructor <;> linarith [Δ.cast_nonneg (α := ℝ)]
    | succ n ih =>
      intro t pos
      rw [← add_halves t, double (half_pos pos), abs_div, abs_two, pow_succ]
      linarith [ih _ (half_pos pos)]
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _) fun n => small n t lt
  rw [mul_zero, abs_nonpos_iff, he, sub_eq_zero] at this
  rw [hY.colen_of_le Φ lt ht.2 fun _ => const_mem ⟨lt.le, le_rfl⟩, ← this]
  field_simp

theorem colen_fixed (pos : 0 < R) (hu : u ∈ Icc (const (-R)) (const 0)) :
    colen Φ 𝔭 R Y (fun _ => u) = size (V 𝔭) * (Δ / 2) * ‖u‖ ^ 2 := by
  obtain ⟨_, _, _, Z, hZ⟩ := (hY.fits pos).exists_red Φ
  have hA := isCoord (α := α) Φ pos
  rw [colen, hA.marked_fixed, ← hZ, coker_along Z (hA.monotone _) (RealFiltration.const_le_iff.1 hu.1 _ le_rfl), hZ,
    ← u.integral_sq_law, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ((ae_mem_law hu).mono fun b hb => ?_)
  dsimp only
  rw [← hA.marked_const, ← neg_sq]
  exact hY.colen_const Φ pos ⟨neg_nonneg.2 hb.2, neg_le.1 hb.1⟩

theorem loss_eq_translate (pos : 0 < R) (hy : ∀ a, (y a).translate t ∈ Icc (const (-R)) (const 0)) : loss Φ 𝔭 Δ Y y =
    Δ / 2 * (𝔼 a, ‖(y a).translate t‖ ^ 2) - colen Φ 𝔭 R Y (fun a => (y a).translate t) / size (V 𝔭) := by
  have unit := size_pos (place_pos V 𝔭)
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop (-t), eventually_ge_atTop (R + t)] with s h₁ h₂
  have nonneg : 0 ≤ s + t := by linarith
  have eq (a) : (y a).translate (-s) = ((y a).translate t).translate (-(s + t)) := by
    rw [RealFiltration.translate_translate]; congr 1; ring
  simp only [eq, norm_translate_sq _ (-(s + t)), Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  rw [hY.colen_of_le Φ (R := R + (s + t)) (R' := 2 * s) (by positivity) (by linarith)
    fun a => translate_mem (hy a) (by linarith) (by linarith), hY.colen_translate' Φ pos nonneg hy,
    hY.colen_const Φ (by positivity) ⟨nonneg, by linarith⟩]
  field_simp
  ring

theorem loss_eq (pos : 0 < R) (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) :
    loss Φ 𝔭 Δ Y y = Δ / 2 * (𝔼 a, ‖y a‖ ^ 2) - colen Φ 𝔭 R Y y / size (V 𝔭) := by
  simpa only [RealFiltration.translate_zero] using
    hY.loss_eq_translate Φ (y := y) (t := 0) pos (by simpa only [RealFiltration.translate_zero] using hy)

theorem loss_translate {a : ℝ} (hy : ∀ i, (y i).IsBounded a) (t : ℝ) : loss Φ 𝔭 Δ Y (fun i => (y i).translate t) = loss Φ 𝔭 Δ Y y := by
  have mem (i) := lowered_mem (hy i) (le_max_left a 1)
  have eq (i) : ((y i).translate t).translate (-max a 1 - t) = (y i).translate (-max a 1) := by
    rw [RealFiltration.translate_translate, add_sub_cancel]
  rw [hY.loss_eq_translate Φ (by positivity) mem, hY.loss_eq_translate Φ (R := 2 * max a 1) (t := -max a 1 - t) (by positivity)
    fun i => (eq i).symm ▸ mem i]
  simp only [eq]

omit hY in
theorem _root_.FontaineMazurTheory.DeRham.Jet.ActsRight.loss_eq {e : Embedding G.toBundle G.toBundle} (h : ActsRight e) (y : α → RealFiltration G.Sub) :
    loss Φ 𝔭 Δ Y (fun i => e.filt (y i)) = loss Φ 𝔭 Δ Y y := by
  simp only [loss, colen, ← e.filt_translate, e.norm_filt, h.coker_eq]

theorem isTame : IsTame (2 * (c + Δ)) (loss Φ 𝔭 Δ Y) := by
  refine isTame_of_nonpos (by positivity) (hY.loss_translate Φ) fun {R y y'} pos hy hy' le => ?_
  obtain ⟨h₁, h₂⟩ := hY.colen_sub_mem Φ pos hy hy' le
  obtain ⟨h₃, h₄⟩ := expect_norm_sq_sub_mem hy hy' le
  have h₃ := mul_nonneg (Δ.cast_nonneg (α := ℝ)) h₃
  have h₄ := mul_le_mul_of_nonneg_left h₄ (Δ.cast_nonneg (α := ℝ))
  rw [hY.loss_eq Φ pos hy, hY.loss_eq Φ pos hy', abs_le]
  constructor <;> linarith

theorem submodular (pos : 0 < R) (hy : ∀ a, y a ∈ Icc (const (-R)) (const 0)) (hy' : ∀ a, y' a ∈ Icc (const (-R)) (const 0)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ size (V 𝔭) * (loss Φ 𝔭 Δ Y (y ⊓ y') + loss Φ 𝔭 Δ Y (y ⊔ y') - loss Φ 𝔭 Δ Y y - loss Φ 𝔭 Δ Y y') ≤
      𝔼 a, ∫ s, contact (δ • V 𝔭) ((y a).step s) ((y' a).step s) := by
  obtain ⟨d, hd, _, Z, hZ⟩ := (hY.fits pos).exists_red Φ
  have unit := size_pos (place_pos V 𝔭)
  refine ⟨d, hd.le, le_trans ?_ ((isCoord Φ pos).coker_supermodular Z hy y')⟩
  have sort : 𝔼 a, (‖(y ⊓ y') a‖ ^ 2 + ‖(y ⊔ y') a‖ ^ 2) ≤ 𝔼 a, (‖y a‖ ^ 2 + ‖y' a‖ ^ 2) :=
    Finset.expect_le_expect fun a _ => by
      simpa only [inf_idem, sup_idem, ← EuclideanCone.norm_def, Pi.inf_apply, Pi.sup_apply] using IsSortingLattice.sort (y a) 0 (y' a) 0
  simp only [Finset.expect_add_distrib] at sort
  rw [← le_div_iff₀' unit, hZ, hY.loss_eq Φ pos hy, hY.loss_eq Φ pos hy',
    hY.loss_eq Φ (y := y ⊓ y') pos fun a => ⟨le_inf (hy a).1 (hy' a).1, inf_le_of_left_le (hy a).2⟩,
    hY.loss_eq Φ (y := y ⊔ y') pos fun a => ⟨le_sup_of_le_left (hy a).1, sup_le (hy a).2 (hy' a).2⟩]
  simp only [colen, div_eq_mul_inv _ (size _)]
  linarith [mul_le_mul_of_nonneg_left sort (Δ.cast_nonneg (α := ℝ))]

theorem isEnergy [G.Perms] : IsEnergy (V 𝔭) (2 * (c + Δ)) (loss Φ 𝔭 Δ Y) where
  toIsTame := hY.isTame Φ
  pos := place_pos V 𝔭
  fixed {a u} hu := by
    have mem := lowered_mem hu (le_max_left a 1)
    have unit := size_pos (place_pos V 𝔭)
    rw [hY.loss_eq_translate Φ (by positivity) fun _ => mem, hY.colen_fixed Φ (by positivity) mem, Fintype.expect_const]
    field_simp
    ring
  translate := hY.loss_translate Φ
  perm {_ y} _ g := (actsRight_perm g).loss_eq Φ y
  rename {_ y} _ f := (actsRight_rename f).loss_eq Φ y
  submodular {a y y'} hy hy' := by
    obtain ⟨δ, nonneg, le⟩ := hY.submodular Φ (by positivity) (fun i => lowered_mem (hy i) (le_max_left a 1))
      fun i => lowered_mem (hy' i) (le_max_left a 1)
    refine ⟨δ, nonneg, ?_⟩
    rw [← hY.loss_translate Φ hy (-max a 1), ← hY.loss_translate Φ hy' (-max a 1),
      ← hY.loss_translate Φ (y := y ⊓ y') (fun a => ⟨le_inf (hy a).1 (hy' a).1, inf_le_of_left_le (hy a).2⟩) (-max a 1),
      ← hY.loss_translate Φ (y := y ⊔ y') (fun a => ⟨le_sup_of_le_left (hy a).1, sup_le (hy a).2 (hy' a).2⟩) (-max a 1)]
    exact le.trans_eq (Finset.expect_congr rfl fun i _ =>
      integral_sub_right_eq_self (fun s => contact (δ • V 𝔭) ((y i).step s) ((y' i).step s)) _)

end IsSystem

namespace Covers

variable {A : ℕ} {Y : ℕ → Submodule (𝓞 F) (Γ → (𝓞 F)[X])} {Y' : ℕ → Submodule (𝓞 F) (β → (𝓞 F)[X])} {π : Γ → β → Γ}
  (h : Covers 𝔭.asIdeal A Y Y' π) (hY : IsSystem 𝔭.asIdeal c Δ Y) (hY' : IsSystem 𝔭.asIdeal c' Δ' Y')
include h hY hY'

theorem exists_lat (pos : 0 < R) : ∃ Z Z' : G.Lat, Z ≤ Z' ∧ Z' ≤ G.o ∧ -((A * R) • V 𝔭) +ᵥ Z' ≤ Z ∧
    ∀ y : Γ → RealFiltration G.Sub, (∀ γ, y γ ≤ const 0) →
      colen Φ 𝔭 R Y y = R * coker Z (marked (coord Φ R) fun i : β × Γ => y i.2) ∧
      𝔼 γ, colen Φ 𝔭 R Y' (y ∘ π γ) = R * coker Z' (marked (coord Φ R) fun i : β × Γ => y i.2) := by
  obtain ⟨C, h⟩ := h.2
  choose φ le near flags using fun s => h (order R s)
  have fit := hY.fits_copies β pos
  have fit' := hY'.fits_copies Γ pos
  refine ⟨_, _, fit.lat_mono Φ le, (fit.mono le).lat_le_o Φ, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rw [← fit.lat_sup_of_relLength Φ near]
    exact (fit.mono le).twist_le Φ ((rate_order pos.le).mul A) fun _ => le_sup_left
  · exact ((colen_copies Φ hY.bounded pos fun i : β × Γ => y i.2).trans (Fintype.expect_const (colen Φ 𝔭 R Y y))).symm
  · have key := coker_comap Φ pos pos fit' φ (fit.mono le).high Prod.snd (fun i => π i.1 i.2) (.const 0) (fun g j => by
      refine ((fit'.mono fun _ => le_sup_right).lat_sup_of_relLength Φ fun s => (flags s g (j s)).2).symm.trans
        (congrArg _ (funext fun s => ?_))
      rw [sup_left_comm]
      exact sup_eq_right.2 (flags s g (j s)).1) hy
    rw [coker_marked_zero Φ pos (fit'.lat_le_o Φ), Fintype.card_congr (.prodComm β Γ), div_self (by positivity)] at key
    simp only [neg_zero, RealFiltration.translate_zero, add_zero, one_mul] at key
    rw [← key]
    exact (colen_copies Φ hY'.bounded pos fun i : Γ × β => y (π i.1 i.2)).symm

theorem isTame (eq : Δ = Δ' + A) : IsTame (4 * A) fun y => loss Φ 𝔭 Δ Y y - 𝔼 γ, loss Φ 𝔭 Δ' Y' (y ∘ π γ) := by
  rw [show (4 * A : ℝ) = 2 * (2 * A) by ring]
  refine isTame_of_nonpos (by positivity) (fun {a y} hy t => ?_) fun {R y y'} pos hy hy' le => ?_
  · exact congrArg₂ _ (hY.loss_translate Φ hy t) (Finset.expect_congr rfl fun γ _ => hY'.loss_translate Φ (fun b => hy (π γ b)) t)
  obtain ⟨Z, Z', hZ, hZ', near, key⟩ := h.exists_lat Φ hY hY' pos
  have value {y : Γ → RealFiltration G.Sub} (hy : ∀ γ, y γ ∈ Icc (const (-R)) (const 0)) :
      loss Φ 𝔭 Δ Y y - 𝔼 γ, loss Φ 𝔭 Δ' Y' (y ∘ π γ) = A / 2 * (𝔼 γ, ‖y γ‖ ^ 2) -
        R * (coker Z (marked (coord Φ R) fun i : β × Γ => y i.2) - coker Z' (marked (coord Φ R) fun i : β × Γ => y i.2)) / size (V 𝔭) := by
    have norms : 𝔼 γ, 𝔼 b, ‖(y ∘ π γ) b‖ ^ 2 = 𝔼 γ, ‖y γ‖ ^ 2 := by
      rw [Finset.expect_comm, ← Fintype.expect_const (ι := β) (𝔼 γ, ‖y γ‖ ^ 2)]
      exact Finset.expect_congr rfl fun b _ => Fintype.expect_bijective _ (h.1 b) _ _ fun _ => rfl
    obtain ⟨h₁, h₂⟩ := key y fun γ => (hy γ).2
    rw [hY.loss_eq Φ pos hy, Finset.expect_congr rfl fun γ _ => hY'.loss_eq Φ (y := y ∘ π γ) pos fun b => hy _,
      Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.expect_div, norms, h₁, h₂, eq]
    push_cast
    ring
  obtain ⟨h₁, h₂⟩ := coker_marked_sub_mem Φ pos hZ hZ' near (fun i : β × Γ => hy i.2) (fun i => hy' i.2) fun i => le i.2
  rw [← Finset.univ_product_univ, Finset.expect_product] at h₂
  simp only [Fintype.expect_const] at h₂
  obtain ⟨h₃, h₄⟩ := expect_norm_sq_sub_mem hy hy' le
  have h₃ := mul_nonneg (A.cast_nonneg (α := ℝ)) h₃
  have h₄ := mul_le_mul_of_nonneg_left h₄ (A.cast_nonneg (α := ℝ))
  rw [value hy, value hy', abs_le]
  simp only [div_eq_mul_inv _ (size _)] at h₁ h₂ ⊢
  constructor <;> linarith

end Covers

end FontaineMazurTheory.DeRham.Jet
