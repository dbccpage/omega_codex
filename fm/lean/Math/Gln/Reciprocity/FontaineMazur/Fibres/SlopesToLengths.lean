import Gln.Reciprocity.FontaineMazur.Fibres.MapsToJets

noncomputable section

open Finset MetricLattice RealFiltration

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {S W Q : Bundle Λ} [W.IsNeutral] (τ : Tensor S W Q) (I : Set ℝ)
  (M : ℝ → Q.Sub) (B : ℝ → S.Sub)

structure Holds (h : RealFiltration W.Sub) : Prop where
  const_le : const (-1) ≤ h
  le : ∀ t ∈ I, M t ≤ τ.left (B t) ⊔ τ.right (h.step (t - 1))

structure Steep (l T : ℝ) : Prop where
  dim_eq : W.dim = 1
  pos : 0 < l
  nonneg : 0 ≤ T
  le_one : ∀ t ∈ I, t ≤ 1
  le : ∀ t ∈ I, ∀ Y, Maps τ (M t) (B t) Y → M t ≤ τ.left (B t) ⊔ τ.right (Y.hn.step (l * (t - 1) - T))

variable {τ I M B} {h : RealFiltration W.Sub} {l T : ℝ} {δ : Λ} {Y : W.Lat}

omit [W.IsNeutral] in
theorem const_mono {a c : ℝ} (le : a ≤ c) : (const a : RealFiltration W.Sub) ≤ const c :=
  translate_le_translate le_rfl le

omit [W.IsNeutral] in
theorem mean_translate_of (dim : W.dim = 1) (h : RealFiltration W.Sub) (c : ℝ) :
    (h.translate c).mean = h.mean + c := by
  rw [mean_translate, show CompleteMetricLattice.mass W.Sub = 1 from dim, mul_one]

omit [W.IsNeutral] in
theorem mean_const_of (dim : W.dim = 1) (c : ℝ) : (const c : RealFiltration W.Sub).mean = c := by
  rw [const, mean_translate_of dim, mean_zero, zero_add]

omit [W.IsNeutral] in
theorem step_inv_smul {l : ℝ} (pos : 0 < l) (y : RealFiltration W.Sub) (a : ℝ) :
    (l⁻¹.toNNReal • y).step a = y.step (l * a) := by
  rw [step_smul (by simpa using pos), Real.coe_toNNReal _ (by positivity), div_inv_eq_mul, mul_comm]

omit [W.IsNeutral] in
theorem mean_inv_smul {l : ℝ} (pos : 0 < l) (y : RealFiltration W.Sub) :
    l * (l⁻¹.toNNReal • y).mean = y.mean := by
  rw [mean_smul, Real.coe_toNNReal _ (by positivity), mul_inv_cancel_left₀ pos.ne']

omit [W.IsNeutral] in
theorem Holds.inf_zero (H : Holds τ I M B h) (le : ∀ t ∈ I, t ≤ 1) : Holds τ I M B (h ⊓ const 0) :=
  ⟨le_inf H.const_le (const_mono (by norm_num)), fun t ht => by
    simpa [step_inf, step_const, le t ht] using H.le t ht⟩

omit [W.IsNeutral] in
theorem Holds.maps (H : Holds τ I M B h) {R t : ℝ} (bounded : h.IsBounded R) (hδ : 0 ≤ δ) (ht : t ∈ I) :
    Maps τ (M t) (B t) ((1 - t) • δ +ᵥ filtLat δ h) := by
  rw [← filtLat_translate hδ bounded]
  exact maps_filtLat hδ (isBounded_translate bounded _) fun a ha =>
    maps_red (smul_nonneg ha hδ) (le_sup_step (y := h) (H.le t ht) (by linarith)) le_rfl

namespace Steep

variable (H : Steep τ I M B l T)
include H

theorem holds (hδ : 0 ≤ δ) (maps : ∀ t ∈ I, Maps τ (M t) (B t) ((1 - t) • δ +ᵥ Y)) {η : Λ}
    (ge : η +ᵥ W.o ≤ Y) (hη : -(l + size δ) ≤ size η) :
    Holds τ I M B ((l + size δ)⁻¹.toNNReal • Y.hn.translate T) := by
  have pos : 0 < l + size δ := by linarith [H.pos, size_nonneg hδ]
  refine ⟨const_le_iff.2 fun a ha => ?_, fun t ht => ?_⟩ <;> rw [step_inv_smul pos, step_translate]
  · exact const_le_iff.1 (Lat.const_le_harderNarasimhan ge) _ (by nlinarith [H.nonneg])
  · have := H.le t ht _ (maps t ht)
    rw [Lat.harderNarasimhan_vadd, step_translate, size_smul] at this
    exact le_sup_step this (by linarith)

theorem exists_fibre {θ : ℝ} (hθ : 0 < θ) : ∃ h, Holds τ I M B h ∧ h ≤ const 0 ∧ HtLE h ((l + T) / θ) ∧
    ∀ h', Holds τ I M B h' → h.mean - 2 * θ ≤ h'.mean := by
  have low {h} (hh : Holds τ I M B h) : -1 ≤ h.mean :=
    (mean_const_of H.dim_eq _).ge.trans (mean_mono hh.const_le)
  have zero : Holds τ I M B (const 0) :=
    ⟨const_mono (by norm_num), fun t ht => by simp [step_const, H.le_one t ht]⟩
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, near⟩ := Real.lt_sInf_add_pos (s := mean '' {h | Holds τ I M B h})
    ⟨_, _, zero, rfl⟩ hθ
  have hh := Holds.inf_zero hh₀ H.le_one
  have bounded := isBounded_of_le zero_le_one hh.const_le inf_le_right
  have := H.pos; have := H.nonneg
  obtain ⟨δ, hδ, hs⟩ := exists_size_eq Λ (a := (l + T) / θ) (by positivity)
  have pos : 0 < l + size δ := by linarith [size_nonneg hδ]
  have by_δ := boundedBy_filtLat hδ bounded zero_le_one
  rw [one_smul] at by_δ
  have new := (H.holds hδ (fun t ht => hh.maps bounded hδ ht) by_δ.ge (by simp; linarith)).inf_zero H.le_one
  refine ⟨_, new, inf_le_right, ?_, fun h' hh' => ?_⟩
  · refine (HtLE.of_bounded (h := size δ) (by norm_num) new.const_le inf_le_right fun c => ?_).mono
      (by simp [hs])
    rw [step_inf, step_const, step_inv_smul pos, step_translate]
    split_ifs
    · simpa [H.dim_eq] using by_δ.degGE_step_harderNarasimhan _
    · exact ⟨by simp, by simpa using size_nonneg hδ⟩
  have inf_le : sInf (mean '' {h | Holds τ I M B h}) ≤ h'.mean :=
    csInf_le ⟨-1, Set.forall_mem_image.2 fun _ => low⟩ ⟨_, hh', rfl⟩
  have eq := mean_inv_smul pos ((filtLat δ (h₀ ⊓ const 0)).hn.translate T)
  rw [mean_translate_of H.dim_eq, Lat.mean_harderNarasimhan, val_filtLat hδ bounded] at eq
  rw [eq_div_iff hθ.ne'] at hs
  have le : ((l + size δ)⁻¹.toNNReal • (filtLat δ (h₀ ⊓ const 0)).hn.translate T).mean ≤
      (h₀ ⊓ const 0).mean + θ := le_of_mul_le_mul_left (by nlinarith [low hh]) pos
  linarith [(mean_mono (inf_le_left (b := const 0))).trans le, mean_mono (inf_le_left (a := h₀) (b := const 0))]

theorem sum_relVal_le {μ ε : ℝ} (least : ∀ h', Holds τ I M B h' → μ ≤ h'.mean) (hh : Holds τ I M B h)
    (le : h ≤ const 0) {ι : Type*} {s : Finset ι} {d : ι → Λ} {y : ι → RealFiltration W.Sub}
    (apart : Depth.Apart s d) (hy : ∀ i ∈ s, (y i).IsBounded 1) (hε : 0 ≤ ε)
    (maps : ∀ t ∈ I, ∀ i ∈ s, Maps τ (M t) (B t) ((1 - t + ε) • d i +ᵥ filtLat (d i) (y i)))
    {δ₀ δ₁ : Λ} (h₀ : 0 ≤ δ₀) (h₁ : 0 ≤ δ₁) (ge : -δ₀ +ᵥ W.o ≤ Y) (small : size δ₀ ≤ l)
    (mapsY : ∀ t ∈ I, Maps τ (M t) (B t) (δ₁ +ᵥ Y)) :
    ∑ i ∈ s, relVal (filtLat (d i) h) (filtLat (d i) (y i)) ≤
      size (∑ i ∈ s, d i) * (h.mean - μ + ε) + (val Y + size δ₁ - l * μ + T) + size (δ₀ ⊓ ∑ i ∈ s, d i) := by
  have bounded := isBounded_of_le zero_le_one hh.const_le le
  have hδ := apart.sum_nonneg
  let X i := filtLat (d i) h ⊓ filtLat (d i) (y i)
  have geX (i) (hi : i ∈ s) : -d i +ᵥ W.o ≤ X i := by
    simpa only [one_smul] using ((boundedBy_filtLat (apart.nonneg i hi) bounded zero_le_one).inf
      (boundedBy_filtLat (apart.nonneg i hi) (hy i hi) zero_le_one)).ge
  have valX := vol_meet apart geX (fun i hi => inf_le_of_left_le (filtLat_le_o (apart.nonneg i hi) bounded le)) ⊤
  simp only [Lat.vol_top] at valX
  have geZ := vadd_le_meet apart.nonneg geX
  have sum : ∑ i ∈ s, relVal (filtLat (d i) h) (filtLat (d i) (y i)) =
      size (∑ i ∈ s, d i) * h.mean - val (meet s X) := by
    rw [valX, size_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [relVal, val_filtLat (apart.nonneg i hi) bounded]
  have mapsZ (t) (ht : t ∈ I) : Maps τ (M t) (B t) ((1 - t + ε) • (∑ i ∈ s, d i) +ᵥ meet s X) :=
    maps_sum_meet (by linarith [H.le_one t ht]) apart.nonneg fun i hi =>
      ((hh.maps bounded (apart.nonneg i hi) ht).mono_vadd
        (smul_le_smul_of_nonneg_right (by linarith) (apart.nonneg i hi))).vadd_inf (maps t ht i hi)
  generalize ∑ i ∈ s, d i = δ at *
  have pos : 0 < l + size δ := by linarith [H.pos, size_nonneg hδ]
  have new := H.holds (Y := (ε • δ + δ₁) +ᵥ (Y ⊓ meet s X)) (η := -(δ₀ + δ)) hδ
    (fun t ht => by
      rw [vadd_vadd, ← add_assoc, ← add_smul]
      exact ((mapsY t ht).mono_vadd (le_add_of_nonneg_left
        (smul_nonneg (by linarith [H.le_one t ht]) hδ))).vadd_inf
        ((mapsZ t ht).mono_vadd (le_add_of_nonneg_right h₁)))
    ((le_inf ((Lat.vadd_le_vadd (neg_le_neg (le_add_of_nonneg_right hδ)) le_rfl).trans ge)
      ((Lat.vadd_le_vadd (neg_le_neg (le_add_of_nonneg_left h₀)) le_rfl).trans geZ)).trans
      (Lat.le_vadd (add_nonneg (smul_nonneg hε hδ) h₁) _)) (by rw [size_neg, size_add]; linarith)
  have key := mul_le_mul_of_nonneg_left (least _ new) pos.le
  rw [mean_inv_smul pos, mean_translate_of H.dim_eq, Lat.mean_harderNarasimhan] at key
  have overlap := val_mono (sup_le_sup ge geZ)
  rw [← Lat.sup_vadd, ← neg_inf] at overlap
  simp only [Lat.val_vadd, H.dim_eq, size_add, size_smul, size_neg, val_o] at key overlap
  linarith [val_sup_add_val_inf Y (meet s X)]

end Steep

end FontaineMazurTheory.Fibres
