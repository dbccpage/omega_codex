import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Flag

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

omit [IsRich Ω] in
theorem _root_.SteinbergRankThree.IsEnergyMinimisingPair.eq_of_integral {X Y : ℝ → Ω.Sub ι} (x : Monotone X) (y : Monotone Y) (c : Tendsto X (𝓝[≥] τ) (𝓝 (X τ)))
    (l : ∀ τ ∈ Set.Ico 0 1, X τ ≤ Y τ) (i : ∫ τ in 0..1, rk (Y τ) ≤ ∫ τ in 0..1, rk (X τ)) (t : τ ∈ Set.Ico 0 1) : X τ = Y τ := by
  refine eq_of_le_of_rk_le (l τ t) (not_lt.1 fun h => i.not_gt ?_)
  obtain ⟨σ, k, s⟩ := ((((continuous_rk.tendsto _).comp (c.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))).eventually (gt_mem_nhds h)).and
    (Ioo_mem_nhdsGT t.2)).exists
  have j {X : ℝ → Ω.Sub ι} (x : Monotone X) {a b} : IntervalIntegrable (fun τ => rk (X τ)) volume a b := (rk_strictMono.monotone.comp x).intervalIntegrable
  have add {X : ℝ → Ω.Sub ι} (x : Monotone X) (a b c) := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := c) (j x) (j x)
  have le {a b : ℝ} (p : 0 ≤ a) (q : a ≤ b) (r : b ≤ 1) :=
    intervalIntegral.integral_mono_on_of_le_Ioo q (j x) (j y) fun τ h => rk_mono (l τ ⟨p.trans h.1.le, h.2.trans_le r⟩)
  have lt := intervalIntegral.intervalIntegral_pos_of_pos_on ((j y).sub (j x))
    (fun _ h => sub_pos.2 (((rk_mono (x h.2.le)).trans_lt k).trans_le (rk_mono (y h.1.le)))) s.1
  rw [intervalIntegral.integral_sub (j y) (j x)] at lt
  linarith [add x 0 τ σ, add x 0 σ 1, add y 0 τ σ, add y 0 σ 1, le le_rfl t.1 t.2.le, le (t.1.trans s.1.le) s.2.le le_rfl]

variable (e : S.IsCell E) (a : v.field A)
include e a

theorem integral_affine_shade {f : ℝ → ℝ} {c d : ℝ} (h : ∀ τ ∈ Set.Ico 0 1, f τ = c + rk (v.shade E τ A) * d) : ∫ τ in 0..1, f τ = c + rk A * d := by
  have i : IntervalIntegrable (fun τ => rk (v.shade E τ A)) volume 0 1 := by simpa using v.integrable_rk_shade e a ⊤ 0 1
  trans ∫ τ in 0..1, c + rk (v.shade E τ A) * d
  · simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ t => h τ ⟨t.1.le, t.2⟩
  · simp [intervalIntegral.integral_add intervalIntegrable_const (i.mul_const d), v.integral_rk_shade e a]

theorem shade_preimage_le {f : Ω.Map κ ι} (c : v.const f.graph) (τ) : v.shade E τ (f.preimage A) ≤ f.preimage (v.shade E τ A) := by
  have i := v.shade_max e (Class.HasMap.preimage (v.const_le c) a) τ (v.shade E τ (f.preimage A) ⊓ f.preimage (v.shade E τ A))
  generalize v.shade E τ (f.preimage A) = Y at *
  refine Lin.Map.image_le_iff.1 ((le_sup_left (b := v.shade E τ A)).trans (v.le_shade e a ?_))
  have k := v.acts_sup_add_inf e a a (f.image Y) (v.shade E τ A)
  have r := congr(τ * $(IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃ f Y (v.shade E τ A)))
  simp only [v.acts_preimage e a c, f.image_inf_preimage, sup_idem, inf_idem] at i k
  rw [excess_eq_rank_sub_rank_inf₂, exc] at r; linarith

theorem image_shade_le {f : Ω.Map ι κ} (c : v.const f.graph) (τ) : f.image (v.shade E τ A) ≤ v.shade E τ (f.image A) :=
  have b := Class.HasMap.image (v.const_le c) a
  Lin.Map.image_le_iff.2 ((v.shade_mono e a (Class.HasMap.preimage (v.const_le c) b) (f.gc.le_u_l A) le_rfl).trans (v.shade_preimage_le e b c τ))

theorem shade_preimage_inf {f : Ω.Map κ ι} {X} (c : v.const f.graph) (x : v.const X) (l : A ≤ f.image X) (t : τ ∈ Set.Ico 0 1) :
    v.shade E τ (f.preimage A ⊓ X) = f.preimage (v.shade E τ A) ⊓ X := by
  have p := Class.HasMap.preimage (v.const_le c) a
  have b := Class.inf _ p (v.const_le x)
  have r {A} (l : A ≤ f.image X) : rk (f.preimage A ⊓ X) = rk X - rk (f.image X) + rk A * 1 := by
    have h := IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃ f X A
    rw [excess_of_ge₂ l, excess_eq_rank_sub_rank_inf₂, inf_comm] at h; linarith
  refine IsEnergyMinimisingPair.eq_of_integral (Y := fun τ => f.preimage (v.shade E τ A) ⊓ X) (v.monotone_shade e b)
    (fun _ _ h => inf_le_inf_right _ (f.preimage_mono (v.monotone_shade e a h))) (v.tendsto_shade e b τ)
    (fun τ t => le_inf ((v.shade_mono e b p inf_le_left le_rfl).trans (v.shade_preimage_le e a c τ)) (v.shade_le_const e b x inf_le_right t.2)) ?_ t
  rw [v.integral_rk_shade e b, r l, v.integral_affine_shade e a fun τ t => r (v.shade_le_const e a (Class.HasMap.image c x) l t.2)]

theorem shade_preimage {f : Ω.Map κ ι} (c : v.const f.graph) (l : A ≤ f.range) (t : τ ∈ Set.Ico 0 1) :
    v.shade E τ (f.preimage A) = f.preimage (v.shade E τ A) := by simpa using v.shade_preimage_inf e a c (Class.top _) l t

theorem shade_image {f : Ω.Map ι κ} (c : v.const f.graph) (l : f.ker ≤ A) (t : τ ∈ Set.Ico 0 1) :
    v.shade E τ (f.image A) = f.image (v.shade E τ A) := by
  have b := Class.HasMap.image (v.const_le c) a
  have h := v.shade_preimage e b c (f.image_mono le_top) t
  rw [f.preimage_image, sup_eq_left.2 l] at h
  rw [h, f.image_preimage, inf_eq_right.2 (v.shade_le_const e b (Class.HasMap.image c (Class.top _)) (f.image_mono le_top) t.2)]

theorem shade_relImage {Θ : Ω.Sub (ι ⊕ κ)} {X' Z'} (c : v.const Θ) (i : GraphIso Θ X Z X' Z') (lo : X ≤ A) (hi : A ≤ Z) (t : τ ∈ Set.Ico 0 1) :
    v.shade E τ (Θ.relImage A) = Θ.relImage (v.shade E τ A) := by
  have b := Class.relImage _ (v.const_le c) a
  have h := v.shade_preimage_inf e a (Class.HasMap.ofMat .fst) c (by simpa [i.source]) t
  have k := v.shade_preimage_inf e b (Class.HasMap.ofMat .snd) c (by simpa [i.target] using i.relImage_le) t
  have s : A.comap .fst ⊓ Θ = (Θ.relImage A).comap .snd ⊓ Θ := le_antisymm (le_inf (map_le_iff.1 le_rfl) inf_le_right) <|
    le_inf (map_le_iff.1 ((i.relPreimage_relImage A).trans_le (sup_le inf_le_left lo))) inf_le_right
  simp only [Lin.Map.preimage_ofMat] at h k
  conv_rhs => rw [relImage, ← h, s, k, inf_comm, map_inf_comap]
  exact (inf_eq_right.2 (v.shade_le_const e b (Class.map _ c) (i.target ▸ i.relImage_le) t.2)).symm

theorem shade_inf_pow (c : v.const Q) (i : Indep A Q) (t : τ < 1) : v.shade E τ (A ⊓ Q.pow ι) = v.shade E τ A ⊓ Q.pow ι := by
  have q : v.const (Q.pow ι) := Class.pow _ c
  have b := Class.inf _ a (v.const_le q)
  obtain n | n := lt_or_ge τ 0
  · simp [v.shade_of_neg e a n, v.shade_of_neg e b n]
  refine IsEnergyMinimisingPair.eq_of_integral (Y := fun τ => v.shade E τ A ⊓ Q.pow ι) (v.monotone_shade e b) ((v.monotone_shade e a).inf monotone_const)
    (v.tendsto_shade e b τ) (fun τ t => le_inf (v.shade_mono e b a inf_le_left le_rfl) (v.shade_le_const e b q inf_le_right t.2)) ?_ ⟨n, t⟩
  simp [v.integral_rk_shade e b, v.integral_rk_shade e a, rk_inf_pow i, fun τ => rk_inf_pow (i.imp fun _ h => ⟨v.on_shade e a h.1 τ, h.2⟩)]

theorem shade_sup_pow (c : v.const Q) (i : Indep A Q) (t : 0 ≤ τ) : v.shade E τ (A ⊔ Q.pow ι) = v.shade E τ A ⊔ Q.pow ι := by
  have q : v.const (Q.pow ι) := Class.pow _ c
  have b := Class.sup _ a (v.const_le q)
  obtain n | n := le_or_gt 1 τ
  · simp [v.shade_of_one_le e a n, v.shade_of_one_le e b n]
  refine (IsEnergyMinimisingPair.eq_of_integral (X := fun τ => v.shade E τ A ⊔ Q.pow ι) ((v.monotone_shade e a).sup monotone_const) (v.monotone_shade e b)
    ((v.tendsto_shade e a τ).sup_nhds tendsto_const_nhds)
    (fun τ t => sup_le (v.shade_mono e a b le_sup_left le_rfl) (v.const_le_shade e b q le_sup_right t.1)) ?_ ⟨t, n⟩).symm
  rw [v.integral_rk_shade e b, rk_sup_pow i, v.integral_affine_shade e a fun τ _ => rk_sup_pow (i.imp fun _ h => ⟨v.on_shade e a h.1 τ, h.2⟩)]

omit a in
def shadowLaxMap₂ (t : τ ∈ Set.Ico 0 1) : Lax v.field.lin Ω where
  toFun A := v.shade E τ (v.field.incl A)
  map_top := by intros; rw [Lax.map_top]; exact v.shade_const e (Class.top _) t
  map_bot := by intros; rw [Lax.map_bot]; exact v.shade_const e (Class.bot _) t
  le_comap {_ _ _ _ f A B} l := (v.shade_mono e (v.field.incl_mem A) (v.field.incl_mem _) (v.field.incl.mono l) le_rfl).trans <| by
    simpa using v.shade_preimage_le e (v.field.incl_mem B) (Class.HasMap.ofMat f) τ

theorem shade_prod {B : Ω.Sub κ} (b : v.field B) (τ) : v.shade E τ (A.prod B) = (v.shade E τ A).prod (v.shade E τ B) := by
  obtain n | n := lt_or_ge τ 0
  · simp (disch := in_class) [v.shade_of_neg e]
  obtain t | t := le_or_gt 1 τ
  · simp (disch := in_class) [v.shade_of_one_le e]
  obtain ⟨A, rfl⟩ := v.field.exists_incl a
  obtain ⟨B, rfl⟩ := v.field.exists_incl b
  rw [← Lax.map_prod]; exact (v.shadowLaxMap₂ e ⟨n, t⟩).map_prod A B

omit a in
theorem shade_pi {A : κ → Ω.Sub ι} (a : ∀ k, v.field (A k)) (τ) : v.shade E τ (pi A) = pi fun k => v.shade E τ (A k) := by
  obtain n | n := lt_or_ge τ 0
  · ext; simp (disch := in_class) [v.shade_of_neg e, funext_iff]
  obtain t | t := le_or_gt 1 τ
  · ext; simp (disch := in_class) [v.shade_of_one_le e]
  choose B h using fun k => v.field.exists_incl (a k)
  obtain rfl := funext h
  rw [← Lax.map_pi]; exact (v.shadowLaxMap₂ e ⟨n, t⟩).map_pi B

omit a in
theorem shade_pow (c : v.field C) (τ) : v.shade E τ (C.pow ι) = (v.shade E τ C).pow ι := by
  obtain n | n := lt_or_ge τ 0
  · simp (disch := in_class) [v.shade_of_neg e]
  obtain t | t := le_or_gt 1 τ
  · simp (disch := in_class) [v.shade_of_one_le e]
  obtain ⟨C, rfl⟩ := v.field.exists_incl c
  rw [← Lax.map_pow]; exact (v.shadowLaxMap₂ e ⟨n, t⟩).map_pow C

end SteinbergRankThree.Surface.Var
