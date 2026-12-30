import Gln.Reciprocity.FontaineMazur.Ground.Pairing.IntermediateLattice

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

open Bundle Pairing

variable {Λ : DepthSpace} {E : Bundle Λ} {S : E.Sub} {x y : RealFiltration E.Sub} {δ : Λ}
  {R R' : ℝ} {Y : E.Lat}

def filtLat (δ : Λ) (x : RealFiltration E.Sub) : E.Lat :=
  @Classical.epsilon _ ⟨E.o⟩ (IsLeast {Y | ∀ a : ℝ, (x.step a).cut (a • δ +ᵥ E.o) Y ≤ Y})

theorem filtLat_eq (hδ : 0 ≤ δ) (hx : x.IsBounded R)
    (h : ∀ a : ℝ, MeetLE (x.step a) (a • δ +ᵥ E.o) Y ∧ JoinGE (x.step a) (a • δ +ᵥ E.o) Y) : filtLat δ x = Y := by
  have : IsLeast {Y | ∀ a : ℝ, (x.step a).cut (a • δ +ᵥ E.o) Y ≤ Y} Y :=
    ⟨fun a => (h a).1, fun _ => le_of_joinGE_of_meetLE hδ hx fun a => (h a).2⟩
  exact (Classical.epsilon_spec (p := IsLeast _) ⟨Y, this⟩).unique this

theorem meetLE_filtLat (hδ : 0 ≤ δ) (hx : x.IsBounded R) (a : ℝ) :
    MeetLE (x.step a) (a • δ +ᵥ E.o) (filtLat δ x) := by
  obtain ⟨Y, h, h'⟩ := Pairing.exists_between hδ hx
  exact filtLat_eq hδ hx (fun a => ⟨h a, h' a⟩) ▸ h a

theorem joinGE_filtLat (hδ : 0 ≤ δ) (hx : x.IsBounded R) (a : ℝ) :
    JoinGE (x.step a) (a • δ +ᵥ E.o) (filtLat δ x) := by
  obtain ⟨Y, h, h'⟩ := Pairing.exists_between hδ hx
  exact filtLat_eq hδ hx (fun a => ⟨h a, h' a⟩) ▸ h' a

theorem filtLat_le_iff (hδ : 0 ≤ δ) (hx : x.IsBounded R) :
    filtLat δ x ≤ Y ↔ ∀ a : ℝ, (x.step a).cut (a • δ +ᵥ E.o) Y ≤ Y :=
  ⟨fun h a => (meetLE_filtLat hδ hx a).mono le_rfl le_rfl h, le_of_joinGE_of_meetLE hδ hx (joinGE_filtLat hδ hx)⟩

theorem le_filtLat_iff (hδ : 0 ≤ δ) (hx : x.IsBounded R) :
    Y ≤ filtLat δ x ↔ ∀ a : ℝ, Y ≤ (x.step a).cut (Y ⊔ (a • δ +ᵥ E.o)) (a • δ +ᵥ E.o) :=
  ⟨fun h a => (joinGE_filtLat hδ hx a).mono le_rfl le_rfl h,
    fun h => le_of_joinGE_of_meetLE hδ hx h (meetLE_filtLat hδ hx)⟩

theorem val_filtLat (hδ : 0 ≤ δ) (hx : x.IsBounded R) : val (filtLat δ x) = size δ * x.mean :=
  (val_le_of_joinGE hδ hx (joinGE_filtLat hδ hx)).antisymm (le_val_of_meetLE hδ hx (meetLE_filtLat hδ hx))

theorem filtLat_mono (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R') (le : x ≤ y) :
    filtLat δ x ≤ filtLat δ y :=
  (filtLat_le_iff hδ hx).2 fun a => (meetLE_filtLat hδ hy a).mono (le a) le_rfl le_rfl

theorem relVal_filtLat_le (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R') :
    relVal (filtLat δ x) (filtLat δ y) ≤ size δ * relVal x y := by
  have h := Pairing.isBounded_inf hx hy
  refine (relVal_mono le_rfl (filtLat_mono hδ h hy inf_le_right)).trans_eq ?_
  rw [relVal_of_ge (filtLat_mono hδ h hx inf_le_left), val_filtLat hδ hx, val_filtLat hδ h, ← mul_sub]
  rfl

theorem dist_filtLat_le (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R') :
    dist (filtLat δ x) (filtLat δ y) ≤ size δ * (relVal x y + relVal y x) := by
  rw [dist_eq_relVal_add_relVal, mul_add]
  exact add_le_add (relVal_filtLat_le hδ hx hy) (relVal_filtLat_le hδ hy hx)

theorem filtLat_translate (hδ : 0 ≤ δ) (hx : x.IsBounded R) (c : ℝ) :
    filtLat δ (x.translate c) = c • δ +ᵥ filtLat δ x :=
  filtLat_eq hδ (Pairing.isBounded_translate hx c) fun a => by
    simpa only [ray_add, add_sub_cancel, step_translate] using
      And.intro ((meetLE_filtLat hδ hx (a - c)).vadd (c • δ)) ((joinGE_filtLat hδ hx (a - c)).vadd (c • δ))

theorem filtLat_const (hδ : 0 ≤ δ) (c : ℝ) : filtLat δ (const c) = c • δ +ᵥ E.o :=
  filtLat_eq hδ (Pairing.isBounded_const c) fun a => by
    rw [step_const]
    split_ifs with h
    · simpa using ray_mono hδ h
    · simpa using ray_mono hδ (not_le.1 h).le

theorem filtLat_zero (hδ : 0 ≤ δ) : filtLat δ 0 = E.o := by
  simpa [RealFiltration.const_zero] using filtLat_const (E := E) hδ 0

theorem filtLat_zero_depth (hx : x.IsBounded R) : filtLat 0 x = E.o :=
  filtLat_eq le_rfl hx fun a => ⟨meetLE_of_le (by simp), joinGE_of_le (by simp)⟩

theorem filtLat_smul (hδ : 0 ≤ δ) (hx : x.IsBounded R) (t : ℝ≥0) :
    filtLat δ (t • x) = filtLat ((t : ℝ) • δ) x := by
  rcases eq_or_ne t 0 with rfl | ne
  · simp [RealFiltration.zero_smul, filtLat_zero hδ, filtLat_zero_depth hx]
  have h : 0 ≤ (t : ℝ) • δ := smul_nonneg t.2 hδ
  refine filtLat_eq hδ (hx.smul t) fun a => ?_
  simpa [step_smul ne, smul_smul, ne] using And.intro (meetLE_filtLat h hx (a / t)) (joinGE_filtLat h hx (a / t))

theorem filtLat_le_vadd_of_Icc {δ' η : Λ} {b c : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hx : x.IsBounded R)
    (hbc : b ≤ c) (ge : const b ≤ x) (le : x ≤ const c) (h : ∀ a ∈ Icc b c, a • δ ≤ η + a • δ') :
    filtLat δ x ≤ η +ᵥ filtLat δ' x := by
  have key (a) (ha : a ∈ Icc b c) : MeetLE (x.step a) (a • δ +ᵥ E.o) (η +ᵥ filtLat δ' x) :=
    ((meetLE_filtLat hδ' hx a).vadd η).mono le_rfl (by rw [vadd_vadd]; exact Lat.vadd_le_vadd (h a ha) le_rfl) le_rfl
  refine (filtLat_le_iff hδ hx).2 fun a => ?_
  rcases le_total a b with hb | hb
  · exact (key b ⟨le_rfl, hbc⟩).mono (by simp [const_le_iff.1 ge]) (ray_mono hδ hb) le_rfl
  rcases le_or_gt a c with hc | hc
  · exact key a ⟨hb, hc⟩
  · simp [le_const_iff.1 le a hc]

theorem filtLat_le_vadd_filtLat {δ' : Λ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hx : x.IsBounded R) (hR : 0 ≤ R) :
    filtLat δ x ≤ R • |δ - δ'| +ᵥ filtLat δ' x :=
  filtLat_le_vadd_of_Icc hδ hδ' hx (neg_le_self hR) hx.1 hx.2 fun a ha => by
    rw [← sub_le_iff_le_add, ← smul_sub]
    exact (le_abs_self _).trans ((Depth.abs_smul _ _).trans_le
      (smul_le_smul_of_nonneg_right (abs_le.2 ha) (abs_nonneg _)))

theorem filtLat_mono_depth {δ' : Λ} (hδ : 0 ≤ δ) (le : δ ≤ δ') (hx : x.IsBounded R) (nonneg : 0 ≤ x) :
    filtLat δ x ≤ filtLat δ' x := by
  simpa using filtLat_le_vadd_of_Icc (η := 0) hδ (hδ.trans le) hx (abs_nonneg R)
    (RealFiltration.const_zero.trans_le nonneg) (hx.mono (le_abs_self R)).2
    fun a ha => by simpa using smul_le_smul_of_nonneg_left le ha.1

theorem filtLat_anti_depth {δ' : Λ} (hδ : 0 ≤ δ) (le : δ ≤ δ') (hx : x.IsBounded R) (nonpos : x ≤ 0) :
    filtLat δ' x ≤ filtLat δ x := by
  simpa using filtLat_le_vadd_of_Icc (η := 0) (hδ.trans le) hδ hx (neg_nonpos.2 (abs_nonneg R))
    (hx.mono (le_abs_self R)).1 (nonpos.trans RealFiltration.const_zero.ge)
    fun a ha => by simpa using smul_le_smul_of_nonpos_left le ha.2

theorem filtLat_indicator (hδ : 0 ≤ δ) (S : E.Sub) : filtLat δ (indicator S) = δ +ᵥ S.red δ := by
  have e := Pairing.vadd_red 1 1 δ S
  conv_lhs at e => rw [one_smul]
  rw [e, sub_self]
  have le := S.cut_le (ray_mono (Y := E.o) hδ zero_le_one)
  refine filtLat_eq hδ (Pairing.isBounded_indicator S) fun a => ?_
  rw [step_indicator]
  split_ifs with h h'
  · exact ⟨meetLE_of_le ((ray_mono hδ h).trans (Sub.le_cut ..)), joinGE_top⟩
  · exact ⟨(meetLE_iff (Sub.le_cut ..)).2 (Sub.cut_mono le_rfl (ray_mono hδ h') le_rfl),
      (joinGE_iff le (ray_mono hδ h')).2 (Sub.cut_mono le_rfl le_rfl (ray_mono hδ (not_le.1 h).le))⟩
  · exact ⟨meetLE_bot, joinGE_of_le (le.trans (ray_mono hδ (not_le.1 h').le))⟩

theorem boundedBy_filtLat (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hR : 0 ≤ R) :
    (filtLat δ x).BoundedBy (R • δ) := by
  refine ⟨smul_nonneg hR hδ, ?_, ?_⟩
  · rw [← neg_smul, ← filtLat_const hδ]
    exact filtLat_mono hδ (Pairing.isBounded_const _) hx hx.1
  · rw [← filtLat_const hδ]
    exact filtLat_mono hδ hx (Pairing.isBounded_const _) hx.2

theorem filtLat_inf_const (hδ : 0 ≤ δ) (hx : x.IsBounded R) (c : ℝ) :
    filtLat δ (x ⊓ const c) = filtLat δ x ⊓ (c • δ +ᵥ E.o) :=
  filtLat_eq hδ (Pairing.isBounded_inf hx (Pairing.isBounded_const c)) fun a => by
    rw [step_inf, step_const]
    split_ifs with h
    · rw [inf_top_eq]
      exact ⟨(meetLE_filtLat hδ hx a).inf (meetLE_of_le (ray_mono hδ h)),
        (joinGE_filtLat hδ hx a).mono le_rfl le_rfl inf_le_left⟩
    · exact ⟨by simp, joinGE_of_le (inf_le_right.trans (ray_mono hδ (not_le.1 h).le))⟩

theorem filtLat_sup_const (hδ : 0 ≤ δ) (hx : x.IsBounded R) (c : ℝ) :
    filtLat δ (x ⊔ const c) = filtLat δ x ⊔ (c • δ +ᵥ E.o) :=
  filtLat_eq hδ (Pairing.isBounded_sup hx (Pairing.isBounded_const c)) fun a => by
    rw [step_sup, step_const]
    split_ifs with h
    · exact ⟨meetLE_of_le ((ray_mono hδ h).trans le_sup_right), by simp⟩
    · rw [sup_bot_eq]
      exact ⟨(meetLE_filtLat hδ hx a).mono le_rfl le_rfl le_sup_left,
        (joinGE_filtLat hδ hx a).sup (joinGE_of_le (ray_mono hδ (not_le.1 h).le))⟩

theorem filtLat_truncate (hδ : 0 ≤ δ) (hx : x.IsBounded R) (c : ℝ≥0) :
    filtLat δ (x.truncate c) = filtLat δ x ⊓ ((c : ℝ) • δ +ᵥ E.o) ⊔ ((-c : ℝ) • δ +ᵥ E.o) := by
  rw [truncate, filtLat_sup_const hδ (Pairing.isBounded_inf hx (Pairing.isBounded_const c)), filtLat_inf_const hδ hx]

theorem lengthMod_step_le_relVal (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R') (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    lengthMod (s • δ) (x.step t) (y.step (t - s)) ≤ relVal (filtLat δ x) (filtLat δ y) := by
  rw [lengthMod, ← Lat.relVal_vadd (t • δ), Pairing.vadd_red, Pairing.vadd_red]
  exact (relVal_mono ((meetLE_filtLat hδ hx t).cut_le _)
    ((joinGE_filtLat hδ hy (t - s)).le_cut (ray_mono hδ (sub_le_self t hs)))).trans (Pairing.relVal_clamp_le ..)

theorem filtLat_le_of_red (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R')
    (le : ∀ t, ∀ s > (0 : ℝ), (x.step t).red (s • δ) ≤ (y.step (t - s)).red (s • δ)) :
    filtLat δ x ≤ filtLat δ y := by
  refine (le_filtLat_iff hδ hy).2 fun b => ?_
  have key : filtLat δ x ≤ (y.step b).cut (max R b • δ +ᵥ E.o) (b • δ +ᵥ E.o) := by
    refine (filtLat_le_iff hδ hx).2 fun a => ?_
    rcases le_or_gt a b with hb | hb
    · exact meetLE_of_le ((ray_mono hδ hb).trans (Sub.le_cut ..))
    rcases lt_or_ge R a with hR | hR
    · simp [hx.bot a hR]
    have := Lat.vadd_le_vadd (le_refl (a • δ)) (le a (a - b) (sub_pos.2 hb))
    rw [Pairing.vadd_red, Pairing.vadd_red, sub_sub_cancel] at this
    exact (meetLE_iff (Sub.le_cut ..)).2
      (this.trans (Sub.cut_mono le_rfl (ray_mono hδ (le_max_of_le_left hR)) le_rfl))
  have h := ray_mono (Y := E.o) hδ (le_max_right R b)
  exact (joinGE_iff (key.trans (Sub.cut_le _ h)) h).2 key

end FontaineMazurTheory
