import Gln.GaussianModel.MaassForms.Curve.MarkedSections
import Gln.GaussianModel.MaassForms.Descent.Coordinates

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {T T' : Frame Ω G P} {A B S X : Ω.Sub ι} {α : Profile G} {c d : ℝ}

namespace Oscillation

theorem exists_sites {L : Lin} [Sited L] (A : L.Sub ι) : ∃ R : Set Site, R.Countable ∧ On R A :=
  let ⟨R, c, h⟩ := Sited.exists_fixed A; ⟨R, c, R, le_rfl, c, h⟩

variable (v) in
theorem exists_frame (w : ℝ) (A B : Ω.Sub ι) : ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧ On T.sitesᶜ B := by
  obtain ⟨R, c, a⟩ := exists_sites A; obtain ⟨R', c', b⟩ := exists_sites B
  obtain ⟨T, m, e, d⟩ := v.exists_frame w (c.union c')
  exact ⟨T, m, e, On.compl (On.inl a) d, On.compl (On.inr b) d⟩

theorem val_mark (m : T ∈ v.frames) (a : v.dom T A) (α : Profile G) (y) :
    v.field (T.mark (α.about v.pt) A) ∧ v.val y (T.mark (α.about v.pt) A) = T.mark (α.about y) (v.val y A) := by
  have z := v.const_K_zero m
  have i (E) : Indep A (T.K E) := ⟨_, a.2, by simpa using T.on_K E⟩
  refine ⟨v.field.toClass.sup (v.field.toClass.pow (v.field_K m α)) (v.field.inf a.1 (v.field.toClass.pow (v.const_le z))), ?_⟩
  rw [Frame.mark, (v.val y).map_layer_pow a.1 (v.const_le z) (v.field_K m α) (i _) (i _) (T.K_le _), v.val_K y m, v.val_const y z, Frame.mark]

theorem tendsto_jets (m : T ∈ v.frames) (a : v.dom T A) (s : v.const S) (α : Profile G) :
    Tendsto (fun y => T.jets (α.about y) S (v.val y A)) (far G P) (𝓝 (T.jets (α.about v.pt) S A)) := by
  simpa only [(val_mark m a α _).2, v.val_const _ s, Frame.jets] using (v.tendsto_excess_value (v.const_le s) (val_mark m a α v.pt).1).div_const T.unit

theorem jets_val_le (m : T ∈ v.frames) (a : v.dom T A) (s : v.const S) (α : Profile G) (y) :
    T.jets (α.about y) S (v.val y A) ≤ T.jets (α.about v.pt) S A :=
  div_le_div_of_nonneg_right (by simpa only [(val_mark m a α y).2, v.val_const _ s] using (v.val y).exc_value_le₂ (v.const_le s) (val_mark m a α y).1)
    T.unit_pos.le

theorem jets_le_jets (m : T ∈ v.frames) (m' : T' ∈ v.frames) (a : v.Subbundle₃ A) (o : On T.sitesᶜ A) (o' : On T'.sitesᶜ A) (α : Profile G) :
    T.jets (α.about v.pt) (v.Γ T A) A ≤ T'.jets (α.about v.pt) (v.Γ T' A) A + v.h1 A (T'.width - α.mass) := by
  refine le_of_tendsto_of_tendsto_of_frequently (tendsto_jets m ⟨a.1, o⟩ (v.const_Γ ..) α) ((tendsto_jets m' ⟨a.1, o'⟩ (v.const_Γ ..) α).add_const _)
    ((Points.unbounded v.base).mono ?_)
  rintro _ ⟨g, rfl⟩
  have r := v.rational_base.smul g
  dsimp only
  generalize g • v.base = y at r
  have k : v.IsMarking {(α.about y, v.val y A)} := ⟨by simp, by simpa using r.div α, by simpa using v.const_val r a.1⟩
  have e {T} (m : T ∈ v.frames) (o : On T.sitesᶜ A) :
      T.jets (α.about y) (v.Γ T A) (v.val y A) = v.h0 A T.width - v.h0m {(α.about y, v.val y A)} A T.width := by
    have := v.rk_Γ_marks k m (by simpa using (v.val y).on a.1 o) ⟨a.1, o⟩
    rw [Frame.marks, ← inf_assoc, inf_eq_left.2 (v.Γ_le T A), iInf_singleton] at this
    rw [Frame.jets, excess_eq_rank_sub_rank_inf₂, this, v.rk_Γ m ⟨a.1, o⟩, ← mul_sub, mul_div_cancel_left₀ _ T.unit_pos.ne']
  have h := v.cost_markedHeight_union_sub_h0m_mem_Icc (M := ∅) ⟨by simp, by simp, by simp⟩ k (r.div α) (by simp) (by simp) a
  simp only [Set.empty_union, v.h0m_empty, v.markedHeight_empty, Divisor.mass_about] at h
  rw [e m o, e m' o', Curve.Var.h1]; linarith [(h T.width).1, (h T'.width).2]

theorem jets_Γ_le (m : T ∈ v.frames) (a : v.dom T A) (s : v.const S) {n : ℕ} (l : T.width ≤ n * α.mass) :
    n * (T.jets (α.about v.pt) (v.Γ T A) A - T.jets (α.about v.pt) S A) ≤ n * α.mass * rk A - v.h0 A T.width + exc (v.Γ T A) S / T.unit := by
  have u := T.unit_pos
  have h₁ := v.rk_le_jets m (v.const.inf (v.const_Γ T A) s) (inf_le_left.trans (v.Γ_le T A)) l
  have h₂ := v.jets_Γ m a (α.about v.pt)
  have h₃ := v.h0_le_add a.1 (sub_le_self T.width α.mass_nonneg)
  rw [Divisor.mass_about] at h₂
  rw [excess_eq_rank_sub_rank_inf₂, sub_div, v.rk_Γ m a, mul_div_cancel_left₀ _ u.ne']
  generalize α.about v.pt = E, v.Γ T A = Γ at *
  have : T.jets E Γ A + T.jets E (Γ ⊓ S) ⊥ ≤ T.jets E Γ ⊥ + T.jets E S A := by
    have z : T.mark E (⊥ : Ω.Sub ι) ≤ T.mark E A := by simp [Frame.mark]
    simp only [Frame.jets, ← add_div]; gcongr ?_ / _
    have t := excess_triangle₄ Γ (Γ ⊓ S ⊔ T.mark E ⊥) (T.mark E A)
    have e : exc Γ (Γ ⊓ S ⊔ T.mark E ⊥) = exc Γ (T.mark E ⊥) - exc (Γ ⊓ S) (T.mark E ⊥) := by simp [exc, ← sup_assoc]
    linarith [excess_sup_le₂ (Γ ⊓ S) (T.mark E ⊥) (T.mark E A), excess_eq_zero₂.2 z, excess_mono₃ (inf_le_right : Γ ⊓ S ≤ S) (le_refl (T.mark E A))]
  have : T.jets E Γ A - T.jets E S A ≤ α.mass * rk A - T.jets E (Γ ⊓ S) ⊥ := by linarith
  linarith [mul_le_mul_of_nonneg_left this n.cast_nonneg]

theorem tendsto_conj (g : G) : Tendsto (fun α : Profile G => (g • α).about g⁻¹) (thin G) (thin G) := fun s h => by
  obtain ⟨V, n, δ, p, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨(fun u => g * u * g⁻¹) ⁻¹' V, ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa), δ, p,
    fun α z l b => h _ (by simpa [← Divisor.mass_pos] using z) (fun u m => ?_) (by simp [b])⟩
  simpa using @l (g⁻¹ * (u * g)) (by simpa using m)

end Oscillation

open Descent.Oscillation

variable (v) in
def HalfOscillationLe (A : Ω.Sub ι) (α : Profile G) (c : ℝ) : Prop := ∀ T ∈ v.frames, On T.sitesᶜ A → T.jets (α.about v.pt) (v.Γ T A) A ≤ c

namespace HalfOscillationLe

theorem mono (h : HalfOscillationLe v A α c) (l : c ≤ d) : HalfOscillationLe v A α d := fun T m o => (h T m o).trans l

theorem of_sections (a : v.Subbundle₃ A) (p : 0 < α.mass) (H : ℝ) (h : ∃ᶠ w in atTop, ∀ η > 0, ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧
    ∃ S, v.const S ∧ exc (v.Γ T A) S / T.unit ≤ H ∧ T.jets (α.about v.pt) S A ≤ c + η) : HalfOscillationLe v A α c := fun T m o => by
  refine le_of_forall_pos_le_add fun δ q => ?_
  have q' : 0 < δ / 3 := by positivity
  obtain ⟨w, h, z, small, large⟩ := (h.and_eventually <| (eventually_gt_atTop 0).and <|
    (((v.tendsto_h1 a).comp (tendsto_atTop_add_const_right _ (-α.mass) tendsto_id)).eventually_le_const q').and <|
      ((tendsto_id.atTop_div_const p).atTop_mul_const q').eventually_ge_atTop (α.mass * rk A + v.ht A + H)).exists
  obtain ⟨T', m', rfl, o', S, s, e, j⟩ := h _ q'
  have n₁ := Nat.le_ceil (T'.width / α.mass)
  have n₂ := Nat.ceil_lt_add_one (div_pos z p).le
  generalize ⌈T'.width / α.mass⌉₊ = n at n₁ n₂
  have : T'.jets (α.about v.pt) (v.Γ T' A) A - T'.jets (α.about v.pt) S A ≤ δ / 3 := by
    refine le_of_mul_le_mul_left ((jets_Γ_le m' ⟨a.1, o'⟩ s ((div_le_iff₀ p).1 n₁)).trans ?_) ((div_pos z p).trans_le n₁)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ p] at n₂
    dsimp only [id] at large
    linarith [v.le_ht a T'.width, mul_le_mul_of_nonneg_right n₂.le (rk_nonneg A), mul_le_mul_of_nonneg_right n₁ q'.le]
  have small : v.h1 A (T'.width - α.mass) ≤ δ / 3 := small
  linarith [jets_le_jets m m' a o o' α]

theorem of_frames (a : v.Subbundle₃ A) (p : 0 < α.mass)
    (h : ∀ᶠ w in atTop, ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧ T.jets (α.about v.pt) (v.Γ T A) A ≤ c) : HalfOscillationLe v A α c :=
  of_sections a p 0 <| h.frequently.mono fun _ ⟨T, m, e, o, l⟩ η q => ⟨T, m, e, o, _, v.const_Γ T A, by simp, by linarith⟩

variable (h : HalfOscillationLe v A α c) (a : v.Subbundle₃ A) (p : 0 < α.mass)
include h a p

protected theorem inf (h' : HalfOscillationLe v B α d) (b : v.Subbundle₃ B) : HalfOscillationLe v (A ⊓ B) α (c + d) := of_frames (v.Subbundle₃.inf a b) p <| .of_forall fun w => by
  obtain ⟨T, m, e, o, o'⟩ := exists_frame v w A B
  refine ⟨T, m, e, (On _).inf o o', le_trans ?_ (add_le_add (h T m o) (h' T m o'))⟩
  simp only [Frame.jets, v.Γ_inf m ⟨a.1, o⟩ ⟨b.1, o'⟩, T.mark_inf o o', ← add_div]
  exact div_le_div_of_nonneg_right (excess_inf_inf ..) T.unit_pos.le

protected theorem comap (f : Mat κ ι) : HalfOscillationLe v (A.comap f) α c := of_frames (v.Subbundle₃.comap a) p <| .of_forall fun w => by
  obtain ⟨T, m, e, o, -⟩ := exists_frame v w A A
  refine ⟨T, m, e, (On _).comap o, le_trans ?_ (h T m o)⟩
  simp only [Frame.jets, v.Γ_comap m ⟨a.1, o⟩, T.mark_comap o]
  exact div_le_div_of_nonneg_right ((excess_inf_right_le ..).trans (excess_comap_le₄ ..)) T.unit_pos.le

protected theorem map (f : Mat ι κ) : HalfOscillationLe v (A.map f) α c := of_sections (v.Subbundle₃.map a) p (v.ht A) <|
    Eventually.frequently <| (eventually_ge_atTop 0).mono fun w z η q => by
  obtain ⟨T, m, rfl, o, -⟩ := exists_frame v w A A
  refine ⟨T, m, rfl, (On _).map o, (v.Γ T A).map f, v.const.map (v.const_Γ T A), ?_, le_add_of_le_of_nonneg (le_trans ?_ (h T m o)) q.le⟩
  · rw [excess_of_ge₂ (v.map_Γ_le T f A), sub_div, v.rk_Γ m ((v.dom T).map ⟨a.1, o⟩), mul_div_cancel_left₀ _ T.unit_pos.ne']
    linarith [(v.rk_map_Γ m a o f).1, v.h0_le_add (v.field.map (f := f) a.1) z, v.h0_of_nonpos (A.map f) le_rfl]
  · exact div_le_div_of_nonneg_right ((excess_mono₃ le_rfl (T.map_mark_le f _)).trans (excess_map_le₃ ..)) T.unit_pos.le

protected theorem perm (g) : HalfOscillationLe v (perm g A) α c := of_frames ((v.subbundle_perm g).2 a) p <| .of_forall fun w => by
  obtain ⟨T, m, e, o, -⟩ := exists_frame v w A A
  refine ⟨T.move g, v.move_mem m g, e, by simpa [Set.image_compl_eq g.bijective] using On.image o g, le_of_eq_of_le ?_ (h T m o)⟩
  rw [v.Γ_move, Frame.jets, Frame.jets, ← (perm g).excess_hom_eq (v.Γ T A)]
  simp only [Frame.mark, Hom.map_sup, Hom.map_inf, Lax.map_pow, Frame.move_K, Frame.move_unit]

omit h in
protected theorem tr (g : G) (h : HalfOscillationLe v A ((g • α).about g⁻¹) c) : HalfOscillationLe v (v.tr g A) α c := of_frames (v.subbundle_translate g a) p <| .of_forall fun w => by
  obtain ⟨T, m, e, o, -⟩ := exists_frame v w A A
  refine ⟨T.translate g, v.translate_mem m g, e, (v.val _).on a.1 o,
    le_of_eq_of_le ?_ ((jets_val_le m ⟨a.1, o⟩ (v.const_Γ T A) _ (g • v.pt)).trans (h T m o))⟩
  rw [v.Γ_translate g m ⟨a.1, o⟩, Divisor.about_about, inv_smul_smul, ← Divisor.translate_about]; rfl

end HalfOscillationLe

variable {A B : ℕ → Ω.Sub ι}

theorem equicontinuous_iff (a : ∀ n, v.Subbundle₃ (A n)) : Equicontinuous v A ↔ ∀ ε > 0, ∀ᶠ α in thin G, ∀ n, HalfOscillationLe v (A n) α (ε * α.mass) := by
  refine forall₂_congr fun ε _ => eventually_congr <| thin_mass_pos.mono fun α p => forall_congr' fun n =>
    ⟨fun ⟨w, h⟩ => .of_frames (a n) p <| (eventually_ge_atTop w).mono fun w l => ?_, fun h => ⟨0, fun T m _ => h T m⟩⟩
  obtain ⟨T, m, rfl, o, -⟩ := exists_frame v w (A n) (A n)
  exact ⟨T, m, rfl, o, h T m l o⟩

namespace Equicontinuous

theorem of_eventually (h : Equicontinuous v A) (b : ∀ n, v.field (B n)) (e : ∀ᶠ n in atTop, B n ∈ Set.range A) : Equicontinuous v B := fun ε p => by
  obtain ⟨N, e⟩ := eventually_atTop.1 e
  filter_upwards [h ε p, (Set.finite_Iio N).eventually_all.2 fun n _ => v.jets_Γ_val (b n) p] with α h h' n
  obtain l | l := lt_or_ge n N
  · exact ⟨0, fun T m _ o => by simpa only [v.val_pt (b n)] using h' n l T m o v.pt⟩
  · obtain ⟨i, e⟩ := e n l; exact e ▸ h i

theorem of_const (c : ∀ n, v.const (A n)) : Equicontinuous v A := fun ε p => .of_forall fun α n => ⟨0, fun T m _ o => by
  rw [v.Γ_const m (c n) o, Frame.jets, Frame.mark, excess_eq_zero₂.2 le_sup_right, zero_div]; exact mul_nonneg p.le α.mass_nonneg⟩

variable (h : Equicontinuous v A) (a : ∀ n, v.Subbundle₃ (A n))
include h a

protected theorem inf (h' : Equicontinuous v B) (b : ∀ n, v.Subbundle₃ (B n)) : Equicontinuous v fun n => A n ⊓ B n :=
  (equicontinuous_iff fun n => v.Subbundle₃.inf (a n) (b n)).2 fun ε p => by
    filter_upwards [(equicontinuous_iff a).1 h _ (half_pos p), (equicontinuous_iff b).1 h' _ (half_pos p), thin_mass_pos] with α h h' q n
    exact ((h n).inf (a n) q (h' n) (b n)).mono (by linarith)

protected theorem map (f : Mat ι κ) : Equicontinuous v fun n => (A n).map f := (equicontinuous_iff fun n => v.Subbundle₃.map (a n)).2 fun ε p => by
  filter_upwards [(equicontinuous_iff a).1 h ε p, thin_mass_pos] with α h q n using (h n).map (a n) q f

protected theorem comap (f : Mat κ ι) : Equicontinuous v fun n => (A n).comap f := (equicontinuous_iff fun n => v.Subbundle₃.comap (a n)).2 fun ε p => by
  filter_upwards [(equicontinuous_iff a).1 h ε p, thin_mass_pos] with α h q n using (h n).comap (a n) q f

protected theorem perm (g) : Equicontinuous v fun n => perm g (A n) := (equicontinuous_iff fun n => (v.subbundle_perm g).2 (a n)).2 fun ε p => by
  filter_upwards [(equicontinuous_iff a).1 h ε p, thin_mass_pos] with α h q n using (h n).perm (a n) q g

protected theorem tr (g : G) : Equicontinuous v fun n => v.tr g (A n) := (equicontinuous_iff fun n => v.subbundle_translate g (a n)).2 fun ε p => by
  filter_upwards [(tendsto_conj g).eventually ((equicontinuous_iff a).1 h ε p), thin_mass_pos] with α h q n
  exact .tr (a n) q g (by simpa using h n)

end Equicontinuous
end Maass.Descent
