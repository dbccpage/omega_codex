import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Bundles

noncomputable section

namespace Maass.Curve.Var

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Roch (defect marking_empty)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {E : Divisor G P} {A B S X : Ω.Sub ι} {w w' ε : ℝ}

def Subbundle₃ : Class Ω := ⟨fun A => v.field A ∧ BddAbove (.range fun w => w * rk A - v.h0 A w),
  Roch.bdd_defect v (Class.top _) fun w _ => Roch.defect_const v (Class.top _) w,
  fun a b => Roch.bdd_defect v (Class.inf _ a.1 b.1) fun w p => (Roch.defect_inf v a.1 b.1 p).trans (add_le_add (le_ciSup a.2 w) (le_ciSup b.2 w)),
  fun a => Roch.bdd_defect v (Class.map _ a.1) fun w p => (Roch.defect_map v a.1 _ p).trans (le_ciSup a.2 w),
  fun a => Roch.bdd_defect v (Class.comap _ a.1) fun w p => (Roch.defect_comap v a.1 _ p).trans (le_ciSup a.2 w)⟩

theorem dom_iff : v.dom T A ↔ v.field A ∧ On T.sitesᶜ A := .rfl
theorem subbundle_iff₂ : v.Subbundle₃ A ↔ v.field A ∧ ∃ h, ∀ w, w * rk A - v.h0 A w ≤ h := and_congr_right' (exists_congr fun _ => Set.forall_mem_range)

theorem const_Γ (T) (A : Ω.Sub ι) : v.const (v.Γ T A) := Roch.const_Γ v T A
theorem Γ_le (T) (A : Ω.Sub ι) : v.Γ T A ≤ (T.K 0).pow ι := Roch.Γ_le v T A
@[gcongr] theorem Γ_mono (T) (h : A ≤ B) : v.Γ T A ≤ v.Γ T B := Roch.Γ_mono v T h
theorem le_Γ (c : v.const S) (l : S ≤ (T.K 0).pow ι) (h : Tendsto (fun α : Profile G => T.jets (α.about v.pt) S A / α.mass) (thin G) (𝓝 0)) :
    S ≤ v.Γ T A := Roch.Sec.le_Γ (h.congr fun _ => Roch.jets_eq l) c l
theorem Γ_move (g) (T : Frame Ω G P) (A : Ω.Sub ι) : v.Γ (T.move g) (perm g A) = perm g (v.Γ T A) := Roch.Γ_move v g T A
theorem on_Γ {R : Set Site} (T : Frame Ω G P) (o : On R A) : On (T.sites ∪ R) (v.Γ T A) := Roch.on_Γ v T o
theorem map_Γ_le (T) (f : Mat ι κ) (A : Ω.Sub ι) : (v.Γ T A).map f ≤ v.Γ T (A.map f) := Roch.map_Γ_le v T f A

section

variable (m : T ∈ v.frames)
include m

theorem Γ_inf (a : v.dom T A) (b : v.dom T B) : v.Γ T (A ⊓ B) = v.Γ T A ⊓ v.Γ T B := Roch.Γ_inf v m a.2 b.2
theorem Γ_comap (a : v.dom T A) (f : Mat κ ι) : v.Γ T (A.comap f) = (v.Γ T A).comap f ⊓ (T.K 0).pow κ := Roch.Γ_comap v m a.2 f
theorem Γ_prod {B : Ω.Sub κ} (a : v.dom T A) (b : v.dom T B) : v.Γ T (A.prod B) = (v.Γ T A).prod (v.Γ T B) := Roch.Γ_prod v T A B
theorem Γ_pi {A : κ → Ω.Sub ι} (a : ∀ k, v.dom T (A k)) : v.Γ T (pi A) = pi fun k => v.Γ T (A k) := Roch.Γ_pi v m fun k => (a k).2
theorem Γ_pow {Q : Ω.Sub Unit} (a : v.dom T Q) : v.Γ T (Q.pow ι) = (v.Γ T Q).pow ι :=
  le_antisymm (Roch.Γ_inter_le ..) ((Roch.sec_Γ v m a.2).pow.le_Γ (Class.pow _ (v.const_Γ ..)) (pow_mono (by simpa using v.Γ_le T Q)))
theorem Γ_const (c : v.const X) (o : On T.sitesᶜ X) : v.Γ T X = X ⊓ (T.K 0).pow ι := Roch.Γ_const v m o c
theorem Γ_sub (a : v.dom T A) (d : v.Div E) : v.Γ (T.sub E) A = v.Γ T A ⊓ (T.K E).pow ι := Roch.Γ_sub v m a.2 d
theorem excess_sections_le_of_excess (a : v.dom T A) (p : 0 < ε) : ∃ δ > 0, ∀ B, v.dom T B → exc B A ≤ δ → exc (v.Γ T B) (v.Γ T A) ≤ ε :=
  (Roch.excess_sections_sections_le v m a.2 p).imp fun _ => .imp_right fun h B b => h B b.2
theorem excess_sections_le₂ (a : v.dom T A) (p : 0 < ε) : ∃ η > 0, ∀ᶠ α in thin G, ∀ S, v.const S → S ≤ (T.K 0).pow ι →
    T.jets (α.about v.pt) S A ≤ η * α.mass → exc S (v.Γ T A) ≤ ε := Roch.excess_sections_le_of_jets v m a.2 p

theorem rk_Γ (a : v.dom T A) : rk (v.Γ T A) = T.unit * v.h0 A T.width := Roch.rk_Γ v m a.2
theorem tendsto_jets_Γ (a : v.dom T A) : Tendsto (fun α : Profile G => T.jets (α.about v.pt) (v.Γ T A) A / α.mass) (thin G) (𝓝 0) :=
  Tendsto.congr (fun _ => (Roch.jets_eq (v.Γ_le T A)).symm) (Roch.sec_Γ v m a.2)
theorem tendsto_dist_step (a : v.dom T A) : Tendsto (fun α : Profile G =>
    dist (v.Γ T A ⊔ (T.K (α.about v.pt)).pow ι) (T.mark (α.about v.pt) (v.step A T.width)) / α.mass) (thin G) (𝓝 0) := by
  simpa [Roch.stepm_empty, inf_eq_left.2 (v.Γ_le T A)] using (Roch.val_Γ v marking_empty a.1 m a.2 (by simp)).dist
theorem Γ_step (a : v.dom T A) (l : T.width ≤ w) : v.Γ T (v.step A w) = v.Γ T A := by
  refine le_antisymm (v.Γ_mono T (Roch.stepm_empty v A ▸ Roch.stepm_le v a.1 w)) ?_
  simpa [Roch.stepm_empty, inf_eq_left.2 (v.Γ_le T A)] using (Roch.le_Γ_stepm v marking_empty a.1 m a.2 (by simp)).trans
    (v.Γ_mono T (Roch.stepm_mono v marking_empty a.1 a.1 le_rfl le_rfl l))
theorem rk_le_jets {ψ : Profile G} {n : ℕ} (c : v.const S) (l : S ≤ (T.K 0).pow ι) (h : T.width ≤ n * ψ.mass) :
    rk S / T.unit ≤ n * T.jets (ψ.about v.pt) S ⊥ := by
  rw [Frame.jets, ← mul_div_assoc, div_le_div_iff_of_pos_right T.unit_pos]
  simpa [Frame.mark] using Roch.excess_le_cells v m c l (Class.bot _) (Class.bot _) h
theorem rk_map_Γ (a : v.Subbundle₃ A) (o : On T.sitesᶜ A) (f : Mat ι κ) :
    T.width * rk (A.map f) - v.ht A ≤ rk ((v.Γ T A).map f) / T.unit ∧ rk ((v.Γ T A).map f) / T.unit ≤ max T.width 0 * rk (A.map f) := by
  have := a.1
  have h (w) : defect v A w ≤ v.ht A := by rw [ht]; exact le_ciSup a.2 w
  obtain p | p := le_total T.width 0
  · simpa [Roch.eq_bot_of_nonpos (v.Γ_le T A) p, p] using
      (mul_nonpos_of_nonpos_of_nonneg p (rk_nonneg (A.map f))).trans ((Roch.defect_nonneg v a.1 le_rfl).trans (h 0))
  have x := Roch.defect_nonneg v (A := A ⊓ ker f) (by in_class) p
  have y := Roch.defect_nonneg v (A := A.map f) (by in_class) p
  rw [Roch.rk_map_Γ v m o, max_eq_left p]; unfold defect at h x y
  exact ⟨by linear_combination h T.width + x + T.width * rk_exact f A, by linarith [Roch.h0_exact v A f T.width]⟩

end

variable (C) in
theorem _root_.Maass.Curve.le_h0_value {s : Set (Divisor G P)} (u : Divisor.Uniform s) (W : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ α in thin G, ∀ (v : C.Var), ∀ T ∈ v.frames, T.width ≤ W → ∀ E ∈ s, v.Div E → E.mass + α.mass = T.width →
    ∀ (ι : Type) [Finite ι] (S Y : Ω.Sub ι), v.const S → v.const Y → On T.sitesᶜ Y → S ≤ Y ⊓ (T.K 0).pow ι →
      α.mass * (rk S - η * T.unit * rk Y) ≤ v.h0 ((S ⊔ (T.K (α.about v.pt)).pow ι) ⊓ (T.K E).pow ι) T.width := Roch.le_h0_value C u W p

theorem h0_nonneg (A : Ω.Sub ι) (w) : 0 ≤ v.h0 A w := Roch.h0m_empty v A ▸ Roch.h0m_nonneg ..
theorem h0_of_nonpos (A : Ω.Sub ι) (h : w ≤ 0) : v.h0 A w = 0 := Roch.h0m_empty v A ▸ Roch.h0m_of_nonpos v ∅ A h
@[simp] theorem h0_perm (g) (A : Ω.Sub ι) : v.h0 (perm g A) = v.h0 A := by simpa [Roch.h0m_empty] using Roch.h0m_perm v g ∅ A
theorem h0_const (c : v.const X) (w) : v.h0 X w = max w 0 * rk X := Roch.h0_const v c w
theorem monotone_h0 (a : v.field A) : Monotone (v.h0 A) := Roch.h0m_empty v A ▸ fun _ _ => Roch.h0m_mono v marking_empty le_rfl le_rfl
theorem convexOn_h0 (a : v.field A) : ConvexOn ℝ .univ (v.h0 A) := Roch.h0m_empty v A ▸ Roch.convexOn_h0m v marking_empty a
theorem h0_le_add (a : v.field A) (l : w ≤ w') : v.h0 A w' ≤ v.h0 A w + (w' - w) * rk A := Roch.h0m_empty v A ▸ Roch.h0m_le_add v marking_empty a l
theorem h0_mono (a : v.field A) (b : v.field B) (l : A ≤ B) (w) : v.h0 A w ≤ v.h0 B w := by
  simpa only [Roch.h0m_empty] using Roch.h0m_mono v marking_empty le_rfl l le_rfl
theorem h0_sup_inf (a : v.field A) (b : v.field B) (w) : v.h0 A w + v.h0 B w ≤ v.h0 (A ⊔ B) w + v.h0 (A ⊓ B) w := by
  simpa only [Roch.h0m_empty] using Roch.h0m_sup_inf v marking_empty A B w
theorem h0_exact (a : v.field A) (f : Mat ι κ) (w) : v.h0 A w ≤ v.h0 (A ⊓ ker f) w + v.h0 (A.map f) w := Roch.h0_exact v A f w
theorem h0_prod {B : Ω.Sub κ} (a : v.field A) (b : v.field B) (w) : v.h0 (A.prod B) w = v.h0 A w + v.h0 B w := Roch.h0_prod v A B w
theorem h0_inf_pow {Q : Ω.Sub Unit} (a : v.field A) (c : v.const Q) (i : Indep A Q) (w) : v.h0 (A ⊓ Q.pow ι) w = rk Q * v.h0 A w := by
  obtain ⟨T, m, rfl, a, q⟩ := Roch.exists_dom v A Q w
  apply mul_left_cancel₀ T.unit_pos.ne'
  rw [← Roch.rk_Γ v m (by in_class), Roch.Γ_inf_const v m a (by in_class) (by in_class), rk_inf_pow (Roch.indep_Γ v i q), Roch.rk_Γ v m a]; ring
theorem h0_tens_const {Y : Ω.Sub κ} (a : v.field A) (c : v.const Y) (i : Indep A Y) (w) : v.h0 (A.tens Y) w = rk Y * v.h0 A w := by
  obtain ⟨T, m, rfl, a, q⟩ := Roch.exists_dom v A Y w
  apply mul_left_cancel₀ T.unit_pos.ne'
  rw [← Roch.rk_Γ v m (by in_class), Roch.Γ_tens v m a c i q, rk_tens (Roch.indep_Γ v i q), Roch.rk_Γ v m a]; ring
theorem h0_le_add_of_excess_le (a : v.field A) (w) (p : 0 < ε) : ∃ δ > 0, ∀ B, v.field B → exc B A ≤ δ → v.h0 B w ≤ v.h0 A w + ε :=
  (Roch.markedH0_le_add_of_excess v marking_empty A w p).imp fun _ => .imp_right fun h B _ => by simpa only [Roch.h0m_empty] using h B

theorem mem_field_of_bdl (a : v.Subbundle₃ A) : v.field A := a.1
theorem le_ht (a : v.Subbundle₃ A) (w) : w * rk A - v.h0 A w ≤ v.ht A := by rw [ht]; exact le_ciSup a.2 w
theorem ht_le {h : ℝ} (a : v.field A) (l : ∃ᶠ w in atTop, w * rk A - v.h0 A w ≤ h) : v.Subbundle₃ A ∧ v.ht A ≤ h :=
  ⟨v.subbundle_iff₂.2 ⟨a, h, Roch.defect_le v a l⟩, by rw [ht]; exact ciSup_le (Roch.defect_le v a l)⟩
theorem tendsto_ht (a : v.Subbundle₃ A) : Tendsto (fun w => w * rk A - v.h0 A w) atTop (𝓝 (v.ht A)) := by
  rw [ht]; exact tendsto_atTop_ciSup (Roch.defect_mono v a.1) a.2
theorem ht_nonneg (a : v.Subbundle₃ A) : 0 ≤ v.ht A := (Roch.defect_nonneg v a.1 le_rfl).trans (v.le_ht a 0)
theorem tendsto_h1 (a : v.Subbundle₃ A) : Tendsto (v.h1 A) atTop (𝓝 0) := (sub_self (v.ht A) ▸ (v.tendsto_ht a).const_sub (v.ht A)).congr fun w => by rw [h1]; ring
theorem const_iff : v.const A ↔ v.Subbundle₃ A ∧ v.ht A = 0 :=
  ⟨fun c => (v.ht_le (v.const_le c) (.of_forall (Roch.defect_const v c))).elim fun a h => ⟨a, h.antisymm (v.ht_nonneg a)⟩,
    fun h => Roch.const_of_defect v fun w => (v.le_ht h.1 w).trans_eq h.2⟩
@[simp] theorem subbundle_perm (g) : v.Subbundle₃ (perm g A) ↔ v.Subbundle₃ A := by simp [subbundle_iff₂]
@[simp] theorem ht_perm (g) (A : Ω.Sub ι) : v.ht (perm g A) = v.ht A := by simp [ht]
theorem ht_sup_inf (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) : v.ht (A ⊔ B) + v.ht (A ⊓ B) ≤ v.ht A + v.ht B :=
  le_of_tendsto_of_tendsto' ((v.tendsto_ht (by in_class)).add (v.tendsto_ht (by in_class))) ((v.tendsto_ht a).add (v.tendsto_ht b)) (Roch.defect_sup_inf v A B)
theorem ht_exact (a : v.Subbundle₃ A) (f : Mat ι κ) : v.ht (A ⊓ ker f) + v.ht (A.map f) ≤ v.ht A :=
  le_of_tendsto_of_tendsto' ((v.tendsto_ht (by in_class)).add (v.tendsto_ht (by in_class))) (v.tendsto_ht a) (Roch.defect_exact v A f)
theorem ht_comap_le (a : v.Subbundle₃ A) (f : Mat κ ι) : v.ht (A.comap f) ≤ v.ht A :=
  le_of_tendsto_of_tendsto (v.tendsto_ht (by in_class)) (v.tendsto_ht a) ((eventually_ge_atTop 0).mono fun _ => Roch.defect_comap v a.1 f)
theorem ht_prod {B : Ω.Sub κ} (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) : v.ht (A.prod B) = v.ht A + v.ht B :=
  tendsto_nhds_unique ((v.tendsto_ht (by in_class)).congr (Roch.defect_prod v A B)) ((v.tendsto_ht a).add (v.tendsto_ht b))
theorem ht_inf_pow {Q : Ω.Sub Unit} (a : v.Subbundle₃ A) (c : v.const Q) (i : Indep A Q) : v.ht (A ⊓ Q.pow ι) = rk Q * v.ht A := by
  rw [ht, ht, Real.mul_iSup_of_nonneg (rk_nonneg Q)]; congr with w; rw [v.h0_inf_pow a.1 c i, rk_inf_pow i]; ring
theorem isClosed_ht_le (h : ℝ) : IsClosed {A : Ω.Sub ι | v.Subbundle₃ A ∧ v.ht A ≤ h} := by
  convert (v.field.closed ι).inter (isClosed_iInter fun w => Roch.isClosed_h0m v marking_empty w (f := fun A => w * rk A - h) (by fun_prop)) using 1
  ext A; simp only [Set.mem_inter_iff, Set.mem_iInter, Roch.h0m_empty, sub_le_comm (b := h)]
  exact ⟨fun a => ⟨a.1.1, fun w => (v.le_ht a.1 w).trans a.2⟩, fun a => v.ht_le a.1 (.of_forall a.2)⟩
theorem subbundle_kernel (m : T ∈ v.frames) (ψ : Profile G) : v.Subbundle₃ (T.K (ψ.about v.pt)) := by
  obtain p | p := le_total T.width 0
  · rw [T.K_eq_bot.2 (p.trans (Divisor.mass_nonneg _))]; exact Class.bot _
  · exact Roch.bdd_defect v (v.field_K m ψ) fun _ => Roch.defect_K v m p ψ
theorem ht_K_le (m : T ∈ v.frames) (p : 0 ≤ T.width) (ψ : Profile G) :
    v.ht (T.K (ψ.about v.pt)) ≤ T.unit * (ψ.mass * T.width + C.bound * ∫ g, ψ g ^ 2) :=
  le_of_tendsto (v.tendsto_ht (v.subbundle_kernel m ψ)) ((eventually_ge_atTop 0).mono fun _ => Roch.defect_K v m p ψ)
theorem exists_subbundle_dist_lt₃ (a : v.field A) (p : 0 < ε) : ∃ B, v.Subbundle₃ B ∧ dist A B < ε :=
  Class.closure_iff.1 ((v.field_toClass.trans_le (Class.closure_mono (Q := v.Subbundle₃)
    (Class.adjoin_le.2 ⟨fun _ _ _ c => (v.const_iff.1 c).1, fun p => v.subbundle_kernel p.1.2 p.2⟩))) a) ε p

theorem step_le (a : v.field A) (w) : v.step A w ≤ A := Roch.stepm_empty v A ▸ Roch.stepm_le v a w
theorem subbundle_step (a : v.field A) (w) : v.Subbundle₃ (v.step A w) := by
  rw [← Roch.stepm_empty, subbundle_iff₂, ← Roch.h0m_empty]; exact ⟨Roch.field_stepm v marking_empty a w, _, Roch.defect_stepm_le v marking_empty a w⟩
theorem on_step {R : Set Site} (a : v.field A) (o : On R A) (w) : On R (v.step A w) := Roch.stepm_empty v A ▸ Roch.on_stepm v marking_empty a o (by simp) w
theorem step_mono (a : v.field A) (b : v.field B) (l : A ≤ B) (h : w ≤ w') : v.step A w ≤ v.step B w' := by
  simpa only [Roch.stepm_empty] using Roch.stepm_mono v marking_empty a b le_rfl l h
theorem step_step (a : v.field A) (w w') : v.step (v.step A w) w' = v.step A (min w w') := by
  simpa only [Roch.stepm_empty] using Roch.stepm_stepm v marking_empty a w w'
theorem h0_step_of_le (a : v.field A) (l : w ≤ w') : v.h0 (v.step A w') w = v.h0 A w := by
  simpa only [Roch.stepm_empty, Roch.h0m_empty] using Roch.h0m_stepm_of_le v marking_empty a l
theorem h0_step_of_ge (a : v.field A) (l : w ≤ w') : v.h0 (v.step A w) w' = w' * rk (v.step A w) - v.ht (v.step A w) := by
  simpa only [Roch.stepm_empty, Roch.h0m_empty, Roch.markedHeight_empty_eq] using Roch.h0m_stepm_of_ge v marking_empty a l
theorem h0_eq_step (a : v.field A) (w) : v.h0 A w = w * rk (v.step A w) - v.ht (v.step A w) :=
  (v.h0_step_of_le a le_rfl).symm.trans (v.h0_step_of_ge a le_rfl)
theorem h1_step (a : v.field A) (l : w ≤ w') : v.h1 (v.step A w) w' = 0 := by rw [h1, v.h0_step_of_ge a l]; ring
theorem step_le_of_h0 (a : v.field A) (x : v.field X) (l : X ≤ A) (h : v.h0 A w ≤ v.h0 X w) : v.step A w ≤ X := by
  rw [step]; exact sInf_le ⟨x, l, (v.h0_mono x a l w).antisymm h⟩
theorem tendsto_step (a : v.Subbundle₃ A) : Tendsto (v.step A) atTop (𝓝 A) :=
  Roch.stepm_empty v A ▸ Roch.tendsto_stepm v marking_empty a.1 (Roch.h0m_empty v A ▸ a.2)
theorem tendsto_ht_step (a : v.Subbundle₃ A) : Tendsto (fun w => v.ht (v.step A w)) atTop (𝓝 (v.ht A)) := by
  refine tendsto_order.2 ⟨fun h l => ?_, fun h l => .of_forall fun w => lt_of_le_of_lt ?_ l⟩
  · exact ((v.tendsto_step a).eventually ((v.isClosed_ht_le h).compl_mem_nhds fun k => k.2.not_gt l)).mono fun w k => not_le.1 fun l => k ⟨v.subbundle_step a.1 w, l⟩
  obtain p | p := le_total w 0
  · nlinarith [v.h0_eq_step a.1 w, v.h0_nonneg A w, v.ht_nonneg a, rk_nonneg (v.step A w)]
  · nlinarith [v.h0_eq_step a.1 w, v.le_ht a w, rk_mono (v.step_le a.1 w)]

end Maass.Curve.Var
