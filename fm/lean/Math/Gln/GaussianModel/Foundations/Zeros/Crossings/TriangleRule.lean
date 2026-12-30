import Gln.GaussianModel.Foundations.CurveSquare.Jets

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {X Y : L.Sub Unit} {φ ψ : Z → ℝ} {w : ℝ} {S : Set Site}

variable (C) in
def wide : Filter (Factor C) := ⨅ p : {S : Set Site // S.Countable} × ℝ, 𝓟 {F | p.2 ≤ F.width ∧ Disjoint p.1.1 F.sites}

theorem wide_disjoint (c : S.Countable) : ∀ᶠ F in wide C, Disjoint S F.sites := 
  mem_iInf_of_mem (⟨S, c⟩, 0) (by intro _ h; exact h.2)

theorem tendsto_width : Tendsto Factor.width (wide C) atTop :=
  tendsto_atTop.2 fun w => mem_iInf_of_mem (⟨∅, Set.countable_empty⟩, w) fun _ h => h.1

theorem wide_gt (w : ℝ) : ∀ᶠ F in wide C, w < F.width := tendsto_width.eventually_gt_atTop w

theorem wide_off (X : L.Sub Unit) : ∀ᶠ F in wide C, On F.sitesᶜ X :=
  let ⟨_, c, o⟩ := exists_on X; (wide_disjoint c).mono fun _ d => On.compl o d.symm

theorem h0_eq (X : L.Sub Unit) (w) : h0 ⊥ X w = w * rk X - ht X + h1 ⊥ X w := by
  have := h0_sub_h1 ⊥ X w; simp only [ht_bot, rk_bot] at this; linarith

theorem isSubbundlePair_bot₂ (b : Bdl X) : IsSubbundlePair ⊥ X := ⟨Class.bot _, b, bot_le⟩

theorem h1_inf (i : Indep X Y) (x : Bdl X) (y : Bdl Y) (w) : h1 ⊥ (X ⊓ Y) w ≤ rk Y * h1 ⊥ X (w / 2) + h1 ⊥ Y (w / 2) := by
  have := (adds_sub_sub x y i).h0_le_add (-(w / 2)) w
  rw [neg_neg, show -(w / 2) + w = w / 2 by ring, h0_eq, h0_eq, h0_eq, i.rk_inf, i.ht_inf x y, rk_bot] at this
  nlinarith [rk_le_one X, h1_nonneg (isSubbundlePair_bot₂ y) (w / 2)]

theorem h1_sup (x : Bdl X) (y : Bdl Y) (w) : h1 ⊥ (X ⊔ Y) w ≤ h1 ⊥ X w + h1 ⊥ Y w := by
  simpa using h1_sup_sup (isSubbundlePair_bot₂ x) (isSubbundlePair_bot₂ y) w

theorem excess_sections_sup (F : Factor C) (i : Indep X Y) (x : Bdl X) (y : Bdl Y) (o : F.Off X := by member) (o' : F.Off Y := by member) :
    F.width * exc (F.Γ (X ⊔ Y)) (F.Γ X ⊔ F.Γ Y) ≤ h1 ⊥ (X ⊓ Y) F.width := by
  have e := congrArg (F.width * ·) (rk_sup_add_inf (F.Γ X) (F.Γ Y))
  have e' := congrArg (F.width * ·) (rk_sup_add_inf X Y)
  obtain ⟨_, _⟩ := id o; obtain ⟨_, _⟩ := id o'
  simp only [mul_add, ← F.Γ_inf, F.rk_Γ X, F.rk_Γ Y, F.rk_Γ (X ⊓ Y), h0_eq] at e e'
  rw [excess_of_ge₂ (sup_le (F.Γ_mono le_sup_left) (F.Γ_mono le_sup_right)), mul_sub, F.rk_Γ (X ⊔ Y), h0_eq]
  linarith [h1_sup x y F.width, i.ht_inf x y, i.ht_sup x y]

theorem frequently_wide {p : Factor C → Prop} (h : ∀ S : Set Site, S.Countable → ∀ w, ∃ F : Factor C, w ≤ F.width ∧ Disjoint S F.sites ∧ p F) :
    ∃ᶠ F in wide C, p F := by
  have : Nonempty {S : Set Site // S.Countable} := ⟨∅, Set.countable_empty⟩
  refine (hasBasis_iInf_principal fun p q => ⟨(⟨_, p.1.2.union q.1.2⟩, max p.2 q.2), ?_⟩).frequently_iff.2 fun p _ => (h _ p.1.2 p.2).imp fun _ => and_assoc.2
  simp +contextual

variable [C.Wide]

instance : (wide C).NeBot := (frequently_true_iff_neBot _).1 (frequently_wide fun _ c w => by simpa using C.exists_factor c w)

theorem fin_add [C.Subadditive] (h : C.Fin φ) (h' : C.Fin ψ) : C.Fin (φ + ψ) := (Subadditive.out h h').1

variable (C) in
def gap (ψ : Z → ℝ) (w v : ℝ) : ℝ := C.V ψ w v - (w - mass ψ) * (v - comass ψ) + C.E ψ

theorem gap_adj (f : C.Fin ψ) (w v) : gap C (Z.adj ψ) v w = gap C ψ w v := by
  rw [gap, gap, V_adj f.1, E_adj f.1, mass_adj, comass_adj]; ring

variable [C.Flat]

theorem ht_K_T (F : Factor C) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) :
    F.width * ht (F.K ψ ⊓ F.T w) = (w - mass ψ) * comass ψ + C.E ψ := by
  have := tendsto_nhds_unique (Flat.out f (sub_pos.2 m))
    (F.tendsto_defect f.1 (sub_pos.2 m).le (by simpa) (by simpa using (F.bundle_kernel_inf_truncation f l).1))
  rw [add_sub_cancel] at this; linarith

theorem h1_K_T (F : Factor C) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) (v) : F.width * h1 ⊥ (F.K ψ ⊓ F.T w) v = gap C ψ w v := by
  have r := F.rk_K_T f.profile l; rw [max_eq_left (sub_pos.2 m).le] at r
  rw [gap, ← F.h0_K_T f.1 l, h0_eq]; linear_combination ht_K_T F f m l - v * r

theorem tendsto_gap (f : C.Fin ψ) (m : mass ψ < w) : Tendsto (gap C ψ w) atTop (𝓝 0) := by
  have := ((Flat.out f (sub_pos.2 m)).comp (tendsto_atTop_add_const_right _ (-comass ψ) tendsto_id)).const_sub (C.E ψ)
  rw [sub_self] at this
  exact this.congr fun v => by simp [gap, defect]; ring

theorem tendsto_h1_adj (f : C.Fin ψ) (m : mass ψ < w) : Tendsto (fun G => G.width * h1 ⊥ (G.K (Z.adj ψ)) w) (wide C) (𝓝 0) :=
  ((tendsto_gap f m).comp tendsto_width).congr' <| (wide_gt (mass (Z.adj ψ))).mono fun G l => by
    simpa [G.T_width, gap_adj f] using (h1_K_T G f.adj l le_rfl w).symm

theorem h1_inf_K_T (F : Factor C) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) (x : Bdl X) (v) (o : On F.sitesᶜ X := by member) :
    F.width * h1 ⊥ (X ⊓ (F.K ψ ⊓ F.T w)) v ≤ w * h1 ⊥ X (v / 2) + gap C ψ w (v / 2) := by
  have := F.width_pos; have := h1_nonneg (isSubbundlePair_bot₂ x) (v / 2); have := mass_nonneg f.profile
  grw [h1_inf (F.indep' o) x (F.bundle_kernel_inf_truncation f l).1, mul_add, h1_K_T F f m l, ← mul_assoc, F.rk_K_T f.profile l]
  gcongr; exact max_le (by linarith) (by linarith)

theorem turn {F G H : Factor C} (d₁ : Disjoint F.sites G.sites) (d₂ : Disjoint H.sites G.sites) (d₃ : Disjoint H.sites F.sites)
    {A A' B P P' : Z → ℝ} (a : C.Fin A) (a' : C.Fin A') (b : IsProfile B) (p : C.Fin P) (p' : C.Fin P') (le : A' ≤ A + B)
    (fits : Fits C.box P P' (Z.adj B)) (m : comass A' < w) (l : w ≤ G.width) :
    G.width * (F.width * exc (G.Γ (H.K P ⊓ F.K A) ⊓ G.T w) (F.Γ (H.K P') ⊔ G.Γ (F.K A'))) ≤
      w * h1 ⊥ (H.K P') (F.width / 2) + gap C (Z.adj A') w (F.width / 2) := by
  have := F.width_pos; have := G.width_pos
  have t := Factor.triangle d₂ p.1 p'.profile b.adj fits .zero a.adj.profile
  rw [H.K_zero, inf_top_eq, zero_add, ← adj_add] at t
  grw [← h1_inf_K_T G a'.adj (by simpa) l (H.bundle_kernel_of_finite p') _, ← excess_sections_sup F (G.indep' (A := H.K P') (B := G.K (Z.adj A') ⊓ G.T w)) (H.bundle_kernel_of_finite p') (G.bundle_kernel_inf_truncation a'.adj l).1]
  gcongr _ * (_ * exc ?_ (_ ⊔ ?_))
  · rw [G.Γ_inf, Factor.symm d₁ a.1, ← F.Γ_eq (G.Γ (H.K P)), ← F.Γ_inf]
    nth_rw 1 [← F.Γ_eq (G.T w), ← F.Γ_inf]
    gcongr F.Γ ?_
    grw [t, G.K_anti a'.adj.profile (a.profile.add b).adj (adj_mono le), inf_comm _ (G.T w), inf_comm _ (G.T w), sup_comm (H.K P'), sup_comm (H.K P'),
      inf_sup_indep (G.indep (A := G.T w) (B := H.K P')) G.indep]
    gcongr; exact le_sup_left
  · rw [Factor.symm d₁ a'.1]; exact F.Γ_mono inf_le_left

end GaussianFoundations.Cross
