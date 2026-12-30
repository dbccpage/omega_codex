import Gln.GaussianModel.Foundations.CurveSquare.Jets

noncomputable section
namespace GaussianFoundations.Rules.Cancel
open Filter Topology GaussianFoundations.Flow Factor
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G H : Factor C} {B D X Y : L.Sub Unit} {α φ χ ψ P V₀ V₁ : Z → ℝ} {w w₁ η : ℝ}

theorem rk_Γ_le (H : Factor C) (A) (h : H.Off A := by member) : rk (H.Γ A) ≤ rk A :=
  le_of_mul_le_mul_left ((H.rk_Γ A h).trans_le (h0_bot_le' A H.width_pos.le)) H.width_pos

theorem le_rk_Γ (h : H.Off X) (b : Bdl X) : rk X - rk (H.Γ X) ≤ ht X / H.width := by
  rw [le_div_iff₀' H.width_pos, mul_sub, H.rk_Γ X h]; linarith [le_h0_bot b le_rfl H.width]

theorem exc_le_sections_of_factor (H : Factor C) (b : Bdl X) (b' : Bdl Y) (c : C.Const D) (x : H.Off X := by member) (y : H.Off Y := by member)
    (o : On H.sitesᶜ D := by member) : exc (X ⊔ Y) D ≤ exc (H.Γ X ⊔ H.Γ Y) D + (ht X + ht Y) / H.width := by
  have l : (H.Γ X ⊔ H.Γ Y) ⊓ D ≤ H.Γ ((X ⊔ Y) ⊓ D) := by
    rw [Γ_inf, H.Γ_const c o]; exact inf_le_inf_right _ (sup_le (H.Γ_mono le_sup_left) (H.Γ_mono le_sup_right))
  have r := C.const_reg c
  have i := rk_Γ_le H (X ⊓ Y)
  rw [Γ_inf] at i; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, add_div]
  linarith [rk_mono l, rk_Γ_le H ((X ⊔ Y) ⊓ D), rk_sup_add_inf X Y, rk_sup_add_inf (H.Γ X) (H.Γ Y), le_rk_Γ x b, le_rk_Γ y b']

section
variable (d : Disjoint F.sites G.sites) (d₁ : Disjoint F.sites H.sites) (d₂ : Disjoint G.sites H.sites)
include d d₁ d₂

theorem sections_le (o : IsOpenProfile φ) (k : H.Γ (G.K ψ) ⊓ H.K (Z.adj φ) ≤ B) :
    H.Γ (F.K φ ⊓ F.T w₁ ⊓ (G.K ψ ⊓ G.T w)) ≤ F.Γ (B ⊓ G.T w) ⊓ F.T w₁ := by
  grw [← k]
  simp only [Γ_inf, Factor.symm d₁ o, H.Γ_eq (F.T w₁), H.Γ_eq (G.T w), F.Γ_eq (H.Γ (G.K ψ)), F.Γ_eq (G.T w)]
  order

theorem excess_sections_le₆ [C.Wide] (f : C.Fin α) (o : IsOpenProfile χ) (m : mass α ≤ w) (l : w ≤ G.width) (l₁ : w₁ ≤ F.width) :
    F.width * exc (F.Γ ((G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w) ⊓ F.T w₁) (F.Γ (G.K α)) ≤
      h0 (G.K α ⊓ G.T w) (G.T w) (-w) + mass α / G.width * max (w + w₁ - mass χ) 0 := by
  have s := G.subq_K_inf_T (G.bundle_kernel_of_finite f) w
  have le : G.K α ⊓ G.T w ≤ (G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w := by order
  have k := SmoothingHypothesisPrice.h0_le (A := H.K (Z.adj χ)) C.prices s G.indep G.indep le inf_le_right
    (by rw [inf_sup_indep G.indep G.indep]; order) (-w) (w + w₁)
  have h : h0 ⊥ (H.K (Z.adj χ)) (w + w₁) ≤ max (w + w₁ - mass χ) 0 := h0_bot_le_of fun X b le => by
    have := H.comass_mul_le o.adj b le
    rw [comass_adj] at this
    nlinarith [rk_le_one X, rk_nonneg X, le_max_left (w + w₁ - mass χ) 0, le_max_right (w + w₁ - mass χ) 0]
  replace h := mul_le_mul_of_nonneg_left h (div_nonneg (mass_nonneg f.profile) G.width_pos.le)
  rw [neg_add_cancel_left, G.rk_jets f.profile m l] at k
  have a := h0_subadd' (A := (G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w) (isSubbundlePair_bot s.1) bot_le w₁
  rw [inf_eq_right.2 le, sup_eq_left.2 le] at a
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, ← Γ_inf, show (G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w ⊓ G.K α = G.K α ⊓ G.T w by order, mul_sub,
    F.rk_Γ_T (G.K α ⊓ G.T w) l₁, F.rk_Γ_T ((G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w) l₁]
  linarith

end

variable [C.Wide] [C.Subadditive] (G)

theorem exchange_of_le (f : C.Fin P) (o : IsOpenProfile V₀) (p : 0 < w) (l : w ≤ G.width) (hη : 0 < η) :
    ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R V w₁}, C.Fin R → C.Fin V → V₀ ≤ V → w₁ ≤ F.width → ∀ t,
      F.width * G.width * exc (F.K (R + P) ⊓ F.T w₁ ⊓ (G.K (Z.shift t V) ⊓ G.T w) ⊔ F.K (R + Z.shift t V) ⊓ F.T w₁ ⊓ (G.K P ⊓ G.T w))
        (F.Γ (G.K α)) ≤ mass α * (max (w + w₁ - mass R - mass P - mass V₀) 0 + η) := by
  have q : 0 < η / 3 := by positivity
  obtain ⟨P', iP, mP, -⟩ := f.1.exists_within q
  obtain ⟨V', iV, mV, -⟩ := o.exists_within q
  obtain ⟨δ₁, p₁, leadP⟩ := leading C iP f.1
  obtain ⟨δ₂, p₂, leadV⟩ := leading_shift C iV o
  filter_upwards [C.eventually_diagonal p₁, C.eventually_diagonal p₂, G.jets p l q] with α a₁ a₂ ⟨m, _, jets⟩ F d R V w₁ r v le l₁ t
  have vt := (v.shift t).1
  have rp := (Square.Subadditive.out r f).1
  have rv := (Square.Subadditive.out r vt).1
  have b := Bdl.inf (F.bundle_kernel_inf_truncation rp l₁).1 (G.bundle_kernel_inf_truncation vt l).1
  have b' := Bdl.inf (F.bundle_kernel_inf_truncation rv l₁).1 (G.bundle_kernel_inf_truncation f l).1
  have pF := F.width_pos; have pG := G.width_pos; have pα := a₁.mass_pos
  rw [← le_div_iff₀' (mul_pos pF pG)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨H, wide, d'⟩ := C.exists_factor (F.countable.union G.countable)
    ((ht (F.K (R + P) ⊓ F.T w₁ ⊓ (G.K (Z.shift t V) ⊓ G.T w)) + ht (F.K (R + Z.shift t V) ⊓ F.T w₁ ⊓ (G.K P ⊓ G.T w))) / ε)
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 d'
  refine (exc_le_sections_of_factor H b b' (F.const_Γ (G.K α))).trans (add_le_add ?_ ((div_le_comm₀ hε H.width_pos).1 wide))
  have count := excess_sections_le₆ d d₁ d₂ a₁.fin ((r.1.add iP.isOpen).add (iV.isOpen.shift t)) m l l₁
  rw [← le_div_iff₀' pF] at count
  have anti {φ} (o : IsOpenProfile φ) (h : R + P' + Z.shift t V' ≤ φ) :=
    sup_le_sup_left (H.K_anti ((r.1.add iP.isOpen).add (iV.isOpen.shift t)).adj.profile o.adj.profile (adj_mono h)) (G.K α)
  refine (excess_mono₃ (sup_le (sections_le d d₁ d₂ rp.1 ?_) (sections_le d d₁ d₂ rv.1 ?_)) le_rfl).trans (count.trans ?_)
  · have k := leadV d₂ t a₂.thin .zero rp.1.adj.profile
    simp only [K_zero, inf_top_eq, zero_add, shift_one, ← adj_add] at k
    grw [G.K_anti (o.shift t).profile vt.profile fun _ => le _]
    exact k.trans (anti (rp.1.add (iV.isOpen.shift t)) (by grw [iP.le f.1]))
  · have k := leadP d₂ a₁.thin .zero rv.1.adj.profile
    simp only [K_zero, inf_top_eq, zero_add, shift_one, ← adj_add] at k
    have : Z.shift t V' ≤ Z.shift t V := fun _ => ((iV.le o).trans le) _
    exact k.trans (anti (rv.1.add iP.isOpen) (by grw [add_right_comm, this]))
  · have : max (w + w₁ - mass (R + P' + Z.shift t V')) 0 ≤ max (w + w₁ - mass R - mass P - mass V₀) 0 + 2 * (η / 3) := by
      rw [mass_add (r.1.add iP.isOpen).profile (iV.isOpen.shift t).profile, mass_add r.profile iP.1, mass_shift]
      exact max_le (by linarith [le_max_left (w + w₁ - mass R - mass P - mass V₀) 0]) (by positivity)
    grw [jets, this]; apply le_of_eq; field_simp; ring

variable (f : C.Fin P) (v : C.Fin V₁) (one : mass V₁ = 1) (m : mass P < w) (l : w ≤ G.width) (hη : 0 < η)
include f v one m l hη

theorem exchange_shift : ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R}, C.Fin R → w + mass R ≤ F.width → ∀ t,
    F.width * G.width * exc (F.K (R + P) ⊓ F.T (w + mass R) ⊓ (G.K (Z.shift t ((w - mass α) • V₁)) ⊓ G.T w) ⊔
      F.K (R + Z.shift t ((w - mass α) • V₁)) ⊓ F.T (w + mass R) ⊓ (G.K P ⊓ G.T w)) (F.Γ (G.K α)) ≤ mass α * (w - mass P + η) := by
  have p := (mass_nonneg f.profile).trans_lt m
  obtain ⟨e, q, k⟩ := exists_between (lt_min p (half_pos hη))
  rw [lt_min_iff] at k
  filter_upwards [exchange_of_le G f (v.1.smul (sub_pos.2 k.1).le) p l (half_pos hη), C.eventually_mass_le q, C.eventually_diagonal q]
    with α h small a F d R r l₁ t
  refine (h d r (v.smul (by linarith : 0 ≤ w - mass α)).1 (fun σ => mul_le_mul_of_nonneg_right (by linarith) (v.1.nonneg σ)) l₁ t).trans
    (mul_le_mul_of_nonneg_left ?_ a.mass_pos.le)
  rw [mass_smul, one, max_eq_left (by linarith)]; linarith

theorem exchange : ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R}, C.Fin R → w + mass R ≤ F.width →
    F.width * G.width * exc (F.K (R + P) ⊓ F.T (w + mass R) ⊓ (G.K ((w - mass α) • V₁) ⊓ G.T w) ⊔
      F.K (R + (w - mass α) • V₁) ⊓ F.T (w + mass R) ⊓ (G.K P ⊓ G.T w)) (F.Γ (G.K α)) ≤ mass α * (w - mass P + η) :=
  (exchange_shift G f v one m l hη).mono fun α h F d R r l₁ => by simpa only [shift_one] using h d r l₁ 1

end GaussianFoundations.Rules.Cancel
