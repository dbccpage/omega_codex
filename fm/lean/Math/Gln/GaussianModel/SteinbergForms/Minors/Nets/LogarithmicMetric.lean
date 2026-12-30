import Gln.GaussianModel.SteinbergForms.Minors.Nets.ComponentRing

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergRankThree.Picard.Relations SteinbergForms.Lam Function Filter
open SteinbergRankThree.Bundles (IsVertical ell_rpow_strictMono)
open scoped NNReal Matrix
variable [Datum] {ι P : Type} [Fintype ι] [Leaf P] {e : Edge ι} {B : ℝ≥0}

theorem exists_lines {δ : (ι → LeafGroup) → (ι → Hs₂) → ℝ} {k : ℕ} (p : k ≠ 0) (h : IsVertical (ι → Γ) fun g z => k * δ g z) :
    ∃ μ ν : Lines ι, Line.Like μ.1 ν.1 ∧ Positive ν ∧ ∀ g z, μ.1.ω g z = (ℓ : ℝ≥0) ^ δ g z * ν.1.ω g z := by
  obtain ⟨N, b⟩ := h.exists_le
  have n0 : (k : ℝ) ≠ 0 := by simpa
  replace b g z := abs_le.1 (show |δ g z| ≤ N from .trans (by rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by simp; omega)) (b g z))
  obtain ⟨μ, x, ν, y, l, h⟩ := exists_ratio admissible_closed (zero_mem _) (zero_mem _) rfl (by simp) (τ := fun g z => (ℓ : ℝ≥0) ^ δ g z) (C := (ℓ : ℝ≥0) ^ (N : ℝ))
    (fun γ g z => by rw [mul_left_cancel₀ n0 (h.smul ..)]) (fun R => by simpa [n0] using (h.step R).map fun a z => (ℓ : ℝ≥0) ^ (a z / k))
    (fun g => .of_nat_mul p (h.trop g)) (fun g z => mul_le_mul_left (ell_rpow_strictMono.monotone (b g z).2) _) fun g z => by
      rw [Line.zero_ω, mul_one, ← NNReal.rpow_add ell_pos.ne']; exact NNReal.one_le_rpow one_lt_ell.le (by linarith [(b g z).1])
  exact ⟨⟨μ, x⟩, ⟨ν, y⟩, by rwa [add_zero, zero_add] at l, h⟩

namespace Log

theorem exists_comparable : ∃ C ≥ 1, ∀ y z : Hs m, logGap y z ≤ C * gap y z ∧ gap y z ≤ C * logGap y z := by
  have l1 := one_lt_ell.le
  have big : (ℓ : ℝ≥0) ^ 1 ≤ (ℓ ^ 1 * (ℓ ^ 4 * ℓ ^ 1)) ^ (2 * m + 3) := by simp only [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ l1 (by omega)
  have one := one_le_mul (one_le_pow₀ l1 (n := 1)) ((one_le_pow₀ l1).trans big)
  refine ⟨_, one, fun y z => ?_⟩
  obtain ⟨γ, h⟩ := exists_smul_mem_chamber z
  replace h := mem_region_iff_height.1 (chamber_subset h)
  rw [← SteinbergForms.Lam.gap_sl_smul γ, ← logGap_sl_smul γ]
  generalize γ • y = y, γ • z = z at *
  constructor
  · obtain l | l := le_or_gt 1 (gap y z)
    · exact (logGap_le_one ..).trans (one_le_mul one l)
    rw [gap_comm] at l ⊢
    refine inf_le_of_right_le (iSup_sub_le_iff.2 fun a => ?_)
    grw [← nnnorm_neg, neg_sub, z.form_sub_le, SteinbergForms.Lam.vec_sub_le_gap, height_le_spread z y, SteinbergForms.Lam.spread_le_of_gap l, h]
    exact le_of_eq (by ring)
  · obtain l | l := le_or_gt 1 (logGap y z)
    · exact (gap_le_one ..).trans (one_le_mul one l)
    have k : ‖z.vec - y.vec‖₊ ≤ height z * logGap y z := pi_nnnorm_le_iff.2 fun i => by
      grw [← z.vec_le_height i, mul_comm, ← nnnorm_neg]; simpa using (logGap_le_iff l).1 le_rfl (Pi.single i 1)
    grw [gap_comm, SteinbergForms.Lam.gap_le_height, k, h, ← big, mul_assoc]

theorem nef_iSup : Nef ⊥ fun z : Hs m × Hs m => ⨆ a, ‖(z.1.form a - z.2.form a) / z.2.form a‖₊ := fun R => by
  obtain ⟨s, h⟩ := (SteinbergForms.Lam.finiteUpToPowers_logForm (m := m) R).exists_le
  refine (NefOn.finsetSup (s := s ×ˢ .univ) (ρ := fun c (z : Hs m × Hs m) => ‖(z.1.form (c.1 c.2) - z.2.form (c.1 c.2)) / z.2.form (c.1 c.2)‖₊)
    fun _ _ => IsFn.nefOn (by simp only [div_eq_mul_inv]; is_fn)).congr fun (y, z) r => eq_of_forall_ge_iff fun K => ?_
  simp only [Finset.sup_apply, Finset.sup_le_iff, iSup_sub_le_iff]
  refine ⟨fun k a => ?_, fun k c _ => nnnorm_div (α := Cl) .. ▸ NNReal.div_le_of_le_mul (k _)⟩
  obtain ⟨δ, e⟩ := SteinbergForms.Lam.exists_logForm_eq z
  obtain ⟨γ, i, l⟩ := h δ z (mem_region_prod.1 r).2
  have o := (Hs.orth_smul γ).2 ((SteinbergForms.Lam.logForm_le γ z).antisymm (e ▸ l))
  obtain ⟨c, rfl⟩ : ∃ c, c ᵥ* γ.1 = a := ⟨a ᵥ* γ⁻¹.1, by simp⟩
  rw [y.form_vecMul]; nth_rw 1 [z.form_vecMul]; rw [← Finset.sum_sub_distrib]
  refine ultra_sum fun j _ => ?_
  replace k := k (γ, j) (by simpa); replace o := o c j
  rw [nnnorm_div, div_le_iff₀ (Hs.row_pos γ z j)] at k
  rw [Hs.nnnorm_vec_smul, Hs.nnnorm_form_smul, ← mul_div_assoc, div_le_div_iff_of_pos_right (Hs.factor_pos γ z)] at o
  grw [← smul_sub, nnnorm_smul, k, mul_left_comm, o]

theorem ratio {f k : P → Hs m} (a : IsFn ⊥ f) (b : IsFn ⊥ k) (R) : Ratio R fun z => logGap (f z) (k z) := by
  have h := Ratio.of_nef (nef_iSup.comp (φ := fun z => (f z, k z)) (by is_fn) R)
  refine (h.mul (((Ratio.of_nef .one).sup h).inv fun _ => lt_sup_of_lt_left one_pos)).congr fun z _ => ?_
  exact (mul_inv_eq_iff_eq_mul₀ (lt_sup_of_lt_left one_pos).ne').2 ((min_mul_max ..).trans (one_mul _)).symm

end Log

theorem exists_both_comparable : ∃ C ≥ 1, ∀ y z, both logGap y z ≤ C * both gap y z ∧ both gap y z ≤ C * both logGap y z :=
  Log.exists_comparable.imp fun C ⟨one, h⟩ => ⟨one, fun y z =>
    ⟨both_le_iff.2 fun j => by grw [(h ..).1, le_both gap], both_le_iff.2 fun j => by grw [(h ..).2, le_both logGap]⟩⟩

theorem isKernel_logGap : IsKernel (ℓ ^ 5) (both logGap) :=
  isKernel_both logGap_smul logGap_le_one fun _ _ l => (spread_of_logGap l).trans_le (one_le_pow₀ one_lt_ell.le)

theorem ratio_both_logGap {f k : P → Hs₂} (a : IsFn ⊥ f) (b : IsFn ⊥ k) (R) : Ratio R fun z => both logGap (f z) (k z) :=
  have h (j) := Log.ratio ((isFn_apply j).comp a) ((isFn_apply j).comp b) R
  ((h 0).sup (h 1)).congr fun _ _ => (both_eq ..).symm

theorem Ratio.prod {α : Type*} {R} {ρ : α → P → ℝ≥0} (h : ∀ a, Ratio R (ρ a)) (s : Finset α) : Ratio R (∏ a ∈ s, ρ a) :=
  s.prod_induction _ _ (fun _ _ => .mul) (.of_nef .one) fun a _ => h a

structure IsLog (e : Edge ι) (μ ν : Lines ι) : Prop where
  positive : Positive ν
  like : Line.Like (μ.1 + e.twist) (e.graph + ν.1)
  ω (g z) : μ.1.ω g z = e.prod (both logGap) g z * ν.1.ω g z

theorem exists_isLog (e : Edge ι) : ∃ μ ν, IsLog e μ ν := by
  classical
  obtain ⟨C, one, l⟩ := exists_both_comparable
  have k (g z) : e.prod (both logGap) g z ≤ C * e.gap g z ∧ e.gap g z ≤ C * e.prod (both logGap) g z := by
    obtain ⟨δ, h⟩ := e.exists_nearest (e.sparse.mono le_sup_right .rfl) g z
    rw [Edge.gap, e.prod_eq isKernel_gap h, e.prod_eq isKernel_logGap h]
    split_ifs; exacts [l .., by simpa]
  obtain ⟨μ, a, ν, b, l, p, h⟩ := exists_ratio admissible_closed (graph_mem e) (twist_mem e) rfl e.twist_pos (C := C) (e.prod_smul isKernel_logGap)
    (e.isStep_prod isKernel_logGap) (fun g R => by
      obtain ⟨s, h⟩ := e.finite_parts (isCompact_singleton (x := g)) (ℓ ^ 5) R
      refine (Ratio.prod (fun γ : Γ => ratio_both_logGap (isFn_gamma_smul (isFn_apply (A := fun _ => Hs₂) e.a) γ) (isFn_apply e.b) R)
        (s.filter (· ∈ e.parts g))).congr fun z r => (Finset.prod_apply ..).trans (finprod_cond_eq_prod_of_cond_iff _ fun {γ} o => ?_).symm
      rw [Finset.mem_filter]
      exact (and_iff_right_of_imp fun p => h g rfl z r γ p (le_of_not_ge (mt isKernel_logGap.far o))).symm)
    (fun g z => by grw [(k g z).1, Edge.graph_ω]; exact le_of_eq (by ring)) fun g z => by grw [Edge.graph_ω, (k g z).2]; exact le_of_eq (by ring)
  exact ⟨⟨μ, a⟩, ⟨ν, b⟩, p, l, h⟩

namespace Germ
variable (o : Germ ι) {δ : Γ} {τ : (ι → Hs₂) → ℝ≥0}

theorem exists_near (h : Sparse (B * B) e.U) (z : ι → Hs₂) : ∃ δ, ∀ᶠ g in o.𝒰, ∀ γ ∈ e.parts g, γ ≠ δ → B ≤ both spread (γ • z e.a) (z e.b) := by
  classical
  obtain ⟨C, u, c⟩ := o.bounded
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨s, f⟩ := e.finite_parts c B R
  refine ((Ultrafilter.eventually_exists_mem_iff (insert 1 s).finite_toSet).1 (Eventually.mono u fun g u => ?_)).imp fun _ => And.right
  by_cases! c : ∀ γ ∈ e.parts g, B ≤ both spread (γ • z e.a) (z e.b)
  · exact ⟨1, by simp, fun γ p _ => c γ p⟩
  exact c.imp fun δ ⟨q, b⟩ => ⟨Finset.mem_insert_of_mem (f g u z r δ q b.le), fun γ p k => not_lt.1 fun a => k (h.eq p q a b)⟩

theorem exists_near_star (h : Sparse (ℓ * B * ℓ * (ℓ * B * ℓ)) e.U) :
    ∃ δ, ∀ᶠ g in o.𝒰, ∀ z ∈ o.star, ∀ γ ∈ e.parts g, γ ≠ δ → B ≤ both spread (γ • z e.a) (z e.b) := by
  refine (o.exists_near h fun a i => .corner (o.v a i)).imp fun δ h => h.mono fun g h z s γ p k => ?_
  have l (a) : both spread (fun i => .corner (o.v a i)) (z a) ≤ ℓ := both_le_iff.2 fun i => le_of_lt (s a i)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_right ((h γ p k).trans ?_) ell_pos) ell_pos
  grw [both_spread_triangle _ (z e.b), both_spread_triangle (γ • _) (γ • z e.a), both_spread_smul, both_spread_comm (z e.b), l, l]

variable (e δ) in
def Meets : Prop := ∀ᶠ g in o.𝒰, δ ∈ e.parts g ∧ ∀ z ∈ o.star, ∀ γ ∈ e.parts g, γ ≠ δ → ℓ ^ 5 ≤ both spread (γ • z e.a) (z e.b)

variable {o}

theorem Meets.exists_has (h : o.Meets e δ) (r : ∀ R, Ratio R τ) (u : ∀ R, Dom R τ fun z => both gap (δ • z e.a) (z e.b))
    (l : ∀ R, Dom R (fun z => both gap (δ • z e.a) (z e.b)) τ) : ∃ c, o.Has ⟨_, graph_mem e⟩ τ c := by
  refine Germ.exists_has fun R => h.mono fun g ⟨p, far⟩ => ?_
  let w (z : ι → Hs₂) := ∏ᶠ γ ∈ e.parts g \ {δ}, both gap (γ • z e.a) (z e.b)
  have t : SemiOn R (e.twist.ω g) := e.twist.nef g R
  have a : SemiOn R (e.twist.ω g * w) := e.semiample Set.sdiff_subset R
  have b : e.graph.ω g = e.twist.ω g * ((fun z => both gap (δ • z e.a) (z e.b)) * w) := funext fun z => congrArg (_ * ·) <| by
    obtain ⟨ε, k⟩ := e.exists_nearest (e.sparse.mono le_sup_right .rfl) g z
    refine .trans ?_ (finprod_mem_insert' (fun γ : Γ => both gap (γ • z e.a) (z e.b)) (s := e.parts g \ {δ}) (a := δ) (by simp)
      ((Set.finite_singleton ε).subset fun γ q => by_contra fun x => q.2 (isKernel_gap.far (k γ q.1.1 x))))
    rw [Set.insert_sdiff_self_of_mem p]; rfl
  refine ⟨τ * w, fun z s => ?_, (r R).mul ⟨_, t, e.twist_pos g, mul_comm _ w ▸ a⟩, ?_, ?_⟩
  · rw [Pi.mul_apply, show w z = 1 from finprod_mem_eq_one_of_forall_eq_one fun γ q => isKernel_gap.far (far z s γ q.1 q.2), mul_one]
  · simpa only [b, one_mul] using (one_dom t (e.twist_pos g)).mul ((u R).mul (.of_le fun z => le_refl (w z)))
  · simpa only [b, one_mul] using (dom_one t).mul ((l R).mul (.of_le fun z => le_refl (w z)))

theorem Meets.has_log (h : o.Meets e δ) {μ ν} (l : IsLog e μ ν) :
    o.Has ⟨_, graph_mem e⟩ (fun z => both logGap (δ • z e.a) (z e.b)) (o.line μ - o.line ν) :=
  have u : Under ⟨_, graph_mem e⟩ μ := ⟨ν, ⟨_, twist_mem e⟩, l.positive, e.twist_pos, l.like.2⟩
  ⟨μ, ν, l.positive, fun k => u.positive (k ▸ .zero), ⟨⟨_, twist_mem e⟩, ν, e.twist_pos, l.positive, l.like.1⟩, u, rfl,
    h.mono fun g h z s => by rw [l.ω, e.prod_eq isKernel_logGap (h.2 z s), ite_eq_left h.1]⟩

end Germ
end SteinbergForms.Minors
