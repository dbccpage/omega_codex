import Gln.GaussianModel.Foundations.CurveSquare.Volume

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open Filter Topology GaussianFoundations.Rules
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F₀ F₁ F₂ : Factor C} {A B P α β γ : Z → ℝ} {X Y N : L.Sub Unit} {M : ℝ}

structure Gentle (C : Square L Z) (A : Z → ℝ) (M : ℝ) : Prop where
  fin : C.Fin A
  mass : mass A ≤ M
  comass : comass A ≤ M
  slopes (F : Factor C) : 2 * M ≤ F.width → SlopesGe 0 ⊥ (F.K A) (-M)

def tower (F₁ F₂ : Factor C) (A B : Z → ℝ) : L.Sub Unit := F₁.K A ⊔ F₁.Γ (F₂.K B)

def towerDeg (C : Square L Z) (A B : Z → ℝ) (w₁ w₂ : ℝ) : ℝ := mass B * (w₁ * comass A + C.E A) + comass A * (w₂ * comass B + C.E B)

theorem rk_K_eq_one_sub_mass_div_width (F : Factor C) (p : IsProfile A) (l : mass A ≤ F.width) : rk (F.K A) = 1 - mass A / F.width := by
  have := F.width_pos
  rw [← mul_right_inj' this.ne', F.rk_K p, max_eq_left (sub_nonneg.2 l)]; field_simp

theorem le_h0_self (b : Bdl X) (w : ℝ) : w * rk X - ht X ≤ h0 ⊥ X w := by linarith [le_h0_bot b le_rfl w]

theorem le_mul_excess_kernel (F : Factor C) (c : C.Const N) (p : IsProfile α) : mass α * rk N ≤ (F.width + mass α) * exc N (F.K α) := by
  have k (n : ℕ) : ∃ J, C.degree J = n * mass α ∧ exc N (F.van J) ≤ n * exc N (F.K α) := by
    induction n with
    | zero => exact ⟨0, by simp [excess_eq_zero₂.2]⟩
    | succ n k =>
      obtain ⟨J, d, l⟩ := k
      obtain ⟨y, a, v, dom, e⟩ := ((F.van_add_graph J).and (F.val_K.and ((C.eventually_dom (C.const_alg c)).and (C.val_const c)))).exists
      refine ⟨J + C.graph y α, by simp [d, C.degree_graph y p, add_mul], ?_⟩
      have := (C.val y).exc_apply_apply dom (v α p).1
      rw [e, (v α p).2] at this
      grw [a α p, excess_inf_le₂, this, l]; simp [add_mul]
  have w := F.width_pos
  rcases (mass_nonneg p).eq_or_lt with z | m
  · simp [← z, w]
  obtain ⟨J, d, l⟩ := k ⌈F.width / mass α⌉₊
  have := F.rk_van J
  rw [d, max_eq_right (sub_nonpos.2 ((div_le_iff₀ m).1 (Nat.le_ceil _))), mul_eq_zero_iff_left w.ne', rk_eq_zero] at this
  rw [this, excess_bot₂] at l
  have := exc_nonneg N (F.K α)
  grw [l, Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field_simp)

theorem excess_jets_le₄ (F : Factor C) {H : ℝ} (x : Bdl X) (y : Bdl Y) (ox : F.Off X) (oy : F.Off Y) (c : C.Const N) (l : N ≤ F.Γ Y)
    (h : F.width * (rk Y - rk N) ≤ H) (p : IsProfile α) :
    F.width * exc (F.Γ X) (N ⊔ F.K α) ≤ mass α * (exc X Y + (ht X + ht Y + H + mass α) / F.width) := by
  have w := F.width_pos; have m := mass_nonneg p
  have a : F.width * exc (F.Γ X) (F.K α) ≤ mass α * rk X := by
    have := F.rk_Γ_K X p le_rfl
    rw [F.T_width, inf_top_eq] at this
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [F.rk_Γ X, h0_le_add' X (sub_le_self F.width m)]
  have b : exc (F.Γ X) (N ⊔ F.K α) ≤ exc (F.Γ X) (F.K α) - exc (F.Γ X ⊓ N) (F.K α) := by
    refine (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_right (a := F.Γ X)) _)).trans ?_
    simp [exc, ← sup_assoc]
  have d : F.width * rk (X ⊓ Y) - (ht X + ht Y + H) ≤ F.width * rk (F.Γ X ⊓ N) := by
    have := mul_le_mul_of_nonneg_left (excess_inf_right_le (F.Γ Y) N (F.Γ X)) w.le
    rw [excess_of_ge₂ (inf_le_inf_right _ l), excess_of_ge₂ l, ← F.Γ_inf, inf_comm, inf_comm N] at this
    linarith [F.rk_Γ Y, F.rk_Γ (X ⊓ Y), le_h0_self (Bdl.inf x y) F.width, ht_inf_le x y, h0_bot_le y w.le]
  have e := le_mul_excess_kernel F (C.Const.inf (F.const_Γ X) c) p
  have f : F.width * exc (F.Γ X ⊓ N) (F.K α) ≤ mass α := by grw [inf_le_left, a, rk_le_one, mul_one]
  rw [excess_eq_rank_sub_rank_inf₂ X, ← mul_le_mul_iff_right₀ w, mul_left_comm _ (mass α), mul_add F.width, mul_div_cancel₀ _ w.ne']
  linear_combination F.width * a + F.width ^ 2 * b + mass α * d + F.width * e + mass α * f

variable [C.Wide]

theorem ht_K_le (F : Factor C) (f : C.Fin A) : ht (F.K A) ≤ (F.width * comass A + C.E A) / F.width := by
  have := (F.bundle_kernel_inf_truncation f le_rfl).2; have n := comass_nonneg f.profile
  rw [F.T_width, inf_top_eq] at this
  grw [le_div_iff₀' F.width_pos, this, max_le (sub_le_self _ (mass_nonneg f.profile)) F.width_pos.le]

theorem h1_K_le (F : Factor C) (f : C.Fin A) (l : comass A ≤ M) : F.width * h1 ⊥ (F.K A) M ≤ C.E A := by
  have := (F.bundle_kernel_inf_truncation f le_rfl).2; have w := F.width_pos
  rw [F.T_width, inf_top_eq, ← F.rk_K f.profile] at this
  have e := h0_sub_h1 ⊥ (F.K A) (comass A)
  rw [F.h0_K_comass f.1, ht_bot, rk_bot] at e
  grw [h1_anti (isSubbundlePair_bot (F.bundle_kernel_of_finite f)) l]; linear_combination this - F.width * e

theorem Gentle.gentle_of_opposite_combs (h : ∀ ε > 0, ∃ Ψ Ψ', Ψ ⊓ Ψ' = A ∧ ∀ Φ ∈ [Ψ, Ψ'], C.Fin Φ ∧ Rules.mass Φ ≤ M ∧ Rules.comass Φ ≤ M ∧ C.E Φ ≤ ε) :
    Gentle C A M := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨Ψ, Ψ', e, ⟨f, m, n, -⟩, ⟨f', -⟩, -⟩ := h 1 one_pos
  have fin : C.Fin A := e ▸ (f.lattice f').2.1
  refine ⟨fin, (mass_mono fin.profile f.profile (e ▸ inf_le_left)).trans m, (comass_mono fin.profile f.profile (e ▸ inf_le_left)).trans n, fun F l => ?_⟩
  rw [slopesGe_iff (isSubbundlePair_bot (F.bundle_kernel_of_finite fin)), neg_neg]
  refine nonpos_of_mul_nonpos_right (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) F.width_pos
  obtain ⟨Ψ, Ψ', rfl, ⟨f, m, n, e⟩, ⟨f', m', n', e'⟩, -⟩ := h (ε / 2) (by positivity)
  rw [F.K_inf f.profile f'.profile (by linarith [mass_sup_add_inf f.profile f'.profile, mass_nonneg fin.profile])]
  have := mul_le_mul_of_nonneg_left (h1_sup_sup (isSubbundlePair_bot (F.bundle_kernel_of_finite f)) (isSubbundlePair_bot (F.bundle_kernel_of_finite f')) M) F.width_pos.le
  rw [sup_idem] at this; linarith [h1_K_le F f n, h1_K_le F f' n']

theorem Gentle.corank_tower_eq_mul (b : Gentle C B M) (d : Disjoint F₁.sites F₂.sites) (w₁ : 2 * M ≤ F₁.width) (w₂ : 2 * M ≤ F₂.width)
    (p : IsProfile A) (m : Rules.mass A ≤ M) : 1 - rk (tower F₁ F₂ A B) = (1 - rk (F₁.K A)) * (1 - rk (F₂.K B)) := by
  have n := mass_nonneg p
  have s {w} := (b.slopes F₂ w₂).h0_eq (isSubbundlePair_bot (F₂.bundle_kernel_of_finite b.fin)) (w := w)
  have e := F₁.rk_Γ_K (F₂.K B) p le_rfl; have f := F₁.rk_Γ (F₂.K B); have k := F₁.rk_K p
  rw [s (by linarith)] at e f; rw [F₁.T_width, inf_top_eq, inf_comm] at e
  rw [max_eq_left (by linarith)] at k; rw [rk_bot] at e f
  rw [← mul_right_inj' F₁.width_pos.ne', tower]
  linear_combination e - f - rk (F₂.K B) * k - F₁.width * rk_sup_add_inf (F₁.K A) (F₁.Γ (F₂.K B))

structure Tower (F₁ F₂ : Factor C) (A B : Z → ℝ) (M : ℝ) : Prop where
  left : Gentle C (Z.adj A) M
  right : Gentle C B M
  apart : Disjoint F₁.sites F₂.sites
  wide₁ : 2 * M ≤ F₁.width
  wide₂ : 2 * M ≤ F₂.width

namespace Tower
variable (T : Tower F₁ F₂ A B M)
include T

theorem fin : C.Fin A := by simpa using T.left.fin.adj
theorem isBundle_tower : Bdl (tower F₁ F₂ A B) := Bdl.sup (F₁.bundle_kernel_of_finite T.fin) (by member)

theorem corank_tower_eq : 1 - rk (tower F₁ F₂ A B) = mass A / F₁.width * (mass B / F₂.width) := by
  have a : mass A ≤ M := by simpa using T.left.comass
  have := mass_nonneg T.fin.profile
  rw [T.right.corank_tower_eq_mul T.apart T.wide₁ T.wide₂ T.fin.profile a, rk_K_eq_one_sub_mass_div_width F₁ T.fin.profile (by linarith [T.wide₁]),
    rk_K_eq_one_sub_mass_div_width F₂ T.right.fin.profile (by linarith [T.wide₂, T.right.mass])]; ring

theorem sections (d₁ : Disjoint F₁.sites F₀.sites) (d₂ : Disjoint F₂.sites F₀.sites) (w : 2 * M ≤ F₀.width) :
    let N := F₁.Γ (F₀.K (Z.adj A)) ⊔ F₁.Γ (F₂.K B)
    N = F₁.Γ (F₀.K (Z.adj A) ⊔ F₂.K B) ∧ N ≤ F₀.Γ (tower F₁ F₂ A B) ∧
      F₀.width * (rk (tower F₁ F₂ A B) - rk N) ≤ towerDeg C A B F₁.width F₂.width / (F₁.width * F₂.width) := by
  intro N
  have := T.apart; have := F₀.width_pos; have w₁ := F₁.width_pos; have := F₂.width_pos
  have x := F₀.bundle_kernel_of_finite T.left.fin; have y := F₂.bundle_kernel_of_finite T.right.fin
  have i : Indep (F₀.K (Z.adj A)) (F₂.K B) := F₀.indep
  have a := T.left.slopes F₀ w; have b := T.right.slopes F₂ T.wide₂
  have r : h0 ⊥ (F₀.K (Z.adj A) ⊔ F₂.K B) F₁.width ≤ F₁.width * rk N := by
    have z := ((adds_sub_sub x y i).ge a b).h1_eq (isSubbundlePair_bot (Bdl.inf x y)) (w := F₁.width) (by linarith [T.wide₁])
    have s := h1_sup_sup (isSubbundlePair_bot x) (isSubbundlePair_bot y) F₁.width
    rw [eq_sub_of_add_eq (rk_sup_add_inf _ _), ← F₁.Γ_inf, mul_sub, mul_add, F₁.rk_Γ (F₀.K _), F₁.rk_Γ (F₂.K _), F₁.rk_Γ (F₀.K _ ⊓ F₂.K _)]
    simp only [fun (X : L.Sub Unit) w => eq_add_of_sub_eq (h0_sub_h1 ⊥ X w), z, i.rk_inf, i.rk_sup, i.ht_inf x y, i.ht_sup x y, sup_idem] at s ⊢
    linarith
  refine ⟨F₁.eq_of_le (sup_le (F₁.Γ_mono le_sup_left) (F₁.Γ_mono le_sup_right)) (by rwa [F₁.rk_Γ (F₀.K _ ⊔ F₂.K _)]),
    sup_le ((Factor.symm d₁ T.fin.1).ge.trans (F₀.Γ_mono le_sup_left)) ((F₀.Γ_eq (F₁.Γ (F₂.K B))).ge.trans (F₀.Γ_mono le_sup_right)), ?_⟩
  have := mass_nonneg T.right.fin.profile; have := comass_nonneg T.fin.profile
  replace r := (div_le_iff₀' w₁).2 ((le_h0_self (Bdl.sup x y) _).trans r)
  rw [i.rk_sup, i.ht_sup x y, rk_K_eq_one_sub_mass_div_width F₀ T.left.fin.profile (by linarith [T.left.mass, T.right.mass]),
    rk_K_eq_one_sub_mass_div_width F₂ T.right.fin.profile (by linarith [T.wide₂, T.right.mass]), sub_sub_cancel, sub_sub_cancel, mass_adj] at r
  rw [← sub_sub_cancel 1 (rk (tower ..)), T.corank_tower_eq]
  grw [← r, ht_K_le F₀ T.left.fin, ht_K_le F₂ T.right.fin, comass_adj, Square.E_adj T.fin.1, towerDeg]
  exact le_of_eq (by field_simp; ring)

omit T in
theorem _root_.GaussianFoundations.Zeros.Binom.exists_third (F₁ F₂ : Factor C) {p : ℝ → Prop} (h : ∀ᶠ w in atTop, p w) :
    ∃ F₀ : Factor C, Disjoint F₁.sites F₀.sites ∧ Disjoint F₂.sites F₀.sites ∧ p F₀.width := by
  obtain ⟨w, h⟩ := eventually_atTop.1 h
  obtain ⟨F₀, l, d⟩ := C.exists_factor (F₁.countable.union F₂.countable) w
  exact ⟨F₀, d.mono_left le_sup_left, d.mono_left le_sup_right, h _ l⟩

theorem ht_le : ht (tower F₁ F₂ A B) ≤ towerDeg C A B F₁.width F₂.width / (F₁.width * F₂.width) := by
  by_contra! h
  obtain ⟨F₀, d₁, d₂, w, k⟩ := exists_third F₁ F₂ ((eventually_ge_atTop (2 * M)).and ((tendsto_sub_h0 T.isBundle_tower).eventually_const_lt h))
  obtain ⟨-, l, r⟩ := T.sections d₁ d₂ w
  linarith [mul_le_mul_of_nonneg_left (rk_mono l) F₀.width_pos.le, F₀.rk_Γ (tower F₁ F₂ A B) (by unfold tower; member)]

theorem K_le (f : C.Fin P) (fits : Fits C.box P B (Z.adj A)) : F₂.K P ≤ tower F₁ F₂ A B := by
  refine excess_eq_zero₂.1 (le_antisymm (le_of_not_gt fun h => ?_) (exc_nonneg ..))
  obtain ⟨F₀, d₁, d₂, w, k⟩ := exists_third F₁ F₂ ((eventually_ge_atTop (2 * M)).and ((tendsto_id.atTop_mul_const h).eventually_gt_atTop (ht (F₂.K P))))
  obtain ⟨e, l, -⟩ := T.sections d₁ d₂ w
  have := T.apart
  have t := F₁.Γ_mono (Factor.triangle d₂ f.1 T.right.fin.profile T.left.fin.profile fits .zero .zero)
  simp only [Factor.K_zero, inf_top_eq, zero_add] at t
  rw [F₁.Γ_eq (F₀.Γ (F₂.K P)), sup_comm, ← e] at t
  have r := F₀.rk_Γ (F₂.K P ⊓ tower F₁ F₂ A B) (by unfold tower; member)
  rw [F₀.Γ_inf, inf_of_le_left (t.trans l), F₀.rk_Γ (F₂.K P)] at r
  rw [excess_eq_rank_sub_rank_inf₂, id] at k
  linarith [le_h0_self (F₂.bundle_kernel_of_finite f) F₀.width, h0_bot_le' (F₂.K P ⊓ tower F₁ F₂ A B) F₀.width_pos.le]

theorem excess_box_le₂ (d₁ : Disjoint F₁.sites F₀.sites) (d₂ : Disjoint F₂.sites F₀.sites) (w : 2 * M ≤ F₀.width) (f : C.Fin P)
    (a : IsProfile α) (b : IsProfile β) (c : IsProfile γ) (fa : Fits C.box (Z.adj A) α γ) (fb : Fits C.box B β γ) :
    F₀.width * (exc (F₀.Γ (F₂.K P)) (F₀.K α ⊔ F₂.K β) * (1 - rk (F₁.K γ))) ≤ mass α * (exc (F₂.K P) (tower F₁ F₂ A B) +
      ((F₂.width * comass P + C.E P) / F₂.width + 2 * (towerDeg C A B F₁.width F₂.width / (F₁.width * F₂.width)) + mass α) / F₀.width) := by
  obtain ⟨-, l, r⟩ := T.sections d₁ d₂ w
  have := T.apart; have := F₀.width_pos; have := mass_nonneg a
  have k := excess_jets_le₄ F₀ (F₂.bundle_kernel_of_finite f) T.isBundle_tower (by member) (by unfold tower; member) (by member) l r a
  grw [T.ht_le, ht_K_le F₂ f, add_assoc (_ / _), ← two_mul] at k
  refine le_trans (mul_le_mul_of_nonneg_left ?_ F₀.width_pos.le) k
  have s := Factor.triangle d₁.symm T.left.fin.1 a c fa .zero .zero
  have t := Factor.triangle T.apart.symm T.right.fin.1 b c fb .zero .zero
  simp only [Factor.K_zero, inf_top_eq, zero_add] at s t
  rw [← excess_sup_pow₂ (F₁.indep' (A := F₀.Γ (F₂.K P)) (B := F₁.K γ)) (F₁.indep' (A := F₀.K α ⊔ F₂.K β) (B := F₁.K γ)),
    show (F₁.K γ).pow Unit = F₁.K γ by ext; simp]
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero]
  exact excess_mono₃ le_rfl (by grw [s, t]; order)

end Tower

theorem eventually_h1 [C.Flat] (f : C.Fin P) {w ε : ℝ} (l : mass P < w) (p : 0 < ε) :
    ∀ᶠ w₀ in atTop, ∀ F : Factor C, F.width = w₀ → F.width * h1 ⊥ (F.K (Z.adj P)) w ≤ ε := by
  filter_upwards [((Square.Flat.out f (sub_pos.2 l)).comp (tendsto_atTop_add_const_left _ (-comass P) tendsto_id)).eventually_const_lt
    (sub_lt_self _ p), eventually_ge_atTop (comass P)]
  rintro _ k m F rfl
  have e := F.defect_eq f.adj.1 (sub_nonneg.2 m) (by simp) (w - mass P)
  have h := (F.bundle_kernel_inf_truncation f.adj le_rfl).2
  simp only [Square.defect_adj f.1, Square.E_adj f.1, mass_adj, comass_adj, add_sub_cancel, F.T_width, inf_top_eq, max_eq_left (sub_nonneg.2 m),
    Function.comp_apply, id, neg_add_eq_sub] at e h k
  linarith

theorem integral_box_le [C.Flat] [C.Sharp] {w : ℕ} {x : ℝ} (ga : Gentle C (Z.adj A) M) (gb : Gentle C B M) (f : C.Fin P) (k : Continuous P)
    (a : IsProfile α) (b : IsProfile β) (c : IsProfile γ) (fa : Fits C.box (Z.adj A) α γ) (fb : Fits C.box B β γ)
    (wide : 2 * M ≤ w) (mb : mass P < w - mass β) (mc : mass γ ≤ w)
    (h : ∀ F₁ F₂ : Factor C, F₁.width = w → F₂.width = w → Tower F₁ F₂ A B M → exc (F₂.K P) (tower F₁ F₂ A B) ≤ x / w ^ 2) :
    mass γ * (∫ σ, Z.exp σ * ∫ ϑ, C.box (Z.adj P σ) (α (σ * ϑ)) ((Z.exp σ)⁻¹ * β ϑ)) ≤ mass α * x := by
  have := mass_nonneg a; have m := mass_nonneg c
  have pos : (0 : ℝ) < w := by linarith [mass_nonneg f.profile, mass_nonneg b]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => mass α * (x + w ^ 2 * ε) + 2 * mass γ * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  obtain ⟨w₀, large⟩ := eventually_atTop.1 ((eventually_h1 f mb p).and ((eventually_ge_atTop (2 * M)).and
    ((tendsto_id.const_div_atTop ((w * comass P + C.E P) / w + 2 * (towerDeg C A B w w / (w * w)) + mass α)).eventually_le_const p)))
  obtain ⟨F₀, l, sharp⟩ := Square.Sharp.out f.adj (continuous_adj k) a b ε p w₀
  obtain ⟨small, l, err⟩ := large _ l
  obtain ⟨F₁, w₁, d₁⟩ := C.exists_factor_eq F₀.countable (Nat.cast_pos.1 pos)
  obtain ⟨F₂, w₂, d⟩ := C.exists_factor_eq (F₀.countable.union F₁.countable) (Nat.cast_pos.1 pos)
  obtain ⟨d₂, d⟩ := Set.disjoint_union_left.1 d
  have T : Tower F₁ F₂ A B M := ⟨ga, gb, d, w₁ ▸ wide, w₂ ▸ wide⟩
  have box := T.excess_box_le₂ d₁.symm d₂.symm l f a b c fa fb
  rw [id] at err
  grw [h F₁ F₂ w₁ w₂ T, rk_K_eq_one_sub_mass_div_width F₁ c (w₁ ▸ mc), w₁, w₂, err, Factor.symm d₂.symm f.1] at box
  have const := F₂.const_Γ (F₀.K (Z.adj P))
  obtain ⟨y, s, v₀, v₂, dom, e⟩ := (sharp.and_eventually (F₀.val_K.and (F₂.val_K.and ((C.eventually_dom (C.const_alg const)).and (C.val_const const))))).exists
  rw [← (C.val y).exc_apply_apply dom ((C.dom y).sup (v₀ α a).1 (v₂ β b).1), e, PHom.map_sup _ (v₀ α a).1 (v₂ β b).1, (v₀ α a).2, (v₂ β b).2] at box
  have len := F₂.length_le_excess (F₀.reg_K _) (F₀.bundle_kernel_of_finite f.adj) (by member) (F₀.const_van (C.graph y α)) (by member) (C.graph y β)
  rw [C.degree_graph y b, w₂] at len
  have := F₀.width_pos
  field_simp at box
  linear_combination box + mass γ * s + mass γ * F₀.width * len + mass γ * small F₀ rfl

end GaussianFoundations.Zeros.Binom
