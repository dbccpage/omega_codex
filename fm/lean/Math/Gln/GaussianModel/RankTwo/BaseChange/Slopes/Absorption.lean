import Gln.GaussianModel.RankTwo.BaseChange.Slopes.AuxiliarySystemsOfHeight
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.RiemannRoch
import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {Z M : Sys Ω} {N A A' C Y : Ω.Sub Unit} {a : Fin 2 → ℝ} {Λ ε : ℝ} {R : Set Site}

omit [Complete Ω] in
theorem tendsto_hullAt (V : Variety Ω (Fin 2)) {X : ℕ → Sys Ω} (x : V.family.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    Tendsto (fun n => V.hull (X n) a Λ) V.family.𝒰 (𝓝 (V.family.hullAt X a Λ)) := by
  simp only [hullAt, Varieties.lim, Variety.family_term, Variety.family_unit, mul_one, one_pow, div_one]
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := -1) (b := Λ + 1)).ultrafilter_le_nhds (V.family.𝒰.map _) ?_).imp fun _ => And.right)
  refine le_principal_iff.2 (x.mono fun n o => ?_)
  obtain ⟨W, κ, b, κ0, h⟩ := V.exists_pad {(X n, Λ)} p one_pos
  have near := abs_le.1 (h (X n, Λ) (by simp) o l)
  have lo := div_nonneg (((∏ i, W i) * X n).hull_nonneg (k := V.const) (mul_nonneg l κ0.le)) κ0.le
  have hi := (div_le_iff₀ κ0).2 (((Sys.Over.prod (s := .univ) fun i _ => b.over i).mul o).hull_le (mul_nonneg l κ0.le))
  constructor <;> linarith

theorem exists_box (V : Variety Ω (Fin 2)) (z : V.family.Rational fun _ => Z) (p : ∀ i, 0 < a i) (l : 1 < Λ) (e : 0 < ε) : ∃ t > 0, ∀ η > 0, ∃ W,
    Height.IsBox V.height W (fun _ => t) η η ∧ V.hull (Z * ∏ i, W i) a (Λ * t ^ 2) < (1 + ε) * t ^ 2 ∧ (1 - ε) * t ^ 2 < V.hull (∏ i, W i) a (Λ * t ^ 2) := by
  obtain ⟨δ, d, d₁, d₂⟩ := exists_small ((small (ε := Λ) (fun δ => (1 + δ) ^ 2) (by simpa)).and (small (ε := 1 + ε / 2) fun δ => (1 + δ) ^ 2 * (1 - δ) + δ * Λ))
  obtain ⟨t, t0, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i =>
    (tendsto_id.const_mul_atTop d).eventually_ge_atTop (a i + V.family.deg (fun _ => Z) i / δ))).exists
  have L0 : 0 ≤ Λ * t ^ 2 := by positivity
  obtain ⟨B, b⟩ := V.family.exists_box (a := fun _ => t) fun _ => t0.le
  obtain ⟨T, κ, pad, H⟩ := exists_isPad (fun _ : Unit => b.even.over.mul z.over) p
  have up := Absorbed.even_mul (Λ := (1 + δ) ^ 2 * t ^ 2) (Λ' := Λ * t ^ 2) (mul_assoc T B _ ▸ (H ()).1) pad.unit_pos (pad.box.mul b).even z d
    ((Finset.prod_le_prod₀ (g := fun _ => (1 + δ) * t) (fun i _ => by have := p i; have := V.family.deg_nonneg (fun _ => Z) i; dsimp; positivity)
      fun i _ => by have := big i; dsimp at this ⊢; linarith).trans_eq (by simp [mul_pow])) (by gcongr)
  grw [hullIn_le (Λ := (1 + δ) ^ 2 * t ^ 2) ((pad.box.mul b).even.over.mul z.over) pad.unit_pos (by positivity)] at up
  rw [mul_assoc, (H ()).2 _ L0] at up
  have lo := (b.hull_eq L0).ge.trans (hull_le_hullAt b.even.over p L0)
  have t2 := pow_pos t0 2
  rw [Finset.prod_const, Finset.card_fin, min_eq_left (le_mul_of_one_le_left t2.le l.le)] at lo
  obtain ⟨W, eq, box⟩ := Stable.exists_terms b
  refine ⟨t, t0, fun η η0 => ?_⟩
  obtain ⟨n, eq, box, h⟩ := (eq.and <| (box η η0).and <|
    ((tendsto_hullAt V (b.even.over.mul z.over) p L0).eventually_lt_const (u := (1 + ε) * t ^ 2) (by linear_combination up + t ^ 2 * d₂ + mul_pos e t2 / 2)).and <|
    (tendsto_hullAt V b.even.over p L0).eventually_const_lt (u := (1 - ε) * t ^ 2) (by linear_combination lo + mul_pos e t2)).exists
  exact ⟨W n, by simp only [Variety.family_unit, mul_one] at box; exact box, by rw [eq, mul_comm Z]; exact h⟩

theorem unnormalizedHull_le_of_presents (r : k.Rich) (m : M.Over k F) (n : k N) (c : k C) (oY : On R Y) (oA : On Rᶜ A) (l : 0 ≤ Λ) (A') :
    (1 - rk A) * (exc N Y * ((sys N Y * M).hull k Λ - M.hull k Λ)) ≤
      (1 - rk A') * ((sys ⊤ A' * M).hull k Λ - M.hull k Λ) + Λ * dist (A' ⊔ C) (Y ⊔ A) := by
  have m0 := m.pos
  have h4 {N : Ω.Sub Unit} (n : k N) (B) : M.raw k Λ * exc N B ≤ (sys N B * M).raw k Λ := by
    simpa [mul_comm M] using Sys.unnormalizedHull_le_mul (Y := sys N B) r m.source (by simpa) l
  have a₁ := Sys.mul_add_quot n l le_top Y M
  have a₂ := Sys.mul_add_quot c l le_top A' M
  have a₃ := Sys.unnormalizedHull_le_mul (X := sys ⊤ Y * M) (Y := sys ⊤ A) r (Sys.source_mem_mul (by simp) m.source) (by simp) l
  have a₄ := Sys.mul_le_add_inf k.top m.source l (Y ⊔ A) (A' ⊔ C)
  have b₁ := h4 k.top (Y ⊔ N); have b₂ := h4 c A'
  have p := M.unnormalised_nonneg (k := k) l; have q := sub_nonneg.2 (rk_le_one A)
  have e₁ := exc_nonneg (A' ⊔ C) (Y ⊔ A); have e₂ := exc_nonneg (Y ⊔ A) (A' ⊔ C)
  rw [mul_right_comm (sys ⊤ Y), sys_mul (Class.top _) oY (Class.top _) oA, inf_idem, Sys.rank_sys, excess_top_unit] at a₃
  rw [top_inf_eq] at a₄
  rw [Hulls.exc_sup_eq_sub_of_le le_top, excess_top_unit] at b₁
  rw [exc, sup_comm] at b₂
  rw [mul_sub (exc N Y), mul_sub (1 - rk A'), ← excess_top_unit A', Sys.excess_mul_hull_mul n m l, Sys.excess_mul_hull_mul k.top m l, excess_top_unit, Sys.hull_eq_div,
    ← mul_div_cancel_right₀ (Λ * _) m0.ne', dist_eq_excess_add_excess]
  linear_combination ((1 - rk A) * (a₁ + b₁) + a₂ + b₂ + a₃ + a₄ + M.raw k Λ * (e₁ - (On.indep_compl oY oA).rk_sup - excess_swap₂ (A' ⊔ C) (Y ⊔ A)) +
    exc (Y ⊔ A) (A' ⊔ C) * Sys.raw_le_mul_rank m.source l) / M.rank

end RankTwoForms.Slopes
