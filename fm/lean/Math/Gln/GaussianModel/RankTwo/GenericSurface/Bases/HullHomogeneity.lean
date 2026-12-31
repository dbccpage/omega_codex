import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SmallBases

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Real Filter Bases Spanning

variable {Ω : Lin} [Tensor Ω] {X O : Sys Ω} {ε δ κ d t : ℝ}

namespace Presurface
variable (S : Presurface Ω)

theorem alg_act (x : S.spanning.Alg X) (u) : S.spanning.Alg ((S.act u).sysMap X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, f, p⟩ := alg_sys.1 x
  exact (S.act u).sysMap_sys N A ▸ alg_sys.2 ⟨by simpa, S.formula_act u f, by simpa⟩

theorem deg_act_le (x : S.spanning.Alg X) (u i) : Bases.deg S.height ((S.act u).sysMap X) i ≤ u.scale i * Bases.deg S.height X i := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := alg_sys.1 x
  have f := S.Formula.inf (S.formula_const n) a
  have h : GaussianFoundations.ht ((S.height i).emb (N ⊓ A)) ≤ Bases.deg S.height (Maass.sys N A) i * exc N A := le_of_forall_sub_le fun ε e => by
    obtain ⟨Λ, l, z⟩ := ((S.le_tilt_act f i e).and (eventually_ge_atTop 0)).exists
    grw [← x.rat.tilt_le i z, Height.tilt_sys _ trivial trivial]
    simpa [p.ne'] using l 1
  refine ciSup_le fun Λ => ?_
  have := u.pos i
  grw [SitedFieldEmbedding.sysMap_sys, Height.tilt_sys _ trivial trivial, Emb.excess_hom_eq, div_le_iff₀ p, mul_assoc, ← h, ← S.height_act f,
    ← tiltHt_le_ht Λ.cast_nonneg (S.bdl_height_emb_of_formula (S.formula_act u f) i)]
  simp

theorem deg_act (x : S.spanning.Alg X) (u i) : Bases.deg S.height ((S.act u).sysMap X) i = u.scale i * Bases.deg S.height X i :=
  (S.deg_act_le x u i).antisymm (by simpa [le_inv_mul_iff₀ (u.pos i)] using S.deg_act_le (S.alg_act x u) u⁻¹ i)

theorem pad_act {s} (t0 : 0 < t) (p : S.spanning.Pad O κ (fun _ => d) δ ε ((S.act (.of t t)⁻¹).sysMap '' s)) :
    S.spanning.Pad ((S.act (.of t t)).sysMap O) (κ / t ^ 2) (fun _ => t * d) δ ε s := by
  have e : κ / t ^ 2 * (t * d * (t * d)) = κ * (d * d) := by field
  have d0 : 0 < d := p.pos 0
  have k0 := p.unit_pos
  refine ⟨⟨S.alg_act p.alg _, fun i => by grw [S.deg_act p.alg, Member.scale_diag t0, p.deg_le], fun N m n c l => ?_⟩, fun _ => by positivity, e ▸ p.one_le,
    by simpa [e, cap, mean] using p.full⟩
  have c0 (i) : 0 < c i := (l i).trans_lt' (add_pos_of_pos_of_nonneg (by positivity) (Bases.deg_nonneg ..))
  have h := p.ent_le _ ⟨N, m, rfl⟩ (S.alg_act n _) (c · / t) fun i => by
    grw [S.deg_act n, ← l i]; exact le_of_eq (by simp [Member.scale_diag t0]; field)
  simp only [ent, mean, ← S.hull_act (m := .of t t) (Z := O * _), map_mul, S.act_act_sys, inv_mul_cancel, S.act_one_sys, log_div (c0 _).ne' t0.ne'] at h
  rw [log_div k0.ne' (by positivity), log_pow]
  exact h.trans (by push_cast; linarith)

end Presurface

variable [Complete Ω]

theorem Bases.hull_mul_le_hull (V : Variety Ω (Fin 2)) (e : 0 < ε) : ∃ δ > 0, ∀ {X Z : Sys Ω} {a b Λ}, X.Over V.const V.field → Z.Over V.const V.field →
    (∀ i, 0 < b i ∧ b i ≤ δ * a i) → (∀ i, ∀ Λ ≥ 0, (V.height i).tilt Z Λ ≤ δ * a i) → 0 ≤ Λ → V.hull (Z * X) b Λ ≤ V.hull X a Λ + ε * Λ := by
  obtain ⟨δ, d0, h⟩ := Stable.exists_corankDominated V.family e
  refine ⟨δ, d0, fun {X Z a b Λ} x o l d z => ?_⟩
  obtain ⟨T, κ, t, H⟩ := exists_isPad (fun _ : Unit => over_family x) fun i => (mul_pos_iff_of_pos_left d0).1 ((l i).1.trans_le (l i).2)
  obtain ⟨S, u, s, H'⟩ := exists_isPad (X := ![T * fun _ => Z, fun _ => Z * X])
    (Fin.forall_fin_two.2 ⟨t.box.even.over.mul (over_family o), over_family (o.mul x)⟩) fun i => (l i).1
  have r := (over_family o).rational (a := (δ * a ·)) fun i Λ => (over_family o).tilt_le Λ.cast_nonneg
    (.of_forall fun n => (d i _ (V.family.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans (by simp))
  rw [← hullAt_family, ← hullAt_family, ← (H ()).2 Λ z]
  refine ((H' 1).2 Λ z).ge.trans ?_
  simpa [Pi.mul_def, mul_assoc] using (h .univ t s r.1 (mul_assoc S .. ▸ (H' 0).1) (fun i _ => ⟨(l i).2, r.2 i⟩) (by simp)).hullIn_le (over_family x) z

theorem GenericSurface.le_hull_act (S : GenericSurface Ω) (e : 0 < ε) : ∃ c > 0, ∀ X : Sys Ω, X.Over S.const ⊤ → ∀ t > 0, ∀ y > 0, ∀ Λ ≥ 0,
    t ^ 2 * (S.hull X (fun _ => c * y) Λ - ε * Λ) ≤ S.hull ((S.act (.of t t)).sysMap X) (fun _ => t * y) (t ^ 2 * Λ) := by
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨η, η0, c, c0, H⟩ := exists_isBaseAt (V := S.variety) S.spanning e3
  obtain ⟨δ, δ0, h⟩ := hull_mul_le_hull S.variety e3
  refine ⟨c * (c * δ), by positivity, fun X x t t0 y y0 Λ z => ?_⟩
  have d0 : 0 < c * δ * y := by positivity
  obtain ⟨l, s, f, w, lo⟩ := H _ d0 ∅
  obtain ⟨l', s', f', -, up⟩ := H _ (mul_pos t0 d0) {(S.act (.of t t)).sysMap (S.prod s * X)}
  obtain ⟨O, κ, p⟩ := S.spanning.exists_full η0 d0 (f.union (f'.image (S.act (.of t t)⁻¹).sysMap))
  have k0 := p.unit_pos
  have o := S.over_act (m := .of t t) |>.2 ((S.over_prod s).mul x)
  have a₁ : S.hull X (fun _ => c * (c * δ) * y) Λ ≤ (O * S.prod s * X).hull S.const (Λ * κ) / κ + ε / 3 * Λ :=
    (lo O κ (p.mono le_rfl le_rfl (by simp))).lower x (fun _ => ⟨by positivity, by linarith⟩) z
  have a₂ : (_ * S.prod s' * _).hull S.const _ / _ ≤ S.hull _ _ _ + _ := (up _ _ (S.pad_act t0 (p.mono le_rfl le_rfl Set.subset_union_right))).upper
    (Λ := t ^ 2 * Λ) (Finset.mem_singleton_self _) o (fun _ => le_rfl) (by positivity)
  have a₃ : S.hull _ _ _ ≤ S.hull _ _ _ + _ := h (a := fun _ => t * y) (b := fun _ => t * (c * δ * y) / c) (Λ := t ^ 2 * Λ)
    (S.over_act (m := .of t t) |>.2 x) (S.over_act (m := .of t t) |>.2 (S.over_prod s)) (fun _ => ⟨by positivity, le_of_eq (by field)⟩)
    (fun i _ z => S.act_prod ▸ (S.tilt_prod _ i z).trans (by
      grw [Member.degree_mul, Member.scale_diag t0, Member.degree_le_total, Member.total_le_weight, w]; exact le_of_eq (by field))) (by positivity)
  grw [mul_right_comm, ← Sys.hull_le_mul S.rich ((S.alg_act p.alg _).1.mul o).1 (S.over_prod s') (by positivity), ← map_mul, S.hull_act, map_mul, a₃,
    show t ^ 2 * Λ * (κ / t ^ 2) = Λ * κ by field, div_div_eq_mul_div, ← mul_assoc O] at a₂
  linear_combination t ^ 2 * a₁ + a₂

end RankTwoForms
