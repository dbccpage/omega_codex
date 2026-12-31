import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Height
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.LogarithmicCount
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.Main

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂ Filter Topology
open scoped RealInnerProductSpace
variable {K F : Ground} {e : K.Hom F} {n : ℕ}

namespace IndependentCopies
attribute [local instance] tensor₀ complete₀ isRich_base₂ tensor complete rich
variable (c : IndependentCopies e.emb n)

abbrev lower : Multi := ⟨c.A₀, fun j => K.S.map (c.low j)⟩
abbrev upper : Multi := ⟨c.A, fun j => F.S.map (c.high j)⟩
abbrev toLower (j) : K.Hom (c.lower.ground j) := K.toMap _
abbrev toUpper (j) : F.Hom (c.upper.ground j) := F.toMap _
abbrev hom : c.lower.Hom c.upper := ⟨c.base, fun j => (c.toLower j).change.cancel ((c.toUpper j).comp e).change (c.comm j)⟩

theorem isolated (j) (l : j < n) : Isolated n c.hom e c.toUpper j := by
  obtain ⟨I, 𝒰, σ₀, σ, comm, diag, other⟩ := c.view j l
  let v : View e c.hom (c.toUpper j) := ⟨I, 𝒰, σ₀, σ, comm, diag, c.toLower j, c.comm j⟩
  exact ⟨v, fun Q i l ne => (other i l ne).elim fun _ => v.exists_other Q (c.toLower i) (c.toUpper i) (c.comm i)⟩

end IndependentCopies

theorem Seen.eq_zero [Towers] {Q : Residue e} {D} (s : Seen Q D) (O : Origin K) (hard : Strong K.k) (copies : ∀ n, Nonempty (IndependentCopies e.emb n))
    (minus : Nef (1 / 2, -D)) : D = 0 := by
  by_contra ne
  obtain ⟨ρ, ⟨ρ0, ρ1⟩, tower⟩ := Towers.out O e ne s.nef.2.2 minus
  obtain ⟨θ, one, small⟩ := exists_between (one_lt_one_div ρ0 ρ1)
  have pos := one_pos.trans one
  obtain ⟨c, tower⟩ := tower ((1 - θ⁻¹) / 16) (by simp [inv_lt_one_of_one_lt₀ one])
  obtain ⟨C, wide⟩ := exists_inv_le
  obtain ⟨a, two⟩ := pow_unbounded_of_one_lt ρ⁻¹ one_lt_two
  obtain ⟨b, h⟩ := eventually_atTop.1 ((eventually_count ⟨mul_pos pos ρ0, (lt_div_iff₀ ρ0).1 small⟩ (tower.and (eventually_gt_atTop 1)) a c).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop C))
  obtain ⟨𝓗, large, L⟩ := hard b
  obtain ⟨⟨n, ⟨tower, n1⟩, small, slow⟩, large⟩ := h _ large
  have : NeZero n := ⟨by omega⟩
  have b1 : (1 : ℝ) ≤ 𝓗.b := mod_cast one_le_two.trans 𝓗.two_le_b
  have L2 := 𝓗.two_le_b.trans 𝓗.b_le_L
  obtain ⟨I⟩ := copies n
  obtain ⟨lam, nef, near, ⟨T⟩⟩ := tower (Fin 𝓗.b × Fin 𝓗.b) (by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]
    refine le_trans ?_ small
    gcongr
    exacts [by simp, le_mul_of_one_le_left ρ0.le one.le]) I.hom I.toLower I.toUpper fun j => Ground.Hom.ext (I.comm j)
  have norm : ‖((1, D) : F.S.SystemClass₂)‖ ≤ 1 := max_le (by simp) (s.nef.2.2.norm_snd_le.trans (by norm_num))
  have l : Nef lam ∧ ‖lam‖ ≤ 2 := ⟨nef, by linarith [norm_le_insert' lam (1, D), inv_pos.2 pos]⟩
  have wide : 1 / 𝓗.L ≤ C * 𝓗.b ^ 2 * _ := wide (𝓗.map (I.low 0)) T (T.curve_mem s l (by linarith [inv_pos.2 pos]) n1) (by positivity) (one_le_pow₀ one.le)
    (T.narrows s l I.isolated one.le near n1) <| calc
      _ ≤ ((2 : ℝ) ^ n ^ c * (2 ^ a) ^ n) ^ 2 := by rw [div_eq_mul_inv, ← inv_pow]; gcongr
      _ ≤ (𝓗.m : ℝ) := by rw [← pow_mul, ← pow_add, ← pow_mul]; exact mod_cast le_trans (by gcongr ?_ ^ ?_ <;> omega) 𝓗.le_m
  refine wide.not_gt ((lt_div_iff₀ (by positivity)).2 (lt_of_lt_of_le ?_ small))
  calc _ < 𝓗.b * 𝓗.b ^ 2 * (θ ^ (n - 1) * ρ ^ n) * 𝓗.L := by gcongr
    _ ≤ 𝓗.b * 𝓗.b ^ 2 * (θ ^ n * ρ ^ n) * 𝓗.b ^ 4 := by gcongr; exacts [one.le, by simp, mod_cast L]
    _ = _ := by ring

theorem exists_projection (f : K.Hom F) {a D} (plus : Nef (a, D)) (minus : Nef (a, -D)) : ∃ E, Nef (a, E) ∧ Nef (a, -E) ∧ Agree f.change (f.cl (1, E)) (1, D) := by
  have : CompleteSpace f.prim.toLinearMap.range := f.prim.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  obtain ⟨_, ⟨E, rfl⟩, orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := f.prim.toLinearMap.range) D
  have h V : ⟪f.prim V, D⟫ = ⟪f.prim V, f.prim E⟫ := sub_eq_zero.1 ((inner_sub_right ..).symm.trans (orth _ ⟨V, rfl⟩))
  have p := Projections.out f (E := E) (by simp [inner_sub_right, h]) plus; have m := Projections.out f (E := -E) (by simp [inner_add_right, h]) minus
  exact ⟨E, p, m, rfl, isTrue_sub (isTrue_prim _ ⟨a, p, m⟩) ⟨a, plus, minus⟩, by simp [inner_sub_right, h]⟩

theorem eventually_nef {a} {D : F.S.Prim} (h : Nef (a, D)) : ∀ᶠ t : ℝ in 𝓝[>] 0, Nef (1 / 2, t • D) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i => (tendsto_id.mul_const (a i)).eventually_le_const (by simp : (0 : ℝ) * a i < 1 / 2))] with t p l
  simpa using (h.smul (le_of_lt p)).add (nef_rulings _ (a := 1 / 2 - t • a) (sub_nonneg.2 l))

instance orthogonal [Towers] : Orthogonal where
  out {K F} O e Δ Q hard copies := by
    rintro ⟨a, plus, minus⟩ ⟨Q', blind, flags⟩ V
    obtain ⟨t, pos, p₁, m₁⟩ := (eventually_mem_nhdsWithin.and ((eventually_nef plus).and (eventually_nef minus))).exists
    rw [smul_neg] at m₁
    obtain ⟨E, p₂, m₂, near⟩ := exists_projection Q.near (D := Q.far.prim (t • Δ)) (Q.far.change.nef p₁) (map_neg Q.far.prim _ ▸ Q.far.change.nef m₁)
    obtain ⟨D, p₃, m₃, far⟩ := exists_projection Q.far (D := Q.near.prim E) (Q.near.change.nef p₂) (map_neg Q.near.prim _ ▸ Q.near.change.nef m₂)
    obtain rfl := Seen.eq_zero ⟨Q', (DeFinettiTheory.nonempty_degeneration flags).some, _, E, ⟨p₁, p₂, p₃⟩, far, near, rfl,
      by simpa using isTrue_prim Q'.far.change ⟨_, p₁, m₁⟩, fun V => by simp [inner_smul_right, blind V]⟩ O hard copies m₃
    have a := far.orth (t • Δ); have b := near.orth
    simp only [IsChange.cl_snd, inner_sub_right, sub_eq_zero, map_zero, inner_zero_right, LinearIsometry.inner_map_map] at a b
    obtain rfl : E = 0 := inner_self_eq_zero.1 ((b E).trans ((real_inner_comm ..).trans a.symm))
    simpa [inner_smul_right, pos.out.ne'] using (b V).symm

end RankTwoForms.Hybrid
