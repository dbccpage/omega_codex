import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.RapidDecay
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.NarrowDivisorBound

noncomputable section

namespace FormsAsCovers.Tests
open Filter Topology

def Sheaves.Trims {P : Type} (T : Sheaves P) (m : ℕ) (C : ℝ) : Prop := ∀ ⦃a t D D' M⦄, T.IsTest (fun _ => True) a t → T.Eff D → T.Eff D' → T.Dom m D' →
  (∀ N, T.Kills D' N → t N = 0) → T.Kills (D' + D) M → |t M| ≤ C * a * T.mass (T.twist (D + D') (T.cone D M))

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods Cox in
theorem Cox.exists_trims (r n₀ m : ℕ) [NeZero r] : ∃ C ≥ 0, ∀ {G B S P : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (K.sheaves reg R).Trims m C := by
  obtain ⟨v, h⟩ := Grand.GradedComplexes.exists_standard r n₀
  let s : Scale r := ⟨1 / 200, by simp, by norm_num, 0, v + m + 1⟩
  have := s.one_le_C
  refine ⟨1200 * s.C * s.C, by positivity, fun {G B S P} _ _ _ _ _ _ 𝒜 _ 𝔸 K reg R _ _ _ a t D D' M test e e' dom zero kills => ?_⟩
  obtain ⟨σ, h⟩ := h s (show v ≤ v + m + 1 by omega) _ reg R
  have mild : IsMild σ := by
    have := (h.turns_twist (n := -1) (by simp [s] <;> omega)).below.mono (show 1 / 200 ≤ Real.pi / 8 by linarith [Real.two_le_pi])
    rwa [neg_one_zsmul] at this
  have turn := (h.turns_twist (n := -m) (by simp [s] <;> omega)).below
  induction M using IsomorphismClass.ind with | _ M =>
  obtain ⟨g, p, rfl⟩ := K.of_eff e
  obtain ⟨g', p', rfl⟩ := K.of_eff e'
  have nef : (m : ℝ) • 𝔸.h - g' ∈ K.nef := by simpa using K.deg_mem (u := (m : ℝ) • K.ord 𝔸.h - K.ord g') dom.2
  have := test.nonneg
  have misses : Boundary.Good.Misses σ (K.form g') (fun _ => True) (fun M => t (ob M)) (a * s.C) :=
    ⟨⟨by simp, by simp, by simp⟩, id, fun _ => id,
      lowers_of_raises fun _ X b => (K.toAmple.below mild nef (turn b)).of_iso (twAdd X (by simp [Nat.cast_smul_eq_nsmul, sub_eq_add_neg])),
      fun e _ _ => test.additive (ext_ob_iff_isExt.2 e) trivial trivial trivial, by positivity,
      fun {M} _ => (test.le trivial).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mass_isoClass.trans_le (h.norm_le M)) this),
      fun _ k => zero _ ((K.killed_ord p').2 k)⟩
  rw [← map_add] at kills ⊢
  have eq : (K.sheaves reg R).twist (K.ord (g + g')) ((K.sheaves reg R).cone (K.ord g) (ob M)) = ob (res (K.form g) ((tw g').obj M)) := by
    change ((ob M).cone (K.form (K.deg _))).twist (K.deg _) = _
    rw [deg_ord, deg_ord, ← IsomorphismClass.twist_twist, ← IsomorphismClass.cone_twist (g := g'), twist_isoClass, cone_isoClass, IsomorphismClass.twist_twist, twist_isoClass]
    exact ob_eq_ob_iff_nonempty_iso.2 ⟨twZero _ (by simp)⟩
  refine (misses.abs_le_cone trivial (K.form_add p' p ▸ (K.killed_ord (by rw [map_add]; exact add_nonneg p' p)).1 kills)).trans ?_
  grw [h.mass_le, eq]
  change _ ≤ _ * (ob _).mass
  rw [mass_isoClass, form_g]
  exact le_of_eq (by ring)

namespace Box
open Grand Grand.Limit FormsAsCovers.Boundary.Good
open FormsAsCovers.Period (total)

variable {P : Type} [Divisors P] {u : P → ℝ} {w : ℝ → ℝ}

def IsThick (T : Sheaves P) (w : ℝ → ℝ) (M : T.Ob) : Prop := ∃ B, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, T.mass (T.cone (ε • majorant) M) ≤ B * w ε

theorem thick (d : u ∈ (total P).Div) (lim : Tendsto w (𝓝[>] 0) (𝓝 0)) {C : ℕ → ℝ} (pos : ∀ m, 0 ≤ C m) : ∀ᶠ T in (total P).rich, (∀ m, T.Trims m (C m)) →
    ∀ ⦃a t⦄, T.IsTest (fun _ => True) a t → (∀ ε > (0 : ℝ), ∀ M, T.Kills (u - ε • majorant) M → t M = 0) → ∀ M, IsThick T w M → T.Kills u M → t M = 0 := by
  obtain ⟨H, x, y⟩ := Space.exists_dominates d
  obtain ⟨m, d⟩ := Limit.Dominates.exists_dominatedSizeLE (H := H) (u := u) ⟨x, y⟩
  have (J : ℕ) : ∃ ε ∈ Set.Ioc (0 : ℝ) 1, C (4 ^ J) * (2 * (4 ^ J + 4 ^ J)) ^ J * |w ε| ≤ (J + 1 : ℝ)⁻¹ :=
    (Eventually.and (Ioc_mem_nhdsGT one_pos) ((lim.abs.const_mul _).eventually_le_const (by simp; positivity))).exists
  choose ε mem small using this
  obtain ⟨b, hb, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (3 * (m + 1 + 0)))).exists
  have dom (J) : DominatedSizeLE (b⁻¹ • ((u - ε J • majorant) ⊔ 0)) (1 ^ J) :=
    ((((d.sub (((isConvex_majorant.dominatedSizeLE_of_sizeLE sizeLE_majorant).const_mul (ε J)).mono (M' := 1) (by simpa [abs_of_pos (mem J).1] using (mem J).2))).max
      (.zero le_rfl)).mono le).const_mul b⁻¹).mono (by simp [abs_of_pos hb, hb.ne'])
  filter_upwards [eventually_dom (f := id) (Y := total P) (fun _ h => h) one_pos dom, Space.eventually_nef (Y := total P) (u := majorant) isConvex_majorant]
    with T dom nef trims a t test zero M ⟨B, thick⟩ kills
  obtain ⟨A, dom⟩ := dom.exists
  obtain ⟨R, -, maj⟩ := T.exists_dom (T.mem_div nef)
  have grows := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  refine abs_nonpos_iff.1 (ge_of_tendsto (f := fun J : ℕ => a * |B| * (J + 1 : ℝ)⁻¹) (x := atTop) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a * |B|)) ?_)
  filter_upwards [grows.eventually_ge_atTop (b * A), grows.eventually_ge_atTop R, eventually_ge_atTop T.C] with J l₁ l₂ l₃
  have d₁ : T.Dom (4 ^ J) (ε J • majorant) := (maj.smul ((abs_of_pos (mem J).1).trans_le (mem J).2)).mono (by grw [one_mul, l₂]; gcongr; norm_num)
  have d₂ : T.Dom (4 ^ J) ((u - ε J • majorant) ⊔ 0) := by
    have := (dom J).smul (abs_of_pos hb).le
    rw [Function.comp_id, smul_inv_smul₀ hb.ne'] at this
    exact this.mono (by grw [← mul_assoc, l₁, ← mul_pow]; norm_num)
  have one : (1 : ℝ) ≤ 4 ^ J := one_le_pow₀ (by norm_num)
  have := test.nonneg; have := pos (4 ^ J)
  have cost : T.cost (4 ^ J + 4 ^ J) ≤ (2 * (4 ^ J + 4 ^ J)) ^ J := pow_le_pow_right₀ (by linarith) l₃
  have := T.mass_nonneg (T.cone (ε J • majorant) M)
  grw [trims (4 ^ J) test ⟨d₁.div, fun p => mul_nonneg (mem J).1.le (majorant_pos p).le⟩ ⟨d₂.div, le_sup_right⟩ (by simpa using d₂)
    (fun N k => zero _ (mem J).1 N (T.kills_mono k fun p => by simp +contextual [le_of_lt])) (T.kills_mono kills fun p _ => by simp [← sub_le_iff_le_add]),
    (d₁.add d₂).mass_le (by linarith), cost, thick _ (mem J), le_abs_self (B * _), abs_mul, ← small]
  exact le_of_eq (by ring)

end Box
end FormsAsCovers.Tests
