import Gln.GaussianModel.RankTwo.Planes.Sheets.WordsAtStages
import Gln.GaussianModel.RankTwo.Lattices.GroupGenerators

noncomputable section
namespace RankTwoForms.Planes.Lines
open GaussianFoundations Maass Lattices Letters Sheets Matrix Filter Topology
open scoped BigOperators
variable {n : Ideal FldInt} {g : G}

theorem norm_sub_le_dist (B g : G) (k k' : Level n) (a i j) (x : FldInt) :
    ‖toArch (a i : FldInt) - (g i j).1 * toArch x‖ ≤ size B * dist (place (arch B) k a).1 (place (arch (B * g)) k' (Pi.single j x)).1 := by
  have (g : G) (x : Fin 2 → Arch) : ‖(arch g *ᵥ x) i‖ ≤ size g * ‖x‖ := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, arch_apply]
    grw [norm_add_le, norm_mul_le, norm_mul_le, norm_le_pi_norm x 0, norm_le_pi_norm x 1, norm_fst_le, norm_fst_le, ← add_mul, size_eq]
    gcongr ?_ * _; fin_cases i <;> simp <;> positivity
  rw [dist_eq_norm, ← size_inv]
  refine le_of_eq_of_le (congrArg _ ?_) (this B⁻¹ _)
  simp only [place, mulVec_sub, mulVec_mulVec, ← map_mul, inv_mul_cancel, inv_mul_cancel_left, map_one, one_mulVec]
  fin_cases i <;> fin_cases j <;> simp [mulVec, dotProduct]

theorem eventually_far (R : ℝ) (x : Arch) : ∀ᶠ η in 𝓝 0, ∀ a : FldInt, ‖toArch a - x‖ ≤ R * η → toArch a = x := by
  have t := (continuous_const_mul R).tendsto' 0 0 (mul_zero R)
  filter_upwards [t.eventually_le_const one_pos, (Adele.finite_ball (x, 0) 1).eventually_all.2 fun a _ => eventually_all.2 fun n : toArch a ≠ x =>
    t.eventually_lt_const (norm_sub_pos_iff.2 n)] with η o h a l
  exact not_not.1 fun n => (h a (mem_closedBall_iff_norm.2 (max_le (l.trans o) (ModN.norm_le _))) n).not_ge l

theorem eventually_mem {x : FldInt} (z : x ≠ 0) : ∀ᶠ d in atTop, ∀ a, a * x ∈ datum.N ^ (d + 1) → a ∈ datum.N := by
  obtain ⟨k, H⟩ := datum.N.exists_pow_inf_eq_pow_smul (Ideal.span {x})
  filter_upwards [eventually_ge_atTop k] with d l a m
  obtain ⟨b, i, e⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono (Ideal.pow_le_self (by omega)) inf_le_right
    ((H (d + 1) (by omega)).le (x := a * x) ⟨by simpa, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩⟩))
  exact mul_right_cancel₀ z e ▸ i

def Strange (g : G) : Prop := (∃ i j, (g i j).1 ∉ Set.range toArch) ∨ (g ≠ 1 ∧ ∀ i j, (g i j).1 = ((1 : G) i j).1)

open Overgroups in
theorem strange (a : Alien g) {ε ε' : ℕ} (l : ε ≤ 1) (l' : ε' ≤ 1) : Strange (dil (.mu ^ ε) * g * (dil (.mu ^ ε'))⁻¹) := by
  have D : dil .mu = (ofSL quarter)⁻¹ * fricke := by simp [fricke_eq]
  have Q := inv_mem (ofSL_mem_rational quarter)
  have left {h} (m : dil (.mu ^ ε) * h ∈ rational) : h * fricke⁻¹ ^ ε ∈ rational := by
    interval_cases ε; · simpa using m
    rw [pow_one, D, mul_assoc, mul_mem_cancel_left Q] at m
    simpa [← mul_assoc] using mul_mem (ofSL_mem_rational (-1)) (conj_mem_rational m)
  have right {h} (m : h * (dil (.mu ^ ε'))⁻¹ ∈ rational) : h * fricke⁻¹ ^ ε' ∈ rational := by
    interval_cases ε'; exacts [by simpa using m, by simpa [D, mul_assoc] using mul_mem m Q]
  refine or_iff_not_imp_left.2 fun m => ?_
  push Not at m
  replace m := left (mul_assoc _ g _ ▸ right m)
  obtain a | ⟨n, e⟩ := alien_iff.1 a
  · exact (a (.fricke⁻¹ ^ ε' * .fricke⁻¹ ^ ε) (by simpa [mul_assoc] using m)).elim
  rw [mul_assoc, mul_mem_cancel_left (mem_rational.2 fun i j => e i j ▸ rational.one_mem i j)] at m
  have f : fricke ∉ rational := fun h => root_mu_irrational (h 1 0)
  obtain rfl : ε = ε' := by interval_cases ε <;> interval_cases ε' <;> simp [f] at m ⊢
  have : arch (dil (.mu ^ ε) * g * (dil (.mu ^ ε))⁻¹) = arch 1 := by rw [map_mul, map_mul, show arch g = arch 1 from Matrix.ext e, ← map_mul, ← map_mul, mul_one, mul_inv_cancel]
  exact ⟨by simpa, fun i j => congr($this i j)⟩

theorem eventually_foreign (D R) (a : Strange g) : ∀ᶠ d in atTop, ∀ᶠ η in 𝓝 0, ∀ B, size B ≤ R → ∀ k u, down (d := d) (u, 1) = level g →
    Foreign D η (arch B) (arch (B * g)) k (k * u) := by
  let x (m : ℤ) := m • intBasis ⟨0, fldDeg_pos⟩
  have ne (m) (i : m ∈ Finset.Icc (1 : ℤ) D) : x m ≠ 0 := smul_ne_zero (by grind) (intBasis.ne_zero _)
  filter_upwards [(Finset.eventually_all _).2 fun m i => eventually_mem (ne m i)] with d deep
  obtain ⟨i, j, H⟩ : ∃ i j, ∀ m ∈ Finset.Icc (1 : ℤ) D, ∀ (a : FldInt) u, shallow (d := d) u = (g i j).2 →
      toArch a = (g i j).1 * toArch (x m) → Letters.residue a ≠ u * Letters.residue (x m) := by
    obtain ⟨i, j, a⟩ | ⟨n, e⟩ := a
    · exact ⟨i, j, fun m k b _ _ e _ => a ⟨b * (x m : Fld)⁻¹, by rw [map_mul, e, mul_assoc, ← map_mul, mul_inv_cancel₀ (by simpa using ne m k), map_one, mul_one]⟩⟩
    obtain ⟨i, j, n⟩ : ∃ i j, (g i j).2 ≠ (ofSL 1 i j).2 := by
      contrapose! n; exact Matrix.SpecialLinearGroup.ext _ _ fun i j => Prod.ext (e i j) (by rw [n, map_one])
    rw [← map_one ofSL] at e
    refine ⟨i, j, fun m k a => residue_surjective.forall.2 fun u s t r => n ?_⟩
    rw [e, ofSL_apply, toAdele_fst, ← map_mul, ← map_mul, toArch.injective.eq_iff, NumberField.RingOfIntegers.coe_injective.eq_iff] at t
    rw [← s, shallow_residue, ofSL_apply, toAdele_snd, ← sub_eq_zero, ← map_sub]
    exact toModN_eq_zero.2 (deep m k _ (residue_eq_zero.1 (by rw [sub_mul, ← t, map_sub, r, map_mul, sub_self])))
  filter_upwards [(Finset.Icc (1 : ℤ) D).eventually_all.2 fun m _ => eventually_far R ((g i j).1 * toArch (x m))] with η far B z k u e
  refine ⟨j, ⟨0, fldDeg_pos⟩, fun m b a c => le_of_not_ge fun l => H m b (a i) (u.1 i j) congr($(e).1 i j) (far m b _ ?_) ?_⟩
  · exact (norm_sub_le_dist B g k (k * u) a i j _).trans (mul_le_mul z l dist_nonneg ((size_pos B).le.trans z))
  simp only [place, Units.val_mul, ← mulVec_mulVec] at c
  refine (congrFun (mulVec_injective_of_isUnit k.isUnit c) i).trans ?_
  fin_cases j <;> simp [mulVec, dotProduct, x]

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

theorem exists_barycentre_correlation [Alphabets] (marks : Letters.HasMarks L) {S : Set G} (fin : S.Finite) (alien : ∀ g ∈ S, Alien g) :
    ∃ A ≥ 1, ∃ c > 0, ∀ (R : ℝ) (M : ℕ) [NeZero M], ∃ (d : ℕ) (X : Script W d A), ∀ (ρ : Reader W X.T X.S X.J) (r : Leg), r.cls = 0 → (1 : ℝ) ≤ r → ‖r‖ ≤ R →
      ∀ B k, size B ≤ 3 → ∃ E : X.T → L.Sub Unit, (∀ t, On ρ.Uᶜ (E t) ∧ Bdl (E t)) ∧
        8 * c ≤ 𝔼 j : Fin M, meet (ρ.cell (X.word ⟨B, r, 1, j⟩ k)) E + A * 𝔼 j : Fin M, X.unstable.count ⟨B, r, 1, j⟩ k ∧
        ∀ g ∈ S, ∀ u, down u = level g → 𝔼 j : Fin M, meet (ρ.cell (X.word ⟨B * g, r, 1, j⟩ (k * u))) E ≤
          c + A * 𝔼 j : Fin M, X.unstable.count ⟨B, r, 1, j⟩ k + A * 𝔼 j : Fin M, X.unstable.count ⟨B * g, r, 1, j⟩ (k * u) := by
  classical
  obtain ⟨A, a, c, p, H⟩ := Alphabets.out W marks
  refine ⟨_, one_le_mul_of_one_le_of_one_le a one_le_skewConst, c, p, fun R₀ M _ => ?_⟩
  let Z (ε : ℕ) := Finset.univ.image fun j : Fin M => upper (auxMu ^ ε * j.1)
  have mean ε (f : _ → ℝ) : 𝔼 γ ∈ Z ε, f γ = 𝔼 j : Fin M, f (upper (auxMu ^ ε * j.1)) := Finset.expect_image fun a _ b _ e => Fin.ext (by simpa using congr($e 0 1))
  have two := Set.finite_le_nat 1
  obtain ⟨R, le, big⟩ := ((eventually_ge_atTop R₀).and (two.eventually_all.2 fun ε _ => ((Z ε).eventually_all.2 fun γ _ => eventually_ge_atTop (size (ofSL γ))).and
    ((fin.insert 1).eventually_all.2 fun g _ => eventually_ge_atTop (3 * size (g * (dil (.mu ^ ε))⁻¹))))).exists
  obtain ⟨D, H⟩ := H R
  obtain ⟨d, foreign⟩ := ((fin.prod (two.prod two)).eventually_all.2 fun x m => eventually_foreign D R (strange (alien _ m.1) m.2.1 m.2.2)).exists
  obtain ⟨η, e, foreign⟩ := ((fin.prod (two.prod two)).eventually_all.2 foreign).exists_gt
  obtain ⟨X, H⟩ := H η e (datum.N ^ (d + 1))
  refine ⟨d, script X, fun ρ r z o top B k b => ?_⟩
  have small {ε g} (l : ε ≤ 1) (m : g ∈ insert 1 S) : size (B * g * (dil (.mu ^ ε))⁻¹) ≤ R := by
    grw [mul_assoc, size_mul_le, ← (big ε l).2 g m]; gcongr; exact (size_pos _).le
  have free (k : Stage d) : ∃ ε ≤ 1, ∃ δ, down (δ, 1) = 1 ∧ ∀ B,
      (∀ E, 𝔼 j : Fin M, meet (ρ.cell ((script X).word ⟨B, r, 1, j⟩ k)) E =
        𝔼 γ ∈ Z ε, meet (ρ.cell (X.word (.free (B * (dil (.mu ^ ε))⁻¹ * ofSL γ) r z) (k.1 * δ * reduce γ))) E) ∧
      A * 𝔼 γ ∈ Z ε, X.unstable.count (.free (B * (dil (.mu ^ ε))⁻¹ * ofSL γ) r z) (k.1 * δ * reduce γ) ≤
        A * skewConst * 𝔼 j : Fin M, (script X).unstable.count ⟨B, r, 1, j⟩ k := by
    obtain ⟨ε, l, δ, e, c⟩ := exists_free (W := W) d z (Leg.coe_one.trans_le o) k.2
    refine ⟨ε, l, δ, e, fun B => ?_⟩
    simp only [mean, mul_assoc k.1, ← fun j => cell_eq X ρ (c _ B j), ← fun j => count_eq X.unstable (c _ B j)]
    exact ⟨fun _ => trivial, mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) one_le_skewConst) (Finset.expect_nonneg fun _ _ => X.unstable_nonneg ..)⟩
  obtain ⟨ε, l, δ, e, f⟩ := free k
  have b := small l (.inl rfl); rw [mul_one] at b
  obtain ⟨E, on, own, other⟩ := H ρ r z o (top.trans le) (Z ε) _ (k.1 * δ) ⟨by simp [Z], (big ε l).1⟩ b
  refine ⟨E, on, own.trans (add_le_add ((f B).1 E).ge (f B).2), fun g m u v => ?_⟩
  obtain ⟨ε', l', δ', e', f'⟩ := free (k * u)
  refine ((f' _).1 E).trans_le ((other (Z ε') _ _ ⟨by simp [Z], (big ε' l').1⟩ (small l' (.inr m)) ?_).trans (add_le_add_three le_rfl (f B).2 (f' _).2))
  have := foreign (g, ε, ε') ⟨m, l, l'⟩ _ b (k.1 * δ) (δ⁻¹ * u.1 * δ') (show down ((δ, 1)⁻¹ * u * (δ', 1)) = _ by simp only [map_mul, map_inv, e, e', v, level_dil, inv_one])
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, Prod.fst_mul] using this

end RankTwoForms.Planes.Lines
