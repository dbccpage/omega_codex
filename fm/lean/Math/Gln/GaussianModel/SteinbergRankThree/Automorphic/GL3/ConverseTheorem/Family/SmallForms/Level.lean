import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms.Spectrum
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms.Sobolev
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize

noncomputable section
namespace AutomorphicGLn.Family.Small
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MeasureTheory MvPolynomial Real

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {r : ℕ}
  {e : Place k →₀ ℕ} {φ : G k r → ℂ}

theorem divides_levelNorm (e : Place k →₀ ℕ) (v) : Divides v (e v) (levelNorm e : Adele k) := by
  simpa [levelNorm] using divides_principal_iff.2 (Ideal.le_of_dvd (pow_dvd_levelIdeal e v) (Ideal.absNorm_mem _))

theorem exists_level {t : (Adele k)ˣ} (h : IsInt t.1) :
    ∃ e : Place k →₀ ℕ, (∀ v, Valued.v (t.1.2 v) = WithZero.exp (-e v : ℤ)) ∧ levelNorm e = ‖t.1.2‖⁻¹ := by
  have nn (v) : ((ideleOrd t v).toNat : ℤ) = ideleOrd t v := Int.toNat_of_nonneg <| by
    have := h v
    rwa [val_eq_ideleOrd, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos] at this
  refine ⟨(ideleOrd t).mapRange Int.toNat rfl, fun v => by rw [val_eq_ideleOrd, Finsupp.mapRange_apply, nn], ?_⟩
  rw [levelNorm_eq, finNorm_eq_prod, Finsupp.prod_mapRange_index (by simp), Finsupp.prod, Finsupp.prod, Nat.cast_prod,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [zpow_neg, inv_inv, Nat.cast_pow, ← zpow_natCast, nn]

theorem level_eq_zero {v : Place k} (h : levelNorm e < below v) : e v = 0 := by
  by_contra ne
  exact h.not_ge (Nat.le_of_dvd (levelNorm_pos e) ((Nat.minFac_dvd _).trans
    (map_dvd Ideal.absNorm ((dvd_pow_self _ ne).trans (pow_dvd_levelIdeal e v)))))

theorem principalCongruenceAdelic_subset (e : Place k →₀ ℕ) : (PrincipalCongruenceAdelic k r (levelNorm e) : Set (G k r)) ⊆ congruence r .univ e := by
  rintro g ⟨inf, ord, mul⟩
  refine ⟨?_, fun v => ⟨ord v, fun i j => (mul i j v).trans (divides_levelNorm e v)⟩⟩
  rintro (_ | v) h
  · simpa [agree_none_iff] using inf
  · simp at h

theorem hasLevel_act (h : HasLevel e φ) {b : Poly k} (hb : ∀ x ∈ b.vars, e x.1 = 0) : HasLevel e (act b φ) := by
  classical
  suffices ∀ s : Finset (Power k), s ⊆ b.vars → ∀ a ∈ Cong k r .univ e, (∀ x ∈ b.vars, x ∉ s → Agree a 1 (some x.1)) →
      ∀ g, act b φ (g * a) = act b φ g from fun a ha => this _ subset_rfl a ha (by tauto)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ a ha ag g
    have := act_right b φ fun x hx => ag x hx (by simp)
    rw [show right a φ = φ from funext (h a ha)] at this
    exact (congrFun this g).symm
  | insert x s _ ih =>
    intro sub a ha ag g
    obtain ⟨hx, sub⟩ := Finset.insert_subset_iff.1 sub
    have fix : Fixed (congruence r {x.1} 0) φ := fun a ha => h a (Cong_mono (Set.subset_univ {x.1}) (e := 0) (by simp [hb x hx]) ha)
    rw [← part_mul_part_compl {some x.1} a, ← mul_assoc, ih sub _ (part_mem_Cong _ ha)]
    · exact fixed_act fix b _ (mem_Cong_single.2 ⟨part_mem_At _ _, (ha.2 _).1.of_agree (agree_part (Set.mem_singleton _) a)⟩) g
    · intro y hy out
      by_cases eq : y.1 = x.1
      · exact agree_part_one (by simp [eq]) a
      · exact (agree_part (by simp [eq]) a).trans (ag y hy (by grind))

theorem mem_heightLE_of_isInt {a : G k r} (inf : infPart a = 1) (int : ∀ i j, IsInt (a i j)) : a ∈ heightLE k r (absDet a)⁻¹ := by
  let O : Subring (Adele k) := ⟨⟨⟨⟨{x | IsInt x}, IsInt.mul⟩, isInt_one⟩, IsInt.add, isInt_zero⟩, IsInt.neg⟩
  let a' : Matrix (Fin r) (Fin r) O := .of fun i j => ⟨a i j, int i j⟩
  have eq : a.1 = O.subtype.mapMatrix a' := rfl
  obtain ⟨e, val, nm⟩ := exists_level (t := a.det) (show IsInt a.1.det by rw [eq, ← RingHom.map_det]; exact a'.det.2)
  have abs : (absDet a)⁻¹ = levelNorm e := by
    have : a.1.det.1 = (infPart a).1.det := (RingHom.fst _ _).map_det a.1
    simp [nm, absDet, this, inf]
  have le {a : G k r} (inf : infPart a = 1) (i j) : ‖(a i j).1‖ ≤ levelNorm e := by
    rw [← infPart_apply, inf]
    by_cases h : i = j <;> simp [h, Nat.one_le_iff_ne_zero, (levelNorm_pos e).ne']
  rw [abs]
  refine ⟨_, levelNorm_pos e, le_rfl, fun i j => ⟨(isInt_natCast _).mul (int i j), fun v => ?_, le inf i j, le (by simp [inf]) i j⟩⟩
  have adj : a.1.det • a⁻¹.1 = a.1.adjugate := by
    rw [← smul_one_mul, ← Matrix.adjugate_mul, mul_assoc, Units.mul_inv, mul_one]
  have : IsInt ((a.1.det • a⁻¹.1) i j) := by rw [adj, eq, ← RingHom.map_adjugate]; exact (a'.adjugate i j).2
  refine le_trans ?_ (this v)
  exact (Valued.v.map_mul ((levelNorm e : Adele k).2 v) ((a⁻¹.1 i j).2 v)).trans_le
    ((mul_le_mul_left ((divides_levelNorm e v).trans (val v).ge) _).trans (Valued.v.map_mul _ _).ge)

theorem support_act (hr : 1 ≤ r) {y : ℝ} (sub : φ.support ⊆ low k r (exp y)) {b : Poly k} (hb : HasDegreeLE y b) :
    (act b φ).support ⊆ low k r (r * (exp y * exp y)) := by
  obtain ⟨S, c, eq, mem, bound⟩ := act_eq_sum r b
  intro g hg
  obtain ⟨a, ha, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (eq φ g ▸ hg : ∑ a ∈ S, c a * φ (g * a⁻¹) ≠ 0)
  obtain ⟨γ, hγ, H⟩ := sub (right_ne_zero_of_mul ne)
  have := mem_heightLE_of_isInt (by simpa [agree_none_iff] using (mem a ha).1 none (by simp)) (mem a ha).2
  exact ⟨γ, hγ, by simpa [mul_assoc] using
    mul_mem_heightLE hr H (heightLE_mono (inv_le_of_inv_le₀ (exp_pos y) (exp_neg y ▸ ((bound y hb).2 a ha).1)) this)⟩

theorem norm_act_le [IsImaginaryQuadratic k] (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hr : 1 ≤ r) {θ a c : ℝ}
    (hθ : 0 < θ) (ha : 0 ≤ a) (hc : 0 ≤ c) : ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ (φ : G k r → ℂ) (e) (R : ℝ),
    IsSmooth φ → HasLevel e φ → LeftInv (global k r) φ → φ.support ⊆ low k r (exp (a * D)) →
    1 ≤ R → levelNorm e * R ^ 2 ≤ exp (12 * θ * D) → (∀ l ≤ d, Tame l (R ^ l * exp (a * D)) φ) →
    ∀ b : Poly k, (∀ x ∈ b.vars, e x.1 = 0) → HasDegreeLE (a * D) b → mass b ≤ 1 →
    (∀ τ ∈ Adelic.spectrum F V r e, (∀ x ∈ τ, F.conductor x.1 ≤ exp (16 * θ * D) ^ r) →
      ‖eval (powerSums (params F τ)) b‖ ≤ exp (-d * D)) → ∀ h, ‖act b φ h‖ ≤ exp (-c * D) := by
  obtain ⟨a', ha'⟩ : ∃ a', a' = (2 * r + 2) * a + 12 * θ + 1 := ⟨_, rfl⟩
  obtain ⟨c', sob⟩ := norm_le_of_eLpNorm_le k hr (a := a') (by rw [ha']; positivity) hc
  obtain ⟨n, hn⟩ := exists_nat_ge (((2 * r + 2) * a + c' + 2) / θ)
  rw [div_le_iff₀ hθ] at hn
  obtain ⟨C, C0, L2⟩ := eLpNorm_act_le hF hV hr n
  obtain ⟨d, hd, hd'⟩ := ((eventually_gt_atTop (r * n)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (a + c' + 1))).exists
  refine ⟨d, ?_⟩
  filter_upwards [sob, eventually_ge_atTop 0, tendsto_exp_atTop.eventually_ge_atTop r, tendsto_exp_atTop.eventually_ge_atTop C,
    tendsto_exp_atTop.eventually_ge_atTop 2, (tendsto_exp_mul hθ).eventually_ge_atTop (2 + 2 * r)]
    with D sob D0 Dr DC D2 Dθ φ e R sm lev aut sub R1 small tame b vars deg mass ignore h
  by_cases zero : act b φ h = 0
  · simp [zero, exp_nonneg]
  have aD := mul_nonneg ha D0
  have θD := mul_nonneg hθ.le D0
  have raD := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) aD
  have e1 : (1 : ℝ) ≤ levelNorm e := by exact_mod_cast levelNorm_pos e
  have eR : R ≤ exp (12 * θ * D) := by nlinarith
  have eN : levelNorm e ≤ exp (12 * θ * D) := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ R1)).trans small
  have sub' : (φ ∘ invTranspose₃).support ⊆ low k r (exp (a' * D)) := fun g hg =>
    low_mono (X := exp (a * D)) (exp_le_exp.2 (by rw [ha']; linarith)) (by simpa using invTranspose_mem_low (sub hg))
  have mem := invTranspose_mem_low (low_mono (Y := exp (a' * D)) (by grw [Dr, ← exp_add, ← exp_add, exp_le_exp, ha']; linarith)
    (support_act hr sub deg zero))
  refine le_of_eq_of_le (by simp) (sob (act b φ ∘ invTranspose₃) _ (levelNorm_pos e).ne' (eN.trans (exp_le_exp.2 (by rw [ha']; linarith)))
    (isSmooth_comp_invTranspose (isSmooth_act sm b)) (fun x hx => fixed_comp_invTranspose (hasLevel_act lev vars) x (principalCongruenceAdelic_subset e hx))
    (fun γ hγ g => ?_) (tame_comp_invTranspose (((tame 1 (by omega)).act sm deg).mono le_rfl ?_)) ?_ _ mem)
  · simp only [Function.comp, map_mul, ← act_left, aut _ (invTranspose_mem_global hγ)]
  · calc _ ≤ 1 * exp ((2 * r + 1) * (a * D)) * (exp (12 * θ * D) ^ 1 * exp (a * D)) := by gcongr
      _ ≤ _ := by simp only [one_mul, pow_one, ← exp_add, exp_le_exp, ha']; linarith
  refine (L2 φ e _ (exp (a * D)) R (exp (θ * D)) (exp (-d * D)) (exp ((2 * r + 1) * (a * D))) b sm lev
    (fun γ hγ g => by simp only [Function.comp, map_mul, aut _ (invTranspose_mem_global hγ)])
    ⟨_, isCompact_heightLE k r _, fun g hg => sub' hg⟩ (isClosed_low _) sub' R1 (one_le_exp θD) (exp_nonneg _) (exp_nonneg _)
    (fun l hl => tame l (by omega)) vars fun τ hτ => ⟨?_, fun H => ignore τ hτ fun x hx => (H x hx).trans ?_⟩).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  · exact (norm_eval_le (by positivity) (norm_powerSums_le hF hτ) deg).trans (mul_le_of_le_one_left (exp_nonneg _) mass)
  · gcongr
    calc _ = levelNorm e * R ^ 2 * ((2 + 2 * r) * exp (θ * D)) ^ 2 := by ring
      _ ≤ exp (12 * θ * D) * (exp (θ * D) * exp (θ * D)) ^ 2 := by gcongr
      _ = _ := by simp only [sq, ← exp_add]; ring_nf
  · have h1 := mul_le_mul_of_nonneg_right hd' D0
    have h2 := mul_le_mul_of_nonneg_right hn D0
    calc _ ≤ exp (-(c' + 1) * D) + exp (-(c' + 1) * D) := by
          grw [DC]
          apply add_le_add <;> simp only [← exp_nat_mul, ← exp_add, ← exp_sub, exp_le_exp] <;> linarith
      _ ≤ exp D * exp (-(c' + 1) * D) := by rw [← two_mul]; gcongr
      _ = _ := by rw [← exp_add]; ring_nf

end AutomorphicGLn.Family.Small
