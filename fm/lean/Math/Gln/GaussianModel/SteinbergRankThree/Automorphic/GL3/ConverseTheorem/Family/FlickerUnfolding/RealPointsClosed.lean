import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  [IsImaginaryQuadratic k]

set_option maxHeartbeats 800000 in
variable (k) in
theorem exists_conj : ∃ σ : Adele k →+* Adele k, Continuous σ ∧ (∀ x, σ x = x ↔ x ∈ realAdeles k) ∧
    ∀ a, ∃ b, principal k b = σ (principal k a) := by
  obtain ⟨m, t, h⟩ := exists_int_coords (intGen k * intGen k)
  set ω := principal k (intGen k) with hω
  have sq : ω * ω = m + t * ω := by simpa using congrArg (fun a : NumberField.RingOfIntegers k => principal k a) h
  let σ (x : Adele k) : Adele k := (coords k x).1 + (coords k x).2 * (t - ω)
  have ap (a b : realAdeles k) : σ (a + b * ω) = a + b * (t - ω) := by
    simp only [σ, hω, ← coords_symm_apply (a, b), ContinuousLinearEquiv.apply_symm_apply]
  have ap' (a b : realAdeles k) {x} (h : x = a + b * ω) : σ x = a + b * (t - ω) := h ▸ ap a b
  have ex (x : Adele k) : ∃ a b : realAdeles k, x = a + b * ω :=
    ⟨_, _, ((coords k).symm_apply_apply x).symm.trans (coords_symm_apply _)⟩
  have fix (a : realAdeles k) : σ a = a := by simpa using ap a 0
  have cont : Continuous σ := by fun_prop
  clear_value σ ω
  refine ⟨⟨⟨⟨σ, fix 1⟩, fun x y => ?_⟩, fix 0, fun x y => ?_⟩, cont, fun x => ⟨fun h => ?_, fun h => fix ⟨x, h⟩⟩,
    fun a => ?_⟩
  · obtain ⟨⟨a, b, rfl⟩, c, d, rfl⟩ := And.intro (ex x) (ex y)
    change σ _ = σ _ * σ _
    rw [ap, ap, ap' (a * c + b * d * m) (a * d + b * c + b * d * t) (by push_cast; linear_combination b.1 * d.1 * sq)]
    push_cast
    linear_combination -(b.1 * d.1) * sq
  · obtain ⟨⟨a, b, rfl⟩, c, d, rfl⟩ := And.intro (ex x) (ex y)
    change σ _ = σ _ + σ _
    rw [ap, ap, ap' (a + c) (b + d) (by push_cast; ring)]
    push_cast
    ring
  · obtain ⟨a, b, rfl⟩ := ex x
    have h := (ap a b).symm.trans h
    have ne : (t - 2 * (intGen k : k) : k) ≠ 0 := fun h => (im_intGen_pos k).ne' (by
      simpa [map_ofNat] using congrArg (fun x => (emb k x).im) h)
    have : b.1 = 0 := (ne.isUnit.map (principal k)).mul_left_eq_zero.1 (by
      rw [map_sub, map_mul, map_intCast, map_ofNat, ← hω]; linear_combination h)
    rw [this, zero_mul, add_zero]
    exact a.2
  · obtain ⟨x, y, rfl⟩ := exists_rat_coords a
    refine ⟨x + y * (t - (intGen k : k)), ?_⟩
    refine Eq.trans ?_ (ap' ⟨_, ratCast_mem_realAdeles x⟩ ⟨_, ratCast_mem_realAdeles y⟩ ?_).symm <;> simp [hω]

theorem exists_compact_real (H : Subgroup (G k n)) {C : Set (G k n)} (hC : IsCompact C) : ∃ C', IsCompact C' ∧
    ∀ g ∈ real k n, ∀ a ∈ global k n ⊓ H, a * g ∈ C → ∃ γ ∈ global k n ⊓ real k n ⊓ H, γ * g ∈ C' := by
  obtain ⟨σ, cont, fix, glob⟩ := exists_conj k
  let θ : G k n →* G k n := Matrix.GeneralLinearGroup.map σ
  have cθ : Continuous θ := Units.continuous_map (continuous_id.matrix_map cont)
  have fθ (g) : θ g = g ↔ g ∈ real k n := by
    simp only [mem_real_iff, ← fix, Matrix.GeneralLinearGroup.ext_iff]
    rfl
  let s (a : G k n) := a * (θ a)⁻¹
  let rep := Function.invFunOn s (global k n ⊓ H : Subgroup (G k n))
  have fin := finite_global_inter (hC.image (f := s) (by fun_prop))
  refine ⟨_, fin.isCompact_biUnion fun x _ => hC.image (continuous_const_mul (rep x)⁻¹), fun g hg a ha h => ?_⟩
  obtain ⟨mem, eq⟩ : rep (s a) ∈ global k n ⊓ H ∧ s (rep (s a)) = s a := Function.invFunOn_pos (s := (global k n ⊓ H : Subgroup (G k n))) ⟨a, ha, rfl⟩
  have hγ := mul_mem (inv_mem mem) ha
  refine ⟨(rep (s a))⁻¹ * a, ⟨⟨hγ.1, (fθ _).1 ?_⟩, hγ.2⟩, Set.mem_biUnion (x := s a) ⟨?_, a * g, h, ?_⟩ ⟨a * g, h, (mul_assoc ..).symm⟩⟩
  · generalize rep (s a) = b at eq
    simpa [s, mul_assoc] using congrArg (b⁻¹ * · * θ a) eq
  · refine mul_mem ha.1 (inv_mem (mem_global_iff.2 fun i j => ?_))
    obtain ⟨x, hx⟩ := mem_global_iff.1 ha.1 i j
    exact (glob x).imp fun _ h => h.trans (congrArg σ hx)
  · simp [s, (fθ g).2 hg, mul_assoc]

theorem tsum_lintegral_ne_top (hψ : IsChar p₀ ψ) {H : Subgroup (G k n)} (le : Uni k n ≤ H) {F : G k n → ℂ} (hF : IsWhittaker ψ F)
    (cont : Continuous F) (cpt : CompactMod (Uni k n) F) :
    ∑' c : Cosets H, ∫⁻ g, ‖F (c.out.1 * g)‖ₑ ∂dquot (global k n ⊓ real k n ⊓ H) (real k n) ≠ ∞ := by
  let F' (g : G k n) : ℂ := ‖F g‖
  have cpt' : CompactMod (Uni k n) F' := by simpa [CompactMod, F'] using cpt
  have per : IsPeriodic F' := fun u hu g => by simp only [F', hF.isPeriodic hψ u hu g]
  obtain ⟨C, hC, sub⟩ := cpt'.global
  obtain ⟨C', hC', h⟩ := exists_compact_real H hC
  have := (isQuot_dquot (Γ := global k n ⊓ real k n ⊓ H) (fun _ h => h.1.1) (.of _ isClosed_real) fun _ h => h.1.2).integrable
    (continuous_orbitSum H cpt' (by fun_prop)) (fun γ hγ g => congrArg _ (orbitSum_mul per ⟨hγ.1.1, hγ.2⟩ g)) hC' fun g hg ne => by
      obtain ⟨c, hc⟩ : ∃ c : Cosets H, F' (c.out.1 * g) ≠ 0 := by
        contrapose! ne
        simp [orbitSum, ne]
      obtain ⟨u, hu, mem⟩ := sub _ hc
      exact h g hg (u * c.out.1) (mul_mem ⟨hu.1, le hu.2⟩ c.out.2) (by rwa [mul_assoc])
  rw [← lintegral_tsum fun c => (Continuous.measurable (by fun_prop)).aemeasurable]
  refine ne_of_eq_of_ne (lintegral_congr fun g => ?_) this.2.ne
  simp only [orbitSum, F', ← Complex.ofReal_tsum, ← ofReal_norm]
  rw [Complex.norm_of_nonneg (by positivity), ENNReal.ofReal_tsum_of_nonneg (by simp) (summable_cosets H cpt g).norm]

end AutomorphicGLn.Family.FlickerUnfolding
