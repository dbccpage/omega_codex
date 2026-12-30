import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Orbits
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.RealPointsClosed
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Chains

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  [IsImaginaryQuadratic k] {H : Subgroup (G k n)} {F : G k n → ℂ}

omit [IsImaginaryQuadratic k] in
theorem mem_stab {c : Cosets H} {γ : G k n} : γ ∈ stab (global k n ⊓ real k n ⊓ H) c ↔
    γ ∈ global k n ⊓ real k n ⊓ H ∧ c.out.1 * γ * c.out.1⁻¹ ∈ Uni k n :=
  ⟨by rintro ⟨γ, h, rfl⟩; exact ⟨γ.2, smul_eq_iff.1 h⟩, fun h => ⟨⟨γ, h.1⟩, smul_eq_iff.2 h.2, rfl⟩⟩

theorem integral_eq_zero (hψ : IsChar p₀ ψ) (hF : IsWhittaker ψ F) (cont : Continuous F) {c : Cosets H}
    (h : ¬IsRelevant ψ c.out.1) : ∫ g, F (c.out.1 * g) ∂dquot (stab (global k n ⊓ real k n ⊓ H) c) (real k n) = 0 := by
  simp only [IsRelevant, not_forall] at h
  obtain ⟨u, hu, r, ne⟩ := h
  have gl : stab (global k n ⊓ real k n ⊓ H) c ≤ global k n := fun _ h => (mem_stab.1 h).1.1.1
  have := countable_of_le gl
  let N := real k n ⊓ (Uni k n).comap (MulAut.conj c.out.1).toMonoidHom
  have mem {x} : x ∈ N ↔ x ∈ real k n ∧ c.out.1 * x * c.out.1⁻¹ ∈ Uni k n := .rfl
  rw [dquot_eq gl]
  refine integral_eq_zero_of_equivariant (H := N) (isClosed_real.inter (isClosed_Uni.preimage
    (f := fun x => c.out.1 * x * c.out.1⁻¹) (by fun_prop))) (fun _ h => mem.2 ⟨(mem_stab.1 h).1.1.2, (mem_stab.1 h).2⟩)
    (fun x h => (IsClosedSub.of _ isClosed_real).isHaar.invariant x h.1) (isWeight_domain gl)
    (Continuous.measurable (by fun_prop)) (fun γ h g => ?_) (mem.2 ⟨r, by simpa [mul_assoc] using hu⟩) (norm_generic u) ne
    fun x h g => ?_
  · simpa [mul_assoc] using hF.isPeriodic hψ _
      ⟨(global k n).mul_mem ((global k n).mul_mem c.out.2.1 (gl h)) ((global k n).inv_mem c.out.2.1), (mem_stab.1 h).2⟩ (c.out.1 * g)
  · have e (g) := hF _ (mem.1 h).2 (c.out.1 * g)
    simp only [mul_assoc, inv_mul_cancel_left] at e
    rw [e, e g]
    simp only [mul_assoc, mul_inv_cancel_left, hF u hu]
    ring

theorem integral_orbitSum (hψ : IsChar p₀ ψ) (hF : IsWhittaker ψ F) (cont : Continuous F) (cpt : CompactMod (Uni k n) F) :
    ∫ g, orbitSum (MirabolicSubgroup₄ k n) F g ∂dquot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (real k n) =
      ∫ g, F g ∂dquot (global k n ⊓ (real k n ⊓ Uni k n)) (real k n) := by
  have per := hF.isPeriodic hψ
  refine (unfold_single (Γ := global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (f := fun (c : Cosets (MirabolicSubgroup₄ k n)) g => F (c.out.1 * g)) inf_le_left
    (fun c => Continuous.measurable (by fun_prop))
    (smul_out per) (tsum_lintegral_ne_top hψ Uni_le_Mir hF cont cpt) ⟦1⟧ fun c hc => integral_eq_zero hψ hF cont fun h => ?_).trans ?_
  all_goals have one : (⟦1⟧ : Cosets (MirabolicSubgroup₄ k n)).out.1 ∈ Uni k n := by simpa using cosets_eq.1 (⟦1⟧ : Cosets (MirabolicSubgroup₄ k n)).out_eq
  · obtain ⟨u, hu, r⟩ := h.exists_real hψ c.out.2
    refine hc ⟨u * c.out.1, ⟨(global k n).mul_mem hu.1 c.out.2.1, r⟩, mul_mem (Uni_le_Mir hu.2) c.out.2.2⟩ (smul_eq_iff.2 ?_)
    simpa [mul_assoc] using mul_mem one hu.2
  · have : stab (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (⟦1⟧ : Cosets (MirabolicSubgroup₄ k n)) = global k n ⊓ (real k n ⊓ Uni k n) := by
      ext γ
      rw [mem_stab, Subgroup.mul_mem_cancel_right _ (inv_mem one), Subgroup.mul_mem_cancel_left _ one]
      exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, Uni_le_Mir h.2.2⟩, h.2.2⟩⟩
    simp [this, per.out]

variable (n) in
theorem exists_integral_eq_flickerIntegral₂ (hψ : IsChar p₀ ψ) : ∃ c : ℝ, 0 < c ∧ ∀ F : G k n → ℂ, IsWhittaker ψ F → Continuous F →
    CompactMod (Uni k n) F → Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) F →
    ∫ g, F g ∂dquot (global k n ⊓ (real k n ⊓ Uni k n)) (real k n) = c * flickerIntegral₂ F := by
  have hU := unimodular_unipotent_real k n
  have hR : IsClosedSub (real k n : Set (G k n)) := .of _ isClosed_real
  have h₁ := isQuot_dquot (Γ := global k n ⊓ (real k n ⊓ Uni k n)) inf_le_left hU.toIsClosedSub fun _ h => ⟨h.2.2, h.2.1⟩
  have h₂ := hU.isQuot hR Set.inter_subset_right
  generalize dquot _ (unipotent k n ∩ _) = μ at h₁
  generalize quot (k := k) (n := n) _ _ = ν at h₂
  obtain ⟨a, ha, same⟩ := (isQuot_dquot (Γ := global k n ⊓ (real k n ⊓ Uni k n)) inf_le_left hR fun _ h => h.2.1).unique (h₁.trans h₂)
  obtain ⟨b, hb, -, iw⟩ := h₂.exists_flickerIntegral₂
  obtain ⟨C, -, hC, sub⟩ := exists_compact_real_Uni (k := k) (n := n)
  have pos : 0 < μ.real .univ := ENNReal.toReal_pos (h₁.measure_pos isOpen_univ (fun _ _ _ => rfl) ⟨1, trivial, hU.one_mem⟩).ne'
    (h₁.measure_lt_top hC fun g _ h => sub g ⟨h.2, h.1⟩).ne
  have := h₁.sfinite
  have := h₂.sfinite
  refine ⟨a * (μ.real .univ * b), by positivity, fun F hF cont cpt fix => ?_⟩
  have inv : LeftInv (unipotent k n ∩ real k n) F := fun u hu g => by rw [hF u hu.1, generic_of_real hψ hu.2, one_mul]
  have inv' : LeftInv (global k n ⊓ (real k n ⊓ Uni k n) : Subgroup (G k n)) F := fun u h => inv u ⟨h.2.2, h.2.1⟩
  have int : Integrable F (μ ∗ₘ ν) ∧ Integrable F ν := by
    obtain ⟨C, hC, sub⟩ := cpt.global
    obtain ⟨C', hC', h⟩ := exists_compact_real (Uni k n) hC
    have (g) (hg : g ∈ real k n) (ne : F g ≠ 0) := (sub g ne).elim fun u hu => h g hg u hu.1 hu.2
    exact ⟨(h₁.trans h₂).integrable cont (fun u h g => congrArg _ (inv' u h g)) hC' fun g hg ne =>
      (this g hg ne).imp fun _ h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩,
      h₂.integrable cont (fun u h g => congrArg _ (inv u h g)) hC' fun g hg ne => (this g hg ne).imp fun _ h => ⟨⟨h.1.2, h.1.1.2⟩, h.2⟩⟩
  rw [same.integral cont.measurable inv', integral_smul_nnreal_measure, integral_mconv int.1,
    integral_congr_ae (g := fun _ => ∫ g, F g ∂ν) (h₁.ae_mem.mono fun u hu => by simp only [inv u hu]), integral_const,
    iw F cont.measurable inv fix int.2]
  simp [NNReal.smul_def, mul_assoc]

end AutomorphicGLn.Family.FlickerUnfolding
