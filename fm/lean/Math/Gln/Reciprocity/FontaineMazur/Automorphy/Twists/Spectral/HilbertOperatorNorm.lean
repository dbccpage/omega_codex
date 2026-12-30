import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ZetaIntegralTheorems

open NumberField MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Twists

theorem norm_le_of_multiples {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (ρ : ι → X ≃ₗᵢ[ℂ] X) {f f₀ : X} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ Z : Submodule ℂ X, (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) → Zᗮ ≠ ⊥ →
      ∃ V ≤ Zᗮ, V ≠ ⊥ ∧ (∀ g, ∀ x ∈ V, ρ g x ∈ V) ∧ ∃ c : ℂ, ‖c‖ ≤ η ∧ f - c • f₀ ∈ Vᗮ) : ‖f‖ ≤ η * ‖f₀‖ := by
  let S : Set (Submodule ℂ X) := {Z | ∀ x ∈ Z, (∀ g, ρ g x ∈ Z) ∧ ∃ y ∈ Z, ‖y‖ ≤ η * ‖x‖ ∧ ⟪x, f⟫_ℂ = ⟪y, f₀⟫_ℂ}
  obtain ⟨Z, -, hZ⟩ := zorn_le_nonempty₀ S (fun c hc chain Y hY => ⟨sSup c, fun x hx => by
    obtain ⟨Z, mem, hx⟩ := (Submodule.mem_sSup_of_directed ⟨Y, hY⟩ chain.directedOn).1 hx
    obtain ⟨inv, y, hy, k⟩ := hc mem x hx
    exact ⟨fun g => le_sSup mem (inv g), y, le_sSup mem hy, k⟩, fun _ => le_sSup⟩) ⊥ (by simp [S])
  have dense : Zᗮ = ⊥ := by
    by_contra ne
    obtain ⟨V, le, V0, inv, c, hc, orth⟩ := h Z (fun g x hx => (hZ.1 x hx).1 g) ne
    have sq {x y} (hx : x ∈ Z) (hy : y ∈ V) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y (le hy x hx)
    refine V0 (eq_bot_iff.2 ((le_inf (le_sup_right.trans (hZ.2 (y := Z ⊔ V) ?_ le_sup_left)) le).trans
      Z.inf_orthogonal_eq_bot.le))
    intro _ mem
    obtain ⟨x, hx, v, hv, rfl⟩ := Submodule.mem_sup.1 mem
    obtain ⟨k, y, hy, small, eq⟩ := hZ.1 x hx
    refine ⟨fun g => map_add (ρ g) x v ▸ Submodule.add_mem_sup (k g) (inv g v hv), y + conj c • v,
      Submodule.add_mem_sup hy (V.smul_mem _ hv), le_of_sq_le_sq ?_ (by positivity), ?_⟩
    · grw [mul_pow, sq hx hv, sq hy (V.smul_mem _ hv), norm_smul, Complex.norm_conj, hc, small]
      linarith
    · have := orth v hv
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at this
      rw [inner_add_left, inner_add_left, inner_smul_left, Complex.conj_conj, eq, this]
  have mem : f ∈ closure (Z : Set X) := Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 dense) f
  have le : ‖⟪f, f⟫_ℂ‖ ≤ η * ‖f‖ * ‖f₀‖ := closure_minimal (t := {x | ‖⟪x, f⟫_ℂ‖ ≤ η * ‖x‖ * ‖f₀‖}) (fun x hx => by
    obtain ⟨-, y, -, small, eq⟩ := hZ.1 x hx
    grw [Set.mem_setOf_eq, eq, norm_inner_le_norm, small]) (isClosed_le (by fun_prop) (by fun_prop)) mem
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at le
  nlinarith [mul_nonneg hη (norm_nonneg f₀)]

open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N in
theorem eLpNorm_le_of_cuspRep {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H} {𝒩 : Set (Subgroup H)}
    (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) (hf : μ D < ⊤)
    (hs : Smoother Γ 𝒩 μ D) {f f₀ : H → ℂ} (cusp : f ∈ C2 Γ 𝒩 μ D) (cusp₀ : f₀ ∈ C2 Γ 𝒩 μ D) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ σ, CuspRep Γ 𝒩 μ D σ → ∃ c : ℂ, ‖c‖ ≤ η ∧ ∀ φ ∈ σ, ∫ g in D, (f - c • f₀) g * conj (φ g) ∂μ = 0) :
    eLpNorm f 2 (μ.restrict D) ≤ ENNReal.ofReal η * eLpNorm f₀ 2 (μ.restrict D) := by
  have all := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have le : ‖jH all ⟨f, cusp⟩‖ ≤ η * ‖jH all ⟨f₀, cusp₀⟩‖ := by
    refine norm_le_of_multiples (lTwoClosureRep all hD).ρ hη fun Z inv ne => ?_
    obtain ⟨V, le, hV, rep⟩ := exists_cusp all hD hΓ hf hs (Z := Zᗮ) ⟨Z.isClosed_orthogonal, fun g x hx y hy => by
      rw [← hx _ (inv g⁻¹ y hy), ← ((lTwoClosureRep all hD).ρ g).inner_map_map _ x]; simp⟩ ne
    obtain ⟨c, hc, orth⟩ := h _ rep
    refine ⟨V, le, hV.2.1, hV.1.2, c, hc, ?_⟩
    rw [← map_smul, ← map_sub, ← fwd_back all hD hΓ hV.1, fwd, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    rintro _ ⟨φ, hφ, rfl⟩
    rw [inner_hilbertEmbedding, ← orth φ hφ]
    exact integral_congr_ae ((jH_ae_eq_restrict all φ).mono fun y hy => by simp only [hy]; rfl)
  rw [norm_hilbertEmbedding, norm_hilbertEmbedding] at le
  rw [← ENNReal.ofReal_toReal cusp.2.2.1.eLpNorm_ne_top, ← ENNReal.ofReal_toReal cusp₀.2.2.1.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hη]
  exact ENNReal.ofReal_le_ofReal le

open UnitaryLift in
theorem eLpNorm_le_of_eigenvalues {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E r}
    (hU : Unr E) (glob : UnitaryWhittaker.Glob ψ m) {f f₀ : AdelicOddUnitary E r → ℂ} (cusp : f ∈ SymplecticTransfer.C2 (ΓG E r) (𝒩G E r) m.μ m.D)
    (cusp₀ : f₀ ∈ SymplecticTransfer.C2 (ΓG E r) (𝒩G E r) m.μ m.D) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ σ, IsCusp m σ → ∃ c : ℂ, ‖c‖ ≤ η ∧ ∀ φ, UnitaryWhittaker.SmV m σ φ →
      ∫ g in m.D, f g * φ g ∂m.μ = c * ∫ g in m.D, f₀ g * φ g ∂m.μ) :
    eLpNorm f 2 (m.μ.restrict m.D) ≤ ENNReal.ofReal η * eLpNorm f₀ 2 (m.μ.restrict m.D) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hΓ, h𝒩, -⟩, -, -, smooth, -⟩ := glob
  obtain ⟨-, countable, finite, meas, -⟩ := UnitaryWhittaker.tMeas' E _ _ (UnitaryWhittaker.unitaryDatumG E r) hU
  obtain ⟨right, -, vol⟩ := meas m.μ m.haar
  have smoother := ((UnitaryWhittaker.tDec' E _ _ (UnitaryWhittaker.unitaryDatumG E r) hU m.μ m.haar).2.2.2 m.D (hΓ ▸ m.fd)).1
  rw [← hΓ] at countable finite vol smoother
  have := m.haar
  refine eLpNorm_le_of_cuspRep m.fd finite (vol _ m.fd) (h𝒩 ▸ smoother) cusp cusp₀ hη fun σ hσ => ?_
  have hσ' := SymplecticTransfer.AbstractUnfolding.cuspRep_cj hσ
  obtain ⟨c, hc, eq⟩ := h _ hσ'
  refine ⟨c, hc, fun φ hφ => ?_⟩
  have mem : star φ ∈ SymplecticTransfer.AbstractUnfolding.cj σ := by simpa [SymplecticTransfer.AbstractUnfolding.mem_conjSubmodule₃] using hφ
  refine SymplecticTransfer.AbstractUnfolding.pair_dense (φ := star φ) (cusp.2.2.1.sub (cusp₀.2.2.1.const_smul c)) (hσ'.1.1 mem).2.2.1 fun ε hε => ?_
  obtain ⟨φ', sm, near, -⟩ := (smooth _ hσ').2.2.1 _ mem ∅ isCompact_empty ε hε
  have sq := (hσ'.1.1 sm.1).2.2.1
  have i : Integrable (fun g => f g * φ' g) (m.μ.restrict m.D) := cusp.2.2.1.integrable_mul sq
  have i₀ : Integrable (fun g => f₀ g * φ' g) (m.μ.restrict m.D) := cusp₀.2.2.1.integrable_mul sq
  refine ⟨φ', sq, near, ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
  rw [integral_sub i (i₀.const_mul c), integral_const_mul, eq φ' sm, sub_self]

end FontaineMazurTheory.Automorphy.Twists
