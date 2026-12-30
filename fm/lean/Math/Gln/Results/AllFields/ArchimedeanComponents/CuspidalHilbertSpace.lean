import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Decomposition
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors

set_option autoImplicit false

open NumberField Matrix
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity.Global
open SymplecticTransfer (URep)
open LocalHarmonicAnalysis (UnitaryContinuousRep ur unitaryPullback)
open LocalHarmonicAnalysis.GlobalFlathSymplectic (IsKFiniteVector₂)
open LocalHarmonicAnalysis.NumberFieldFlath (Dat KFiniteVectorSpace DL hasDerivAt_lieAction tG_eq_zero_of_mem_KA tp mem_KA' rho_mem_VK_of_mem_KU)
open AutomorphicRepresentationsGL (Cusp UnitaryMaximalCompact StandardMaximalCompactAdelic matrixExpGL tG jR jC)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero continuous_expG)
open AutomorphicRepresentation (UnitaryMatrices rt)
open RamanujanSelberg (lie GK)
open AutomorphicRepComparison.FiniteVectorDecomposition (Decomp)
open CyclicBaseChange.V.HilbertDerivativeAdmissibility (RR RR_rho_i_eq_i_rt twU)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev twist {G : Type} [Group G] [TopologicalSpace G] (A : URep G) (c : G →* ℂˣ) (h1 : ∀ g, ‖(c g : ℂ)‖ = 1)
    (hc : Continuous fun g => (c g : ℂ)) : URep G :=
  (twU (ur A) c h1 hc).toURep A.nontriv fun W h => A.irr W h.1 fun g x hx => (W.smul_mem_iff (c g).ne_zero).1 (h.2 g x hx)

theorem shift (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) (X : Matrix (Fin n) (Fin n) 𝕜) {x y : R.E}
    (h : HasDerivAt (fun t : ℝ => R.ρ (matrixExpGL X t) x) y 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => R.ρ (matrixExpGL X t) x) (R.ρ (matrixExpGL X s) y) s := by
  rw [← sub_self s] at h
  have := ((R.ρ (matrixExpGL X s)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (h.comp_sub_const s s)
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  show _ = R.ρ _ (R.ρ _ _)
  rw [← R.mul, ← expG_add, add_sub_cancel]

section transport
variable {H H' : Type} [Group H] [Group H'] (e : H ≃* H') (j : GL (Fin n) 𝕜 →* H) {V : Submodule ℂ (H' → ℂ)}

theorem rt_funLeft_comm (h : H) (φ : H' → ℂ) : rt h (LinearMap.funLeft ℂ ℂ e φ) = LinearMap.funLeft ℂ ℂ e (rt (e h) φ) :=
  funext fun g => congrArg φ (map_mul e g h)

theorem lie_comp (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H' → ℂ) :
    lie j X (LinearMap.funLeft ℂ ℂ e φ) = LinearMap.funLeft ℂ ℂ e (lie (e.toMonoidHom.comp j) X φ) := funext fun g => by
  show deriv (fun t : ℝ => φ (e (g * j (matrixExpGL X t)))) 0 = deriv (fun t : ℝ => φ (e g * e (j (matrixExpGL X t)))) 0
  simp only [map_mul]

theorem back (φ : H' → ℂ) : LinearMap.funLeft ℂ ℂ e.symm (LinearMap.funLeft ℂ ℂ e φ) = φ :=
  funext fun g => congrArg φ (e.apply_symm_apply g)

theorem spans_comp {σ : URep (GL (Fin n) 𝕜)} (h : Spans σ (e.toMonoidHom.comp j) V) :
    Spans σ j (V.map (LinearMap.funLeft ℂ ℂ e)) := by
  refine (Submodule.map_mono h).trans ?_
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨T, t, u, hu, rfl⟩, rfl⟩
  refine ⟨LinearMap.funLeft ℂ ℂ e ∘ₗ T, fun v hv => ⟨⟨_, (t v hv).1, rfl⟩, fun k hk => ?_, fun X v' a => ?_⟩, u, hu, rfl⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, rt_funLeft_comm, (t v hv).2.1 k hk]; rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, lie_comp, (t v hv).2.2 X v' a]

theorem unitarised_comp {R : UnitaryContinuousRep (GL (Fin n) 𝕜)} {i : (H' → ℂ) →ₗ[ℂ] R.E} (h : Unitarised (e.toMonoidHom.comp j) V R i) :
    Unitarised j (V.map (LinearMap.funLeft ℂ ℂ e)) R (i ∘ₗ LinearMap.funLeft ℂ ℂ e.symm) where
  ne z := h.ne (eq_bot_iff.2 fun φ hφ => by
    have : LinearMap.funLeft ℂ ℂ e φ = 0 := z.le ⟨φ, hφ, rfl⟩
    rw [Submodule.mem_bot, ← back e φ, this, map_zero])
  inj := by
    rintro _ ⟨φ, hφ, rfl⟩ z
    rw [LinearMap.comp_apply, back] at z
    rw [h.inj φ hφ z, map_zero]
  compact := by
    rintro _ ⟨φ, hφ, rfl⟩ k hk
    rw [rt_funLeft_comm, LinearMap.comp_apply, LinearMap.comp_apply, back, back]
    exact h.compact φ hφ k hk
  der := by
    rintro _ ⟨φ, hφ, rfl⟩ X y
    rw [lie_comp, LinearMap.comp_apply, LinearMap.comp_apply, back, back]
    exact h.der φ hφ X y
end transport

variable {K : Type} [Field K] [NumberField K] {π : Cusp K (Fin n)} (D : Dat π)

def Good (j : GL (Fin n) 𝕜 →* GK K n) : Prop := Continuous j ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ StandardMaximalCompactAdelic K n) ∧ ∃ A, Decomp D j A

theorem good_of {j : GL (Fin n) 𝕜 →* GK K n} (h : AutomorphicRepComparison.FiniteVectorDecomposition.Good D j) : Good D j :=
  ⟨h.1, fun k hk => by
    obtain ⟨k', a, e⟩ := h.2.1 k hk
    rw [e]
    exact mem_KA'.2 ⟨a, one_mem _⟩, h.2.2.2⟩

open RamanujanSelberg.CapelliAlongHomomorphism (cc cKU continuous_conjGL) in
theorem good_conj {j : GL (Fin n) ℂ →* GK K n} (h : Good D j) : Good D (j.comp (RamanujanSelberg.cj n)) := by
  obtain ⟨c, jK, A, hA⟩ := h
  have s : Function.Surjective (RamanujanSelberg.cj n) := fun g => ⟨_, cc g⟩
  refine ⟨c.comp (continuous_conjGL n), fun k hk => jK _ (cKU hk), unitaryPullback A (RamanujanSelberg.cj n) (continuous_conjGL n) s, fun x hx => ?_⟩
  obtain ⟨m, ι, u, e1, e2⟩ := hA x hx
  exact ⟨m, ι, fun i => ⟨(u i).1, IsKFiniteVector₂.map (π := ur A) (π' := ur (unitaryPullback A (RamanujanSelberg.cj n) (continuous_conjGL n) s)) (u i).2 LinearMap.id
      fun k hk => ⟨_, cKU hk, rfl⟩⟩, e1, fun i => ⟨fun g y => (e2 i).1 _ y, fun v => (e2 i).2
    ⟨v.1, IsKFiniteVector₂.map (π := ur (unitaryPullback A (RamanujanSelberg.cj n) (continuous_conjGL n) s)) (π' := ur A) v.2 LinearMap.id
      fun k hk => ⟨_, cKU hk, congrArg (fun g => A.ρ g v.1) (cc k).symm⟩⟩⟩⟩

theorem good : AutomorphicRepComparison.AtI fun _ _ j => Good D j :=
  ⟨fun w => good_of D (AutomorphicRepComparison.FiniteVectorDecomposition.good_jR D w), fun w => ⟨good_of D (AutomorphicRepComparison.FiniteVectorDecomposition.good_jC₂ D w), good_conj D (good_of D (AutomorphicRepComparison.FiniteVectorDecomposition.good_jC₂ D w))⟩⟩

variable (hs : D.s.re = 0) {j : GL (Fin n) 𝕜 →* GK K n} (cj : Continuous j)

def IsKFiniteIntertwiner (σ : URep (GL (Fin n) 𝕜)) (ι : σ.E →L[ℂ] D.E.E) : Prop :=
  (∀ g y, ι (σ.ρ g y) = (RR D hs j cj).ρ g (ι y)) ∧ ∀ v ∈ KFiniteVectorSpace σ, IsKFiniteVector₂ (ur D.E) (StandardMaximalCompactAdelic K n) (ι v)

theorem copies (h : Good D j) : ∃ σ : URep (GL (Fin n) 𝕜), ∀ x, IsKFiniteVector₂ (ur D.E) (StandardMaximalCompactAdelic K n) x →
    ∃ (m : ℕ) (ι : Fin m → σ.E →L[ℂ] D.E.E) (u : Fin m → KFiniteVectorSpace σ), x = ∑ i, ι i (u i).1 ∧ ∀ i, IsKFiniteIntertwiner D hs cj σ (ι i) := by
  obtain ⟨-, jK, A, hA⟩ := h
  have h1 : ∀ g, ‖(D.ch j g : ℂ)‖ = 1 := fun g => by
    rw [D.twistCharacter_val_eq_exp, Complex.norm_exp]
    simp [hs]
  have hc : Continuous fun g => (D.ch j g : ℂ) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (AutomorphicRepresentationsGL.continuous_logNormDet.comp cj)))
  have e : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y : A.E, (twist A _ h1 hc).ρ k y = A.ρ k y := fun k hk y => by
    show Complex.exp (D.s * tG (j k)) • A.ρ k y = _
    rw [tG_eq_zero_of_mem_KA (jK k hk)]
    simp
  refine ⟨twist A _ h1 hc, fun x hx => ?_⟩
  obtain ⟨m, ι, u, e1, e2⟩ := hA x hx
  refine ⟨m, ι, fun i => ⟨(u i).1, IsKFiniteVector₂.map (π := ur A) (π' := ur (twist A _ h1 hc)) (u i).2 LinearMap.id
      fun k hk => ⟨k, hk, e k hk _⟩⟩, e1, fun i => ⟨fun g y => ?_, fun v hv => (e2 i).2
    ⟨v, IsKFiniteVector₂.map (π := ur (twist A _ h1 hc)) (π' := ur A) hv LinearMap.id fun k hk => ⟨k, hk, (e k hk _).symm⟩⟩⟩⟩
  show ι i (Complex.exp (D.s * tG (j g)) • A.ρ g y) = Complex.exp (D.s * tG (j g)) • D.E.ρ (j g) (ι i y)
  rw [map_smul, (e2 i).1]

theorem lie_eq (X : Matrix (Fin n) (Fin n) 𝕜) (φ ψ : π.1)
    (h : HasDerivAt (fun t : ℝ => (RR D hs j cj).ρ (matrixExpGL X t) (D.i φ)) (D.i ψ) 0) : lie j X φ.1 = ψ.1 := funext fun g =>
  (D.hasDerivAt_pointwise (γ := fun t => j (matrixExpGL X t)) (cj.comp (continuous_expG X)) (by simp [expG_zero]) (shift (RR D hs j cj) X h) g).deriv

variable {D hs cj} {σ : URep (GL (Fin n) 𝕜)} {ι : σ.E →L[ℂ] D.E.E}

theorem IsKFiniteIntertwiner.inclusion_representative_eq (h : IsKFiniteIntertwiner D hs cj σ ι) {v} (hv : v ∈ KFiniteVectorSpace σ) : D.i (D.rp (ι v)) = ι v := D.inclusion_representative_of_kFinite tp (h.2 v hv)

theorem IsKFiniteIntertwiner.der (h : IsKFiniteIntertwiner D hs cj σ ι) (X : Matrix (Fin n) (Fin n) 𝕜) (v : KFiniteVectorSpace σ) :
    HasDerivAt (fun t : ℝ => (RR D hs j cj).ρ (matrixExpGL X t) (ι v.1)) (ι (DL σ X v).1) 0 :=
  ((ι.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_lieAction σ X v)).congr_of_eventuallyEq
    (.of_forall fun _ => (h.1 _ _).symm)

theorem IsKFiniteIntertwiner.mapTo (h : IsKFiniteIntertwiner D hs cj σ ι) (hf : finite σ = (KFiniteVectorSpace σ : Set σ.E)) :
    MapTo σ j (AutomorphicRepComparison.fin π) (π.1.subtype ∘ₗ D.rp ∘ₗ ι.toLinearMap) := fun u hu => by
  replace hu : u ∈ KFiniteVectorSpace σ := hf.le hu
  refine ⟨Submodule.subset_span ((D.fin_iff (D.rp (ι u))).2 ?_), fun k hk => ?_, fun X u' a => ?_⟩
  · rw [h.inclusion_representative_eq hu]
    exact h.2 u hu
  · refine congrArg Subtype.val (D.inj (a₁ := D.rp (ι (σ.ρ k u))) (a₂ := ⟨_, π.rinv (j k) _ (D.rp (ι u)).2⟩) ?_)
    rw [← RR_rho_i_eq_i_rt D hs j cj, h.inclusion_representative_eq hu, ← h.1]
    exact h.inclusion_representative_eq (rho_mem_VK_of_mem_KU σ ((Matrix.mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm).1 hk) hu)
  · obtain rfl : u' = (DL σ X ⟨u, hu⟩).1 := HasDerivAt.unique a (hasDerivAt_lieAction σ X ⟨u, hu⟩)
    refine (lie_eq D hs cj X (D.rp (ι u)) (D.rp (ι (DL σ X ⟨u, hu⟩).1)) ?_).symm
    rw [h.inclusion_representative_eq hu, h.inclusion_representative_eq (DL σ X ⟨u, hu⟩).2]
    exact h.der X ⟨u, hu⟩

variable (D hs)

include hs in
theorem spans (b : St_bridge) (hn : 0 < n) (h : Good D j) : ∃ σ, Spans σ j (AutomorphicRepComparison.fin π) := by
  obtain ⟨σ, hσ⟩ := copies D hs h.1 h
  have hf := (b 𝕜 n hn σ).1
  refine ⟨σ, Submodule.span_le.2 fun φ hφ => ?_⟩
  obtain ⟨m, ι, u, e, c⟩ := hσ _ ((D.fin_iff ⟨φ, hφ.1⟩).1 hφ)
  have : φ = ∑ i, (D.rp (ι i (u i).1)).1 := by rw [← Submodule.coe_sum, ← map_sum, ← e, D.rp_i_eq_self]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, (c i).mapTo hf, _, hf.ge (u i).2, rfl⟩

theorem unitarised (hn : 0 < n) (h : Good D j) {i : (GK K n → ℂ) →ₗ[ℂ] D.E.E} (hi : ∀ φ : π.1, i φ.1 = D.i φ) :
    Unitarised j (AutomorphicRepComparison.fin π) (RR D hs j h.1) i := by
  obtain ⟨u1, -, u2, -⟩ := AutomorphicRepComparison.u1 K n hn π
  refine ⟨u2, fun φ hφ z => ?_, fun φ hφ k _ => ?_, fun φ hφ X y => ?_⟩ <;> replace hφ : φ ∈ π.fin := u1.le hφ
  · exact congrArg Subtype.val (D.inj (((hi ⟨φ, hφ.1⟩).symm.trans z).trans (map_zero _).symm))
  · rw [hi ⟨φ, hφ.1⟩, RR_rho_i_eq_i_rt, ← hi]
    rfl
  · obtain ⟨σ, hσ⟩ := copies D hs h.1 h
    obtain ⟨m, ι, u, e, c⟩ := hσ _ ((D.fin_iff ⟨φ, hφ.1⟩).1 hφ)
    have d : HasDerivAt (fun t : ℝ => (RR D hs j h.1).ρ (matrixExpGL X t) (D.i ⟨φ, hφ.1⟩))
        (D.i (∑ a, D.rp (ι a (DL σ X (u a)).1))) 0 := by
      rw [e, map_sum, Finset.sum_congr rfl fun a _ => (c a).inclusion_representative_eq (DL σ X (u a)).2]
      exact (HasDerivAt.fun_sum fun a _ => (c a).der X (u a)).congr_of_eventuallyEq (.of_forall fun _ => map_sum _ _ _)
    rw [lie_eq D hs h.1 X ⟨φ, hφ.1⟩ _ d, hi, hi ⟨φ, hφ.1⟩]
    exact ((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d

end MainClauses.ArithmeticGeometry.Infinity.Global
