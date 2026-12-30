import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DiagonalScaling
def scale₃ {σ R : Type} [CommRing R] (d : σ → Rˣ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => C (d i : R) * X i

theorem diagonalScaling_diagonalScaling {σ R : Type} [CommRing R] (d d' : σ → Rˣ) (t : MvPolynomial σ R) :
    scale₃ d (scale₃ d' t) = scale₃ (d * d') t := by
  have : (scale₃ d).comp (scale₃ d') = scale₃ (d * d') := by
    apply MvPolynomial.algHom_ext; intro i
    simp [scale₃]; ring
  exact congrArg (fun f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R => f t) this

theorem diagonalScaling_one {σ R : Type} [CommRing R] (t : MvPolynomial σ R) : scale₃ (1 : σ → Rˣ) t = t := by
  have : scale₃ (1 : σ → Rˣ) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [scale₃]
  rw [this]; rfl

theorem vars_scale_subset {σ R : Type} [CommRing R] (d : σ → Rˣ) (t : MvPolynomial σ R) : (scale₃ d t).vars ⊆ t.vars := by
  intro v hv
  have h1 := vars_bind₁ (fun i => C (d i : R) * X i) t (by rw [← aeval_eq_bind₁]; exact hv)
  rw [Finset.mem_biUnion] at h1
  obtain ⟨i, hi, hv'⟩ := h1
  have h2 := vars_mul (C (d i : R)) (X i) hv'
  rw [vars_C, Finset.empty_union] at h2
  have h3 : v = i := by
    by_contra hne
    have : (X i : MvPolynomial σ R).vars ⊆ {i} := by
      intro u hu; rw [vars_def] at hu
      simpa using Multiset.mem_of_le (degrees_X' i) (Multiset.mem_toFinset.1 hu)
    exact hne (Finset.mem_singleton.1 (this h2))
  exact h3 ▸ hi

theorem vars_scale_eq {σ R : Type} [CommRing R] (d : σ → Rˣ) (t : MvPolynomial σ R) : (scale₃ d t).vars = t.vars := by
  apply le_antisymm (vars_scale_subset d t)
  have := vars_scale_subset d⁻¹ (scale₃ d t)
  rwa [diagonalScaling_diagonalScaling, inv_mul_cancel, diagonalScaling_one] at this

theorem mvPolynomial_map_scale {σ R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (d : σ → Rˣ) (t : MvPolynomial σ R) :
    (scale₃ d t).map f = scale₃ (fun i => Units.map f.toMonoidHom (d i)) (t.map f) := by
  have : (map f).comp (scale₃ d).toRingHom = (scale₃ (fun i => Units.map f.toMonoidHom (d i))).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [scale₃]
    · intro i; simp [scale₃]
  exact congrArg (fun g : MvPolynomial σ R →+* MvPolynomial σ R' => g t) this
end DiagonalScaling
namespace TwistAsScaling
open DiagonalScaling
variable {L : Fld} [NumberField L] [IsCMField L]
def dd {R : Type} [CommRing R] (m q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (c : Pl L → Rˣ) : TaylorWilesVariableIndexGL m q S' → Rˣ :=
  Sum.elim (fun x => c x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)))
    (Sum.elim (fun _ => 1) (Sum.elim (fun z => c (w z.1) ^ ((z.2 : ℕ) + 1)) fun z => c (cP (w z.1)) ^ (z.2 : ℕ)))

theorem twist_eq_scale {l : ℕ} [Fact l.Prime] (m q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) {E : Cf l} (c : Pl L → (OE E)ˣ)
    (t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E)) : twE m q S' w c t = scale₃ (dd m q S' w c) t := by
  have : twE m q S' w c = (scale₃ (dd m q S' w c)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [twE, scale₃]
    · intro i; rcases i with x | z | z | z <;> simp [twE, scale₃, dd]
  rw [this]; rfl

theorem heckeOperatorScaling_eq_scale {l : ℕ} [Fact l.Prime] (m q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (c : Pl L → (Ol l)ˣ)
    (t : HeckeRingGLTaylorWiles l m q S') : heckeOperatorScaling l m q S' w c t = scale₃ (dd m q S' w c) t := by
  have : heckeOperatorScaling l m q S' w c = scale₃ (dd m q S' w c) := by
    apply MvPolynomial.algHom_ext
    intro i; rcases i with x | z | z | z <;> simp [heckeOperatorScaling, scale₃, dd]
  rw [this]

theorem scalingUnits_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (m q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L)
    (c : Pl L → Rˣ) : (fun i => Units.map f.toMonoidHom (dd m q S' w c i)) = dd m q S' w (fun v => Units.map f.toMonoidHom (c v)) := by
  funext i
  rcases i with x | z | z | z <;> simp [dd, map_pow]
  split_ifs <;> simp [map_pow]

theorem map_twist_eq_heckeOperatorScaling {l : ℕ} [Fact l.Prime] (m q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (E : Cf l) (c : Pl L → (OE E)ˣ)
    (cv : Pl L → (Ol l)ˣ) (hc : ∀ v, integersInclusion E (c v : OE E) = (cv v : Ol l)) (t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E)) :
    (twE m q S' w c t).map (integersInclusion E) = heckeOperatorScaling l m q S' w cv (t.map (integersInclusion E)) ∧ t.vars = (twE m q S' w c t).vars := by
  have hcv : (fun v => Units.map (integersInclusion E).toMonoidHom (c v)) = cv := by
    funext v; exact Units.ext (hc v)
  refine ⟨?_, ?_⟩
  · rw [twist_eq_scale, heckeOperatorScaling_eq_scale, mvPolynomial_map_scale, scalingUnits_map, hcv]
  · rw [twist_eq_scale, vars_scale_eq]
end TwistAsScaling
namespace AnnihilatorUnderTwist
open DiagonalScaling TwistAsScaling
variable {L : Fld} [NumberField L] [IsCMField L]

theorem kills_comp_rename_of_killsSplitPolynomials {l m q : ℕ} [Fact l.Prime] (E₀ : Fld) {S' : Finset (Pl L)} {E E' : Cf l} {K : ℕ}
    (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (J : Ideal (HeckeRingGLAwayS l m S'))
    (hK : KillsSplitPolynomials E₀ x (J.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q S'))) :
    KillP (SpV E₀) (x.comp (rename Sum.inl).toRingHom) J := by
  intro t ht hmem
  apply hK (rename Sum.inl t)
  · rw [map_rename]; exact Ideal.mem_map_of_mem _ hmem
  · intro z hz
    have h1 := vars_rename Sum.inl t hz
    rw [Finset.mem_image] at h1
    obtain ⟨y, hy, hyz⟩ := h1
    obtain rfl := Sum.inl_injective hyz
    exact ht _ hy

theorem kills_comp_twist_of_killsSplitPolynomials {l m q : ℕ} [Fact l.Prime] (E₀ : Fld) {S' : Finset (Pl L)} (w : Fin q → Pl L) {E E' : Cf l} {K : ℕ}
    (c : Pl L → (OE E)ˣ) (cv : Pl L → (Ol l)ˣ) (hc : ∀ v, integersInclusion E (c v : OE E) = (cv v : Ol l))
    (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (J : Ideal (HeckeRingGLTaylorWiles l m q S'))
    (hK : KillsSplitPolynomials E₀ x (J.map (heckeOperatorScaling l m q S' w cv))) :
    KillP (SpQ E₀) (x.comp (twE m q S' w c)) J := by
  intro t ht hmem
  obtain ⟨h1, h2⟩ := map_twist_eq_heckeOperatorScaling m q S' w E c cv hc t
  apply hK (twE m q S' w c t)
  · rw [h1]; exact Ideal.mem_map_of_mem _ hmem
  · intro z hz
    rw [← h2] at hz
    exact ht _ hz

theorem truncationReduction_comp₃ {l : ℕ} [Fact l.Prime] (E' : Cf l) {K'' K' K : ℕ} (h1 : K'' ≤ K') (h2 : K' ≤ K) :
    (truncationReduction₂ E' h1).comp (truncationReduction₂ E' h2) = truncationReduction₂ E' (h1.trans h2) := by
  apply Ideal.Quotient.ringHom_ext; ext; rfl

theorem deepLevelAnnihilation_of_killDiv_aux (hD : KillDiv) : DeepLevelAnnihilation₂ := by
  intro L _ _ l m q _ E₀ S' E E' K K' N e₁ e₂ h x g V A hN hle hK hg ha
  obtain ⟨g', hg, hgv, hgb⟩ := hg
  obtain ⟨a, ha, hav, hab⟩ := ha
  rw [← Ideal.map_pow] at hK
  have hk := kills_comp_rename_of_killsSplitPolynomials E₀ x _ hK
  rw [← hg] at hk
  exact hD l (IxG m S') (SpV E₀) E E' K N e₁ e₂ K' _ g' a V A h hN hle hgv hav ha hgb hab hk

theorem killsProductIdeal_aux (hD : KillDiv) (hP : ProductIdealAnnihilationHalfPrecision) : ProductFamilyAnnihilation := by
  intro L _ _ l m q _ E₀ S' E E' K K' N e₁ e₂ h x g V₁ V₂ A hN hle hK hg ha
  obtain ⟨g', hg, hgv, hgb⟩ := hg
  obtain ⟨a, ha, hav, hab⟩ := ha
  rw [← Ideal.map_pow] at hK
  have hk := kills_comp_rename_of_killsSplitPolynomials E₀ x _ hK
  rw [← hg, mul_assoc (Ideal.span _) V₁ V₂] at hk
  have h2 : 2 * K' ≤ K := le_trans (by omega : 2 * K' ≤ 2 * K' + e₁ + e₂) (le_trans (Nat.le_mul_of_pos_left _ hN) hle)
  have hk2 := hD l (IxG m S') (SpV E₀) E E' K N e₁ e₂ (2 * K') _ g' a (V₁ * V₂) A h2 hN hle hgv hav ha hgb hab hk
  have := hP l (IxG m S') (SpV E₀) E E' (2 * K') K' (by omega) _ V₁ V₂ le_rfl hk2
  rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, truncationReduction_comp₃] at this
end AnnihilatorUnderTwist
namespace AnnihilatorTwistTransfer
open DiagonalScaling TwistAsScaling AnnihilatorUnderTwist

theorem twistedAnnihilation_of_killDiv (hD : KillDiv) : TwistedAnnihilation := by
  intro L _ _ l m q _ E₀ S' w E E' c cv K K' N e₁ e₂ e₃ h x g u V A hc hN hle hK hg ha hu
  obtain ⟨g', hg, hgv, hgb⟩ := hg
  obtain ⟨a, ha, hav, hab⟩ := ha
  obtain ⟨u', hu, huv, hub⟩ := hu
  set d := dd m q S' w c with hd
  set dQ := dd m q S' w cv with hdQ
  have hcv : (fun v => Units.map (integersInclusion E).toMonoidHom (c v)) = cv := by
    funext v; exact Units.ext (hc v)
  have hdinv : (fun i => Units.map (integersInclusion E).toMonoidHom (d⁻¹ i)) = dQ⁻¹ := by
    funext i
    rw [Pi.inv_apply, Pi.inv_apply, map_inv, hdQ, ← hcv, ← scalingUnits_map]
  have hid : ((heckeOperatorScaling l m q S' w cv : HeckeRingGLTaylorWiles l m q S' →+* HeckeRingGLTaylorWiles l m q S').comp (scale₃ dQ⁻¹ : HeckeRingGLTaylorWiles l m q S' →+* HeckeRingGLTaylorWiles l m q S')) =
      RingHom.id _ := RingHom.ext fun s => by
    show heckeOperatorScaling l m q S' w cv (scale₃ dQ⁻¹ s) = s
    rw [heckeOperatorScaling_eq_scale, ← hdQ, diagonalScaling_diagonalScaling, mul_inv_cancel, diagonalScaling_one]
  set A'' : Ideal (HeckeRingGLTaylorWiles l m q S') := (A.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q S')).map (scale₃ dQ⁻¹ : HeckeRingGLTaylorWiles l m q S' →+* HeckeRingGLTaylorWiles l m q S')
  have hA : A''.map (heckeOperatorScaling l m q S' w cv) = A.map (rename Sum.inl) := by
    show Ideal.map (heckeOperatorScaling l m q S' w cv : HeckeRingGLTaylorWiles l m q S' →+* HeckeRingGLTaylorWiles l m q S') A'' = _
    rw [Ideal.map_map, hid, Ideal.map_id]
  set gg := u' * rename Sum.inl g' with hgg
  have hggm : gg.map (integersInclusion E) = u * rename Sum.inl g := by
    rw [hgg, map_mul, map_rename, hu, hg]
  have hJ : Ideal.span {heckeOperatorScaling l m q S' w cv (rename Sum.inl g)} * (Ideal.span {u} * V).map (heckeOperatorScaling l m q S' w cv) *
      A.map (rename Sum.inl) = (Ideal.span {gg.map (integersInclusion E)} * V * A'').map (heckeOperatorScaling l m q S' w cv) := by
    rw [Ideal.map_mul, Ideal.map_mul, hA, Ideal.map_mul, hggm, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_mul, ← Ideal.span_singleton_mul_span_singleton]
    ring
  rw [hJ, ← Ideal.map_pow] at hK
  have hk := kills_comp_twist_of_killsSplitPolynomials E₀ w c cv hc x _ hK
  have hle' : N * (K' + (e₃ + e₁) + e₂) ≤ K := by
    have : K' + (e₃ + e₁) + e₂ = K' + e₃ + e₁ + e₂ := by omega
    rw [this]; exact hle
  have hggv : ∀ v ∈ gg.vars, SpQ E₀ v := by
    intro v hv
    rcases Finset.mem_union.1 (vars_mul _ _ hv) with h1 | h1
    · exact huv v h1
    · have h2 := vars_rename Sum.inl g' h1
      rw [Finset.mem_image] at h2
      obtain ⟨z, hz, rfl⟩ := h2
      exact hgv z hz
  have hav' : ∀ v ∈ (scale₃ d⁻¹ (rename Sum.inl a)).vars, SpQ E₀ v := by
    intro v hv
    have h2 := vars_rename Sum.inl a (vars_scale_subset _ _ hv)
    rw [Finset.mem_image] at h2
    obtain ⟨z, hz, rfl⟩ := h2
    exact hav z hz
  have ha' : (scale₃ d⁻¹ (rename Sum.inl a)).map (integersInclusion E) ∈ A'' := by
    rw [mvPolynomial_map_scale, hdinv, map_rename]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
  have hggb : ∃ o : OE E', NormFunctor.mkT E' K o = (x.comp (twE m q S' w c)) gg ∧ ‖(l : Ql l)‖ ^ (e₃ + e₁) ≤ ‖(o : Ql l)‖ := by
    obtain ⟨o₁, h1, b1⟩ := hub
    obtain ⟨o₂, h2, b2⟩ := hgb
    refine ⟨o₁ * o₂, ?_, ?_⟩
    · rw [map_mul, h1, h2, hgg, map_mul]; rfl
    · rw [Subring.coe_mul, norm_mul, pow_add]
      exact mul_le_mul b1 b2 (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have hab' : ∃ o : OE E', NormFunctor.mkT E' K o = (x.comp (twE m q S' w c)) (scale₃ d⁻¹ (rename Sum.inl a)) ∧
      ‖(l : Ql l)‖ ^ e₂ ≤ ‖(o : Ql l)‖ := by
    obtain ⟨o, h1, b1⟩ := hab
    refine ⟨o, ?_, b1⟩
    rw [h1]
    show _ = x (twE m q S' w c (scale₃ d⁻¹ (rename Sum.inl a)))
    rw [twist_eq_scale, ← hd, diagonalScaling_diagonalScaling, mul_inv_cancel, diagonalScaling_one]; rfl
  exact hD l (TaylorWilesVariableIndexGL m q S') (SpQ E₀) E E' K N (e₃ + e₁) e₂ K' _ gg _ V A'' h hN hle' hggv hav' ha' hggb hab' hk
end AnnihilatorTwistTransfer
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting

theorem twEMap_holds : TwEMap := by
  intro L _ _ l m q _ S' w E c cv hc t
  exact TwistAsScaling.map_twist_eq_heckeOperatorScaling m q S' w E c cv hc t

theorem deepLevelAnnihilation_of_killDiv (hD : KillDiv) : DeepLevelAnnihilation₂ := AnnihilatorUnderTwist.deepLevelAnnihilation_of_killDiv_aux hD

theorem killsProductIdeal_of (hD : KillDiv) (hP : ProductIdealAnnihilationHalfPrecision) : ProductFamilyAnnihilation := AnnihilatorUnderTwist.killsProductIdeal_aux hD hP

theorem twistedAnnihilation_of_killDiv_of_twistMap (hD : KillDiv) (hT : TwEMap) : TwistedAnnihilation := AnnihilatorTwistTransfer.twistedAnnihilation_of_killDiv hD

end WeightedShifting
end
end
