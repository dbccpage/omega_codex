import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Main02
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements
section
open scoped NumberField Classical Pointwise Matrix
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.ConjugatedLocalModel

def weilGroupConjEquiv (x : WeilDeligneTheory.Pt) (s : CharactersWithLocalConditions.G) (hs : s ∈ x.D) : x.W ≃* x.W where
  toFun g := ⟨s⁻¹ * g * s, RegularReciprocity.WeilGroupConjugation.weilGroup_conj_stable x s g hs g.2⟩
  invFun g := ⟨s * g * s⁻¹, by simpa using RegularReciprocity.WeilGroupConjugation.weilGroup_conj_stable x s⁻¹ g (inv_mem hs) g.2⟩
  left_inv g := by ext1; simp [mul_assoc]
  right_inv g := by ext1; simp [mul_assoc]
  map_mul' a b := by ext1; simp [mul_assoc]

theorem weilGroupConjEquiv_apply (x : WeilDeligneTheory.Pt) (s : CharactersWithLocalConditions.G) (hs : s ∈ x.D) (g : x.W) :
    ((weilGroupConjEquiv x s hs g : x.W) : CharactersWithLocalConditions.G) = s⁻¹ * g * s := rfl

theorem weilGroupConjEquiv_symm_apply (x : WeilDeligneTheory.Pt) (s : CharactersWithLocalConditions.G) (hs : s ∈ x.D) (g : x.W) :
    (((weilGroupConjEquiv x s hs).symm g : x.W) : CharactersWithLocalConditions.G) = s * g * s⁻¹ := rfl

end SemistableCompatibility.ConjugatedLocalModel

namespace SemistableCompatibility.ConjugatedLocalModel
variable {x : LocalCorrespondence.LF}

theorem smooth_iff_smooth_conj (M : LocalCorrespondence.LocalFieldModel x) (s : CharactersWithLocalConditions.G) (hs : s ∈ M.pt.D) (n : ℕ) (ρ : x.W →* LocalCorrespondence.Mat n) :
    WeilDeligneTheory.Smooth (ρ.comp M.θ.symm.toMonoidHom) ↔ WeilDeligneTheory.Smooth (ρ.comp (M.θ.trans (weilGroupConjEquiv M.pt s hs)).symm.toMonoidHom) := by
  have ov := RegularReciprocity.WeilGroupConjugation.over_self_of_mem_decomposition M.pt hs
  have h1 : ∀ g ∈ M.pt.W, s⁻¹⁻¹ * g * s⁻¹ ∈ M.pt.W := fun g hg => by
    simpa using RegularReciprocity.WeilGroupConjugation.weilGroup_conj_stable M.pt s⁻¹ g (inv_mem hs) hg
  have h2 : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P, s⁻¹⁻¹ * g * s⁻¹ ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := fun g hg => by
    rw [inv_inv]
    exact ov.memI.2 (by simpa [mul_assoc] using hg)
  have k1 : ∀ g ∈ M.pt.W, s⁻¹ * g * s ∈ M.pt.W := fun g hg => RegularReciprocity.WeilGroupConjugation.weilGroup_conj_stable M.pt s g hs hg
  have k2 : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P, s⁻¹ * g * s ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := fun g hg => ov.memI.1 hg
  constructor
  · intro h
    have e : ρ.comp (M.θ.trans (weilGroupConjEquiv M.pt s hs)).symm.toMonoidHom =
        (ρ.comp M.θ.symm.toMonoidHom).comp (WeilDeligneTheory.cjH s⁻¹ _ _ h1) := by
      ext g : 1
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.symm_trans_apply]
      congr 2
    rw [e]
    exact h.cj h1 h2
  · intro h
    have e : ρ.comp M.θ.symm.toMonoidHom =
        (ρ.comp (M.θ.trans (weilGroupConjEquiv M.pt s hs)).symm.toMonoidHom).comp (WeilDeligneTheory.cjH s _ _ k1) := by
      ext g : 1
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.symm_trans_apply]
      congr 2
      all_goals (ext1; simp [weilGroupConjEquiv_symm_apply, WeilDeligneTheory.cjH, mul_assoc])
    rw [e]
    exact h.cj k1 k2

end SemistableCompatibility.ConjugatedLocalModel

namespace SemistableCompatibility.ConjugatedLocalModel
variable {x : LocalCorrespondence.LF}

def conjugateModel (M : LocalCorrespondence.LocalFieldModel x) (s : CharactersWithLocalConditions.G) (hs : s ∈ M.pt.D) (i : CharactersWithLocalConditions.Qb →+* x.Kb) (hi : ∀ z, i z = M.ι (s z))
    (hind : ∀ z : CharactersWithLocalConditions.Zb, z ∈ M.pt.P ↔ spectralNorm x.K x.Kb (i z) < 1) : LocalCorrespondence.LocalFieldModel x where
  pt := M.pt
  c := M.c
  tp := M.tp
  ι := i
  alg a := by
    rw [hi, show s (a : CharactersWithLocalConditions.Qb) = a from (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_inf.1 hs).2 _ a.2]
    exact M.alg a
  ind := hind
  θ := M.θ.trans (weilGroupConjEquiv M.pt s hs)
  eq w z := by
    show i ((s⁻¹ * (M.θ w : CharactersWithLocalConditions.G) * s) z) = _
    rw [hi, hi, ← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, AlgEquiv.mul_apply]
    exact M.eq w (s z)
  deg w := by
    show WeilDeligneTheory.deg M.pt.k M.pt.P (s⁻¹ * (M.θ w : CharactersWithLocalConditions.G) * s) = _
    rw [← (RegularReciprocity.WeilGroupConjugation.over_self_of_mem_decomposition M.pt hs).deg WeilDeligneTheory.weil]
    exact M.deg w
  q := M.q
  sm n ρ := (M.sm n ρ).trans (smooth_iff_smooth_conj M s hs n ρ)

theorem conjugateModel_θ (M : LocalCorrespondence.LocalFieldModel x) (s : CharactersWithLocalConditions.G) (hs : s ∈ M.pt.D) (i : CharactersWithLocalConditions.Qb →+* x.Kb) (hi : ∀ z, i z = M.ι (s z))
    (hind : ∀ z : CharactersWithLocalConditions.Zb, z ∈ M.pt.P ↔ spectralNorm x.K x.Kb (i z) < 1) (w : x.W) :
    (((conjugateModel M s hs i hi hind).θ w : M.pt.W) : CharactersWithLocalConditions.G) = s⁻¹ * (M.θ w : CharactersWithLocalConditions.G) * s := rfl

end SemistableCompatibility.ConjugatedLocalModel

namespace SemistableCompatibility.ConjugatedLocalModel

theorem nil_inv {n : ℕ} (v : GL (Fin n) ℂ) (h : IsNilpotent (v.val - 1)) : IsNilpotent ((v⁻¹).val - 1) := by
  have e : (v⁻¹).val - 1 = -((v⁻¹).val * (v.val - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  rw [e]
  have c : Commute (v⁻¹).val (v.val - 1) :=
    (Commute.units_inv_left (Commute.refl v.val)).sub_right (Commute.one_right _)
  exact IsNilpotent.neg (by exact c.isNilpotent_mul_left h)

theorem nil_pow {n : ℕ} (u : GL (Fin n) ℂ) (h : IsNilpotent (u.val - 1)) (k : ℕ) : IsNilpotent ((u ^ k).val - 1) := by
  rw [Units.val_pow_eq_pow_val, ← geom_sum_mul]
  have c : Commute (∑ i ∈ Finset.range k, u.val ^ i) (u.val - 1) :=
    Commute.sub_right (Commute.sum_left _ _ _ fun i _ => (Commute.refl _).pow_left i) (Commute.one_right _)
  exact c.isNilpotent_mul_left h

theorem nil_zpow {n : ℕ} (u : GL (Fin n) ℂ) (h : IsNilpotent (u.val - 1)) (m : ℤ) : IsNilpotent ((u ^ m).val - 1) := by
  cases m with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact nil_pow u h k
  | negSucc k => rw [zpow_negSucc]; exact nil_inv _ (nil_pow u h _)

theorem comm_zpow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : GL (Fin n) ℂ) (h : Commute A u.val) (m : ℤ) :
    Commute A (u ^ m).val := by
  cases m with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; exact h.pow_right k
  | negSucc k =>
    rw [zpow_negSucc]
    exact Commute.units_inv_right (by rw [Units.val_pow_eq_pow_val]; exact h.pow_right _)

theorem trace_unip {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : GL (Fin n) ℂ) (hu : IsNilpotent (u.val - 1))
    (h : Commute A u.val) (m : ℤ) : (A * (u ^ m).val).trace = A.trace := by
  have c : Commute A ((u ^ m).val - 1) := (comm_zpow A u h m).sub_right (Commute.one_right _)
  have hn : IsNilpotent (A * ((u ^ m).val - 1)) := by
    exact c.isNilpotent_mul_left (nil_zpow u hu m)
  have h0 : (A * ((u ^ m).val - 1)).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [mul_sub, mul_one, Matrix.trace_sub, sub_eq_zero] at h0
  exact h0

end SemistableCompatibility.ConjugatedLocalModel
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.FullWeilDeligneMatrices
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ adicCompletionEquivOfEq transport_of_place_eq cEq_alg riso_pull_adicCompletionEquivOfEq shift_shift)

variable {F : Fld} [NumberField F]

theorem mat_a {n : ℕ} (Y : GL (Fin n) ℂ) (A B D : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (hY : Y.val * A = (a • B) * Y.val) :
    A * D * (Y⁻¹).val = (Y⁻¹).val * (a • (B * (Y.val * D * (Y⁻¹).val))) := by
  have hA : A = (Y⁻¹).val * (a • B) * Y.val := by
    rw [Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hA]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem mat_n {n : ℕ} (Y : GL (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) (hY : Y.val * A = B * Y.val) :
    A * (Y⁻¹).val = (Y⁻¹).val * B := by
  rw [← Matrix.one_mul (A * _), ← Units.inv_mul Y, Matrix.mul_assoc, ← Matrix.mul_assoc Y.val, hY, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

end SemistableCompatibility.FullWeilDeligneMatrices

namespace SemistableCompatibility.FullWeilDeligneMatrices
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ adicCompletionEquivOfEq transport_of_place_eq cEq_alg riso_pull_adicCompletionEquivOfEq shift_shift)
variable {F : Fld} [NumberField F]

theorem wd_full (hLg : SemistableCompatibility.Z.FullLocalGlobalAtP) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}
    (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ) {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (i : Qb →+* (LocalCorrespondence.lf v).Kb)
    (ρ : DworkFamily.St.Rep p n) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (a ε rc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rc) (hn : 0 < n) (hF : RegularReciprocity.St.IsTotallyRealOrCM F)
    (hI : AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v)) (hov : RegularReciprocity.St.Over v i) (hiso : RegularReciprocity.St.Iso F ρ (AutomorphyLiftingStatement.gen r))
    (hra : (normTwistedCuspForm Pi e).π.IsRegularAlgebraic) (hat : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r) :
    RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i (rc _ _ σ) ((1 - (n : ℂ) + e) / 2) := by
  rintro j P ⟨hj, hPi⟩
  have hpl := RegularReciprocity.WeilGroupConjugation.isMaximal_and_under_of_spectralNorm LocalCorrespondence.Fin0.modelExistsAtPoint_holds WeilDeligneDictionary.indep hov hPi
  obtain ⟨hP, hv⟩ := hpl
  have hLg' := hLg p n ι (normTwistedCuspForm Pi e) r P hP j hn ⟨inferInstance, hF⟩ hra hat hj
  obtain ⟨V, ⟨R, N, hWD, hRdN, hRdρ⟩, hpar⟩ := hLg'
  obtain ⟨Xr, hX⟩ := hiso
  have hv' : ((normTwistedCuspForm Pi e).pt P hP).v = v := HeightOneSpectrum.ext hv.symm
  have hdw := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) ((normTwistedCuspForm Pi e).pt P hP) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ := hdw
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  let M0 : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩
  have hsi := WeilDeligneDictionary.indep.1 _ i ι'
  obtain ⟨s, hs⟩ := hsi
  have hsF : s ∈ CharactersWithLocalConditions.Gal F := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply ι'.injective
    rw [← hs]
    exact (hov ⟨y, hy⟩).trans ((alg' ⟨y, hy⟩).trans (congrArg _ (cEq_alg hv' _))).symm
  have hsD : s ∈ CharactersWithLocalConditions.Dec P := by
    have h1 : s⁻¹ ∈ CharactersWithLocalConditions.Dec P := by
      rw [CharactersWithLocalConditions.Dec, MulAction.mem_stabilizer_iff]
      ext z
      rw [Ideal.mem_inv_pointwise_smul_iff, show s • z ∈ P ↔ _ from ind' (s • z), hPi, hs]
      rfl
    simpa using (CharactersWithLocalConditions.Dec P).inv_mem h1
  have hsx : s ∈ M0.pt.D := ⟨hsD, hsF⟩
  let M := SemistableCompatibility.ConjugatedLocalModel.conjugateModel M0 s hsx i hs (fun z => hPi z)
  have h1 : AutomorphicRepresentationsGL.Cusp.par ((normTwistedCuspForm Pi e).pt P hP) Pi = M.par (rc _ _ σ) := by
    rw [((LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) a ε rc hL _ M).2.2 n σ]
    exact RegularReciprocity.WeilDeligneComparison₂.recI ((normTwistedCuspForm Pi e).pt P hP) n Pi _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => Pi.loc u) (underlyingRep₂ σ) hI)
  have h2 : (normTwistedCuspForm Pi e).normalizedTwistParameter P hP =
      SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift ((e : ℝ) / 2) (M.par (rc _ _ σ))) := by
    have h2a := ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) n ((normTwistedCuspForm Pi e).pt P hP) (Pi.twAbs (((e : ℝ) / 2 : ℝ) : ℂ))).2.2.2.1
    have h2b := ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) n ((normTwistedCuspForm Pi e).pt P hP) Pi).2.2.1 ((e : ℝ) / 2)
    have : (((e : ℝ) / 2 : ℝ) : ℂ) = (e : ℂ) / 2 := by push_cast; ring
    rw [this] at h2a h2b
    exact h2a.trans (congrArg _ (h2b.trans (congrArg _ h1)))
  have h2' := h2.trans (shift_shift _ _ _)
  have hfl := WeilDeligneDictionary.flat (LocalCorrespondence.lf v) M
  obtain ⟨hN, hV⟩ := hfl
  have hfs := RegularReciprocity.WeilDeligneComparison₂.fssEx ((normTwistedCuspForm Pi e).pt P hP) n V
  obtain ⟨V', hV'F, hV'p, hV'N, F0, u0, hF0, hu0, hu0c, hV'ρ⟩ := hfs
  have htw := RegularReciprocity.WeilDeligneComparison₂.twEx M.pt n (M.fl (rc _ _ σ)) ((e : ℝ) / 2 + (1 - (n : ℝ)) / 2) ((hV n).1 (rc _ _ σ)).1
  obtain ⟨Vc, hVcF, hVcN, hVcρ, hVcp⟩ := htw
  have hip := RegularReciprocity.WeilDeligneComparison₂.isoPar M.pt n V' Vc hV'F hVcF (hV'p.trans (hpar.trans (h2'.trans hVcp.symm)))
  obtain ⟨Y, hYN, hYρ⟩ := hip
  have huN : Commute u0.val V.N := by
    have r1 := V'.rel F0
    have r2 := V.rel F0
    rw [hV'ρ F0, hV'N, hF0, zpow_neg_one] at r1
    rw [hF0] at r2
    have hA : IsUnit (V.ρ F0) := (Group.isUnit F0).map _
    refine Commute.units_inv_left_iff.1 (hA.mul_left_cancel ?_)
    calc V.ρ F0 * ((u0⁻¹ : GL (Fin n) ℂ).val * V.N)
        = V.ρ F0 * (u0⁻¹ : GL (Fin n) ℂ).val * V.N := (mul_assoc _ _ _).symm
      _ = _ := r1
      _ = ((GaloisComparison.qq ((normTwistedCuspForm Pi e).pt P hP).k ((normTwistedCuspForm Pi e).pt P hP).P : ℂ) ^ (-1 : ℤ) • (V.N * V.ρ F0)) * (u0⁻¹ : GL (Fin n) ℂ).val := by
          rw [smul_mul_assoc, mul_assoc]
      _ = V.ρ F0 * V.N * (u0⁻¹ : GL (Fin n) ℂ).val := by rw [r2]
      _ = _ := mul_assoc _ _ _
  have hu0V' : ∀ w, Commute u0.val (V'.ρ w) := fun w => by
    rw [hV'ρ w]
    exact (hu0c w).mul_right ((Commute.refl u0).zpow_right _).units_val
  have himgθ : ∀ γ (w : (LocalCorrespondence.lf v).W), RegularReciprocity.St.IsWeilGroupImage i w (res j γ) → res j γ = ((M.θ w : M.pt.W) : CharactersWithLocalConditions.G) :=
    fun γ w himg => AlgEquiv.ext fun z => i.injective ((himg z).trans (M.eq w z).symm)
  have hflρ : ∀ w, (M.fl (rc _ _ σ)).ρ (M.θ w) = (rc _ _ σ).ρ w := fun w => by
    show (rc _ _ σ).ρ (M.θ.symm (M.θ w)) = _
    rw [MulEquiv.symm_apply_apply]
  have hcomρ : ∀ w, Commute (Y * u0 * Y⁻¹).val ((rc _ _ σ).ρ w) := fun w => by
    have h4 : Commute (Y * u0 * Y⁻¹).val (Vc.ρ (M.θ w)) :=
      RegularReciprocity.WeilDeligneComparison₂.conj_comm Y u0 _ _ (hYρ (M.θ w)) (hu0V' (M.θ w))
    rw [hVcρ, hflρ] at h4
    exact RegularReciprocity.WeilDeligneComparison₂.comm_unsmul (RegularReciprocity.WeilDeligneComparison₂.nrmNe M.pt _ _) h4
  have e0 : Vc.N = (rc _ _ σ).N := hVcN
  have hcomN : Commute (Y * u0 * Y⁻¹).val (rc _ _ σ).N := by
    rw [← e0]
    exact RegularReciprocity.WeilDeligneComparison₂.conj_comm Y u0 _ _ hYN (by rw [hV'N]; exact huN)
  have hNeq : N.map ι * (Y⁻¹ : GL (Fin n) ℂ).val = (Y⁻¹ : GL (Fin n) ℂ).val * (rc _ _ σ).N := by
    rw [← hRdN, ← hV'N, ← e0]
    exact mat_n Y _ _ hYN
  have key : ∀ γ ∈ localGaloisSubgroup j F P, ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (res j γ) → (R γ).map ι * (Y⁻¹ : GL (Fin n) ℂ).val =
      (Y⁻¹ : GL (Fin n) ℂ).val * (LocalCorrespondence.LF.nrm ((1 - (n : ℂ) + e) / 2) w •
        ((rc _ _ σ).ρ w * ((Y * u0 * Y⁻¹) ^ (-LocalCorrespondence.LF.deg w)).val)) := by
    intro γ hγ w himg
    have hg := himgθ γ w himg
    have e1 : V.ρ (M.θ w) = (R γ).map ι := hRdρ γ hγ (M.θ w) hg.symm
    have hd : WeilDeligneTheory.deg ((normTwistedCuspForm Pi e).pt P hP).k ((normTwistedCuspForm Pi e).pt P hP).P ((M.θ w : M.pt.W) : CharactersWithLocalConditions.G) = LocalCorrespondence.LF.deg w :=
      M.deg w
    have e2 : V.ρ (M.θ w) = V'.ρ (M.θ w) * (u0 ^ (-LocalCorrespondence.LF.deg w)).val := by
      rw [hV'ρ (M.θ w), hd, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    have hc : ((((e : ℝ) / 2 + (1 - (n : ℝ)) / 2 : ℝ)) : ℂ) = (1 - (n : ℂ) + e) / 2 := by push_cast; ring
    have e3 : Y.val * V'.ρ (M.θ w) = (LocalCorrespondence.LF.nrm ((1 - (n : ℂ) + e) / 2) w • (rc _ _ σ).ρ w) * Y.val := by
      refine (hYρ (M.θ w)).trans ?_
      rw [hVcρ (M.θ w), hflρ w, hN, hc]
    have e4 : ((Y * u0 * Y⁻¹) ^ (-LocalCorrespondence.LF.deg w)).val =
        Y.val * (u0 ^ (-LocalCorrespondence.LF.deg w)).val * (Y⁻¹ : GL (Fin n) ℂ).val := by
      rw [conj_zpow, Units.val_mul, Units.val_mul]
    rw [← e1, e2, e4]
    exact mat_a Y _ _ _ _ e3
  refine ⟨R, N, RegularReciprocity.WeilGroupConjugation.isWeilDeligne_conj Xr (fun γ hγ => ?_) hWD, fun γ hγ w himg => ?_,
    fun _ => ⟨Y * u0 * Y⁻¹, Y⁻¹, RegularReciprocity.WeilDeligneComparison₂.nil_conj Y u0 hu0, hcomρ, hcomN, hNeq, key⟩⟩
  · show ρ (res j γ) = Xr⁻¹ * AutomorphyLiftingStatement.gen r (res j γ) * Xr
    rw [hX _ hγ.2]
    group
  · have k := key γ hγ w himg
    have e5 : ι (R γ).trace = ((R γ).map ι).trace := by simp [Matrix.trace, map_sum]
    have e6 : ((R γ).map ι).trace = ((R γ).map ι * (Y⁻¹ : GL (Fin n) ℂ).val * Y.val).trace := by
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [e5, e6, k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.trace_smul,
      SemistableCompatibility.ConjugatedLocalModel.trace_unip _ _ (RegularReciprocity.WeilDeligneComparison₂.nil_conj Y u0 hu0) (hcomρ w).symm, smul_eq_mul]
    rfl

end SemistableCompatibility.FullWeilDeligneMatrices
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.Z

theorem brFullp : FullLocalGlobalTransfer := by
  intro hL3 hLg p _ F _ ι f e hF hreg hsat ρ hρ hss hatt a ε rc hIsL v σ i hloc hov hp
  have hsc := RegularReciprocity.WeilDeligneComparison₂.sphericalCompatibility_of_galoisRepExists hL3 p F ι f e ρ hF hreg hsat hρ hss hatt
  obtain ⟨Pi, r, hra, hat, hiso, hr, hlink⟩ := hsc
  exact SemistableCompatibility.FullWeilDeligneMatrices.wd_full hLg ι Pi e σ i ρ r a ε rc hIsL f.pos hF (hlink v σ hloc) hov hiso hra hat

end SemistableCompatibility.Z
end
end
