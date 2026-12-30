import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PatchingRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SphericalLocalCompatibility
def UnramifiedOfUnramifiedTrace : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (φ : Par x),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → SymmetricPowerDeduction.Loc.parameterDim φ = m → SymmetricPowerDeduction.Loc.Unr (l := locOf x) φ → (∃ c : ℝ, ∀ a ∈ φ, |a.2 - c| < 1 / 2) →
  (∀ g ∈ x.W, ι (gen r g).val.trace = chP x φ g) → wdPar x ι (fun g => (gen r g).val) = φ
def UnrTr : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (φ : Par x),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → SymmetricPowerDeduction.Loc.parameterDim φ = m → SymmetricPowerDeduction.Loc.Unr (l := locOf x) φ →
  (∃ c : ℝ, ∀ a ∈ φ, |a.2 - c| < 1 / 2) → (∀ g ∈ x.W, ι (gen r g).val.trace = chP x φ g) →
  ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal x.k → gen r σ = 1
theorem unramifiedOfUnramifiedTrace_of_locT (hA : UnrTr) (hT : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterFromTraces) : UnramifiedOfUnramifiedTrace := fun l m _ x ι r φ hr hl hd hu hs htr =>
  hT l m x ι r φ hr hl hd (fun e he => (hu e he).1) (fun g hg _ => htr g hg) ⟨x.k, x.fd, hA l m x ι r φ hr hl hd hu hs htr⟩
def MonodromyVanishes : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (φ : Par x),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → SymmetricPowerDeduction.Loc.parameterDim φ = m → SymmetricPowerDeduction.Loc.Unr (l := locOf x) φ →
  (∃ c : ℝ, ∀ a ∈ φ, |a.2 - c| < 1 / 2) → (∀ g ∈ x.W, ι (gen r g).val.trace = chP x φ g) →
  (wd x.k x.P fun g => (gen r g).val).N = 0
def FrEig : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (φ : Par x),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → SymmetricPowerDeduction.Loc.parameterDim φ = m → SymmetricPowerDeduction.Loc.Unr (l := locOf x) φ →
  (∃ c : ℝ, ∀ a ∈ φ, |a.2 - c| < 1 / 2) → (∀ g ∈ x.W, ι (gen r g).val.trace = chP x φ g) →
  ∀ f, IsFrob x.k x.P f → ∀ μ : Ql l, Module.End.HasEigenvalue (Matrix.toLin' (gen r f⁻¹).val) μ →
    ¬ Module.End.HasEigenvalue (Matrix.toLin' (gen r f⁻¹).val) ((GaloisComparison.qq x.k x.P : Ql l)⁻¹ * μ)
def SphUnr : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal), 0 < m → (π.loc P hP).Sph →
  SymmetricPowerDeduction.Loc.Unr (l := locOf (π.pt P hP)) (π.normalizedTwistParameter P hP)
def RegularAlgebraicParameterBound : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal), 0 < m → π.π.IsRegularAlgebraic →
  ∃ c : ℝ, ∀ a ∈ π.normalizedTwistParameter P hP, |a.2 - c| < 1 / 2
theorem sphAt (hL : UnramifiedOfUnramifiedTrace) (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) (hD : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterDimension) (hU : SphUnr) (hR : RegularAlgebraicParameterBound)
    (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hm : 0 < m) (hk : Nice π.k) (hra : π.π.IsRegularAlgebraic) (ha : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r) (hl : (l : Zb) ∉ P) (hs : (π.loc P hP).Sph) :
    wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP :=
  hL l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) ha.1.1 hl (hD m π P hP hm) (hU m π P hP hm hs) (hR m π P hP hm hra)
    (hS l m ι π r P hP hm hk hra ha hl)
section
open Module End
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem pow_comm_sub {A N : End K V} {c : K} (h : A * N = c • (N * A)) (μ : K) (k : ℕ) :
    (A - (c * μ) • 1) ^ k * N = c ^ k • (N * (A - μ • 1) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (A - (c * μ) • 1) * N = c • (N * (A - μ • 1)) := by
      rw [sub_mul, h, mul_sub, smul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
    rw [pow_succ, mul_assoc, h1, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ,
      pow_succ c k, mul_comm (c ^ k) c]
theorem maps_gen {A N : End K V} {c : K} (h : A * N = c • (N * A)) (μ : K) {v : V}
    (hv : v ∈ A.maxGenEigenspace μ) : N v ∈ A.maxGenEigenspace (c * μ) := by
  rw [mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have := congrArg (fun f : End K V => f v) (pow_comm_sub h μ k)
  simp only [mul_apply] at this
  rw [this, LinearMap.smul_apply, mul_apply, hk, map_zero, smul_zero]
theorem hasEig {A : End K V} {μ : K} {v : V} (hv : v ∈ A.maxGenEigenspace μ) (h0 : v ≠ 0) : A.HasEigenvalue μ := by
  rw [mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  refine hasEigenvalue_of_hasGenEigenvalue (k := k) ?_
  change A.genEigenspace μ k ≠ ⊥
  rw [Submodule.ne_bot_iff]
  exact ⟨v, mem_genEigenspace_nat.2 hk, h0⟩
theorem n0 [IsAlgClosed K] [FiniteDimensional K V] {A N : End K V} {c : K} (h : A * N = c • (N * A))
    (hno : ∀ μ, A.HasEigenvalue μ → ¬ A.HasEigenvalue (c * μ)) : N = 0 := by
  by_contra hN
  have ex : ∃ μ, ∃ v ∈ A.maxGenEigenspace μ, N v ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    apply hN
    have le : (⨆ μ, A.maxGenEigenspace μ) ≤ LinearMap.ker N := iSup_le fun μ v hv => hc μ v hv
    rw [iSup_maxGenEigenspace_eq_top] at le
    ext v
    exact le Submodule.mem_top
  obtain ⟨μ, v, hv, hNv⟩ := ex
  have v0 : v ≠ 0 := fun e => hNv (by rw [e, map_zero])
  exact hno μ (hasEig hv v0) (hasEig (maps_gen h μ hv) hNv)
end
end RegularReciprocity.SphericalLocalCompatibility
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SphericalLocalCompatibility
open DworkFamily.St
open AdelicSymplecticBasics (Pl)
def SatPar : Prop := ∀ (K : Fld) [NumberField K] (m : ℕ) (τ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal), 0 < m →
  (τ.loc (WeilDeligneTheory.ptP K inferInstance P hP).v).Sph →
  AutomorphicTensorProduct.sat (τ.loc (WeilDeligneTheory.ptP K inferInstance P hP).v) = SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptP K inferInstance P hP) τ)
def UnrFr : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : WeilDeligneTheory.Pt) (ι : Ql l ≃+* ℂ) (r : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol l)),
  AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal x.k) r → (l : Zb) ∉ x.P → SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf x) (WeilDeligneTheory.wdPar x ι fun g => (AutomorphyLiftingStatement.gen r g).val) →
  AutomorphyLiftingStatement.Unram x.k x.P (AutomorphyLiftingStatement.gen r) ∧ ∀ φ, CharactersWithLocalConditions.IsFrob x.k x.P φ →
    (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.polyOf (SymmetricPowerDeduction.Loc.sat (WeilDeligneTheory.wdPar x ι fun g => (AutomorphyLiftingStatement.gen r g).val))
def ParTShift : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal),
  π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) π.π)
theorem cast_q_eq_qv (x : WeilDeligneTheory.Pt) : ((x.q : ℕ) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) := by
  have e : (x.q : ℕ) = Ideal.absNorm x.v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← x.ov]
    rfl
  rw [SymplecticTransfer.qv, e]
  push_cast
  rfl
theorem sat_shift (x : WeilDeligneTheory.Pt) (c : ℝ) (φ : WeilDeligneTheory.Par x) : SymmetricPowerDeduction.Loc.sat (l := WeilDeligneTheory.locOf x) (SymmetricPowerDeduction.Loc.shift c φ) =
    (SymmetricPowerDeduction.Loc.sat (l := WeilDeligneTheory.locOf x) φ).map (fun z => z * ((x.q : ℕ) : ℂ) ^ (-(c : ℂ))) := by
  have hq : ((x.q : ℕ) : ℂ) ≠ 0 := by
    rw [cast_q_eq_qv]; exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne'
  unfold SymmetricPowerDeduction.Loc.sat SymmetricPowerDeduction.Loc.shift
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  have : (WeilDeligneTheory.locOf x).q = x.q := rfl
  rw [this]
  push_cast
  rw [neg_add, Complex.cpow_add _ _ hq]
  ring
abbrev normTwistedCuspForm {F : Fld} [NumberField F] {N : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N)) (e : ℤ) : AutomorphicRepresentationsGL.FC N :=
  ⟨F, inferInstance, Pi.twAbs ((e : ℂ) / 2)⟩
theorem atW (hU : SphUnr) (hW : UnrFr) (hSP : SatPar)
    (hPT : ParTShift) (hT : RegularAlgebraicPatching.TwAbsF) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {F : Fld} [NumberField F] (hF : St.IsTotallyRealOrCM F) {N : ℕ} (hN : 0 < N)
    (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N)) (e : ℤ) (hra : (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic) (r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p))
    (ha : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (v : RamanujanSelberg.Pl F)
    (hv : v.asIdeal = P.under (𝓞 F)) (a : Multiset ℂ) (hs1 : (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph)
    (hs2 : AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a)
    (w : WeilDeligneTheory.wdPar ((normTwistedCuspForm Pi e).pt P hP) ι (fun g => (AutomorphyLiftingStatement.gen r g).val) = (normTwistedCuspForm Pi e).normalizedTwistParameter P hP) :
    St.UnrAt F P (AutomorphyLiftingStatement.gen r) ∧ St.MatchAt ι e (AutomorphyLiftingStatement.gen r) P v a := by
  obtain ⟨s1, s4⟩ := hT F N Pi v ((e : ℂ) / 2) hN (by rw [RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP hv]; exact hs1)
  have hs : ((normTwistedCuspForm Pi e).loc P hP).Sph := by
    have := (hT F N Pi _ ((e : ℂ) / 2) hN hs1).1
    exact this
  have u := hU N (normTwistedCuspForm Pi e) P hP hN hs
  rw [← w] at u
  obtain ⟨h1, h2⟩ := hW p N ((normTwistedCuspForm Pi e).pt P hP) ι r ha.1.1 hp u
  refine ⟨fun g hg => h1 g hg, fun f hf => ?_⟩
  have hvw := RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP hv
  subst hvw
  obtain ⟨s1', s4⟩ := hT F N Pi (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) ((e : ℂ) / 2) hN hs1
  have k1 := h2 f hf
  rw [w, hPT, sat_shift] at k1
  have k2 := hSP F N (Pi.twAbs ((e : ℂ) / 2)) P hP hN s1'
  rw [← k2, s4, hs2, cast_q_eq_qv] at k1
  have hpos : 0 < SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) := SymplecticTransfer.residueCard_pos₃ _
  have h0 : (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have e3 : AutomorphicRepresentationsGL.polyOf ((a.map fun z => (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) ^ (-((e : ℂ) / 2)) * z).map
      fun z => z * (SymplecticTransfer.qv ((normTwistedCuspForm Pi e).pt P hP).v : ℂ) ^ (-(((1 - (N : ℝ)) / 2 : ℝ) : ℂ))) =
      St.heckePoly ((N : ℤ) - 1 - e) (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) a := by
    unfold AutomorphicRepresentationsGL.polyOf St.heckePoly
    rw [Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp]
    congr 2
    have e4 : (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) ^ (-((e : ℂ) / 2)) *
        (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) ^ (-(((1 - (N : ℝ)) / 2 : ℝ) : ℂ)) =
        (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) ^ ((((N : ℤ) - 1 - e : ℤ) : ℂ) / 2) := by
      rw [← Complex.cpow_add _ _ h0]
      congr 1
      push_cast
      ring
    have e5 := RegularAlgebraicPatching.cpow_half_int_eq_sqrt_zpow hpos ((N : ℤ) - 1 - e)
    have ev : ((normTwistedCuspForm Pi e).pt P hP).v = RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP := rfl
    rw [RegularAlgebraicPatching.q_eq, ← e5, ← e4, ev]
    ring_nf
    rfl
  rw [e3] at k1
  have h3 := congrArg (Polynomial.map ι.symm.toRingHom) k1
  rw [Polynomial.map_map] at h3
  have hid : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
  rw [hid, Polynomial.map_id] at h3
  exact h3
theorem atP (hL : UnramifiedOfUnramifiedTrace) (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) (hD : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterDimension) (hU : SphUnr) (hR : RegularAlgebraicParameterBound) (hW : UnrFr) (hSP : SatPar)
    (hPT : ParTShift) (hT : RegularAlgebraicPatching.TwAbsF) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {F : Fld} [NumberField F] (hF : St.IsTotallyRealOrCM F) {N : ℕ} (hN : 0 < N)
    (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N)) (e : ℤ) (hra : (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic) (r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p))
    (ha : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (v : RamanujanSelberg.Pl F)
    (hv : v.asIdeal = P.under (𝓞 F)) (a : Multiset ℂ) (hs1 : (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph)
    (hs2 : AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a) :
    St.UnrAt F P (AutomorphyLiftingStatement.gen r) ∧ St.MatchAt ι e (AutomorphyLiftingStatement.gen r) P v a := by
  have hk : RegularReciprocity.Nice (normTwistedCuspForm Pi e).k := ⟨inferInstance, hF⟩
  have hs : ((normTwistedCuspForm Pi e).loc P hP).Sph := (hT F N Pi _ ((e : ℂ) / 2) hN hs1).1
  exact atW hU hW hSP hPT hT ι hF hN Pi e hra r ha P hP hp v hv a hs1 hs2
    (sphAt hL hS hD hU hR p N ι (normTwistedCuspForm Pi e) r P hP hN hk hra ha hp hs)
end RegularReciprocity.SphericalLocalCompatibility
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SphericalLocalCompatibility

theorem gen_mul_of_mem_weil {l m : ℕ} [Fact l.Prime] {x : Pt} {r : Rep m (Ol l)} (hr : IsRep (Gal x.k) r)
    {a b : G} (ha : a ∈ x.W) (hb : b ∈ x.W) : gen r (a * b) = gen r a * gen r b := by
  have hW : x.W ≤ Gal x.k := by
    have := x.fd; have := x.max
    exact (weilGroup_le_loc (k := x.k) (P := x.P)).trans inf_le_right
  simp only [gen]
  rw [hr.1 a (hW ha) b (hW hb), map_mul]

theorem gen_pow_succ_of_mem_weil {l m : ℕ} [Fact l.Prime] {x : Pt} {r : Rep m (Ol l)} (hr : IsRep (Gal x.k) r)
    {g : G} (hg : g ∈ x.W) (N : ℕ) : gen r (g ^ (N + 1)) = gen r g ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ g, gen_mul_of_mem_weil hr (pow_mem hg _) hg, ih, ← pow_succ]

theorem chP_eq_satake_power_sum {y : Pt} {φ : Par y} (h : SymmetricPowerDeduction.Loc.Unr φ) {g : G} (hg : g ∈ y.W) (N : ℕ)
    (hd : deg y.k y.P g = -(N : ℤ)) : chP y φ g = ((SymmetricPowerDeduction.Loc.sat φ).map (· ^ N)).sum := by
  simp only [chP, SymmetricPowerDeduction.Loc.sat]
  rw [Pi.multiset_sum_apply, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  obtain ⟨h0, hu⟩ := h a ha
  simp only [Function.comp, Pi.mul_apply]
  rw [hu.val weil y hg, hd, h0]
  simp only [seg, zero_add, Finset.sum_range_one, Finset.sum_apply, CharP.cast_eq_zero, zero_div, add_zero, sub_zero,
    neg_neg, zpow_natCast]
  show _ * (GaloisComparison.qq y.k y.P : ℂ) ^ ((deg y.k y.P g : ℂ) * (a.2 : ℂ)) = (a.1.1.1 (Phi y.k y.P) * (GaloisComparison.qq y.k y.P : ℂ) ^ (-(a.2 : ℂ))) ^ N
  rw [hd, mul_pow, ← Complex.cpow_nat_mul]
  push_cast
  ring_nf

theorem q_pos (y : Pt) : 1 < y.q := by
  have := y.fd; have := y.max
  exact one_lt_residueCard₁₃ y.k y.P

theorem sat_norm {y : Pt} {φ : Par y} (h : SymmetricPowerDeduction.Loc.Unr φ) {z : ℂ} (hz : z ∈ SymmetricPowerDeduction.Loc.sat φ) :
    ∃ a ∈ φ, ‖z‖ = (y.q : ℝ) ^ (-a.2) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
  refine ⟨a, ha, ?_⟩
  have n1 : ‖a.1.1.1 (Phi y.k y.P)‖ = 1 := (h a ha).2.norm weil y
  show ‖a.1.1.1 (Phi y.k y.P) * (y.q : ℂ) ^ (-(a.2 : ℂ))‖ = _
  rw [norm_mul, n1, one_mul, Complex.norm_natCast_cpow_of_pos (by have := q_pos y; omega)]
  simp

theorem sat_ne {y : Pt} {φ : Par y} (h : SymmetricPowerDeduction.Loc.Unr φ) : 0 ∉ SymmetricPowerDeduction.Loc.sat φ := fun h0 => by
  obtain ⟨a, -, e⟩ := sat_norm h h0
  rw [norm_zero] at e
  have : (0 : ℝ) < (y.q : ℝ) ^ (-a.2) := Real.rpow_pos_of_pos (by have := q_pos y; positivity) _
  linarith

open Polynomial in
theorem eig_mem {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (M : GL (Fin m) (Ql l)) (s : Multiset ℂ)
    (hc : M.val.charpoly = ((s.map fun z => X - C z).prod).map ι.symm.toRingHom) {μ : Ql l}
    (h : Module.End.HasEigenvalue (Matrix.toLin' M.val) μ) : ∃ z ∈ s, μ = ι.symm z := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hc, Polynomial.map_multiset_prod,
    Multiset.map_map, IsRoot.def, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at h
  obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 h
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
  refine ⟨z, hz, ?_⟩
  simp only [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C] at e
  exact sub_eq_zero.1 e

theorem rpow_inj {q y z : ℝ} (hq : 1 < q) (h : q ^ y = q ^ z) : y = z := by
  have h0 : 0 < q := by linarith
  have := congrArg Real.log h
  rw [Real.log_rpow h0, Real.log_rpow h0] at this
  exact mul_right_cancel₀ (Real.log_pos hq).ne' this

theorem frEig_of (hA : AMs) : FrEig := by
  intro l m _ x ι r φ hrep hl hd hu hs htr f hf μ h1 h2
  have := x.fd; have := x.max
  have hg : f⁻¹ ∈ x.W := inv_mem (mem_weilGroup_of_isFrob hf)
  have hdeg : deg x.k x.P f⁻¹ = -1 := by rw [deg_inv (mem_weilGroup_of_isFrob hf), deg_frob hf]
  have tr : ∀ N : ℕ, 0 < N → ι ((gen r f⁻¹) ^ N).val.trace = ((SymmetricPowerDeduction.Loc.sat φ).map (· ^ N)).sum := by
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [← gen_pow_succ_of_mem_weil hrep hg k, htr _ (pow_mem hg _)]
    refine chP_eq_satake_power_sum hu (pow_mem hg _) (k + 1) ?_
    rw [← zpow_natCast, deg_zpow hg, hdeg]
    push_cast; ring
  have hc := ((hA.2.2 l m ι (gen r f⁻¹) (SymmetricPowerDeduction.Loc.sat φ) (sat_ne hu)).1).2 tr
  obtain ⟨z, hz, rfl⟩ := eig_mem ι _ _ hc h1
  obtain ⟨z', hz', e⟩ := eig_mem ι _ _ hc h2
  have e' : (x.q : ℂ)⁻¹ * z = z' := by
    have := congrArg ι e
    rwa [map_mul, map_inv₀, map_natCast, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at this
  obtain ⟨a, ha, na⟩ := sat_norm hu hz
  obtain ⟨b, hb, nb⟩ := sat_norm hu hz'
  have q1 : (1 : ℝ) < x.q := by exact_mod_cast q_pos x
  have hq0 : (0 : ℝ) < x.q := by linarith
  have key : (x.q : ℝ) ^ (-b.2) = (x.q : ℝ) ^ (-1 + -a.2) := by
    rw [← nb, ← e', norm_mul, na, norm_inv, Complex.norm_natCast, Real.rpow_add hq0, Real.rpow_neg_one]
  have eb := rpow_inj q1 key
  obtain ⟨c, hc'⟩ := hs
  have A := abs_lt.1 (hc' a ha)
  have B := abs_lt.1 (hc' b hb)
  linarith [A.1, A.2, B.1, B.2]

end RegularReciprocity.SphericalLocalCompatibility
end
end
