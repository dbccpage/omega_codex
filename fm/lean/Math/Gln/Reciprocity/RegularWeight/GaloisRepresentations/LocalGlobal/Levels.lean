import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.SphericalPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.WeightMonodromyVariants
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyReal
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.SelfDualUnitary
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.UnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.PoleCounts
section
open scoped NumberField Polynomial Classical Pointwise
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SphericalLocalCompatibility
open DworkFamily.St
open AdelicSymplecticBasics (Pl)
def LatSt : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ρ : Rep p n), IsRep F ρ → St.IsSemisimpleOver F ρ →
  ∃ r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal F) (AutomorphyLiftingStatement.gen r) ∧ St.Iso F ρ (AutomorphyLiftingStatement.gen r)
def AttachedLatticeTwist : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N)) (e : ℤ)
  (φ : RamanujanSelberg.G F N → ℂ) (ρ : Rep p N) (r : AutomorphyLiftingStatement.Rep N (AutomorphyLiftingStatement.Ol p)), 0 < N →
  (∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl F) a, v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
    (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a) →
  St.IsUnramifiedAlmostEverywhere F ρ → St.AttachedAlmostEverywhere ι φ e ρ → AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r → St.Iso F ρ (AutomorphyLiftingStatement.gen r) →
  AutomorphyLifting.E.IsAttachedHalfExponent (Pi.twAbs ((e : ℂ) / 2)) ι (AutomorphyLifting.E.hf N) r
theorem unr_iso {p n : ℕ} [Fact p.Prime] {F : Fld} {P : Ideal Zb} {ρ ρ' : Rep p n} (h : St.Iso F ρ ρ')
    (u : St.UnrAt F P ρ') : St.UnrAt F P ρ := by
  obtain ⟨X, hX⟩ := h
  intro g hg
  have e := hX g hg.2
  rw [u g hg] at e
  have : ρ g = X⁻¹ * 1 * X := by rw [e]; group
  rw [this]; group
theorem unr_iso' {p n : ℕ} [Fact p.Prime] {F : Fld} {P : Ideal Zb} {ρ ρ' : Rep p n} (h : St.Iso F ρ ρ')
    (u : St.UnrAt F P ρ) : St.UnrAt F P ρ' := by
  obtain ⟨X, hX⟩ := h
  intro g hg
  rw [hX g hg.2, u g hg]
  group
theorem semisimple_of_irreducible₇ {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p n} (h : St.Irr F ρ) : St.IsSemisimpleOver F ρ := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun g _ v _ => Submodule.mem_top, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, Matrix.mulVec_zero], isCompl_top_bot⟩
theorem match_iso {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {e : ℤ} {P : Ideal Zb} {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} {ρ ρ' : Rep p n} (h : St.Iso F ρ ρ') (m : St.MatchAt ι e ρ' P v a) : St.MatchAt ι e ρ P v a := by
  obtain ⟨X, hX⟩ := h
  intro f hf
  rw [← m f hf, hX f⁻¹ (inv_mem hf.1)]
  simp only [Units.val_mul]
  rw [Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj X _).symm
theorem allOf_of (hL : UnramifiedOfUnramifiedTrace) (hD : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterDimension) (hU : SphUnr) (hR : RegularAlgebraicParameterBound) (hW : UnrFr) (hSP : SatPar)
    (hPT : ParTShift) (hT : RegularAlgebraicPatching.TwAbsF) (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hDn : W0.LDown) (hLat : LatSt) (hAt : AttachedLatticeTwist) :
    RegularReciprocity.LocalGlobal₂.AllOf := by
  intro hL3 hS p _ F _ ι f e hF hreg hsat
  obtain ⟨ρ, hρ, hss, hun, hatt⟩ := hL3 p F ι f e hF hreg hsat
  obtain ⟨π, hn, hs, hi⟩ := hDn F f.n f.φ hF f.pos f.cusp
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ := π
  change N = f.n at hn
  obtain ⟨n, pos, φ, cusp⟩ := f
  change N = n at hn
  subst hn
  have hra : (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic := hRA F N Pi e hN fun τ => by
    obtain ⟨j, rfl⟩ := RegularAlgebraicPatching.ext_emb' τ
    obtain ⟨l, h1, h2, h3⟩ := hreg (j.comp (algebraMap F Qb))
    have e1 : Pi.inf (j.comp (algebraMap F Qb)) = l := hi j l h1
    rw [e1]
    exact ⟨h2, h3⟩
  have hs' : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl F) a, v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
      (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a :=
    fun P hP v a hv ha => RegularAlgebraicPatching.down_at hDn fd Pi hN hUn hs hP hv ha
  obtain ⟨r, hr, hsr, hiso⟩ := hLat p N F ρ hρ hss
  have ha : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r := ⟨hAt p ι F N Pi e φ ρ r hN hs' hun hatt hr hiso, hsr⟩
  refine ⟨ρ, hρ, hss, fun P v a hP hpP hv ha' => ?_⟩
  obtain ⟨s1, s2⟩ := hs' P hP v a hv ha'
  obtain ⟨u, m⟩ := atP hL hS hD hU hR hW hSP hPT hT ι hF hN Pi e hra r ha P hP hpP v hv a s1 s2
  exact ⟨unr_iso hiso u, match_iso hiso m⟩
open DworkFamily.St
open AdelicSymplecticBasics (Pl)
def UnrRev : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : WeilDeligneTheory.Pt) (ι : Ql l ≃+* ℂ) (r : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol l)),
  AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal x.k) r → (l : Zb) ∉ x.P → AutomorphyLiftingStatement.Unram x.k x.P (AutomorphyLiftingStatement.gen r) →
  SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf x) (WeilDeligneTheory.wdPar x ι fun g => (AutomorphyLiftingStatement.gen r g).val)
def UnrSph : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (P : Ideal Zb) (hP : P.IsMaximal), 0 < m →
  SymmetricPowerDeduction.Loc.Unr (l := WeilDeligneTheory.locOf (π.pt P hP)) (π.normalizedTwistParameter P hP) → (π.loc P hP).Sph
def SphInv : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin N)) (v : Pl k) (y : ℂ), 0 < N →
  ((Pi.twAbs y).loc v).Sph → (Pi.loc v).Sph
theorem regularAlgebraic_twAbs_half {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {N : ℕ} (hN : 0 < N) (ι : Ql p ≃+* ℂ)
    (μ : (Qb →+* Ql p) → Multiset ℤ) (φ : RamanujanSelberg.G F N → ℂ) (e : ℤ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin N)) (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic)
    (hreg : ∀ j, (μ j).Nodup) (hwt : St.Wt ι φ e μ)
    (hi : ∀ (j : Qb →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter (j.comp (algebraMap F Qb)) φ l → Pi.inf (j.comp (algebraMap F Qb)) = l) :
    (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic := hRA F N Pi e hN fun τ => by
  obtain ⟨j', rfl⟩ := RegularAlgebraicPatching.ext_emb' τ
  have hj : ι.toRingHom.comp ((ι.symm.toRingHom.comp j').comp (algebraMap F Qb)) = j'.comp (algebraMap F Qb) := by
    ext x; simp
  have h1 := hwt (ι.symm.toRingHom.comp j')
  rw [hj] at h1
  rw [hi j' _ h1]
  refine ⟨(hreg _).map fun a b h => by exact_mod_cast (sub_right_injective h : (a : ℂ) = b), fun z hz => ?_⟩
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨-m, by push_cast; ring⟩
theorem levOf_of (hU : SphUnr) (hW : UnrFr) (hSP : SatPar) (hPT : ParTShift) (hT : RegularAlgebraicPatching.TwAbsF)
    (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hDn : W0.LDown) (hUp : W0.LUp) (hLat : LatSt) (hAt : AttachedLatticeTwist) (hUR : UnrRev) (hUS : UnrSph)
    (hSI : SphInv) : RegularReciprocity.LocalGlobal₂.LevOf := by
  intro hF k hL4 p n _ F _ ι μ ρ hcm hn hg hirr
  obtain ⟨φ, e, hc, hwt, hatt⟩ := hL4 p n F ι μ ρ hcm hn hg hirr
  obtain ⟨π, hrk, hs, hi⟩ := hDn F n φ hcm hn hc
  obtain ⟨φ', hc', hsat', hinf'⟩ := hUp F n π hcm hrk
  refine ⟨φ', e, hc', fun j => ?_, ?_⟩
  · have := hi (ι.toRingHom.comp j) _ (hwt j)
    have h2 := hinf' (ι.toRingHom.comp j)
    rw [this] at h2
    exact h2
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ := π
  change N = n at hrk
  subst hrk
  have hra := regularAlgebraic_twAbs_half hN ι μ φ e Pi hRA (fun j => (hg.reg j).1) hwt (fun j l h => hi j l h)
  have hs' : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl F) a, v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
      (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a :=
    fun P hP v a hv ha => RegularAlgebraicPatching.down_at hDn fd Pi hN hUn hs hP hv ha
  obtain ⟨r, hr, hsr, hiso⟩ := hLat p N F ρ hg.rep (semisimple_of_irreducible₇ hirr)
  have ha : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r := ⟨hAt p ι F N Pi e φ ρ r hN hs' hg.unr hatt hr hiso, hsr⟩
  intro P v hP hpP hv hu
  have hk : RegularReciprocity.Nice (normTwistedCuspForm Pi e).k := ⟨inferInstance, hcm⟩
  have w := hF p N ι (normTwistedCuspForm Pi e) r P hP hN hk hra ha hpP
  have u1 : AutomorphyLiftingStatement.Unram F P (AutomorphyLiftingStatement.gen r) := unr_iso' hiso hu
  have u2 := hUR p N ((normTwistedCuspForm Pi e).pt P hP) ι r ha.1.1 hpP u1
  rw [w] at u2
  have s0 := hUS N (normTwistedCuspForm Pi e) P hP hN u2
  have s1 : (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph := hSI F N Pi _ _ hN s0
  have sw : W0.sph (⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ : W0.C F) P := ⟨hP, s1⟩
  refine ⟨_, hsat' P v hP hv sw, ?_⟩
  have e2 : AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = W0.sat (⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ : W0.C F) P := by
    have e3 : (if hQ : P.IsMaximal then AutomorphicTensorProduct.sat (Pi.loc (WeilDeligneTheory.ptP F fd P hQ).v) else 0) =
        W0.sat (⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ : W0.C F) P := rfl
    rw [dif_pos hP] at e3
    exact e3
  exact match_iso hiso (atW hU hW hSP hPT hT ι hcm hN Pi e hra r ha P hP hpP v hv _ s1 e2 w).2
open DworkFamily.St
open AdelicSymplecticBasics (Pl)
theorem unram_of_gen {p n : ℕ} [Fact p.Prime] {F : Fld} {P : Ideal Zb} {r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)}
    (h : St.UnrAt F P (AutomorphyLiftingStatement.gen r)) : AutomorphyLiftingStatement.Unram F P r := by
  intro g hg
  have e := congrArg Units.val (h g hg)
  apply Units.ext
  refine Matrix.map_injective (f := algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) Subtype.val_injective ?_
  show (r g).val.map _ = (1 : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p)).map _
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact e
theorem attSt (hT : RegularAlgebraicPatching.TwAbsF) : AttachedLatticeTwist := by
  intro p _ ι F _ N Pi e φ ρ r hN hs hun hatt hr hiso
  obtain ⟨B1, hB1⟩ := hun
  obtain ⟨B2, hB2⟩ := hatt
  refine ⟨hr, B1 ∪ B2, fun P hP hoff => ?_⟩
  have o1 : Off B1 P := fun q hq => hoff q (Finset.mem_union_left _ hq)
  have o2 : Off B2 P := fun q hq => hoff q (Finset.mem_union_right _ hq)
  have hv : (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP).asIdeal = P.under (𝓞 F) := ((WeilDeligneTheory.ptP F inferInstance P hP).ov).symm
  obtain ⟨a, ha, hm⟩ := hB2 P (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) hP o2 hv
  obtain ⟨s1, s2⟩ := hs P hP _ a hv ha
  obtain ⟨t1, t2⟩ := hT F N Pi (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) ((e : ℂ) / 2) hN s1
  refine ⟨⟨hP, t1⟩, unram_of_gen (unr_iso' hiso (hB1 P hP o1)), fun f hf => ?_⟩
  have c1 : (AutomorphyLiftingStatement.gen r f⁻¹).val.charpoly = (ρ f⁻¹).val.charpoly := by
    obtain ⟨X, hX⟩ := hiso
    rw [hX f⁻¹ (inv_mem hf.1)]
    simp only [Units.val_mul]
    rw [Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj X _
  rw [c1, hm f hf, Polynomial.map_map]
  have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext x; simp
  rw [hid, Polynomial.map_id]
  unfold AutomorphyLifting.E.hp St.heckePoly
  rw [t2, s2, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp]
  congr 2
  have hpos : 0 < SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) := SymplecticTransfer.residueCard_pos₃ _
  have h0 : (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hq : ((GaloisComparison.qq F P : ℕ) : ℂ) = (SymplecticTransfer.qv (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP) : ℂ) := cast_q_eq_qv (WeilDeligneTheory.ptP F inferInstance P hP)
  have hfN : ((AutomorphyLifting.E.hf N : ℤ) : ℂ) = (N : ℂ) - 1 := by
    simp only [AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  rw [hq, RegularAlgebraicPatching.q_eq, ← RegularAlgebraicPatching.cpow_half_int_eq_sqrt_zpow hpos, hfN, ← mul_assoc, ← Complex.cpow_add _ _ h0]
  congr 2
  push_cast
  ring
end RegularReciprocity.SphericalLocalCompatibility
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)

def Scf : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (e : ℤ)
  (ρ : DworkFamily.St.Rep p f.n), St.IsTotallyRealOrCM F → UnitaryTraceFormula.RegAlgTw f e → St.HasSatakeAlmostEverywhere f.φ → DworkFamily.St.IsRep F ρ → St.IsSemisimpleOver F ρ → St.AttachedAlmostEverywhere ι f.φ e ρ →
  ∃ (Pi : AutomorphicRepresentationsGL.Cusp F (Fin f.n)) (r : AutomorphyLiftingStatement.Rep f.n (AutomorphyLiftingStatement.Ol p)), (normTwistedCuspForm Pi e).π.IsRegularAlgebraic ∧
    AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (normTwistedCuspForm Pi e) p ι r ∧ St.Iso F ρ (AutomorphyLiftingStatement.gen r) ∧ AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r ∧
    ∀ v σ, St.LocOf v f.φ σ → AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v)

def LocalCompatibilityData (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (n : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (v : RamanujanSelberg.Pl F)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (ρ : DworkFamily.St.Rep p n) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) : Prop :=
  0 < n ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v) ∧ St.Over v i ∧ (p : 𝓞 F) ∉ v.asIdeal ∧ DworkFamily.St.IsRep F ρ ∧
    St.Iso F ρ (AutomorphyLiftingStatement.gen r) ∧ AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r

def BTr : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (n : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ)
  (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (ρ : DworkFamily.St.Rep p n) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) a ε rc,
  LocalCorrespondence.IsLocalLanglandsData a ε rc → LocalCompatibilityData p F n Pi v σ i ρ r →
  (∀ (P : Ideal Zb) (hP : P.IsMaximal), v.asIdeal = P.under (𝓞 F) → ∀ g ∈ ((normTwistedCuspForm Pi e).pt P hP).W,
     ι (AutomorphyLiftingStatement.gen r g).val.trace = WeilDeligneTheory.chP ((normTwistedCuspForm Pi e).pt P hP) ((normTwistedCuspForm Pi e).normalizedTwistParameter P hP) g) →
  St.SameWeilCharacter ι ρ i (rc _ _ σ) ((1 - (n : ℂ) + e) / 2)

def WeilDeligneOfParameterEq : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (n : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ)
  (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (ρ : DworkFamily.St.Rep p n) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) a ε rc,
  LocalCorrespondence.IsLocalLanglandsData a ε rc → LocalCompatibilityData p F n Pi v σ i ρ r →
  (∀ (P : Ideal Zb) (hP : P.IsMaximal), v.asIdeal = P.under (𝓞 F) →
     WeilDeligneTheory.wdPar ((normTwistedCuspForm Pi e).pt P hP) ι (fun g => (AutomorphyLiftingStatement.gen r g).val) = (normTwistedCuspForm Pi e).normalizedTwistParameter P hP) →
  St.IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) ((1 - (n : ℂ) + e) / 2)

def NoMonodromyOfTwistedParameter : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ) (v : RamanujanSelberg.Pl F)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) a ε rc, LocalCorrespondence.IsLocalLanglandsData a ε rc → 0 < n → AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v) →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal), v.asIdeal = P.under (𝓞 F) → (rc _ _ σ).N = 0 → AutomorphyLifting.TrivialMonodromyCompatibility.NoN ((normTwistedCuspForm Pi e).normalizedTwistParameter P hP)

theorem not_mem_P {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {p : ℕ} {P : Ideal Zb} (hv : v.asIdeal = P.under (𝓞 F))
    (hp : (p : 𝓞 F) ∉ v.asIdeal) : (p : Zb) ∉ P := by
  intro h
  apply hp
  rw [hv, Ideal.under, Ideal.mem_comap, map_natCast]
  exact h

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)

theorem localGlobalImplications_of_local_steps (hS' : St.GaloisRepExistsAlmostEverywhere → Scf) (hT : BTr) (hW : WeilDeligneOfParameterEq) (hN : NoMonodromyOfTwistedParameter) (hE : LocEx) : RegularReciprocity.LocalGlobal₂.LocalGlobalImplications := by
  intro hL3
  have hS := hS' hL3
  refine ⟨fun hL => ?_, fun hL => ?_, fun hL => ?_⟩
  · intro p _ F _ ι f e hF hreg hsat ρ hρ hss hatt a ε rc hIsL v σ i hloc hov hp
    obtain ⟨Pi, r, hra, hat, hiso, hr, hlink⟩ := hS p F ι f e ρ hF hreg hsat hρ hss hatt
    exact hT p F ι f.n Pi e v σ i ρ r a ε rc hIsL ⟨f.pos, hlink v σ hloc, hov, hp, hρ, hiso, hr⟩
      fun P hP hv => hL p f.n ι (normTwistedCuspForm Pi e) r P hP f.pos ⟨inferInstance, hF⟩ hra hat (not_mem_P hv hp)
  · intro p _ F _ ι f e hF hreg hsat ρ hρ hss hatt a ε rc hIsL v σ i hloc hov hp
    obtain ⟨Pi, r, hra, hat, hiso, hr, hlink⟩ := hS p F ι f e ρ hF hreg hsat hρ hss hatt
    exact hW p F ι f.n Pi e v σ i ρ r a ε rc hIsL ⟨f.pos, hlink v σ hloc, hov, hp, hρ, hiso, hr⟩
      fun P hP hv => hL p f.n ι (normTwistedCuspForm Pi e) r P hP f.pos ⟨inferInstance, hF⟩ hra hat (not_mem_P hv hp)
  · intro p _ F _ ι f e hF hreg hsat ρ hρ hss hatt a ε rc hIsL v σ i hloc hov hp hN0 hcc
    obtain ⟨Pi, r, hra, hat, hiso, hr, hlink⟩ := hS p F ι f e ρ hF hreg hsat hρ hss hatt
    refine hW p F ι f.n Pi e v σ i ρ r a ε rc hIsL ⟨f.pos, hlink v σ hloc, hov, hp, hρ, hiso, hr⟩
      fun P hP hv => hL p f.n ι (normTwistedCuspForm Pi e) r P hP f.pos ⟨inferInstance, hF⟩ hra hat (not_mem_P hv hp)
        (hN F f.n Pi e v σ a ε rc hIsL f.pos (hlink v σ hloc) P hP hv hN0) fun c hc hcP => ?_
    obtain ⟨σ', h'⟩ := hE F (placeUnder₃ (F := F) (c • P) hcP) f hsat
    exact hN F f.n Pi e _ σ' a ε rc hIsL f.pos (hlink _ σ' h') (c • P) hcP rfl
      (hcc _ σ' ⟨c, P, hc, hP, hv, rfl⟩ h')

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)

theorem sphericalCompatibility_of_local_steps (hDn : W0.LDown) (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hLat : SphericalLocalCompatibility.LatSt) (hAt : SphericalLocalCompatibility.AttachedLatticeTwist) (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties)
    (hH : RamanujanSelberg.HkL) (hLD : RamanujanSelberg.LinkedFormLocalComparison) (hM : RamanujanSelberg.StrongMultiplicityOneSatake) (hL3 : St.GaloisRepExistsAlmostEverywhere) (hUq : St.GaloisRepresentationUnique) : Scf := by
  intro p _ F _ ι f e ρ hF hreg hsat hρ hss hatt
  have hun : St.IsUnramifiedAlmostEverywhere F ρ := by
    obtain ⟨ρ', h1, h2, ⟨B, hB⟩, h4⟩ := hL3 p F ι f e hF hreg hsat
    have hI := hUq p f.n F ι f.φ e ρ ρ' f.cusp hρ h1 hss h2 hatt h4
    exact ⟨B, fun P hP ho => SphericalLocalCompatibility.unr_iso hI (hB P hP ho)⟩
  obtain ⟨π, hn, hs, hi⟩ := hDn F f.n f.φ hF f.pos f.cusp
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN, hUn⟩⟩ := π
  change N = f.n at hn
  obtain ⟨n, pos, φ, cusp⟩ := f
  change N = n at hn
  subst hn
  have hra : (Pi.twAbs ((e : ℂ) / 2)).IsRegularAlgebraic := hRA F N Pi e hN fun τ => by
    obtain ⟨j, rfl⟩ := RegularAlgebraicPatching.ext_emb' τ
    obtain ⟨l, h1, h2, h3⟩ := hreg (j.comp (algebraMap F Qb))
    have e1 : Pi.inf (j.comp (algebraMap F Qb)) = l := hi j l h1
    rw [e1]
    exact ⟨h2, h3⟩
  have hs' : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl F) a, v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
      (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal F P hP)) = a :=
    fun P hP v a hv ha => RegularAlgebraicPatching.down_at hDn fd Pi hN hUn hs hP hv ha
  obtain ⟨r, hr, hsr, hiso⟩ := hLat p N F ρ hρ hss
  refine ⟨Pi, r, hra, ⟨hAt p ι F N Pi e φ ρ r hN hs' hun hatt hr hiso, hsr⟩, hiso, hr, fun v σ hloc => ?_⟩
  obtain ⟨ψ, π', hL', hs2, e1⟩ := loc_iso hD hS hN hloc
  have hsat' : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR Pi u := by
    filter_upwards [hsat, hs2] with u ha h1
    obtain ⟨a, ha⟩ := ha
    obtain ⟨P, hP, hv⟩ := exists_over' u
    have h3 := hs' P hP u a hv ha
    rw [← RegularAlgebraicPatching.eq_placeUnderMaximalIdeal hP hv] at h3
    rw [((hLD hH hS F N ψ π' u hL').1 a (h1 a ha)).2]
    exact h3.2.symm
  exact repIso_trans e1 (hM F N π' Pi hN hsat' v).1

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)
open AutomorphicComparison (Rp GLv)

theorem qq_ne_zero (x : WeilDeligneTheory.Pt) : ((GaloisComparison.qq x.k x.P : ℕ) : ℂ) ≠ 0 := by
  have := x.max
  have := WeilDeligneTheory.one_lt_residueCard₁₃ x.k x.P
  exact_mod_cast (show GaloisComparison.qq x.k x.P ≠ 0 by omega)

theorem nrm_add (x : WeilDeligneTheory.Pt) (a b : ℂ) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.nrm x.k x.P (a + b) g = WeilDeligneTheory.nrm x.k x.P a g * WeilDeligneTheory.nrm x.k x.P b g := by
  unfold WeilDeligneTheory.nrm
  rw [mul_add, Complex.cpow_add _ _ (qq_ne_zero x)]

theorem chP_eq_sum (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.chP x φ g = (φ.map fun a : WeilDeligneTheory.IrrF x × ℝ => a.1.1.1 g * WeilDeligneTheory.seg x a.1.2 a.2 g).sum := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [WeilDeligneTheory.chP, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, Pi.mul_apply] at ih ⊢
    rw [ih]
    erw [Multiset.map_cons, Multiset.sum_cons]

theorem seg_add (x : WeilDeligneTheory.Pt) (j : ℕ) (s c : ℂ) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.seg x j (s + c) g = WeilDeligneTheory.nrm x.k x.P c g * WeilDeligneTheory.seg x j s g := by
  unfold WeilDeligneTheory.seg
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show s + c + (j : ℂ) / 2 - i = (s + (j : ℂ) / 2 - i) + c by ring, nrm_add, mul_comm]

theorem chP_shift (x : WeilDeligneTheory.Pt) (c : ℝ) (φ : WeilDeligneTheory.Par x) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.chP x (SymmetricPowerDeduction.Loc.shift c φ) g = WeilDeligneTheory.nrm x.k x.P c g * WeilDeligneTheory.chP x φ g := by
  rw [chP_eq_sum, chP_eq_sum]
  refine Eq.trans ?_ (Multiset.sum_map_mul_left (s := (φ : Multiset (WeilDeligneTheory.IrrF x × ℝ)))
    (f := fun a : WeilDeligneTheory.IrrF x × ℝ => a.1.1.1 g * WeilDeligneTheory.seg x a.1.2 a.2 g) (a := WeilDeligneTheory.nrm x.k x.P c g))
  unfold SymmetricPowerDeduction.Loc.shift
  erw [Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp]
  push_cast
  rw [seg_add]
  ring

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)
open AutomorphicComparison (Rp GLv)

def RecIsoInvariant : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)) (ρ : Rp (GLv (Fin n) x.v)),
  AutomorphicRepresentationsGL.IsIsomorphicRep (π.loc x.v) ρ → AutomorphicRepresentationsGL.rec' x (Fin n) (π.loc x.v) = AutomorphicRepresentationsGL.rec' x (Fin n) ρ

variable {F : Fld} [NumberField F]

def adicCompletionEquivOfEq {v' v : RamanujanSelberg.Pl F} (h : v' = v) : v'.adicCompletion F ≃+* v.adicCompletion F := h ▸ RingEquiv.refl _

theorem transport_of_place_eq {v' v : RamanujanSelberg.Pl F} (h : v' = v) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (adicCompletionEquivOfEq h) := by
  subst h
  exact ⟨fun _ => rfl, rfl⟩

theorem cEq_alg {v' v : RamanujanSelberg.Pl F} (h : v' = v) (a : F) :
    adicCompletionEquivOfEq h (algebraMap F (v'.adicCompletion F) a) = algebraMap F (v.adicCompletion F) a := by
  subst h
  rfl

theorem riso_pull_adicCompletionEquivOfEq {n : ℕ} {v' v : RamanujanSelberg.Pl F} (h : v' = v) (f : ∀ u : RamanujanSelberg.Pl F, Rp (GLv (Fin n) u))
    (Q : Rp (GLv (Fin n) v)) (hQ : AutomorphicRepresentationsGL.IsIsomorphicRep Q (f v)) : AutomorphicRepresentationsGL.IsIsomorphicRep (f v') (AutomorphicRepresentationsGL.Ld.pull (adicCompletionEquivOfEq h) Q) := by
  subst h
  obtain ⟨e, he⟩ := hQ
  refine ⟨e.symm, fun g y => e.injective ?_⟩
  have hg : AutomorphicRepresentationsGL.Ld.gm (adicCompletionEquivOfEq (rfl : v' = v')) g = g := Units.ext rfl
  simp only [AutomorphicRepresentationsGL.Ld.pull, MonoidHom.comp_apply, hg, he, LinearEquiv.apply_symm_apply]

theorem model_key (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant) (hFl : WeilDeligneDictionary.Flat)
    {n : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp F (Fin n)) (e : ℤ) {v : RamanujanSelberg.Pl F} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) a ε rc
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rc) (hI : AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (Pi.loc v)) {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : v.asIdeal = P.under (𝓞 F)) :
    ∃ M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v), (∀ b : F, M.ι (b : Qb) = algebraMap (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (algebraMap F (LocalCorrespondence.lf v).K b)) ∧
      ∀ w, (M.θ w : CharactersWithLocalConditions.G) ∈ ((normTwistedCuspForm Pi e).pt P hP).W ∧
        WeilDeligneTheory.chP _ ((normTwistedCuspForm Pi e).normalizedTwistParameter P hP) (M.θ w) = LocalCorrespondence.LF.nrm ((1 - (n : ℂ) + e) / 2) w * (rc _ _ σ).tr w := by
  have hv' : ((normTwistedCuspForm Pi e).pt P hP).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    hDW (LocalCorrespondence.lf v) ((normTwistedCuspForm Pi e).pt P hP) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  refine ⟨⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, fun b => ?_, fun w => ⟨(θ' w).2, ?_⟩⟩
  · rw [alg' b]
    exact congrArg _ (cEq_alg hv' b)
  · set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
    set x := (normTwistedCuspForm Pi e).pt P hP with hx
    have h1 : AutomorphicRepresentationsGL.Cusp.par x Pi = M.par (rc _ _ σ) := by
      rw [(hMOD a ε rc hL _ M).2.2 n σ]
      exact hRI x n Pi _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => Pi.loc u) (underlyingRep₂ σ) hI)
    have h2 : (normTwistedCuspForm Pi e).normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift ((e : ℝ) / 2) (M.par (rc _ _ σ))) := by
      have h2a := (hPO n x (Pi.twAbs (((e : ℝ) / 2 : ℝ) : ℂ))).2.2.2.1
      have h2b := (hPO n x Pi).2.2.1 ((e : ℝ) / 2)
      have : (((e : ℝ) / 2 : ℝ) : ℂ) = (e : ℂ) / 2 := by push_cast; ring
      rw [this] at h2a h2b
      exact h2a.trans (congrArg _ (h2b.trans (congrArg _ h1)))
    obtain ⟨hN, hV⟩ := hFl (LocalCorrespondence.lf v) M
    have h3 : WeilDeligneTheory.chP ((normTwistedCuspForm Pi e).pt P hP) (M.par (rc _ _ σ)) (M.θ w) = (rc _ _ σ).tr w := by
      erw [(hV n).1 (rc _ _ σ) |>.2.2.1]
      show WeilDeligneTheory.subgroupExtendByZero₃ _ _ = _
      unfold WeilDeligneTheory.subgroupExtendByZero₃
      rw [dif_pos (M.θ w).2]
      exact congrArg _ (M.θ.symm_apply_apply w)
    rw [h2, chP_shift, chP_shift, h3, ← mul_assoc, ← nrm_add, ← hN]
    congr 2
    push_cast
    ring

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)

theorem tr_conj {R : Type} [CommRing R] {n : ℕ} (X A : GL (Fin n) R) : (X * A * X⁻¹).val.trace = A.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem tr_rep {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep F ρ) {t h : AbsGaloisRat}
    (ht : t ∈ CharactersWithLocalConditions.Gal F) (hh : h ∈ CharactersWithLocalConditions.Gal F) : (ρ (t⁻¹ * h * t)).val.trace = (ρ h).val.trace := by
  have h1 : ρ 1 = 1 := by
    have := hρ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_left_cancel (a := ρ 1) (by rw [mul_one]; exact this.symm)
  have h2 : ρ t⁻¹ = (ρ t)⁻¹ := by
    have := hρ.1 t⁻¹ (inv_mem ht) t ht
    rw [inv_mul_cancel, h1] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [hρ.1 _ (mul_mem (inv_mem ht) hh) _ ht, hρ.1 _ (inv_mem ht) _ hh, h2]
  have := tr_conj (ρ t)⁻¹ (ρ h)
  rwa [inv_inv] at this

theorem bTr (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant) (hFl : WeilDeligneDictionary.Flat) (hInd : WeilDeligneDictionary.Indep) : BTr := by
  intro p _ F _ ι n Pi e v σ i ρ r a ε rc hL hD hT w g himg
  obtain ⟨hn, hI, hov, hp, hρ, hiso, hr⟩ := hD
  obtain ⟨P, hP, hv⟩ := exists_over' v
  obtain ⟨M, halg, hM⟩ := model_key hMOD hDW hPO hRI hFl Pi e σ a ε rc hL hI hP hv
  obtain ⟨t, ht⟩ := hInd.1 _ i M.ι
  have htF : t ∈ CharactersWithLocalConditions.Gal F := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply M.ι.injective
    rw [← ht]
    exact (hov ⟨x, hx⟩).trans (halg ⟨x, hx⟩).symm
  obtain ⟨hW, hch⟩ := hM w
  have hhF : (M.θ w : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal F := AutomorphyLiftingStatement.loc_le (WeilDeligneTheory.weilGroup_le_loc hW)
  have hg : g = t⁻¹ * (M.θ w : CharactersWithLocalConditions.G) * t := by
    have e1 : t * g = (M.θ w : CharactersWithLocalConditions.G) * t := AlgEquiv.ext fun z => M.ι.injective (by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ht, himg z, ht z, ← M.eq w (t z)])
    rw [mul_assoc, ← e1, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨X, hX⟩ := hiso
  calc ι (ρ g).val.trace = ι (ρ (M.θ w : CharactersWithLocalConditions.G)).val.trace := by rw [hg, tr_rep hρ htF hhF]
    _ = ι (AutomorphyLiftingStatement.gen r (M.θ w : CharactersWithLocalConditions.G)).val.trace := by rw [hX _ hhF, tr_conj]
    _ = _ := hT P hP hv _ hW
    _ = _ := hch

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)

def DecompositionOfZeroCharacterEmpty : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ), V.prim j = 0 → WeilDeligneTheory.dec x.k x.P (V.prim j) = 0

theorem prim_zero_of {k : Fld} {P : Ideal Zb} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ k P ℂ n) (h0 : V.N = 0) {j : ℕ} (hj : 0 < j) :
    V.prim j = 0 := by
  have hK : ∀ i, 0 < i → V.K i = ⊥ := by
    intro i hi
    unfold WeilDeligneTheory.WeilDeligneRep₂.K
    rw [h0, zero_pow hi.ne']
    simp
  funext g
  unfold WeilDeligneTheory.WeilDeligneRep₂.prim WeilDeligneTheory.subgroupExtendByZero₃
  split_ifs
  · rw [hK j hj, hK (j + 1) (by omega)]
    exact sub_self _
  · rfl

theorem noMonodromy_of_N_eq_zero (hD : DecompositionOfZeroCharacterEmpty) {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (h0 : V.N = 0) :
    AutomorphyLifting.TrivialMonodromyCompatibility.NoN (x := x) V.par := by
  intro a ha
  unfold WeilDeligneTheory.WeilDeligneRep₂.par at ha
  obtain ⟨j, hj, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  show j = 0
  by_contra hj0
  have hp := prim_zero_of V h0 (Nat.pos_of_ne_zero hj0)
  rw [hD x n V j hp] at hc
  exact Multiset.notMem_zero _ hc

theorem noMonodromy_shift_iff {x : WeilDeligneTheory.Pt} (c : ℝ) (φ : WeilDeligneTheory.Par x) : AutomorphyLifting.TrivialMonodromyCompatibility.NoN (SymmetricPowerDeduction.Loc.shift c φ) ↔ AutomorphyLifting.TrivialMonodromyCompatibility.NoN φ := by
  unfold AutomorphyLifting.TrivialMonodromyCompatibility.NoN SymmetricPowerDeduction.Loc.shift
  simp only [Multiset.forall_mem_map_iff]

theorem noMonodromyOfTwistedParameter_of_models (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant) (hD : DecompositionOfZeroCharacterEmpty) : NoMonodromyOfTwistedParameter := by
  intro F _ n Pi e v σ a ε rc hL hn hI P hP hv hN0
  have hv' : ((normTwistedCuspForm Pi e).pt P hP).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    hDW (LocalCorrespondence.lf v) ((normTwistedCuspForm Pi e).pt P hP) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
  set x := (normTwistedCuspForm Pi e).pt P hP with hx
  have h1 : AutomorphicRepresentationsGL.Cusp.par x Pi = M.par (rc _ _ σ) := by
    rw [(hMOD a ε rc hL _ M).2.2 n σ]
    exact hRI x n Pi _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => Pi.loc u) (underlyingRep₂ σ) hI)
  have h2 : (normTwistedCuspForm Pi e).normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift ((e : ℝ) / 2) (M.par (rc _ _ σ))) := by
    have h2a := (hPO n x (Pi.twAbs (((e : ℝ) / 2 : ℝ) : ℂ))).2.2.2.1
    have h2b := (hPO n x Pi).2.2.1 ((e : ℝ) / 2)
    have : (((e : ℝ) / 2 : ℝ) : ℂ) = (e : ℂ) / 2 := by push_cast; ring
    rw [this] at h2a h2b
    exact h2a.trans (congrArg _ (h2b.trans (congrArg _ h1)))
  rw [h2, noMonodromy_shift_iff, noMonodromy_shift_iff]
  exact noMonodromy_of_N_eq_zero hD (M.fl (rc _ _ σ)) hN0

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open RegularReciprocity.SphericalLocalCompatibility (normTwistedCuspForm)

def WdAt : Prop := ∀ (l n : ℕ) [Fact l.Prime] (x : WeilDeligneTheory.Pt) (ι : Ql l ≃+* ℂ) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l))
  (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (c : ℝ), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal x.k) r → (l : Zb) ∉ x.P → V.IsFrobeniusSemisimple →
  WeilDeligneTheory.wdPar x ι (fun g => (AutomorphyLiftingStatement.gen r g).val) = SymmetricPowerDeduction.Loc.shift c V.par →
  ∃ (Fr : CharactersWithLocalConditions.G) (t : CharactersWithLocalConditions.G → Ql l) (u X : GL (Fin n) ℂ), Fr ∈ x.W ∧ WeilDeligneTheory.deg x.k x.P Fr = -1 ∧ WeilDeligneTheory.IsTameInertiaHom x.k x.P t ∧
    IsNilpotent (u.val - 1) ∧ (∀ w, Commute u.val (V.ρ w)) ∧ Commute u.val V.N ∧
    ∀ (m : ℤ) (σ : CharactersWithLocalConditions.G) (w : x.W), σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → (w : CharactersWithLocalConditions.G) = Fr ^ m * σ →
      (AutomorphyLiftingStatement.gen r w).val.map ι * X.val =
        X.val * (WeilDeligneTheory.nrm x.k x.P c w • (V.ρ w * (u ^ m).val * IsNilpotent.exp (ι (t σ) • V.N)))

def ThC : Prop := ∀ (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x), ContinuousOn (fun a : x.W => (M.θ a : CharactersWithLocalConditions.G)) {a | LocalCorrespondence.LF.deg a = 0}

def InertiaEqDegreeZero : Prop := ∀ (x : WeilDeligneTheory.Pt) (g : CharactersWithLocalConditions.G), (g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → g ∈ x.W) ∧
  (g ∈ x.W → (WeilDeligneTheory.deg x.k x.P g = 0 ↔ g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P))

theorem shift_shift {x : WeilDeligneTheory.Pt} (a b : ℝ) (φ : WeilDeligneTheory.Par x) :
    SymmetricPowerDeduction.Loc.shift a (SymmetricPowerDeduction.Loc.shift b φ) = SymmetricPowerDeduction.Loc.shift (b + a) φ := by
  unfold SymmetricPowerDeduction.Loc.shift
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => ?_
  simp only [Function.comp, add_assoc]

theorem rep_conj {p n : ℕ} [Fact p.Prime] {F : Fld} {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep F ρ) {s h : AbsGaloisRat}
    (hs : s ∈ CharactersWithLocalConditions.Gal F) (hh : h ∈ CharactersWithLocalConditions.Gal F) (hρi : ρ s⁻¹ = (ρ s)⁻¹) (Y R : GL (Fin n) (Ql p)) (hY : R = Y * ρ h * Y⁻¹) :
    ρ (s⁻¹ * h * s) = (Y * ρ s)⁻¹ * R * (Y * ρ s) := by
  rw [hρ.1 _ (mul_mem (inv_mem hs) hh) _ hs, hρ.1 _ (inv_mem hs) _ hh, hρi, hY]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem mat_fin {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (Z G : GL (Fin n) (Ql p)) (X : GL (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (h : G.val.map ι * X.val = X.val * R) :
    (Z⁻¹ * G * Z).val.map ι * ((Matrix.GeneralLinearGroup.map ι.toRingHom Z)⁻¹ * X).val =
      ((Matrix.GeneralLinearGroup.map ι.toRingHom Z)⁻¹ * X).val * R := by
  have hmap : ∀ A : GL (Fin n) (Ql p), A.val.map ι = (Matrix.GeneralLinearGroup.map ι.toRingHom A).val := fun A => rfl
  rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, hmap, hmap, hmap, map_inv, Units.val_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ X.val, Units.mul_inv, Matrix.one_mul, ← hmap, h,
    Matrix.mul_assoc]

theorem fin_step {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (ρ : DworkFamily.St.Rep p n) (g : AbsGaloisRat) (Y Zs Gw : GL (Fin n) (Ql p))
    (X : GL (Fin n) ℂ) (R R' : Matrix (Fin n) (Fin n) ℂ) (e3 : ρ g = (Y * Zs)⁻¹ * Gw * (Y * Zs))
    (key : Gw.val.map ι * X.val = X.val * R) (hR : R = R') :
    (ρ g).val.map ι * ((Matrix.GeneralLinearGroup.map ι.toRingHom (Y * Zs))⁻¹ * X).val =
      ((Matrix.GeneralLinearGroup.map ι.toRingHom (Y * Zs))⁻¹ * X).val * R' := by
  rw [e3, ← hR]
  exact mat_fin ι _ _ X _ key

set_option maxHeartbeats 1000000 in
theorem bWD (hMOD : LocalCorrespondence.MOD) (hDW : LocalCorrespondence.ModelExistsAtPoint) (hPO : AutomorphicRepresentationsGL.T.ParOps) (hRI : RecIsoInvariant) (hFl : WeilDeligneDictionary.Flat) (hInd : WeilDeligneDictionary.Indep)
    (hA : WdAt) (hTh : ThC) (hDg : InertiaEqDegreeZero) : WeilDeligneOfParameterEq := by
  intro p _ F _ ι n Pi e v σ i ρ r a ε rc hL hD hW'
  obtain ⟨hn, hI, hov, hp, hρ, hiso, hr⟩ := hD
  obtain ⟨P, hP, hv⟩ := exists_over' v
  have hv' : ((normTwistedCuspForm Pi e).pt P hP).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    hDW (LocalCorrespondence.lf v) ((normTwistedCuspForm Pi e).pt P hP) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
  have h1 : AutomorphicRepresentationsGL.Cusp.par ((normTwistedCuspForm Pi e).pt P hP) Pi = M.par (rc _ _ σ) := by
    rw [(hMOD a ε rc hL _ M).2.2 n σ]
    exact hRI ((normTwistedCuspForm Pi e).pt P hP) n Pi _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => Pi.loc u) (underlyingRep₂ σ) hI)
  have h2 : (normTwistedCuspForm Pi e).normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift ((e : ℝ) / 2) (M.par (rc _ _ σ))) := by
    have h2a := (hPO n ((normTwistedCuspForm Pi e).pt P hP) (Pi.twAbs (((e : ℝ) / 2 : ℝ) : ℂ))).2.2.2.1
    have h2b := (hPO n ((normTwistedCuspForm Pi e).pt P hP) Pi).2.2.1 ((e : ℝ) / 2)
    have : (((e : ℝ) / 2 : ℝ) : ℂ) = (e : ℂ) / 2 := by push_cast; ring
    rw [this] at h2a h2b
    exact h2a.trans (congrArg _ (h2b.trans (congrArg _ h1)))
  rw [shift_shift] at h2
  obtain ⟨hN, hV⟩ := hFl (LocalCorrespondence.lf v) M
  obtain ⟨Fr, t, u, X, hF, hdF, hT, hu, huρ, huN, hmain⟩ := hA p n ((normTwistedCuspForm Pi e).pt P hP) ι r (M.fl (rc _ _ σ)) _ hr (not_mem_P hv hp)
    ((hV n).1 (rc _ _ σ)).1 ((hW' P hP hv).trans h2)
  obtain ⟨s, hs⟩ := hInd.1 _ i M.ι
  have hsF : s ∈ CharactersWithLocalConditions.Gal F := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply M.ι.injective
    rw [← hs]
    exact (hov ⟨y, hy⟩).trans ((alg' ⟨y, hy⟩).trans (congrArg _ (cEq_alg hv' _))).symm
  obtain ⟨Y, hY⟩ := hiso
  have hθΦ : (θ' (θ'.symm ⟨Fr, hF⟩) : CharactersWithLocalConditions.G) = Fr := by rw [MulEquiv.apply_symm_apply]
  have hII : ∀ b : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg b = 0 → (θ' b : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup ((normTwistedCuspForm Pi e).pt P hP).k ((normTwistedCuspForm Pi e).pt P hP).P := fun b hb =>
    ((hDg ((normTwistedCuspForm Pi e).pt P hP) _).2 (θ' b).2).1 (by rw [deg' b]; exact hb)
  have hfl : ∀ w, (M.fl (rc _ _ σ)).ρ (θ' w) = (rc _ _ σ).ρ w := fun w => by
    show (rc _ _ σ).ρ (θ'.symm (θ' w)) = _
    rw [MulEquiv.symm_apply_apply]
  have h1ρ : ρ 1 = 1 := by
    have := hρ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_left_cancel (a := ρ 1) (by rw [mul_one]; exact this.symm)
  have hρi : ρ s⁻¹ = (ρ s)⁻¹ := by
    have := hρ.1 s⁻¹ (inv_mem hsF) s hsF
    rw [inv_mul_cancel, h1ρ] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  refine ⟨θ'.symm ⟨Fr, hF⟩, fun b => t (θ' b), u,
    (Matrix.GeneralLinearGroup.map ι.toRingHom (Y * ρ s))⁻¹ * X, ?_, ?_, ?_, ?_, hu, ?_, huN, ?_⟩
  · have := deg' (θ'.symm ⟨Fr, hF⟩)
    rw [hθΦ, hdF] at this
    exact this.symm
  · intro b c hb hc
    show t ((θ' (b * c) : CharactersWithLocalConditions.G)) = t (θ' b) + t (θ' c)
    rw [map_mul, Subgroup.coe_mul]
    exact hT.1 _ (hII b hb) _ (hII c hc)
  · exact hT.2.1.comp (hTh _ M) fun b hb => hII b hb
  · obtain ⟨a0, ha0, hne⟩ := hT.2.2
    refine ⟨θ'.symm ⟨a0, (hDg ((normTwistedCuspForm Pi e).pt P hP) a0).1 ha0⟩, ?_, ?_⟩
    · rw [← deg', MulEquiv.apply_symm_apply]
      exact ((hDg ((normTwistedCuspForm Pi e).pt P hP) a0).2 ((hDg ((normTwistedCuspForm Pi e).pt P hP) a0).1 ha0)).2 ha0
    · show t (θ' (θ'.symm ⟨a0, _⟩) : CharactersWithLocalConditions.G) ≠ 0
      rw [MulEquiv.apply_symm_apply]
      exact hne
  · intro w
    have := huρ (θ' w)
    rwa [hfl] at this
  · intro m b g hb himg
    obtain ⟨w0, hw0⟩ : ∃ w0 : ((normTwistedCuspForm Pi e).pt P hP).W, θ' ((θ'.symm ⟨Fr, hF⟩) ^ m * b) = w0 := ⟨_, rfl⟩
    have hw : (w0 : CharactersWithLocalConditions.G) = Fr ^ m * (θ' b : CharactersWithLocalConditions.G) := by
      rw [← hw0, map_mul, map_zpow, MulEquiv.apply_symm_apply, Subgroup.coe_mul, Subgroup.coe_zpow]
    have key := hmain m (θ' b) w0 (hII b hb) hw
    have hρw : (M.fl (rc _ _ σ)).ρ w0 = (rc _ _ σ).ρ ((θ'.symm ⟨Fr, hF⟩) ^ m * b) := by rw [← hw0, hfl]
    have hnw : ∀ c, WeilDeligneTheory.nrm ((normTwistedCuspForm Pi e).pt P hP).k ((normTwistedCuspForm Pi e).pt P hP).P c (w0 : CharactersWithLocalConditions.G) =
        LocalCorrespondence.LF.nrm c ((θ'.symm ⟨Fr, hF⟩) ^ m * b) := fun c => by rw [← hw0, hN]
    have hwF : (w0 : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal F := AutomorphyLiftingStatement.loc_le (WeilDeligneTheory.weilGroup_le_loc w0.2)
    have hg : g = s⁻¹ * (w0 : CharactersWithLocalConditions.G) * s := by
      have e1 : s * g = (w0 : CharactersWithLocalConditions.G) * s := AlgEquiv.ext fun z => ι'.injective
        ((hs (g z)).symm.trans ((himg z).trans ((congrArg _ (hs z)).trans (by rw [← hw0]; exact (eq' _ (s z)).symm))))
      rw [mul_assoc, ← e1, ← mul_assoc, inv_mul_cancel, one_mul]
    subst hg
    have hc : (((e : ℝ) / 2 + (1 - (n : ℝ)) / 2 : ℝ) : ℂ) = (1 - (n : ℂ) + e) / 2 := by push_cast; ring
    have e3 : ρ (s⁻¹ * (w0 : CharactersWithLocalConditions.G) * s) = (Y * ρ s)⁻¹ * AutomorphyLiftingStatement.gen r (w0 : CharactersWithLocalConditions.G) * (Y * ρ s) :=
      rep_conj hρ hsF hwF hρi Y (AutomorphyLiftingStatement.gen r (w0 : CharactersWithLocalConditions.G)) (hY _ hwF)
    refine fin_step ι ρ _ Y (ρ s) (AutomorphyLiftingStatement.gen r (w0 : CharactersWithLocalConditions.G)) X _ _ e3 key ?_
    rw [hnw, hρw, hc]
    rfl

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂

theorem fix_span (E : IntermediateField ℚ CharactersWithLocalConditions.Qb) [FiniteDimensional ℚ E] (g : CharactersWithLocalConditions.G)
    (h : ∀ i, g ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb) = ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)) : g ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have hf : (g.toAlgHom.toLinearMap.comp E.val.toLinearMap : E →ₗ[ℚ] CharactersWithLocalConditions.Qb) = E.val.toLinearMap :=
    (Module.finBasis ℚ E).ext fun i => h i
  exact LinearMap.congr_fun hf ⟨z, hz⟩

theorem fix_nhds (x : LocalCorrespondence.LF) (y : x.Kb) : {σ : x.Kb ≃ₐ[x.K] x.Kb | σ y = y} ∈ nhds (1 : x.Kb ≃ₐ[x.K] x.Kb) := by
  have hI : IsIntegral x.K y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional x.K (IntermediateField.adjoin x.K {y}) := IntermediateField.adjoin.finiteDimensional hI
  refine Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin x.K {y})).mem_nhds (one_mem _)) fun σ hσ => ?_
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ y (IntermediateField.mem_adjoin_simple_self x.K y)

theorem thC : ThC := by
  intro x M
  have hc : Continuous ((Subgroup.subtype _).comp M.θ.toMonoidHom) := by
    refine continuous_of_continuousAt_one _ ?_
    rw [ContinuousAt, map_one]
    intro N hN
    obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb N).1 hN
    have hpr : Continuous fun a : x.W => (a : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 :=
      continuous_fst.comp continuous_subtype_val
    have hV : {a : x.W | ∀ i, (a : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).1 (M.ι ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)) =
        M.ι ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)} ∈ nhds (1 : x.W) := by
      rw [Set.ofPred_forall]
      refine Filter.iInter_mem.2 fun i => ?_
      exact (hpr.continuousAt (x := 1)).preimage_mem_nhds (by exact fix_nhds x (M.ι ((Module.finBasis ℚ E) i : CharactersWithLocalConditions.Qb)))
    refine Filter.mem_map.2 (Filter.mem_of_superset hV fun a ha => hsub ?_)
    refine fix_span E _ fun i => M.ι.injective ?_
    exact (M.eq a _).trans (ha i)
  exact hc.continuousOn

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂

def WdEx : Prop := ∀ (l n : ℕ) [Fact l.Prime] (x : WeilDeligneTheory.Pt) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l)), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal x.k) r →
  (l : Zb) ∉ x.P → WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P (fun g => (AutomorphyLiftingStatement.gen r g).val) (WeilDeligneTheory.wd x.k x.P fun g => (AutomorphyLiftingStatement.gen r g).val)

def FrobeniusSemisimplificationExists : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n), ∃ V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n, V'.IsFrobeniusSemisimple ∧
  V'.par = V.par ∧ V'.N = V.N ∧ ∃ (F : x.W) (u : GL (Fin n) ℂ), WeilDeligneTheory.deg x.k x.P F = -1 ∧ IsNilpotent (u.val - 1) ∧
  (∀ w, Commute u.val (V.ρ w)) ∧ ∀ w, V'.ρ w = V.ρ w * (u ^ WeilDeligneTheory.deg x.k x.P w).val

def TwEx : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (c : ℝ), V.IsFrobeniusSemisimple → ∃ V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n, V'.IsFrobeniusSemisimple ∧
  V'.N = V.N ∧ (∀ w, V'.ρ w = WeilDeligneTheory.nrm x.k x.P c (w : CharactersWithLocalConditions.G) • V.ρ w) ∧ V'.par = (SymmetricPowerDeduction.Loc.shift c V.par : WeilDeligneTheory.Par x)

def IsoPar : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n), V.IsFrobeniusSemisimple → V'.IsFrobeniusSemisimple → V.par = V'.par → V.Iso V'

def NrmNe : Prop := ∀ (x : WeilDeligneTheory.Pt) (c : ℂ) (g : CharactersWithLocalConditions.G), WeilDeligneTheory.nrm x.k x.P c g ≠ 0

def DegFr : Prop := ∀ (x : WeilDeligneTheory.Pt) (F : CharactersWithLocalConditions.G), CharactersWithLocalConditions.IsFrob x.k x.P F⁻¹ → F ∈ x.W ∧ WeilDeligneTheory.deg x.k x.P F = -1 ∧
  ∀ (m : ℤ) (σ : CharactersWithLocalConditions.G), σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → WeilDeligneTheory.deg x.k x.P (F ^ m * σ) = -m

theorem exp_conj {A : Type} [Ring A] [Algebra ℚ A] {g M M' : A} (h : g * M = M' * g) (hM : IsNilpotent M)
    (hM' : IsNilpotent M') : g * IsNilpotent.exp M = IsNilpotent.exp M' * g := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨b, hb⟩ := hM'
  rw [IsNilpotent.exp_eq_sum (k := a + b) (by rw [pow_add, ha, zero_mul]),
    IsNilpotent.exp_eq_sum (k := a + b) (by rw [pow_add, hb, mul_zero]), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]

theorem map_exp {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (Ql l))
    (h : IsNilpotent M) : (IsNilpotent.exp M).map ι = IsNilpotent.exp (M.map ι) := by
  obtain ⟨k, hk⟩ := h
  have hk' : (M.map ι) ^ k = 0 := by
    have := congrArg ι.toRingHom.mapMatrix hk
    rwa [map_pow, map_zero] at this
  rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hk']
  change ι.toRingHom.mapMatrix _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_rat_smul, map_pow]
  rfl

theorem conj_comm {n : ℕ} (Y u : GL (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) (hY : Y.val * A = B * Y.val)
    (h : Commute u.val A) : Commute (Y * u * Y⁻¹).val B := by
  have hB : B = Y.val * A * Y⁻¹.val := by rw [hY, mul_assoc, Units.mul_inv, mul_one]
  rw [hB]
  simp only [Commute, SemiconjBy, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc u.val, h.eq, mul_assoc]

theorem comm_unsmul {n : ℕ} {M B : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} (ha : a ≠ 0) (h : Commute M (a • B)) :
    Commute M B := by
  have := h.smul_right a⁻¹
  rwa [inv_smul_smul₀ ha] at this

theorem nil_conj {n : ℕ} (Y u : GL (Fin n) ℂ) (h : IsNilpotent (u.val - 1)) : IsNilpotent ((Y * u * Y⁻¹).val - 1) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have e : (Y * u * Y⁻¹).val - 1 = Y.val * (u.val - 1) * Y⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
  rw [e, Units.conj_pow, hk, mul_zero, zero_mul]

theorem wdAt_of (hWd : WdEx) (hFs : FrobeniusSemisimplificationExists) (hTw : TwEx) (hIso : IsoPar) (hNe : NrmNe) (hDF : DegFr) : WdAt := by
  intro l n _ x ι r V c hr hl hV hpar
  obtain ⟨F, t, hF, hT, hW⟩ := hWd l n x r hr hl
  rw [WeilDeligneTheory.wdPar] at hpar
  generalize (WeilDeligneTheory.wd x.k x.P fun g => (AutomorphyLiftingStatement.gen r g).val) = W at hW hpar
  obtain ⟨W', hW'F, hW'p, hW'N, F0, u0, hF0, hu0, hu0c, hW'ρ⟩ := hFs x n (W.map ι.toRingHom)
  obtain ⟨Vc, hVcF, hVcN, hVcρ, hVcp⟩ := hTw x n V c hV
  obtain ⟨Y, hYN, hYρ⟩ := hIso x n W' Vc hW'F hVcF (hW'p.trans (hpar.trans hVcp.symm))
  obtain ⟨hFW, hdF, hdeg⟩ := hDF x F hF
  have huN : Commute u0.val (W.map ι.toRingHom).N := by
    have r1 := W'.rel F0
    have r2 := (W.map ι.toRingHom).rel F0
    rw [hW'ρ F0, hW'N, hF0, zpow_neg_one] at r1
    rw [hF0] at r2
    have hA : IsUnit ((W.map ι.toRingHom).ρ F0) := (Group.isUnit F0).map _
    refine Commute.units_inv_left_iff.1 (hA.mul_left_cancel ?_)
    calc (W.map ι.toRingHom).ρ F0 * ((u0⁻¹ : GL (Fin n) ℂ).val * (W.map ι.toRingHom).N)
        = (W.map ι.toRingHom).ρ F0 * (u0⁻¹ : GL (Fin n) ℂ).val * (W.map ι.toRingHom).N := (mul_assoc _ _ _).symm
      _ = _ := r1
      _ = ((GaloisComparison.qq x.k x.P : ℂ) ^ (-1 : ℤ) • ((W.map ι.toRingHom).N * (W.map ι.toRingHom).ρ F0)) *
          (u0⁻¹ : GL (Fin n) ℂ).val := by rw [smul_mul_assoc, mul_assoc]
      _ = (W.map ι.toRingHom).ρ F0 * (W.map ι.toRingHom).N * (u0⁻¹ : GL (Fin n) ℂ).val := by rw [r2]
      _ = _ := mul_assoc _ _ _
  have hu0W' : ∀ w, Commute u0.val (W'.ρ w) := fun w => by
    rw [hW'ρ w]
    exact (hu0c w).mul_right ((Commute.refl u0).zpow_right _).units_val
  refine ⟨F, t, Y * u0 * Y⁻¹, Y⁻¹, hFW, hdF, hT, nil_conj Y u0 hu0, fun w => ?_, ?_, ?_⟩
  · exact comm_unsmul (hNe x c w) (by rw [← hVcρ w]; exact conj_comm Y u0 _ _ (hYρ w) (hu0W' w))
  · rw [← hVcN]
    exact conj_comm Y u0 _ _ hYN (by rw [hW'N]; exact huN)
  · intro m σ w hσ hw
    have e1 : (AutomorphyLiftingStatement.gen r w).val = W.ρ w * IsNilpotent.exp (t σ • W.N) := hW m σ hσ w hw
    have hd : WeilDeligneTheory.deg x.k x.P w = -m := by rw [hw]; exact hdeg m σ hσ
    have e2 : (AutomorphyLiftingStatement.gen r w).val.map ι = (W.map ι.toRingHom).ρ w *
        IsNilpotent.exp (ι (t σ) • (W.map ι.toRingHom).N) := by
      have hs : (t σ • W.N).map ι = ι (t σ) • W.N.map ι := by ext i j; simp
      rw [e1, Matrix.map_mul, map_exp ι _ (W.nil.smul _), hs]
      rfl
    have e3 : (W.map ι.toRingHom).ρ w = W'.ρ w * (u0 ^ m).val := by
      rw [hW'ρ w, hd, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    have e4 : Y.val * IsNilpotent.exp (ι (t σ) • (W.map ι.toRingHom).N) = IsNilpotent.exp (ι (t σ) • V.N) * Y.val :=
      exp_conj (by rw [mul_smul_comm, ← hW'N, hYN, hVcN, smul_mul_assoc]) ((W.map _).nil.smul _) (V.nil.smul _)
    have e5 : Y.val * (u0 ^ m).val = ((Y * u0 * Y⁻¹) ^ m).val * Y.val := by
      rw [conj_zpow]
      simp only [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    have key : Y.val * (AutomorphyLiftingStatement.gen r w).val.map ι = (WeilDeligneTheory.nrm x.k x.P c w • (V.ρ w * ((Y * u0 * Y⁻¹) ^ m).val *
        IsNilpotent.exp (ι (t σ) • V.N))) * Y.val := by
      rw [e2, e3, ← mul_assoc, ← mul_assoc, hYρ w, hVcρ w, mul_assoc _ Y.val, e5, mul_assoc, mul_assoc, e4]
      simp only [smul_mul_assoc, mul_assoc]
    calc (AutomorphyLiftingStatement.gen r w).val.map ι * (Y⁻¹ : GL (Fin n) ℂ).val
        = (Y⁻¹ : GL (Fin n) ℂ).val * (Y.val * (AutomorphyLiftingStatement.gen r w).val.map ι) * (Y⁻¹ : GL (Fin n) ℂ).val := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [key]; simp only [mul_assoc, Units.mul_inv, mul_one]

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂

def FrobeniusDegreeResidue : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Ideal Zb) (j : Qb →+* Ql p) (γ : Γ p) (a b a1 b1 : ℕ),
  P.IsMaximal → Ind j P → (∀ z : Zb, (res j γ • z) ^ p ^ b1 - z ^ p ^ a1 ∈ P) → a + b1 = b + a1 → PadicHodge.Deg γ a b

def ResSpec : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (γ : Γ p) (z : Qb), j (res j γ z) = γ (j z)

def WeilElementHasDegree : Prop := ∀ (x : WeilDeligneTheory.Pt) (g : CharactersWithLocalConditions.G), g ∈ x.W → WeilDeligneTheory.IsDeg x.k x.P g (WeilDeligneTheory.deg x.k x.P g)

theorem padicCl_of (hDW : LocalCorrespondence.ModelExistsAtPoint) (hInd : WeilDeligneDictionary.Indep) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hRS : ResSpec)
    (hDD : WeilElementHasDegree) (hDZ : FrobeniusDegreeResidue) : PadicCl := by
  intro F _ v p _ i hov hp
  obtain ⟨P0, hP0, hv⟩ := exists_over' v
  have hv' : (WeilDeligneTheory.ptP F inferInstance P0 hP0).v = v := HeightOneSpectrum.ext hv.symm
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    hDW (LocalCorrespondence.lf v) (WeilDeligneTheory.ptP F inferInstance P0 hP0) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  obtain ⟨s, hs⟩ := hInd.1 _ i ι'
  have hsF : s ∈ CharactersWithLocalConditions.Gal F := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    apply ι'.injective
    rw [← hs]
    exact (hov ⟨y, hy⟩).trans ((alg' ⟨y, hy⟩).trans (congrArg _ (cEq_alg hv' _))).symm
  have hfix : ∀ a : 𝓞 F, s • (algebraMap (𝓞 F) Zb a) = algebraMap (𝓞 F) Zb a := fun a => by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hsF _ (a : F).2
  have hunder : (s⁻¹ • P0).under (𝓞 F) = P0.under (𝓞 F) := by
    ext a
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff, hfix]
  have hpP0 : (p : Zb) ∈ P0 := by
    have : ((p : 𝓞 F) : 𝓞 F) ∈ P0.under (𝓞 F) := hv ▸ hp
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
    exact this
  obtain ⟨j0, hj0⟩ := (hT p).ex P0 hP0 hpP0
  have hj : Ind (j0.comp (s : Qb →+* Qb)) (s⁻¹ • P0) := fun z => by
    rw [Ideal.mem_inv_pointwise_smul_iff, hj0]
    rfl
  refine ⟨j0.comp (s : Qb →+* Qb), s⁻¹ • P0, ⟨hj, fun z => ?_⟩, (hv.trans hunder.symm), fun w => ?_⟩
  · rw [Ideal.mem_inv_pointwise_smul_iff]
    refine (ind' (s • z)).trans ?_
    rw [hs]
    rfl
  · have hg0W : (θ' w : CharactersWithLocalConditions.G) ∈ (WeilDeligneTheory.ptP F inferInstance P0 hP0).W := (θ' w).2
    have hg0L := WeilDeligneTheory.weilGroup_le_loc hg0W
    have hg0F : (θ' w : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal F := AutomorphyLiftingStatement.loc_le hg0L
    have hg0D : (θ' w : CharactersWithLocalConditions.G) ∈ DecompositionGroupAt P0 := hg0L.1
    obtain ⟨γ, hγ⟩ : (θ' w : CharactersWithLocalConditions.G) ∈ (res j0).range := ((hT p).range P0 j0 hj0).symm ▸ hg0D
    have hres : res (j0.comp (s : Qb →+* Qb)) γ = s⁻¹ * (θ' w : CharactersWithLocalConditions.G) * s := by
      refine AlgEquiv.ext fun z => ?_
      have e := hRS p (j0.comp (s : Qb →+* Qb)) γ z
      have e2 := hRS p j0 γ (s z)
      rw [hγ] at e2
      have e3 : s (res (j0.comp (s : Qb →+* Qb)) γ z) = (θ' w : CharactersWithLocalConditions.G) (s z) := j0.injective (e.trans e2.symm)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e3]
      simp
    have himg : St.IsWeilGroupImage i w (res (j0.comp (s : Qb →+* Qb)) γ) := fun x => by
      rw [hres, hs, hs, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      rw [← AlgEquiv.mul_apply s s⁻¹, mul_inv_cancel, AlgEquiv.one_apply]
      exact eq' w (s x)
    refine ⟨γ, ⟨⟨?_, ?_⟩, himg, fun m a b hm hab => ?_⟩, fun γ' hγ' => ?_⟩
    · have h1 : PadicHodge.res (j0.comp (s : Qb →+* Qb)) γ ∈ (PadicHodge.res (j0.comp (s : Qb →+* Qb))).range := ⟨γ, rfl⟩
      rw [(hT p).range _ _ hj] at h1
      exact h1
    · rw [hres]
      exact (CharactersWithLocalConditions.Gal F).mul_mem ((CharactersWithLocalConditions.Gal F).mul_mem ((CharactersWithLocalConditions.Gal F).inv_mem hsF) hg0F) hsF
    · obtain ⟨-, a1, b1, hd, hz⟩ := hDD _ _ hg0W
      rw [deg' w] at hd
      have hq : GaloisComparison.qq F P0 = p ^ m := by
        rw [← hm]
        unfold GaloisComparison.qq qN
        rw [hunder]
      refine hDZ p P0 j0 γ a b (m * a1) (m * b1) hP0 hj0 (fun z => ?_) ?_
      · have := hz z
        rw [hγ, pow_mul, pow_mul]
        exact hq ▸ this
      · rw [hd] at hab
        zify
        linear_combination hab
    · apply ((hT p).inj (j0.comp (s : Qb →+* Qb))).1
      refine AlgEquiv.ext fun x => i.injective ?_
      exact (hγ'.2.1 x).trans (himg x).symm

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical Pointwise
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂

def DenseJ : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (x : Ql p), ∃ y : Qb, ‖x - j y‖ < 1
def UnitIsFractionOfIntegers : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Ideal Zb) (j : Qb →+* Ql p) (y : Qb), P.IsMaximal → Ind j P →
  ‖j y‖ = 1 → ∃ B C : Zb, B ∉ P ∧ y * B = C
def AlgebraicIntegerNormLeOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (x : Zb), ‖j x‖ ≤ 1

section
variable {p : ℕ} [Fact p.Prime]

theorem norm_add_lt_one₄ {u v : Ql p} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u + v‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max u v).trans_lt (max_lt hu hv)

theorem norm_sub_lt_one₅ {u v : Ql p} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u - v‖ < 1 := by
  rw [sub_eq_add_neg]
  exact norm_add_lt_one₄ hu (by rwa [norm_neg])

theorem norm_pow_le {u : Ql p} (hu : ‖u‖ ≤ 1) (k : ℕ) : ‖u ^ k‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hu

theorem pow_approx {u v : Ql p} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u - v‖ < 1) (k : ℕ) : ‖u ^ k - v ^ k‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : u ^ (k + 1) - v ^ (k + 1) = u * (u ^ k - v ^ k) + (u - v) * v ^ k := by ring
    rw [e]
    refine norm_add_lt_one₄ ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt ih
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le hv k)).trans_lt h

end

theorem deg_base (hD : DenseJ) (hF : UnitIsFractionOfIntegers) (hN : AlgebraicIntegerNormLeOne) (hRS : ResSpec) {p : ℕ} [Fact p.Prime] {P : Ideal Zb}
    {j : Qb →+* Ql p} {γ : Γ p} {a1 b1 : ℕ} (hP : P.IsMaximal) (hj : Ind j P)
    (hz : ∀ z : Zb, (res j γ • z) ^ p ^ b1 - z ^ p ^ a1 ∈ P) (x : Ql p) (hx : ‖x‖ ≤ 1) :
    ‖(γ x) ^ p ^ b1 - x ^ p ^ a1‖ < 1 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have I : ∀ z : Zb, ‖(γ (j z)) ^ p ^ b1 - (j z) ^ p ^ a1‖ < 1 := fun z => by
    have := (hj _).1 (hz z)
    have c : (((res j γ • z) ^ p ^ b1 - z ^ p ^ a1 : Zb) : Qb) = (res j γ (z : Qb)) ^ p ^ b1 - (z : Qb) ^ p ^ a1 := rfl
    rwa [c, map_sub, map_pow, map_pow, hRS] at this
  rcases hx.lt_or_eq with hx1 | hx1
  · refine norm_sub_lt_one₅ ?_ ?_
    · rw [norm_pow, norm_gal]
      exact pow_lt_one₀ (norm_nonneg _) hx1 (pow_pos hp0 _).ne'
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx1 (pow_pos hp0 _).ne'
  obtain ⟨y, hy⟩ := hD p j x
  have h1 : ‖j y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - j y))
      (by rw [norm_neg, hx1]; exact hy.ne')
    rw [norm_neg, hx1, max_eq_left hy.le] at this
    simpa using this
  obtain ⟨B, C, hB, hBC⟩ := hF p P j y hP hj h1
  have hjB : ‖j B‖ = 1 := le_antisymm (hN p j B) (not_lt.1 fun a => hB ((hj B).2 a))
  have hjC : j C = j y * j B := by rw [← hBC, map_mul]
  have key : ‖(γ (j y)) ^ p ^ b1 - (j y) ^ p ^ a1‖ < 1 := by
    have eC := I C
    rw [hjC, map_mul, mul_pow, mul_pow] at eC
    have t2 : ‖(j y) ^ p ^ a1 * ((γ (j B)) ^ p ^ b1 - (j B) ^ p ^ a1)‖ < 1 := by
      rw [norm_mul, norm_pow, h1, one_pow, one_mul]
      exact I B
    have := norm_sub_lt_one₅ eC t2
    rwa [show (γ (j y)) ^ p ^ b1 * (γ (j B)) ^ p ^ b1 - (j y) ^ p ^ a1 * (j B) ^ p ^ a1 -
        (j y) ^ p ^ a1 * ((γ (j B)) ^ p ^ b1 - (j B) ^ p ^ a1) =
        ((γ (j y)) ^ p ^ b1 - (j y) ^ p ^ a1) * (γ (j B)) ^ p ^ b1 by ring,
      norm_mul, norm_pow, norm_gal, hjB, one_pow, mul_one] at this
  have k1 : ‖(γ x) ^ p ^ b1 - (γ (j y)) ^ p ^ b1‖ < 1 :=
    pow_approx (by rw [norm_gal]; exact hx) (by rw [norm_gal, h1]) (by rw [← map_sub, norm_gal]; exact hy) _
  have k2 : ‖x ^ p ^ a1 - (j y) ^ p ^ a1‖ < 1 := pow_approx hx h1.le hy _
  have := norm_sub_lt_one₅ (norm_add_lt_one₄ k1 key) k2
  rwa [show (γ x) ^ p ^ b1 - (γ (j y)) ^ p ^ b1 + ((γ (j y)) ^ p ^ b1 - (j y) ^ p ^ a1) -
      (x ^ p ^ a1 - (j y) ^ p ^ a1) = (γ x) ^ p ^ b1 - x ^ p ^ a1 by ring] at this

theorem frobeniusDegreeResidue_of (hD : DenseJ) (hF : UnitIsFractionOfIntegers) (hN : AlgebraicIntegerNormLeOne) (hRS : ResSpec) : FrobeniusDegreeResidue := by
  intro p _ P j γ a b a1 b1 hP hj hz hab x hx
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rcases le_total a1 a with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain rfl : b = b1 + t := by omega
    have := pow_approx (norm_pow_le (by rw [norm_gal]; exact hx) _) (norm_pow_le hx _)
      (deg_base hD hF hN hRS hP hj hz x hx) (p ^ t)
    rwa [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at this
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain rfl : b1 = b + t := by omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp0 t)
    have hy1 : ‖y‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg y) (pow_pos hp0 t).ne').1
      (by rw [← norm_pow, hy]; exact hx)
    have := deg_base hD hF hN hRS hP hj hz y hy1
    have e1 : (γ y) ^ p ^ (b + t) = (γ x) ^ p ^ b := by
      rw [← hy, map_pow, ← pow_mul, ← pow_add, add_comm]
    have e2 : y ^ p ^ (a + t) = x ^ p ^ a := by
      rw [← hy, ← pow_mul, ← pow_add, add_comm]
    rwa [e1, e2] at this

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped NumberField Classical
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SphericalLocalCompatibility
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
theorem dimT_holds : AutomorphyLifting.TrivialMonodromyCompatibility.LocalParameterDimension := AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds
theorem satPar : SatPar := fun K _ m τ P hP hm hs => AutomorphyLifting.TrivialMonodromyCompatibility.UnramifiedLocalGlobal.satake_eq_satake_parameter hm τ P hP hs
theorem parTShift : ParTShift := fun m π P hP => AutomorphyLifting.TrivialMonodromyCompatibility.LocalGlobalTotallyRealAssembly.normalizedParameter_eq_shift π P hP
theorem sphUnr : SphUnr := fun m π P hP hm hs => by
  have h := (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) π.π).2.2.2.2.2.1.1 hs
  rw [parTShift]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  exact h b hb
theorem unrSph : UnrSph := fun m π P hP hm hu => by
  refine (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) π.π).2.2.2.2.2.1.2 fun b hb => ?_
  rw [parTShift] at hu
  exact hu (b.1, b.2 + (1 - (m : ℝ)) / 2) (Multiset.mem_map.2 ⟨b, hb, rfl⟩)
theorem unrFr : UnrFr := fun l m _ x ι r hr hl hu => by
  have hq : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hr).mono inf_le_right
  exact ⟨(AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m x ι (gen r) hl hq).1 hu, AutomorphicRepresentationsGL.weilDeligneFacts_holds.frob l m x ι (gen r) hl hq hu⟩
theorem unrRev : UnrRev := fun l m _ x ι r hr hl hu => by
  have hq : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hr).mono inf_le_right
  exact (AutomorphicRepresentationsGL.weilDeligneFacts_holds.unr l m x ι (gen r) hl hq).2 hu
theorem latSt : LatSt := fun p n _ F _ ρ hρ hss => by
  obtain ⟨r, hr, hi⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat n p F inferInstance).1 ρ ⟨hρ.1, hρ.2⟩
  exact ⟨r, hr, UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso hi hss, hi⟩
theorem sphInv : SphInv := fun k _ N Pi v y hN h => by
  have := AutomorphicTensorProduct.Sl.sph_abs (-y) h
  rwa [AutomorphicRepresentationsGL.twAbs_add, add_neg_cancel, AutomorphicRepresentationsGL.twAbs_zero] at this
theorem regularAlgebraicParameterBound_holds : RegularAlgebraicParameterBound := fun m π P hP hm hra => by
  obtain ⟨x, u, hu, he⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π.π hm
  have hs := LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalHarmonicAnalysis.locAll.1 (π.pt P hP) m u hm hu
  refine ⟨x + (1 - (m : ℝ)) / 2, fun a ha => ?_⟩
  rw [parTShift, he] at ha
  have e2 := (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m (π.pt P hP) u).2.2.1 x
  have ha' : a ∈ SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift x (AutomorphicRepresentationsGL.Cusp.par (π.pt P hP) u)) := by
    rw [← e2]; exact ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha'
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
  have := hs c hc
  simp only
  rw [show c.2 + x + (1 - (m : ℝ)) / 2 - (x + (1 - (m : ℝ)) / 2) = c.2 by ring]
  exact this
open AutomorphyLifting.TrivialMonodromyCompatibility.WeilGroupTraceCharacter in
theorem unramifiedOfUnramifiedTrace_of_monodromyVanishes (hZ : MonodromyVanishes) : UnramifiedOfUnramifiedTrace := by
  intro l m _ x ι r φ hrep hl hd hu hs htr
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have aw := ((AutomorphicRepresentationsGL.Wf.wd_spec hl hr).awd).map ι.toRingHom
  obtain ⟨V', hV'⟩ := LocalCoefficients.Det.ex_wd (n := m) φ hd
  have N0 : ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).N = 0 := by
    rw [(AutomorphicRepresentationsGL.Wf.mapN1 _ _)]
    exact hZ l m x ι r φ hrep hl hd hu hs htr
  have N0' : V'.N = 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.N_iff V').2 (by rw [hV']; exact fun e he => (hu e he).1)
  show ((wd x.k x.P fun g => (gen r g).val).map ι.toRingHom).par = φ
  rw [← hV', WeilDeligneTheory.P.par_N0 _ N0, WeilDeligneTheory.P.par_N0 V' N0']
  congr 1
  refine character_eq_of_trace_eq₂ (tr_all _ _ fun w hw => ?_)
  have e1 : ((gen r w).val).map ι.toRingHom = _ := AutomorphicRepresentationsGL.Wf.eq_N0 aw N0 w
  have e2 : ι.toRingHom ((gen r w).val.trace) = ι ((gen r w).val.trace) := rfl
  rw [← e1, tr_map, e2, htr w w.2]
  have := congrFun (WeilDeligneTheory.P.character_par V') (w : G)
  rw [hV', ch, subgroupExtendByZero_coe] at this
  exact this
section
open WeilDeligneTheory AutomorphicRepresentationsGL.Wf in
theorem nZero_of (hE : FrEig) : MonodromyVanishes := by
  intro l m _ x ι r φ hrep hl hd hu hs htr
  have := x.fd; have := x.max
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  have a := (wd_spec hl hr).awd
  obtain ⟨F, t, hF, -, -⟩ := wd_spec hl hr
  let f : x.W := ⟨F⁻¹⁻¹, inv_mem (mem_weilGroup_of_isFrob hF)⟩
  have d : deg x.k x.P f = -1 := by
    show deg x.k x.P F⁻¹⁻¹ = _
    rw [deg_inv (mem_weilGroup_of_isFrob hF), deg_frob hF]
  have rel := algebraicWeilDeligne_monodromy_relation a f
  rw [d, zpow_neg_one] at rel
  change (gen r F⁻¹⁻¹).val * (wd x.k x.P fun g => (gen r g).val).N =
    ((GaloisComparison.qq x.k x.P : ℕ) : Ql l)⁻¹ • ((wd x.k x.P fun g => (gen r g).val).N * (gen r F⁻¹⁻¹).val) at rel
  have hL := congrArg Matrix.toLin' rel
  rw [Matrix.toLin'_mul, LinearEquiv.map_smul, Matrix.toLin'_mul] at hL
  have z := n0 hL fun μ h1 h2 => hE l m x ι r φ hrep hl hd hu hs htr F⁻¹ hF μ h1 h2
  exact Matrix.toLin'.injective (z.trans (map_zero _).symm)
end
theorem allOf_of_unrTr (hA : UnrTr) : RegularReciprocity.LocalGlobal₂.AllOf :=
  allOf_of (unramifiedOfUnramifiedTrace_of_locT hA AutomorphyLifting.TrivialMonodromyCompatibility.localParameterFromTraces_holds) AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds sphUnr regularAlgebraicParameterBound_holds unrFr satPar parTShift RegularReciprocity.RegularAlgebraicPatching.twAbsL RegularReciprocity.RegularAlgebraicPatching.twistRegularAlgebraic_holds
    RegularReciprocity.w0_down latSt (attSt RegularReciprocity.RegularAlgebraicPatching.twAbsL)
theorem allOf_of_nZero (hZ : MonodromyVanishes) : RegularReciprocity.LocalGlobal₂.AllOf :=
  allOf_of (unramifiedOfUnramifiedTrace_of_monodromyVanishes hZ) AutomorphyLifting.TrivialMonodromyCompatibility.localParameterDimension_holds sphUnr regularAlgebraicParameterBound_holds unrFr satPar parTShift RegularReciprocity.RegularAlgebraicPatching.twAbsL RegularReciprocity.RegularAlgebraicPatching.twistRegularAlgebraic_holds
    RegularReciprocity.w0_down latSt (attSt RegularReciprocity.RegularAlgebraicPatching.twAbsL)
theorem allOf_of_frEig (hE : FrEig) : RegularReciprocity.LocalGlobal₂.AllOf := allOf_of_nZero (nZero_of hE)
end RegularReciprocity.SphericalLocalCompatibility
namespace RegularReciprocity.LocalGlobal₂
theorem allOf : AllOf := RegularReciprocity.SphericalLocalCompatibility.allOf_of_frEig (RegularReciprocity.SphericalLocalCompatibility.frEig_of RegularReciprocity.aMs)
theorem levOf : LevOf := RegularReciprocity.SphericalLocalCompatibility.levOf_of RegularReciprocity.SphericalLocalCompatibility.sphUnr RegularReciprocity.SphericalLocalCompatibility.unrFr RegularReciprocity.SphericalLocalCompatibility.satPar RegularReciprocity.SphericalLocalCompatibility.parTShift
  RegularReciprocity.RegularAlgebraicPatching.twAbsL RegularReciprocity.RegularAlgebraicPatching.twistRegularAlgebraic_holds RegularReciprocity.w0_down RegularReciprocity.w0_up RegularReciprocity.SphericalLocalCompatibility.latSt (RegularReciprocity.SphericalLocalCompatibility.attSt RegularReciprocity.RegularAlgebraicPatching.twAbsL)
  RegularReciprocity.SphericalLocalCompatibility.unrRev RegularReciprocity.SphericalLocalCompatibility.unrSph RegularReciprocity.SphericalLocalCompatibility.sphInv
end RegularReciprocity.LocalGlobal₂
end
end
