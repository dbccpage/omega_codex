import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Main
import Gln.Results.Clauses.LFunctions.Poles.Main
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesStatement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.LocalLanglandsUniqueness
import Gln.Reciprocity.FontaineMazur.Character.Pole.PoleOrderImplication

set_option autoImplicit false

open NumberField Matrix Filter SymmetricPowerDeduction.Loc

namespace MainClauses.ArithmeticGeometry
namespace Words

def LocalFields : Prop :=
  LocalConstantsAreDeligne ∧ WeilDeligneTheory.T.Weil ∧ WeilDeligneTheory.LocRec ∧ WeilDeligneTheory.GlobRec ∧ (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], WeilDeligneTheory.IsPhiG k (WeilDeligneTheory.globalArtinMap₂ k)) ∧
    WeilDeligneTheory.T.Rec ∧ WeilDeligneTheory.T.Hecke ∧ WeilDeligneTheory.T.Psi ∧ WeilDeligneTheory.T.Eps ∧ ∀ x : WeilDeligneTheory.Pt, ∃ ϖ : x.Kˣ, x.Unif ϖ

structure Parameters : Prop where
  constituents : WeilDeligneTheory.T.Dec
  bounded : ∀ (x : WeilDeligneTheory.Pt) (M : Multiset (WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P)), WeilDeligneTheory.boundedConstituents x.k x.P (M.map fun a => a.1).sum = M
  product : ∀ (x : WeilDeligneTheory.Pt) (a b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P), ((WeilDeligneTheory.boundedConstituents x.k x.P (a.1 * b.1)).map fun c => c.1).sum = a.1 * b.1
  restriction : ∀ (x y : WeilDeligneTheory.Pt) (s : CharactersWithLocalConditions.G) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P), (∀ g ∈ y.W, s⁻¹ * g * s ∈ x.W) → (∀ g ∈ WeilDeligneTheory.LocalInertiaGroup y.k y.P, s⁻¹ * g * s ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) →
    ((WeilDeligneTheory.boundedConstituents y.k y.P (WeilDeligneTheory.restrictConjCharacter y.W s a.1)).map fun c => c.1).sum = WeilDeligneTheory.restrictConjCharacter y.W s a.1
  induction : ∀ (x y : WeilDeligneTheory.Pt) (s : CharactersWithLocalConditions.G) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter y.k y.P), WeilDeligneTheory.Ov x y s →
    ((WeilDeligneTheory.boundedConstituents x.k x.P (WeilDeligneTheory.restrictConjCharacter x.W s⁻¹ (WeilDeligneTheory.induceCharacter (WeilDeligneTheory.WW x.k y.P) y.W a.1))).map fun c => c.1).sum = WeilDeligneTheory.restrictConjCharacter x.W s⁻¹ (WeilDeligneTheory.induceCharacter (WeilDeligneTheory.WW x.k y.P) y.W a.1)
  inverse : ∀ (x : WeilDeligneTheory.Pt) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P), (WeilDeligneTheory.mk0 x.k x.P fun g => a.1 g⁻¹).1 = fun g => a.1 g⁻¹
  classes : WeilDeligneTheory.T.ParFacts
  epsilon : WeilDeligneTheory.T.ParEps
  tensor : WeilDeligneTheory.T.ClebschGordanParameter
  sum : ∀ (x : WeilDeligneTheory.Pt) (m : ℕ) (d : Fin m → ℕ) (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ (∑ i, d i)) (V : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ (d i)) (j : ∀ i, Matrix (Fin (∑ i, d i)) (Fin (d i)) ℂ),
    ⨆ i, LinearMap.range (j i).mulVecLin = ⊤ → (∀ i, U.N * j i = j i * (V i).N) → (∀ i w, U.ρ w * j i = j i * (V i).ρ w) → U.par = ∑ i, (V i).par
  dual : ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (V U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n), (∀ w, U.ρ w = (V.ρ w⁻¹)ᵀ) → U.N = -V.Nᵀ → U.par = dualP (l := WeilDeligneTheory.locOf x) V.par
  laws : ∀ x, (WeilDeligneTheory.locOf x).Laws
  monodromy : ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (x : WeilDeligneTheory.Pt) (r : CharactersWithLocalConditions.G → WeilDeligneTheory.Mat n (AutomorphyLiftingStatement.Ql ℓ)), (ℓ : CharactersWithLocalConditions.Zb) ∉ x.P → AutomorphyLiftingStatement.IsHom x.D r → r 1 = 1 → ContinuousOn r x.D →
    WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P r (WeilDeligneTheory.wd x.k x.P r) ∧ ∀ V, WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P r V → V.Iso (WeilDeligneTheory.wd x.k x.P r)

structure Components : Prop where
  finite : AutomorphicRepresentationsGL.T.LocalComponentsAdmissible
  infinite : AutomorphicRepresentationsGL.T.LocInf
  parameters : AutomorphicRepresentationsGL.T.ParOps
  twist : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicTensorProduct.CF k) (χ : AutomorphicRepresentationsGL.Hecke k), (π.f.tw χ).1 = π.f.1.map (AutomorphicRepresentationsGL.mulFn fun g => χ.χ (AutomorphicRepresentationsGL.adelicDet g))
  character : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (χ : AutomorphicRepresentationsGL.Hecke k) v y, χ.loc v y = χ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v y)
  unramified : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicTensorProduct.CF k), ∀ᶠ v in cofinite, (π.f.loc v).Sph
  satake : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicTensorProduct.CF k) v, ((π.f.loc v).Sph ↔ ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧
    ∀ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α → AutomorphicTensorProduct.sat (π.f.loc v) = AutomorphicRepresentationsGL.ms α ∧ sat (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k v) π.f) = AutomorphicRepresentationsGL.ms α
  below : ∀ (k k' : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField k'] (f : k →+* k') w, (AutomorphicTensorProduct.below f w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f)

structure Multiplicities : Prop where
  series : ∀ (G E : Type) [Group G] [Field E] (r : ℕ) (ρ : G →* GL (Fin r) E), ∃ (n : ℕ) (W : ℕ → Submodule E (Fin r → E)), W 0 = ⊥ ∧ W n = ⊤ ∧
    ∀ i < n, Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) (W (i + 1))
  occurs : ∀ (G E : Type) [Group G] [Field E] [CharZero E] (r : ℕ) (ρ : G →* GL (Fin r) E) (χ : G →* E), ∃! m, Occurs ρ χ m
  tate : ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    (∀ w, ∃! m, IsTateMultiplicity ρ w m) ∧ ∀ w m : ℕ, FontaineMazurTheory.HasTateMultiplicity ρ w m ↔ IsTateMultiplicity ρ w m

end Words

open Words in
def Words : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ReciprocityAllWeights.CorrespondenceIsUnique ∧ LocalFields ∧ Parameters ∧ Components ∧ Multiplicities ∧
  NormPowers ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (A : AutomorphicTensorProduct.Isob k), AutomorphicTensorProduct.Unit A → LocalLanglandsTheory.TemperedFin A ∧ LocalLanglandsTheory.TemperedInf A

namespace Words

theorem localFields : LocalFields :=
  have h := WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements
  ⟨pureMotives.2.1, WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1, ClassFieldsTheory.reciprocity_main_statements.lr, ClassFieldsTheory.reciprocity_main_statements.gr, fun k _ => Classical.epsilon_spec (ClassFieldsTheory.reciprocity_main_statements.gr k).1.exists,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    fun x => ⟨_, (h.2.2.2.2.2.1.val x ⟨_, (WeilDeligneTheory.weil.phi x).1⟩).trans (congrArg WithZero.exp (WeilDeligneTheory.weil.phi x).2.1)⟩⟩

theorem par_dual (x : WeilDeligneTheory.Pt) (n : ℕ) (V U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (hρ : ∀ w, U.ρ w = (V.ρ w⁻¹)ᵀ) (hN : U.N = -V.Nᵀ) : U.par = dualP (l := WeilDeligneTheory.locOf x) V.par := by
  refine WeilDeligneTheory.Z_inj WeilDeligneTheory.weil x (funext fun t => funext fun g => ?_)
  refine (WeilDeligneTheory.P.Z_par U le_rfl t g).trans (.trans (Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_)
    ((WeilDeligneTheory.Z_dual WeilDeligneTheory.weil x V.par t g).trans (WeilDeligneTheory.P.Z_par V le_rfl t g⁻¹)).symm)
  by_cases h : g ∈ x.W
  · have d : WeilDeligneTheory.deg x.k x.P ((⟨g, h⟩ : x.W)⁻¹ : x.W) = -WeilDeligneTheory.deg x.k x.P g := WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil x h
    have one : (((GaloisComparison.qq x.k x.P : ℂ) ^ (-WeilDeligneTheory.deg x.k x.P g))⁻¹) ^ j = WeilDeligneTheory.nrm x.k x.P j g := by
      rw [_root_.zpow_neg, inv_inv, WeilDeligneTheory.nrm, mul_comm, Complex.cpow_nat_mul, Complex.cpow_intCast]
    have rel := V.rel (⟨g, h⟩ : x.W)⁻¹
    rw [d] at rel
    have a : U.prim j g = WeilDeligneTheory.nrm x.k x.P j g * V.prim j g⁻¹ := by
      refine (WeilDeligneTheory.P.prim_eq U j ⟨g, h⟩).trans ?_
      rw [hρ, hN, ← one]
      exact (WeilDeligneDictionary.WeilDeligneDualParameter.primitiveTrace_transpose _ _ (WeilDeligneTheory.P.nu_ne ℂ x _) rel j).trans (congrArg (_ * ·) (WeilDeligneTheory.P.prim_eq V j (⟨g, h⟩ : x.W)⁻¹).symm)
    have b : WeilDeligneTheory.nrm x.k x.P (-((j : ℂ) / 2)) g⁻¹ = WeilDeligneTheory.nrm x.k x.P j g * WeilDeligneTheory.nrm x.k x.P (-((j : ℂ) / 2)) g :=
      (WeilDeligneTheory.nrm_inv WeilDeligneTheory.weil x _ h).trans (.trans (congrArg (WeilDeligneTheory.nrm x.k x.P · g) (by ring)) (congrFun (WeilDeligneTheory.nrm_add WeilDeligneTheory.weil x _ _) g))
    rw [a, b]
    ring
  · have a : U.prim j g = 0 := WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ h
    have b : V.prim j g⁻¹ = 0 := WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ fun k => h (inv_mem_iff.1 k)
    rw [a, b, zero_mul, zero_mul]

theorem parameters : Parameters where
  constituents := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.1
  bounded x M := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.1.inj x |> fun inj => by
    have e (N : Multiset (WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P)) : ((N.map fun a => (a, (0 : ℝ))).map fun a => a.1.1 * WeilDeligneTheory.nrm x.k x.P a.2).sum = (N.map fun a => a.1).sum := by
      rw [Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => funext fun g => by simp)
    exact Multiset.map_injective (fun _ _ h => congrArg Prod.fst h) (inj ((e _).trans
      ((Classical.epsilon_spec (p := fun N : Multiset (WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) => (N.map fun a => a.1).sum = (M.map fun a => a.1).sum) ⟨M, rfl⟩).trans (e M).symm)))
  product x a b := by
    obtain ⟨_, -, ha⟩ := a.isB (b := True)
    obtain ⟨_, -, hb⟩ := b.isB (b := True)
    exact (ha.mul hb).sum_boundedConstituents
  restriction x y s a h k := (a.isB (b := True)).elim fun _ ha => (ha.2.res h k).sum_boundedConstituents
  induction x y s a h := (a.isB (b := True)).elim fun _ ha => (h.ind WeilDeligneTheory.weil ha.2).sum_boundedConstituents
  inverse x a := WeilDeligneTheory.mk0_val (WeilDeligneTheory.isIrr_dual a)
  classes := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  epsilon := (WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1
  tensor := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.1
  sum x m d U V j onto hN hρ := (WeilDeligneDictionary.WeilDeligneDirectSum₂.par_sum U V (fun _ => 0) rfl j onto hN fun i w => by simp [WeilDeligneTheory.nrm, hρ]).trans
    (Finset.sum_congr rfl fun i _ => SymmetricPowerDeduction.Loc.shift_zero (l := WeilDeligneTheory.locOf x) _)
  dual := par_dual
  laws := LocalCoefficients.wlf.laws
  monodromy ℓ n _ x r a b c d :=
    have h := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.1 ℓ n x r a b c d
    ⟨Classical.epsilon_spec h.1, fun V hV => h.2 _ _ hV (Classical.epsilon_spec h.1)⟩

theorem components : Components where
  finite := LocalCoefficients.locF_holds
  infinite := LocalCoefficients.locInf
  parameters := LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  twist _ _ π χ := π.f.tw_val χ
  character _ _ χ v y := AutomorphicRepresentationsGL.Hecke.loc_apply χ v y
  unramified k _ π := (LocalHarmonicAnalysis.flathAll k _ π.f).unr.mono fun v h => h _ (LocalCoefficients.locF_holds _ _ π.f v).1
  satake k _ π v := ⟨⟨ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM, fun ⟨_, h⟩ => h.1⟩, fun _ h =>
    ⟨LFunctionPoles.satake_eq_multiset h, (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := WeilDeligneTheory.ptV k v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 h).2⟩⟩
  below _ _ _ _ f w := BaseChangeAndInduction.below_spec f w

theorem multiplicities : Multiplicities := by
  have series (G E : Type) [Group G] [Field E] (r : ℕ) (ρ : G →* GL (Fin r) E) :=
    FontaineMazurTheory.exists_series_minimal (stable := fun U : Submodule E (Fin r → E) => ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) (fun _ _ _ => trivial) ⊥
  have occurs (G E : Type) [Group G] [Field E] [CharZero E] (r : ℕ) (ρ : G →* GL (Fin r) E) (χ : G →* E) : ∃! m, Occurs ρ χ m := by
    classical
    obtain ⟨n, W, a, b, c⟩ := series G E r ρ
    refine ⟨_, fun n' W' a' b' c' => ?_, fun m h => h n W a b c⟩
    have h := LFunctionPoles.Count.good_series ρ χ W a n c
    have h' := LFunctionPoles.Count.good_series ρ χ W' a' n' c'
    rw [b, Finset.sum_boole] at h
    rw [b', Finset.sum_boole] at h'
    have e := Nat.cast_injective (R := E) (h.unique h')
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at e
    simpa only [Finset.coe_filter, Finset.mem_range] using e
  refine ⟨series, occurs, fun F _ ℓ r _ ρ => ⟨fun w => ?_, fun w m => and_congr (by rw [Int.odd_coe_nat]) ⟨fun h j e n W => ?_, fun h j n W e => ?_⟩⟩⟩
  · obtain ⟨j, e | e⟩ := Int.even_or_odd' w
    · obtain ⟨m, h, u⟩ := occurs _ _ r ρ (LFunctionPoles.tateHom F ℓ j)
      refine ⟨m, ⟨fun ⟨i, o⟩ => by omega, fun i o => ?_⟩, fun m' h' => u m' (h'.2 j e)⟩
      obtain rfl : i = j := by omega
      exact h
    · exact ⟨0, ⟨fun _ => rfl, fun i o => by omega⟩, fun m h => h.1 ⟨j, e⟩⟩
  · lift j to ℕ using by omega
    exact h j n W (by omega)
  · exact h j (by omega) n W

end Words

theorem words : Words := by
  refine ⟨pureMotives.1, ReciprocityAllWeights.correspondenceIsUnique, Words.localFields, Words.parameters, Words.components, Words.multiplicities, poles_main.1, fun k _ A h => ?_⟩
  obtain ⟨D, -, -, c⟩ := Collection.Top.langlandsGroup.2.1
  obtain ⟨ρ, -, m⟩ := (c k).1 A h
  exact ⟨m.temperedFin, m.temperedInf⟩

end MainClauses.ArithmeticGeometry
