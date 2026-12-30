import Gln.Results.Clauses.AutomorphicForms.Functoriality.GaloisWeightsAtInfinity
import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.LocalLanglands.Compatibility.Prerequisites

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex Filter Kronecker FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open LocalLanglandsTheory Galois
open AutomorphicTensorProduct (Isob twI)

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ n m : ℕ} [Fact ℓ.Prime]

theorem IsLift.cocharacter {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A Y : Isob F} (alg : IsAlgebraic r) (y : IsLift r A Y) (w : InfinitePlace F) (ε : ℂ)
    {a : Fin n → ℤ} {h : Multiset ℤ} (ha : (Finset.univ.val.map a).map (Int.cast : ℤ → ℂ) = (BaseChangeAndInduction.pE A w.embedding).map fun q : ℤ × ℂ => -(q.2 + ε * q.1 / 2))
    (hh : h.map (Int.cast : ℤ → ℂ) = (BaseChangeAndInduction.pE Y w.embedding).map fun q : ℤ × ℂ => -(q.2 + ε * q.1 / 2)) (z : ℂˣ) (g : GL (Fin n) ℂ)
    (hg : g.val = diagonal fun b => (z : ℂ) ^ a b) : (r g).val.trace = (h.map fun b => (z : ℂ) ^ b).sum := by
  rw [Multiset.map_map] at ha
  obtain ⟨p, e, hp⟩ := exists_enum _ _ _ _ ha.symm
  have pow (b : ℤ) : (z : ℂ) ^ b = exp (b * log z) := by rw [exp_int_mul, exp_log z.ne_zero]
  refine (torus (f := fun g => (r g).val.trace) (SatoTateMaximalCompact.ZariskiClosure.sum_mem' fun b => alg b b) p (BaseChangeAndInduction.pE Y w.embedding) (fun q => exp (-(q.2 + ε * q.1 / 2) * log z))
    (by simp) (fun q q' => ?_) (fun l hl => y.complex w l fun u => ?_) g ?_).trans ?_
  · rw [← exp_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
    exact congrArg exp (by ring)
  · rw [hl, trace_diagonal, characterOnComplexUnits, e, Multiset.map_map]
    rfl
  · rw [hg]
    exact congrArg diagonal (funext fun b => by rw [hp b (Finset.mem_univ b)]; exact pow _)
  · have := congrArg (Multiset.map fun x => exp (x * log z)) hh
    rw [Multiset.map_map, Multiset.map_map] at this
    simp only [pow]
    exact congrArg Multiset.sum this.symm

theorem composite (S : St_alg) (ex : Existence) (L : AlgebraicLifts) : ForPairs Composite := by
  intro F _ i ℓ n _ σ ρ A c m r alg
  obtain ⟨loc, -, -, ⟨Y, y, -⟩, weak⟩ := L F n m r A alg c.exact.choose_spec.rank
  let ρ' := (GeneralLinearGroup.map σ.toRingHom).comp ρ
  let τ : Rep F ℓ m := (GeneralLinearGroup.map σ.symm.toRingHom).comp (r.comp ρ')
  have val (g) : (τ g).val.map σ.toRingHom = (r (ρ' g)).val := Matrix.ext fun _ _ => σ.apply_symm_apply _
  have geo : IsGeometric τ := geometric_of_coefficient fun a b => coefficient_reg σ c.geometric (alg a b)
  have ss : IsSemisimple τ := semisimple_map σ.symm (τ := r.comp ρ') (fun _ => rfl) ((semisimple_iff _).2
    (S.semisimple _ n m r ρ' alg ((semisimple_iff _).1 (semisimple_map σ (fun _ => rfl) c.semisimple))))
  have up (Z) (z : IsLift r A Z) : Corresponds i σ τ Z := by
    refine (((ex F i ℓ σ).2 m τ geo ss).2 Z).2 ?_
    filter_upwards [c.weak, (weak Z).1.1 z, System.tensor_eventually_hecke Z] with v ⟨_, eA⟩ eZ u
    refine ⟨u, fun 𝔓 max lies g acts => ?_⟩
    rw [← charpoly_map, val]
    exact eZ _ ((congrArg Polynomial.roots (charpoly_map _ σ.toRingHom)).trans (eA 𝔓 max lies g acts))
  have y' := up Y y
  refine ⟨τ, fun g => Units.ext (val g), fun Z => ⟨fun z => ((ex F i ℓ σ).2 m τ geo ss).1.unique y' z ▸ y, up Z⟩, fun v V U hV hU => ?_,
    fun e a h wa wh => ?_⟩
  · replace hV := (c.weilDeligne v).2 V hV
    replace hU := (y'.weilDeligne v).2 U hU
    obtain ⟨T, t, -⟩ := (loc v).2 V hV
    have k := y.fin v V T hV t
    exact ⟨T, t, (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj (WeilDeligneTheory.ptV F v) m U T).2 hU.1 k.1 (hU.2.trans k.2.symm)⟩
  · replace wa := (st_weights F i ℓ n σ ρ A c e _).1 wa
    replace wh := (st_weights F i ℓ m σ τ Y y' e _).1 wh
    generalize σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = t at wa wh
    obtain ⟨ε, k⟩ : ∃ ε : ℂ, ∀ B : Isob F, ((BaseChangeAndInduction.pE B t).map fun q : ℤ × ℂ => -(q.2 + (q.1 : ℂ) / 2)) =
        (BaseChangeAndInduction.pE B (InfinitePlace.mk t).embedding).map fun q : ℤ × ℂ => -(q.2 + ε * q.1 / 2) := by
      rcases InfinitePlace.embedding_mk_eq t with k | k <;> rw [k]
      · exact ⟨1, fun B => by simp only [one_mul]⟩
      · refine ⟨-1, fun B => ?_⟩
        have : BaseChangeAndInduction.pE B (ComplexEmbedding.conjugate t) = (BaseChangeAndInduction.pE B t).map fun a => (-a.1, a.2) :=
          (Multiset.bind_congr fun π _ => AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj π.f t).trans (Multiset.map_bind ..).symm
        rw [this, Multiset.map_map]
        exact Multiset.map_congr rfl fun q _ => by simp
    exact y.cocharacter alg _ ε (wa.trans (k A)) (wh.trans (k Y))

omit [NumberField F] in
theorem semisimple_one (χ : Rep F ℓ 1) : IsSemisimple χ := fun W _ => W.exists_isCompl.imp fun W' c => ⟨fun g v mem => by
  have : (χ g).val *ᵥ v = (χ g).val 0 0 • v := funext fun a => by
    rw [Subsingleton.elim a 0]
    simp [mulVec, dotProduct]
  exact this ▸ W'.smul_mem _ mem, c⟩

theorem exists_hecke {B : Isob F} (h : AutomorphicTensorProduct.rank B = 1) : ∃ η, B = isobaricOfHecke η := by
  induction B using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.rank] at h
  | cons π B =>
    obtain ⟨⟨k, P⟩, pos⟩ := π
    rw [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at h
    change k + _ = 1 at h
    change 0 < k at pos
    obtain ⟨rfl, zero⟩ : k = 1 ∧ (B.map AutomorphicTensorProduct.CF.rk).sum = 0 := by omega
    obtain rfl : B = 0 := Multiset.eq_zero_of_forall_notMem fun π mem => π.2.ne' (Multiset.sum_eq_zero_iff.1 zero _ (Multiset.mem_map_of_mem _ mem))
    obtain ⟨η, e, -⟩ := LocalCoefficients.gl1.2 F P
    obtain rfl : P = η.cusp := Subtype.ext e
    exact ⟨η, rfl⟩

theorem twist (ex : Existence) (P : Products) : ForPairs Twist := by
  intro F _ i ℓ n _ σ ρ A c
  have key (χ : Rep F ℓ 1) (geo : IsGeometric χ) (η) (mχ : MainClauses.ArithmeticGeometry.Matches σ χ (isobaricOfHecke η)) :
      ∃ τ : Rep F ℓ n, (∀ g, (τ g).val = (χ g).val 0 0 • (ρ g).val) ∧ Corresponds i σ τ (twI η A) := by
    obtain ⟨⟨T, t⟩, k⟩ := System.tensorProducts F ℓ σ n 1 ρ χ c.geometric c.semisimple geo (semisimple_one χ)
    obtain ⟨gT, -, k⟩ := k T t
    have mul (a b) : (χ (a * b)).val 0 0 = (χ a).val 0 0 * (χ b).val 0 0 := by simp [Matrix.mul_apply]
    let τ : Rep F ℓ n := MonoidHom.toHomUnits ⟨⟨fun g => (χ g).val 0 0 • (ρ g).val, by simp⟩, fun a b => by
      simp only [mul, map_mul ρ, Units.val_mul, smul_mul_smul_comm]⟩
    have val (g) : (τ g).val = (χ g).val 0 0 • (ρ g).val := rfl
    clear_value τ
    have char (g) : (τ g).val.charpoly = (T g).val.charpoly := by
      rw [t, charpoly_reindex, ← charpoly_reindex (Equiv.prodUnique (Fin n) (Fin 1)), val]
      exact congrArg charpoly (Matrix.ext fun _ _ => mul_comm _ _)
    refine ⟨τ, val, (((ex F i ℓ σ).2 n τ (geometric_of_coefficient fun a b =>
      ⟨_, T, entryLinearMap _ _ (finProdFinEquiv (a, 0)) (finProdFinEquiv (b, 0)), gT, fun g => ?_⟩) fun W st => ?_).2 _).2 ?_⟩
    · simp [t g, val, mul_comm]
    · refine (c.semisimple W fun g v mem => ?_).imp fun W' h => ⟨fun g v mem => ?_, h.2⟩
      · have := W.smul_mem ((χ g⁻¹).val 0 0) (st g v mem)
        rwa [val, smul_mulVec, smul_smul, ← mul, inv_mul_cancel, map_one, Units.val_one, one_apply_eq, one_smul] at this
      · rw [val, smul_mulVec]
        exact W'.smul_mem _ (h.1 g v mem)
    · have := (k A _ c.weak mχ _).2 ((((P F A).1 _).2 _).1.1 ((P F A).2.1 η))
      simpa only [MainClauses.ArithmeticGeometry.Matches, char] using this
  refine ⟨fun χ geo => ?_, fun j => ?_⟩
  · obtain ⟨B, b, -⟩ := ((ex F i ℓ σ).2 1 χ geo (semisimple_one χ)).1
    obtain ⟨η, rfl⟩ := exists_hecke b.exact.choose_spec.rank
    exact ⟨η, b, key χ geo η b.weak⟩
  · have one := geometric_one (F := F) (ℓ := ℓ) (n := 1)
    obtain ⟨a, b, d⟩ := (geometric_iff _).1 (((geometric_iff _).2 ⟨one.1, one.2, one.3⟩).twist (-j))
    have val (g) : (FontaineMazurTheory.Checks.DeRhamExamples.twist (1 : Rep F ℓ 1) (-j) g).val = tateCharacter F ℓ j g • 1 := by
      rw [twist_val, tateCharacter, ← algebraMap_smul (R := ℚ_[ℓ]) (PadicAlgCl ℓ), map_zpow₀, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
      rfl
    refine (key _ ⟨a, b, d⟩ (AutomorphicRepresentationsGL.Hecke.abs F (-j)) ?_).imp fun τ h => ⟨fun g => by rw [h.1, val]; simp, h.2⟩
    filter_upwards [LFunctionPoles.tateCharacter_frobenius F ℓ j, System.tensor_eventually_hecke (isobaricOfHecke (AutomorphicRepresentationsGL.Hecke.abs F (-j)))] with v k u
    refine ⟨u, fun 𝔓 max lies g acts => ?_⟩
    have e := (LFunctionPoles.sat_normPower compatibilityPrerequisites_holds.inn.glob (-j) v).2
    rw [AutomorphicRepresentationsGL.Cusp.twAbs_eq, AutomorphicRepresentationsGL.Hecke.one_tw] at e
    rw [val, LFunctionPoles.roots_scalar, k 𝔓 max lies g acts, LFunctionPoles.map_norm, AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    exact e.symm

end MainClauses.ArithmeticGeometry.FunctorialOperations
