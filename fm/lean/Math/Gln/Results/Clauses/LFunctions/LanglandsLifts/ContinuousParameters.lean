import Gln.Results.Clauses.LFunctions.LanglandsLifts.ShapiroLemma
import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroParameter
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements
import Gln.Reciprocity.LocalLanglands.EulerFactors.InertiaInvariants
import Gln.Reciprocity.LocalLanglands.CuspidalSupport.JacquetShalikaBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open LocalLanglandsTheory.FunctorialityConsequences Topology

theorem loc_cont (D : Datum) (k : Fld) (p x) :
    ContinuousOn (fun g : WW k (D.prime p x) × SU2 => D.loc p x g.1 g.2) {g | (g.1 : GQ) ∈ LocalInertiaGroup k (D.prime p x)} := by
  have d : ∀ σ : LocalInertiaGroup k (D.prime p x), Deg (D.P p) p (D.gal x * σ * (D.gal x)⁻¹) 0 := fun σ => WeilAux.deg_conj _ ⟨0, 0, rfl, fun y => by
    rw [pow_zero, pow_one, pow_one]; exact σ.2.1 y⟩
  let φ : LocalInertiaGroup k (D.prime p x) →* D.Z := MonoidHom.mk' (fun σ => D.w p (D.gal x * σ * (D.gal x)⁻¹)) fun σ τ => by
    rw [← D.w_mul p _ _ _ _ (d σ) (d τ), Subgroup.coe_mul]
    congr 1
    group
  have c : Continuous φ := continuous_of_continuousAt_one φ fun V hV => by
    rw [map_one] at hV
    obtain ⟨A, hA⟩ := D.w_cont p V hV
    have : ∀ᶠ σ : LocalInertiaGroup k (D.prime p x) in 𝓝 1, ∀ a ∈ A, (D.gal x * σ * (D.gal x)⁻¹) a = a := (eventually_all_finset A).2 fun a _ => by
      have o := (stabilizer_isOpen_of_isIntegral (K := ℚ) ((D.gal x)⁻¹ a)).preimage (continuous_subtype_val (p := (· ∈ LocalInertiaGroup k (D.prime p x))))
      filter_upwards [o.mem_nhds (one_mem (MulAction.stabilizer GQ ((D.gal x)⁻¹ a)))] with σ hσ
      have e : (σ : GQ) ((D.gal x)⁻¹ a) = (D.gal x)⁻¹ a := hσ
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    exact mem_map.2 (this.mono fun σ h => hA _ (d σ) h)
  rw [continuousOn_iff_continuous_restrict]
  have c1 : Continuous fun g : {g : WW k (D.prime p x) × SU2 | (g.1 : GQ) ∈ LocalInertiaGroup k (D.prime p x)} => φ ⟨g.1.1, g.2⟩ :=
    c.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
  exact (continuous_const.mul (c1.mul ((D.s_cont p).comp (continuous_snd.comp continuous_subtype_val)))).mul continuous_const

variable {D : Datum} (B : Base D) (cA : Compatibility D) {k : Fld} [NumberField k]
include B cA

theorem exists_cont {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)} (hf : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) :
    (∀ P : Ideal (𝓞 Qb), P.IsMaximal → ∃ l, IsFin k f P l ∧ ContinuousOn (fun g => (l g).left) {g | (g.1 : GQ) ∈ LocalInertiaGroup k P}) ∧
    ∀ e, ∃ l, IsInf k f e l ∧ Continuous fun u => (l u).left := by
  have H : ∀ g, D.H (inc k) g ↔ D.gal g ∈ Gal k := ((B.bridge k).2 D).1
  choose ρ hρ using fun i => (B.lawsA (E i)).par (f i) (hf i).2
  have cρ := fun i => cA (E i) (f i) _ (ρ i) (hρ i)
  obtain ⟨Φ, hR, hC, hT⟩ := shapiro B k E (fun i => AutomorphicTensorProduct.rank (f i)) ρ fun i => (hρ i).2.1
  refine ⟨fun P hP => ?_, fun e => ?_⟩
  · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
    have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ ((((B.bridge k).2 D).2 p x hP _ σ _).2 ⟨rfl, σ.2, rfl⟩)
    let w : WW k (D.prime p x) × SU2 →* (Gal k).comap D.gal := MonoidHom.mk' (fun g => ⟨D.loc p x g.1 g.2, (H _).1 ((W g.1).2 g.2)⟩)
      fun g g' => Subtype.ext (B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1)
    refine ⟨Φ.comp w, fun g => ?_, hC.fst.comp_continuousOn (IsInducing.subtypeVal.continuousOn_iff.2 (loc_cont D k p x) : ContinuousOn w _)⟩
    have eg : D.gal (w g) = g.1 := B.weil.gal p x g.1 g.2 (W g.1).1
    refine ⟨(hR _).trans eg, fun i t ht => ?_⟩
    obtain ⟨z, hz⟩ := D.onto t
    refine (hT (w g) i t z hz (by rw [eg]; exact ht)).trans ?_
    have e1 := B.weil.move p x z
    have e2 := B.weil.conjugation₂ p x z g.1 g.2
    have e3 := (cρ i).fin p (x * z) g.2 ((t : GQ)⁻¹ * g.1 * t)
    have e4 := (B.weil.max p (x * z)).1
    rw [hz] at e1 e2
    rw [e1] at e3 e4
    rw [e2] at e3
    exact e3 (conj_mem_weilGroup (hf i).1 hP e4 t.2 g.1.2 ht)
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e
    have g1 : ∀ u, D.gal (x⁻¹ * D.ι u * x) = 1 := fun u => by rw [map_mul, map_mul, D.ι_gal, mul_one, ← map_mul, inv_mul_cancel, map_one]
    let w : ℂˣ →* (Gal k).comap D.gal := MonoidHom.mk' (fun u => ⟨x⁻¹ * D.ι u * x, by rw [Subgroup.mem_comap, g1]; exact one_mem _⟩)
      fun u u' => Subtype.ext (by
        change x⁻¹ * D.ι (u * u') * x = x⁻¹ * D.ι u * x * (x⁻¹ * D.ι u' * x)
        rw [map_mul]; group)
    have ew : ∀ u, (w u : D.Z) = x⁻¹ * D.ι u * x := fun _ => rfl
    have cw : Continuous w := ((continuous_const.mul D.ι_cont).mul continuous_const).subtype_mk _
    refine ⟨Φ.comp w, fun u => ⟨Subtype.ext ((hR _).trans (g1 u)), fun i t => ?_⟩, hC.fst.comp cw⟩
    obtain ⟨z, hz⟩ := D.onto t
    refine (hT (w u) i t z hz (by rw [ew, g1, mul_one, inv_mul_cancel]; exact one_mem _)).trans ?_
    rw [← hz, along_eq, ← (cρ i).complex, ew]
    congr 2
    group

omit cA in
theorem exists_conj (e : Qb →+* ℂ) (h : ComplexEmbedding.IsReal (along e 1 k)) : ∃ c : Gal k, ∀ a, e ((c : GQ) a) = conj (e a) := by
  obtain ⟨x, rfl⟩ := B.weil.embOnto e
  rw [along_one] at h
  refine ⟨⟨D.gal (x⁻¹ * D.j * x), (((B.bridge k).2 D).1 _).1 ((B.weil.real k (inc k) x).2 h)⟩, fun a => ?_⟩
  refine Eq.trans (congrArg D.e ?_) (D.j_gal (D.gal x a))
  change (D.gal x * D.gal (x⁻¹ * D.j * x)) a = (D.gal D.j * D.gal x) a
  rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]

omit cA in
theorem exists_over (τ : k →+* ℂ) : ∃ e, along e 1 k = τ :=
  let ⟨x, h⟩ := B.weil.embAll k (inc k) τ; ⟨_, (along_one D k x).trans h⟩

theorem power_sums {A : Isob k} {n} {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : IsAttachedParameter A D ρ) {v a} (u : D.Unr (inc k) ρ v a) (P) (hP) (hv : v = (PolarisedDeformation.pt k P hP).v) (m : ℕ) :
    finiteParameterCharacter A P (Phi k P ^ (m : ℤ)) 1 = (a.map (· ^ m)).sum := by
  obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
  have ph := weil.phi (ptP k inferInstance _ hP)
  have hm : Phi k (D.prime p x) ^ (m : ℤ) ∈ WW k (D.prime p x) := zpow_mem ph.1 _
  have hd : deg k (D.prime p x) (Phi k (D.prime p x) ^ (m : ℤ)) = -m :=
    (weil_deg_zpow₃ weil (ptP k inferInstance _ hP) ph.1 _).trans (by rw [ph.2.1]; ring)
  exact ((cA k A n ρ h).fin p x 1 _ hm).symm.trans (u p x _ m 1 ((((B.bridge k).2 D).2 p x hP _ _ _).2 ⟨hv, hm, hd⟩))

theorem strong_multiplicity_one_unitary {Y Y' : Isob k} (hY : AutomorphicTensorProduct.Unit Y) (hY' : AutomorphicTensorProduct.Unit Y') (h : ∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = finiteParameter (ptV k v) Y) : Y' = Y := by
  obtain ⟨ρ, a⟩ := (B.lawsA k).par Y hY
  obtain ⟨ρ', a'⟩ := (B.lawsA k).par Y' hY'
  refine ((B.lawsA k).inj _ _ ρ' ρ Y' Y a' a).2 ((B.laws k (inc k)).unique _ _ ρ' ρ a'.2.1 a.2.1 ?_)
  filter_upwards [h, a.2.2, a'.2.2] with v e u u'
  refine ⟨_, fun p x σ m c w => (u' p x σ m c w).trans ?_, u⟩
  have hv : v = (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v := IsDedekindDomain.HeightOneSpectrum.ext (ptV k v).ov.symm
  rw [← power_sums B cA a u _ _ hv, ← power_sums B cA a' u' _ _ hv, ((s_small B.prerequisites₃ k Y).2 v).2.1, ((s_small B.prerequisites₃ k Y').2 v).2.1, e]

end MainClauses.ArithmeticGeometry.Lift
