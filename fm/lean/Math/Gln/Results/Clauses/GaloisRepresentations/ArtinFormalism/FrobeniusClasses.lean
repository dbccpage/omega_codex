import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Statement
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.ZetaStatement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Main
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.ArtinType
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.RealExponents
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.GaloisWeightsAtInfinity
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedRepresentation
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

noncomputable section
namespace MainClauses.ArithmeticGeometry.Formal
open AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI satI)

section
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {f : G →* H}

omit [TopologicalSpace H] in
theorem continuous_comp [IsTopologicalGroup G] {X : Type} [TopologicalSpace X] (F : H → X) (h : ∀ᶠ g in 𝓝 1, f g = 1) : Continuous fun g => F (f g) := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := F (f x))).congr ?_
  rw [← map_mul_left_nhds_one x]
  exact mem_map.2 (h.mono fun g m => congrArg F ((map_mul f x g).trans (by rw [m, mul_one])).symm)

theorem continuous_of_near [IsTopologicalGroup G] (h : ∀ᶠ g in 𝓝 1, f g = 1) : Continuous f := continuous_comp id h

theorem near_of_finite [T1Space H] (c : Continuous f) (h : (Set.range f).Finite) : ∀ᶠ g in 𝓝 1, f g = 1 :=
  mem_of_superset (((h.subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl.preimage c).mem_nhds fun m => m.2 f.map_one) fun g m => by_contra fun z => m ⟨⟨g, rfl⟩, z⟩
end

theorem exists_generators {F L : Type} [Field F] [Field L] [Algebra F L] (M : IntermediateField F L) (_ : FiniteDimensional F M) :
    ∃ (d : ℕ) (b : Fin d → L), ∀ g : Gal(L/F), (∀ j, g (b j) = b j) → g ∈ M.fixingSubgroup :=
  ⟨_, fun j => Module.finBasis F M j, fun g h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    LinearMap.congr_fun ((Module.finBasis F M).ext (f₁ := g.toLinearMap ∘ₗ M.val.toLinearMap) (f₂ := M.val.toLinearMap) h) ⟨x, hx⟩⟩

theorem irreducible_conj {G : Type} [Group G] {n : ℕ} {r r' : G →* GL (Fin n) ℂ} {a} (e : ∀ g, r g = a * r' g * a⁻¹) (i : IsIrreducible r) : IsIrreducible r' := by
  have inj : Function.Injective a.val.mulVecLin := mulVec_injective_of_isUnit a.isUnit
  refine ⟨i.1, fun W s => (i.2 (W.map a.val.mulVecLin) ?_).imp (fun z => Submodule.map_injective_of_injective inj (z.trans (Submodule.map_bot _).symm))
    fun z => top_le_iff.1 ((Submodule.map_le_map_iff_of_injective inj ⊤ W).1 (le_top.trans z.ge))⟩
  rintro g _ ⟨v, m, rfl⟩
  refine ⟨_, s g v m, ?_⟩
  simp only [mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, e, inv_mul_cancel_right]

variable {k : Fld} [NumberField k] {n : ℕ} {ρ ρ' : Rep k n} {A B : Isob k} (i : Qb ≃ₐ[k] AlgebraicClosure k)

def move : Gal k ≃* Gal(AlgebraicClosure k/k) := k.fixingSubgroupEquiv.trans i.autCongr

omit [NumberField k] in
theorem transport_move (g) : transport i ((move i).symm g) = g := (move i).apply_symm_apply g

omit [NumberField k] in
theorem transport_apply (g : Gal k) (x) : transport i g (i x) = i ((g : GQ) x) := congrArg (fun y => i ((g : GQ) y)) (i.symm_apply_apply x)

omit [NumberField k] in
theorem move_apply (g x) : i ((((move i).symm g : Gal k) : GQ) x) = g (i x) := by rw [← transport_apply, transport_move]

theorem exists_level (c : Continuous ρ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : GQ) ∈ Gal N → ρ (transport i g) = 1 := by
  obtain ⟨M, fd, h⟩ := (ArtinSatoTate.openKer k _ n ρ).1.1 c
  obtain ⟨d, b, fix⟩ := exists_generators M fd
  refine ⟨IntermediateField.adjoin ℚ (Set.range fun j => i.symm (b j)), IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral,
    fun g m => h _ (fix _ fun j => ?_)⟩
  have := transport_apply i g (i.symm (b j))
  rwa [(IntermediateField.mem_fixingSubgroup_iff _ _).1 m _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩), i.apply_symm_apply] at this

omit [NumberField k] in
theorem near_level (N : Fld) [FiniteDimensional ℚ N] : ∀ᶠ g in 𝓝 1, (((move i).symm g : Gal k) : GQ) ∈ Gal N := by
  obtain ⟨d, b, fix⟩ := exists_generators N inferInstance
  have : ∀ᶠ g : Gal(AlgebraicClosure k/k) in 𝓝 1, ∀ j, g (i (b j)) = i (b j) :=
    eventually_all.2 fun j => (stabilizer_isOpen_of_isIntegral (K := k) (i (b j))).mem_nhds (one_mem _)
  exact this.mono fun g h => fix _ fun j => i.injective ((move_apply i g _).trans (h j))

theorem nonempty_move (k : Fld) : Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) :=
  Deligne.nonempty_closure_equiv k Qb ⟨inferInstance, .tower_top (K := ℚ) k⟩

theorem Corresponds.near (c : Corresponds ρ A) : ∀ᶠ g in 𝓝 1, ρ g = 1 := by
  obtain ⟨r, ⟨-, N, fd, h⟩, ⟨i, a, e⟩, -⟩ := c
  refine (near_level i N).mono fun g m => ?_
  have := Units.ext ((e _).symm.trans (h _ m) : _ = (1 : GL (Fin n) ℂ).val)
  rwa [transport_move, mul_inv_eq_one, mul_eq_left] at this

theorem Corresponds.continuous (c : Corresponds ρ A) : Continuous ρ := continuous_of_near c.near

variable (ρ) in
def Eigenvalues (a : Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) : Prop := ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure k)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure k/k),
  (∀ x : 𝓞 (AlgebraicClosure k), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → (ρ g⁻¹).val.charpoly.roots = a

theorem Corresponds.frobenius (c : Corresponds ρ A) (v) (s : AutomorphicTensorProduct.SphI A v) : Eigenvalues ρ (satI A v) v := fun 𝔓 max lies g frob => by
  obtain ⟨r, h, ⟨i, a, e⟩, c⟩ := c
  obtain ⟨D, B⟩ := Deligne.exists_base
  obtain ⟨R, o, att⟩ := (Artin.iff_param Artin.s_roots B (localGlobal.2 D B.laws).1 h).1 c
  let f : 𝓞 Qb ≃ₐ[𝓞 k] 𝓞 (AlgebraicClosure k) := RingOfIntegers.mapAlgEquiv i
  have smul (x : 𝓞 Qb) : f ((((move i).symm g⁻¹ : Gal k) : GQ) • x) = g⁻¹ • f x := RingOfIntegers.ext (move_apply i g⁻¹ x)
  obtain ⟨p, x, z⟩ := B.weil.onto (𝔓.comap f) inferInstance
  have w : D.Weil (inc k) v p x (((move i).symm g⁻¹ : Gal k) : GQ) (-1) := by
    refine ⟨fun y => ?_, fun y => ((move i).symm g⁻¹).2 ⟨y.1, y.2⟩, ?_⟩
    · rw [z]
      exact Ideal.mem_of_liesOver (𝔓.comap f) v.asIdeal y
    · rw [z]
      refine ⟨0, 1, rfl, fun y => Ideal.mem_comap.2 ?_⟩
      rw [pow_zero, pow_one, pow_one, map_sub, map_pow, smul]
      exact Deligne.geometric_frobenius frob _
  have := Deligne.frobenius_roots B att.2.1 ((B.lawsA k).good _ R A att v s) w
  rw [o _ _ (B.weil.gal p x _ 1 (B.weil.inW k _ v p x _ _ w).1), e, transport_move, ReciprocityAllWeights.GaloisAwayFromEll.charpoly_conj] at this
  exact this.symm

variable (ρ A) in
def Weak : Prop := ∀ᶠ v in cofinite, Eigenvalues ρ (satI A v) v

theorem Corresponds.weak (c : Corresponds ρ A) : Weak ρ A := (Loc.sph_ae compatibilityPrerequisites_holds A).mono c.frobenius

theorem Weak.unique (a : Weak ρ A) (b : Weak ρ B) : A = B := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A B (by
  filter_upwards [a, b, ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := k) (AlgebraicClosure k)] with v a b ⟨g, 𝔓, p, q, s⟩
  exact (a 𝔓 p q g s).symm.trans (b 𝔓 p q g s))

omit [NumberField k] in
theorem semisimple {E : Type} [Field E] [CharZero E] {τ : Gal(AlgebraicClosure k/k) →* GL (Fin n) E} (h : ∀ᶠ g in 𝓝 1, τ g = 1) : IsSemisimple τ := fun W st => by
  have : Finite (_ ⧸ τ.ker) := Subgroup.quotient_finite_of_isOpen _ (τ.ker.isOpen_of_mem_nhds h)
  have : τ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨W', c⟩ := W.exists_isCompl
  refine System.Clifford.maschke (System.Induce.act τ) τ.ker st (fun g m v z => ?_) c
  show (τ g).val *ᵥ v ∈ W'
  rwa [MonoidHom.mem_ker.1 m, Units.val_one, one_mulVec]

theorem Corresponds.conj (c : Corresponds ρ A) {a} (e : ∀ g, ρ' g = a * ρ g * a⁻¹) : Corresponds ρ' A :=
  let ⟨r, h, ⟨i, b, f⟩, c⟩ := c
  ⟨r, h, ⟨i, b * a⁻¹, fun g => (f g).trans (congrArg Units.val (by rw [e]; group))⟩, c⟩

theorem of_artin {r : Gal k →* LocalLanglandsTheory.Mat n} {h : IsArtin r} (c : Artin.Corresponds h A) : Corresponds (r.toHomUnits.comp (move i).symm.toMonoidHom) A :=
  ⟨r, h, ⟨i, 1, fun g => by
    rw [inv_one, mul_one, one_mul]
    exact congrArg r ((move i).symm_apply_apply g).symm⟩, c⟩

theorem Corresponds.type (c : Corresponds ρ A) : AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A ∧ AutomorphicTensorProduct.rank A = n :=
  let ⟨r, h, _, c⟩ := c
  have := ((artin_correspondence_holds.2.2.2.1 k).2 n r h).2 A c
  ⟨c.unitary, this.1, this.2.1⟩

theorem exists_rep (u : AutomorphicTensorProduct.Unit A) (t : Artin.IsArtinType A) : ∃ ρ : Rep k (AutomorphicTensorProduct.rank A), Corresponds ρ A :=
  let ⟨_, _, c⟩ := (artin_correspondence_holds.2.2.2.1 k).1 A u t
  (nonempty_move k).elim fun i => ⟨_, of_artin i c⟩

theorem pair (eu : ∀ v (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure k) v) s, localLFactorInv A v s = Φ.euler (dual ρ) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) (c : Corresponds ρ A) : Pair ρ A := by
  obtain ⟨r, h, ⟨i, a, e⟩, d⟩ := id c
  obtain ⟨-, -, one, iso, -⟩ := ((artin_correspondence_holds.2.2.2.1 k).2 n r h).2 A d
  have fr : ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure k) v, satI A v = (ρ Φ.σ⁻¹).val.charpoly.roots := c.weak.mono fun v w Φ => by
    have := v.isMaximal
    have := Φ.prime
    have := Φ.lies
    exact (w Φ.P (Ideal.IsMaximal.of_liesOver_isMaximal Φ.P v.asIdeal) Φ.lies _ Φ.frob).symm
  refine ⟨c.type, one.trans ?_, fun r' h' => ⟨fun f => ?_, fun d' => ?_⟩, fun ρ' => ⟨fun c' => ?_, fun ⟨_, f⟩ => c.conj f⟩,
    fun B => ⟨fun z => z ▸ fr, fun z => AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k B A ((z.and fr).mono fun v z => ?_)⟩, eu⟩
  · have f (g) : (r.toHomUnits.comp (move i).symm.toMonoidHom) g = a * ρ g * a⁻¹ := Units.ext ((e _).trans (congrArg (fun x => (a * ρ x * a⁻¹).val) (transport_move i g)))
    have f' (g) : ρ g = a⁻¹ * (r.toHomUnits.comp (move i).symm.toMonoidHom) g * a⁻¹⁻¹ := by
      rw [f]
      group
    have z : WeilDeligneTheory.Irred r ↔ IsIrreducible (r.toHomUnits.comp (move i).symm.toMonoidHom) :=
      and_congr_right fun _ => forall_congr' fun W => imp_congr_left ((move i).symm.surjective.forall (p := fun g => ∀ v ∈ W, r g *ᵥ v ∈ W))
    exact z.trans ⟨irreducible_conj f, irreducible_conj f'⟩
  · obtain ⟨⟨B, b, -⟩, -⟩ := (artin_correspondence_holds.2.2.2.1 k).2 n r' h'
    exact (Corresponds.weak ⟨r', h', f, b⟩).unique c.weak ▸ b
  · obtain ⟨b, f⟩ := (iso r' h').1 d'
    refine ⟨i, b⁻¹ * a, fun g => ?_⟩
    rw [← one_mul (r' g), ← b.inv_mul, mul_assoc, ← f, e, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (by group)
  · refine IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ _ n _ _ (semisimple c.near) (semisimple c'.near) (congrFun (ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius
      (continuous_comp (fun x => x.val.trace) c.near) (continuous_comp (fun x => x.val.trace) c'.near) ?_))
    filter_upwards [c.weak, c'.weak] with v w w' 𝔓 p q g s
    exact (trace_eq_sum_roots_charpoly _).trans ((congrArg Multiset.sum ((w 𝔓 p q g s).trans (w' 𝔓 p q g s).symm)).trans (trace_eq_sum_roots_charpoly _).symm)
  · obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob k (AlgebraicClosure k) v
    exact (z.1 Φ).trans (z.2 Φ).symm

section
variable {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)

omit [NumberField k] in
theorem adic_val (g) : (adicRepOfComplex ρ σ g).val.map σ.toRingHom = (ρ g).val := Matrix.ext fun _ _ => σ.apply_symm_apply _

omit [NumberField k] in
theorem exists_complex (τ : FunctorialOperations.Rep k ℓ n) : ∃ ρ, τ = adicRepOfComplex ρ σ :=
  ⟨(GeneralLinearGroup.map σ.toRingHom).comp τ, MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => (σ.symm_apply_apply _).symm)⟩

theorem matches_iff : MainClauses.ArithmeticGeometry.Matches σ (adicRepOfComplex ρ σ) A ↔ Weak ρ A := eventually_congr ((Dict.hecke_ae A).mono fun v u => by
  simp only [← charpoly_map, adic_val]
  exact and_iff_right u)

end

structure Inputs : Prop where
  finite : ForAll FiniteImage
  geometric (k : Fld) [NumberField k] (ℓ n : ℕ) [Fact ℓ.Prime] (σ) (τ : FunctorialOperations.Rep k ℓ n) (A) : (∀ᶠ g in 𝓝 1, τ g = 1) → IsLAlgebraic A → MainClauses.ArithmeticGeometry.Matches σ τ A → IsGeometric τ

variable (fin : Inputs)
include fin

theorem Corresponds.adic {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c : Corresponds ρ A) : FunctorialOperations.Corresponds i σ (adicRepOfComplex ρ σ) A :=
  have near : ∀ᶠ g in 𝓝 1, Formal.adicRepOfComplex ρ σ g = 1 := c.near.mono fun _ e => (congrArg (GeneralLinearGroup.map σ.symm.toRingHom) e).trans (map_one _)
  have m := (matches_iff σ).2 c.weak
  (((FunctorialOperations.existence isobaricReciprocity k i ℓ σ).2 n _ (fin.2 k ℓ n σ _ A near
    (fun π mem τ z hz => ⟨0, by rw [c.type.2.1 π mem τ] at hz; simpa using Multiset.eq_of_mem_replicate hz⟩) m) (semisimple near)).2 A).2 m

theorem exists_form (c : Continuous ρ) : ∃ (A : Isob k) (r : _) (h : IsArtin r) (a : GL (Fin n) ℂ), (∀ g, r g = (a * ρ (transport i g) * a⁻¹).val) ∧ Artin.Corresponds h A := by
  obtain ⟨-, -, a, u⟩ := fin.1 k _ n ρ c
  obtain ⟨N, fd, l⟩ := exists_level i c
  have h : IsArtin ((Units.coeHom _).comp ((MulAut.conj a).toMonoidHom.comp (ρ.comp (transport i)))) := ⟨fun g => mem_unitaryGroup_iff'.1 (u _), N, fd, fun g m => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, l g m, map_one, map_one]⟩
  obtain ⟨⟨A, d, -⟩, -⟩ := (artin_correspondence_holds.2.2.2.1 k).2 n _ h
  exact ⟨A, _, h, a, fun _ => rfl, d⟩

theorem exists_sum (c : Continuous ρ) : ∃ A, Corresponds ρ A :=
  let ⟨i⟩ := nonempty_move k
  let ⟨A, r, h, a, e, d⟩ := exists_form i fin c
  ⟨A, r, h, ⟨i, a, e⟩, d⟩

theorem iff_weak (c : Continuous ρ) : Corresponds ρ A ↔ Weak ρ A :=
  ⟨Corresponds.weak, fun w => (exists_sum fin c).elim fun _ b => b.weak.unique w ▸ b⟩

theorem iff_adic {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c : Continuous ρ) : Corresponds ρ A ↔ FunctorialOperations.Corresponds i σ (adicRepOfComplex ρ σ) A :=
  ⟨Corresponds.adic i fin σ, fun a => (iff_weak fin c).2 ((matches_iff σ).1 a.weak)⟩

end MainClauses.ArithmeticGeometry.Formal
