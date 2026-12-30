import Gln.Results.Clauses.AutomorphicForms.Functoriality.Steps
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.InfinitePlaces
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Pure
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.GeometricDual
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Semisimple

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open BaseChangeAndInduction (pE)

variable {k : Fld} [NumberField k] {A A' B B' Y Y' : Isob k}

omit [NumberField k] in
theorem emb_cases {P : (k →+* ℂ) → Prop} (r : ∀ w : RP k, P w.1.embedding) (c : ∀ w : CP k, P w.1.embedding ∧ P (ComplexEmbedding.conjugate w.1.embedding)) (τ) : P τ := by
  rcases (InfinitePlace.mk τ).isReal_or_isComplex with h | h
  · exact InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h) ▸ r ⟨_, h⟩
  · rcases InfinitePlace.embedding_mk_eq τ with e | e
    · exact e ▸ (c ⟨_, h⟩).1
    · have := (c ⟨_, h⟩).2
      rwa [e, show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ from star_star τ] at this

theorem IsProduct.symm (h : IsProduct A B Y) : IsProduct B A Y where
  fin v := (h.fin v).trans ((LocalCoefficients.wlf.laws _).tensorComm₂ _ _)
  real w := (h.real w).trans (Arch.parR_ext _ _ (Arch.complex_parameter_eq_of_character_eq _ _ fun u => (Arch.tC_resRC_tensor_eq _ _ u).trans ((mul_comm _ _).trans (Arch.tC_resRC_tensor_eq _ _ u).symm))
    fun s => (Arch.tR_tensor_eq _ _ s).trans ((mul_comm _ _).trans (Arch.tR_tensor_eq _ _ s).symm))
  complex w := (h.complex w).trans (Arch.complex_parameter_eq_of_character_eq _ _ fun u => (Arch.tC_bind_add_eq_mul _ _ u).trans ((mul_comm _ _).trans (Arch.tC_bind_add_eq_mul _ _ u).symm))

theorem IsProduct.add (a : IsProduct A B Y) (b : IsProduct A' B Y') : IsProduct (A + A') B (Y + Y') where
  fin v := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.fin v) (b.fin v)).trans
    ((Multiset.add_bind ..).symm.trans (congrArg (tenP · _) (Multiset.add_bind ..).symm)))
  real v := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.real v) (b.real v)).trans
    ((Multiset.add_bind ..).symm.trans (congrArg (tenP (l := locR) · _) (Multiset.add_bind ..).symm)))
  complex v := (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.complex v) (b.complex v)).trans
    ((Multiset.add_bind ..).symm.trans (congrArg (tensorComplexParameters · _) (Multiset.add_bind ..).symm)))

theorem IsProduct.twist (a : IsProduct A B Y) (x : ℝ) : IsProduct (A.map (normTwist x)) B (Y.map (normTwist x)) where
  fin v := by rw [tensorParameterFinite, (Grand.shift_twist A x).1, (Grand.shift_twist Y x).1, shift_tensorParameter, a.fin, tensorParameterFinite]
  real w := by
    rw [tensorParameterReal, (Grand.shift_twist A x).2.1, (Grand.shift_twist Y x).2.1, a.real]
    exact (shift_tensorParameter (l := locR) x _ _).symm
  complex w := by
    rw [tensorParameterComplex, (Grand.shift_twist A x).2.2, (Grand.shift_twist Y x).2.2, a.complex]
    simp only [tensorParameterComplex, tensorComplexParameters, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, add_right_comm]

theorem product_of_unit (un : ∀ A, AutomorphicTensorProduct.Unit A → ∃ Y, IsProduct A B Y) (A) : ∃ Y, IsProduct A B Y := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons π A ih =>
    obtain ⟨Y, r⟩ := ih
    obtain ⟨π₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
    have e' : π = normTwist x (AutomorphicTensorProduct.cf π₀ π.2) := congrArg (AutomorphicTensorProduct.cf · π.2) e
    obtain ⟨X, s⟩ := un {AutomorphicTensorProduct.cf π₀ π.2} (Pairs.unit u)
    have := (s.twist x).add r
    rw [Multiset.map_singleton, ← e', Multiset.singleton_add] at this
    exact ⟨_, this⟩

theorem IsProduct.weak (h : IsProduct A B Y) : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y := by
  filter_upwards [Transfer.Finite.unr_ae A, Transfer.Finite.unr_ae B, Transfer.Finite.unr_ae Y] with v a b y
  rw [← a.2, ← b.2, ← y.2, h.fin]
  exact (LocalCoefficients.wlf.laws _).satakeClass_tensorParameter (ofReal_ne_zero.1 ((ofReal_natCast _).trans_ne (Loc.q_ne (ptV k v)))) a.1 b.1

theorem products (P : FunctorialProduct) : Products := fun k _ A => by
  have un (A B : Isob k) (a : AutomorphicTensorProduct.Unit A) (b : AutomorphicTensorProduct.Unit B) : ∃ Y, AutomorphicTensorProduct.Unit Y ∧ IsProduct A B Y :=
    let ⟨Y, u, _, f, r, c, _⟩ := P k A B a b
    ⟨Y, u, f, r, c⟩
  have one (B Y Y') (b : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y) (b' : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y') : Y = Y' := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k Y Y' ((b.and b').mono fun _ e => e.1.trans e.2.symm)
  have key (B) : (∃! Y, IsProduct A B Y) ∧ ∀ Y, IsProduct A B Y ↔ AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Y := by
    obtain ⟨Y, y⟩ := product_of_unit (B := B) (fun X u => (product_of_unit (B := X) (fun Z u' => (un Z X u' u).imp fun _ h => h.2) B).imp fun _ h => h.symm) A
    exact ⟨⟨Y, y, fun Z z => one _ _ _ z.weak y.weak⟩, fun Z => ⟨IsProduct.weak, fun z => one _ _ _ y.weak z ▸ y⟩⟩
  refine ⟨fun B => ⟨(key B).1, fun Y => ⟨(key B).2 Y, fun y => ⟨?_, fun a b => ?_⟩⟩⟩, fun η => ((key _).2 _).2 (Chars.weakTensor_heckeTwist₂ compatibilityPrerequisites_holds.inn.glob η A), Grand.dual_par A⟩
  · obtain ⟨v⟩ : Nonempty (AutomorphicTensorProduct.Pl k) := inferInstance
    rw [← Grand.dim Y v, y.fin, ← Grand.dim A v, ← Grand.dim B v]
    exact (LocalCoefficients.wlf.laws _).dim_tensorParameter _ _
  · obtain ⟨Z, u, z⟩ := un A B a b
    exact (key B).1.unique z y ▸ u

theorem IsProduct.pE (h : IsProduct A B Y) (τ) : pE Y τ = tensorComplexParameters (pE A τ) (pE B τ) := by
  refine emb_cases (P := fun τ => BaseChangeAndInduction.pE Y τ = tensorComplexParameters (BaseChangeAndInduction.pE A τ) (BaseChangeAndInduction.pE B τ)) (fun w => ?_) (fun w => ⟨?_, ?_⟩) τ
  · rw [Inf.pE_real_eq_resRC_recR₂, Inf.pE_real_eq_resRC_recR₂, Inf.pE_real_eq_resRC_recR₂, h.real]
    exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => (Arch.tC_resRC_tensor_eq _ _ u).trans (Arch.tC_bind_add_eq_mul _ _ u).symm
  · rw [Inf.pE_complex_eq_recC₂, Inf.pE_complex_eq_recC₂, Inf.pE_complex_eq_recC₂, h.complex, tensorParameterComplex]
  · rw [Transfer.Inf.pE_conjugate_embedding, Transfer.Inf.pE_conjugate_embedding, Transfer.Inf.pE_conjugate_embedding, h.complex]
    simp only [tensorParameterComplex, tensorComplexParameters, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, neg_add]

theorem pE_dualI_eq_map_neg (A : Isob k) (τ) : pE (dualI A) τ = (pE A τ).map fun a => (-a.1, -a.2) := by
  refine emb_cases (P := fun τ => pE (dualI A) τ = (pE A τ).map fun a => (-a.1, -a.2)) (fun w => ?_) (fun w => ⟨?_, ?_⟩) τ
  · rw [Inf.pE_real_eq_resRC_recR₂, Inf.pE_real_eq_resRC_recR₂, (Grand.dual_par A).2.1, restrictRealParameterToComplex, restrictRealParameterToComplex, dualP, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun a _ => ?_
    rcases a with ⟨c | c, y⟩
    · simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual, add_comm]
    · simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual, add_comm]
      exact Multiset.cons_swap _ _ 0
  · rw [Inf.pE_complex_eq_recC₂, Inf.pE_complex_eq_recC₂, (Grand.dual_par A).2.2]
  · rw [Transfer.Inf.pE_conjugate_embedding, Transfer.Inf.pE_conjugate_embedding, (Grand.dual_par A).2.2, Multiset.map_map, Multiset.map_map]
    rfl

theorem iso {x : Pt} {n : ℕ} {U T : ComplexWeilDeligne x n} (a : U.IsFrobeniusSemisimple) (b : T.IsFrobeniusSemisimple) (e : U.par = T.par) : U.Iso T := (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj x n U T).2 a b e

variable (ex : Existence) (wd : St_wd) (wt : St_weights)
include ex wd wt

theorem tensor (P : Products) (T : TensorProducts) : ForPairs Tensor := fun F _ i ℓ n _ σ ρ A c n' ρ' B c' => by
  obtain ⟨a, b⟩ := T F ℓ σ n n' ρ ρ' c.1 c.2 c'.1 c'.2
  refine ⟨a, fun τ t => ?_⟩
  obtain ⟨g, s, m⟩ := b τ t
  have key (Y) : Corresponds i σ τ Y ↔ IsProduct A B Y :=
    (((ex F i ℓ σ).2 _ τ g s).2 Y).trans ((m A B c.weak c'.weak Y).trans (((P F A).1 B).2 Y).1.symm)
  obtain ⟨Y, y, -⟩ := ((P F A).1 B).1
  have y' := (key Y).2 y
  refine ⟨key, fun v V V' U h h' u => ?_, fun e h h' w w' => (wt F i ℓ _ σ τ Y y' e _).2 ?_⟩
  · obtain ⟨T, p, q, f⟩ := wd.tensor _ _ _ V V'
    replace h := (c.weilDeligne v).2 V h
    replace h' := (c'.weilDeligne v).2 V' h'
    replace u := (y'.weilDeligne v).2 U u
    exact ⟨T, p, iso u.1 (f h.1 h'.1) (by rw [u.2, y.fin, q, h.2, h'.2]; rfl)⟩
  · have z : (h.bind fun a => h'.map (a + ·)).map (Int.cast : ℤ → ℂ) = (h.map (Int.cast : ℤ → ℂ)).bind fun a => (h'.map (Int.cast : ℤ → ℂ)).map (a + ·) := by
      simp only [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, Int.cast_add]
    rw [z, (wt F i ℓ _ σ ρ A c e _).1 w, (wt F i ℓ _ σ ρ' B c' e _).1 w', y.pE]
    simp only [tensorComplexParameters, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, Int.cast_add]
    exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => by ring

theorem contragredient (ss : ∀ {G E : Type} [Group G] [Field E] {n : ℕ} {τ : G →* GL (Fin n) E}, IsSemisimple τ → IsSemisimple (dual τ)) :
    ForPairs DualIsContragredient := fun F _ i ℓ n _ σ ρ A c => by
  have s : IsSemisimple (dual ρ) := ss c.2
  have d : Corresponds i σ (dual ρ) (dualI A) := (((ex F i ℓ σ).2 _ _ (DualFunctionalEquation.st_geometric F ℓ n ρ c.1) s).2 _).2 (DualFunctionalEquation.matches_dual compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ c.weak)
  refine ⟨d, fun v V U h u => ?_, fun e h w => (wt F i ℓ _ σ _ _ d e _).2 ?_⟩
  · obtain ⟨T, p, q, f⟩ := wd.dual _ _ V
    replace h := (c.weilDeligne v).2 V h
    replace u := (d.weilDeligne v).2 U u
    exact ⟨T, p, iso u.1 (f h.1) (by rw [u.2, (Grand.dual_par A).1, q, h.2])⟩
  · have z : (h.map Neg.neg).map (Int.cast : ℤ → ℂ) = (h.map (Int.cast : ℤ → ℂ)).map Neg.neg := by
      simp only [Multiset.map_map, Function.comp_def, Int.cast_neg]
    rw [z, (wt F i ℓ _ σ ρ A c e _).1 w, pE_dualI_eq_map_neg, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => by simp only [Function.comp_def, Int.cast_neg]; ring

theorem restriction (bc : Transfer.BaseChange) (R : Restrictions) : ForPairs Restriction := fun F _ i ℓ n _ σ ρ A c K _ j h => by
  refine ⟨(R F K h).1, fun res t => ?_⟩
  obtain ⟨g, s, m⟩ := (R F K h).2 res t ℓ σ n ρ c.1 c.2
  have key (B) : Corresponds j σ (ρ.comp res) B ↔ Transfer.IsBaseChange h A B :=
    (((ex K j ℓ σ).2 _ _ g s).2 B).trans ((m A c.weak B).trans ((bc F K h A).2 B).1.symm)
  obtain ⟨B, y, -⟩ := (bc F K h A).1
  have y' := (key B).2 y
  refine ⟨key, fun v w V U o a u => ?_, fun e a w => (wt K j ℓ _ σ _ B y' e _).2 ?_⟩
  · obtain ⟨T, p, q, f⟩ := wd.restriction _ _ _ _ V (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o)
    replace a := (c.weilDeligne v).2 V a
    replace u := (y'.weilDeligne w).2 U u
    exact ⟨T, p, iso u.1 (f a.1) (by rw [u.2, y.fin v w o, q, a.2])⟩
  · rw [y.complex]
    exact (wt F i ℓ _ σ ρ A c e _).1 w

omit wd in
theorem induction (ai : Transfer.Induction) (R : Inductions) : ForPairs Induction := fun F _ i ℓ n _ σ ρ A c k _ j h => by
  refine ⟨(R k F h).1, fun res t => ?_⟩
  obtain ⟨a, b⟩ := (R k F h).2 res t ℓ σ n ρ c.1 c.2
  refine ⟨a, fun m τ t => ?_⟩
  obtain ⟨g, s, m'⟩ := b m τ t
  have key (B) : Corresponds j σ τ B ↔ Transfer.IsInduction h A B :=
    (((ex k j ℓ σ).2 _ _ g s).2 B).trans ((m' A c.weak B).trans ((ai k F h A).2 B).1.symm)
  obtain ⟨B, y, -⟩ := (ai k F h A).1
  have y' := (key B).2 y
  refine ⟨?_, key, fun v U V a u => ?_, fun e a w => (wt k j ℓ _ σ _ B y' e _).2 ?_⟩
  · rw [← y'.exact.choose_spec.rank, (((ai k F h A).2 B).2 y).1, c.exact.choose_spec.rank]
  · rw [((y'.weilDeligne v).2 U u).2, y.fin]
    exact congrArg (indFin h · v) (funext fun w => ((c.weilDeligne w).2 _ (a w)).2.symm)
  · let _ := Fintype.ofFinite (Emb k F)
    have := Transfer.Inf.sum_over h (σ.toRingHom.comp e) (pE A)
    rw [y.complex]
    refine .trans ?_ (congrArg (Multiset.map _) this)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Transfer.multiset_map_finset_sum₃, Transfer.multiset_map_finset_sum₃]
    refine Finset.sum_congr rfl fun t _ => ((wt F i ℓ n σ ρ A c (e.comp ((t.out : GQ) : Qb →+* Qb)) (a t)).1 (w t)).trans ?_
    exact congrArg (fun τ => (pE A τ).map _) (RingHom.ext fun _ => rfl)

end MainClauses.ArithmeticGeometry.FunctorialOperations
