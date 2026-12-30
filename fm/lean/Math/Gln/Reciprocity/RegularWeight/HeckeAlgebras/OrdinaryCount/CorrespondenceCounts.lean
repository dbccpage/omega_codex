import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.Vanishing
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace CorrespondenceFibreCount
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)

variable {K : Type} [Field K]

abbrev Fib {C X : SmallScheme₂} (d : C ⟶ X) (x : Sp K ⟶ X) : Type := {z : Sp K ⟶ C // z ≫ d = x}

def correspondenceCountVector {C X' X : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) (x : Sp K ⟶ X) : (Sp K ⟶ X') →₀ ℤ :=
  ∑ᶠ z : Fib d₂ x, Finsupp.single (z.1 ≫ d₁) 1

theorem correspondenceCountVector_apply {C X' X : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) (x : Sp K ⟶ X) [Finite (Fib d₂ x)] (x' : Sp K ⟶ X') :
    correspondenceCountVector d₁ d₂ x x' = (Nat.card {z : Sp K ⟶ C // z ≫ d₁ = x' ∧ z ≫ d₂ = x} : ℤ) := by
  have := Fintype.ofFinite (Fib d₂ x)
  rw [correspondenceCountVector, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_boole]
  have e : {z : Sp K ⟶ C // z ≫ d₁ = x' ∧ z ≫ d₂ = x} ≃ {z : Fib d₂ x // z.1 ≫ d₁ = x'} :=
    { toFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩
      invFun := fun z => ⟨z.1.1, z.2, z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem map_correspondenceCountVector {C X' X : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) (x : Sp K ⟶ X) [Finite (Fib d₂ x)] {M : Type}
    [AddCommGroup M] (g : ((Sp K ⟶ X') →₀ ℤ) →+ M) :
    g (correspondenceCountVector d₁ d₂ x) = ∑ᶠ z : Fib d₂ x, g (Finsupp.single (z.1 ≫ d₁) 1) := by
  rw [correspondenceCountVector, AddMonoidHom.map_finsum g (Set.toFinite _)]

structure CorrespondenceCombination₂ {X' X : SmallScheme₂} (f' : X' ⟶ Sp K) (f : X ⟶ Sp K) : Type 1 where
  ι : Type
  [fi : Fintype ι]
  C : ι → SmallScheme₂
  d₁ : ∀ i, C i ⟶ X'
  d₂ : ∀ i, C i ⟶ X
  [fin : ∀ i, IsFinite (d₂ i)]
  [et : ∀ i, Etale (d₂ i)]
  ov : ∀ i, d₁ i ≫ f' = d₂ i ≫ f
  a : ι → ℤ
  fib : ∀ i (x : Sp K ⟶ X), x ≫ f = 𝟙 _ → Finite (Fib (d₂ i) x)
attribute [instance] CorrespondenceCombination₂.fi CorrespondenceCombination₂.fin CorrespondenceCombination₂.et

section
variable {X'' X' X : SmallScheme₂} {f'' : X'' ⟶ Sp K} {f' : X' ⟶ Sp K} {f : X ⟶ Sp K}

def CorrespondenceCombination₂.cv (Γ : CorrespondenceCombination₂ f' f) (x : Sp K ⟶ X) : (Sp K ⟶ X') →₀ ℤ := ∑ i, Γ.a i • correspondenceCountVector (Γ.d₁ i) (Γ.d₂ i) x

def CorrespondenceCombination₂.IsCombinationOperator (Λ : Type) [CommRing Λ] (Γ : CorrespondenceCombination₂ f' f) (b : ℤ) (T : EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b) : Prop :=
  ∃ Ts : Γ.ι → (EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b), (∀ i, NearbyCycles.IsPullPushOperator Λ (Γ.d₁ i) (Γ.d₂ i) b (Ts i)) ∧
    T = ∑ i, Γ.a i • Ts i

theorem CorrespondenceCombination₂.op_zero {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) [IsAlgClosed K] [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] [LocallyOfFiniteType f']
    [LocallyOfFiniteType f] (Γ : CorrespondenceCombination₂ f' f) {b : ℤ} {T} (hT : Γ.IsCombinationOperator Λ b T) (h0 : ∀ x, x ≫ f = 𝟙 _ → Γ.cv x = 0) : T = 0 := by
  obtain ⟨Ts, hTs, rfl⟩ := hT
  refine (hG K f' f).2.2 Γ.ι Γ.C Γ.d₁ Γ.d₂ Γ.a Γ.ov (fun x' x hx => ?_) b Ts hTs
  have h1 := congrArg (fun v => v x') (h0 x hx)
  simp only [CorrespondenceCombination₂.cv, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h1
  have := fun i => Γ.fib i x hx
  simpa only [correspondenceCountVector_apply] using h1

def CorrespondenceCombination₂.add (Γ Γ' : CorrespondenceCombination₂ f' f) : CorrespondenceCombination₂ f' f where
  ι := Γ.ι ⊕ Γ'.ι
  C := Sum.elim Γ.C Γ'.C
  d₁ := fun i => match i with | .inl i => Γ.d₁ i | .inr i => Γ'.d₁ i
  d₂ := fun i => match i with | .inl i => Γ.d₂ i | .inr i => Γ'.d₂ i
  fin := fun i => match i with | .inl i => Γ.fin i | .inr i => Γ'.fin i
  et := fun i => match i with | .inl i => Γ.et i | .inr i => Γ'.et i
  ov := fun i => match i with | .inl i => Γ.ov i | .inr i => Γ'.ov i
  a := Sum.elim Γ.a Γ'.a
  fib := fun i => match i with | .inl i => Γ.fib i | .inr i => Γ'.fib i

theorem CorrespondenceCombination₂.combination_countVector_add (Γ Γ' : CorrespondenceCombination₂ f' f) (x : Sp K ⟶ X) : (Γ.add Γ').cv x = Γ.cv x + Γ'.cv x :=
  Fintype.sum_sum_type _

theorem CorrespondenceCombination₂.op_add {Λ : Type} [CommRing Λ] {b : ℤ} {Γ Γ' : CorrespondenceCombination₂ f' f} {T T'} (h : Γ.IsCombinationOperator Λ b T) (h' : Γ'.IsCombinationOperator Λ b T') :
    (Γ.add Γ').IsCombinationOperator Λ b (T + T') := by
  obtain ⟨Ts, hTs, rfl⟩ := h
  obtain ⟨Ts', hTs', rfl⟩ := h'
  refine ⟨fun i => match i with | .inl i => Ts i | .inr i => Ts' i, fun i => ?_, ?_⟩
  · rcases i with i | i
    · exact hTs i
    · exact hTs' i
  · erw [Fintype.sum_sum_type]; rfl

def CorrespondenceCombination₂.smul (c : ℤ) (Γ : CorrespondenceCombination₂ f' f) : CorrespondenceCombination₂ f' f := { Γ with a := fun i => c * Γ.a i }

theorem CorrespondenceCombination₂.combination_countVector_smul (c : ℤ) (Γ : CorrespondenceCombination₂ f' f) (x : Sp K ⟶ X) : (Γ.smul c).cv x = c • Γ.cv x := by
  simp only [CorrespondenceCombination₂.cv, CorrespondenceCombination₂.smul, Finset.smul_sum, mul_smul]; rfl

theorem CorrespondenceCombination₂.op_smul {Λ : Type} [CommRing Λ] {b : ℤ} (c : ℤ) {Γ : CorrespondenceCombination₂ f' f} {T} (h : Γ.IsCombinationOperator Λ b T) :
    (Γ.smul c).IsCombinationOperator Λ b (c • T) := by
  obtain ⟨Ts, hTs, rfl⟩ := h
  exact ⟨Ts, hTs, by simp only [CorrespondenceCombination₂.smul, Finset.smul_sum, mul_smul]; rfl⟩

def CorrespondenceCombination₂.one {C : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (ov : d₁ ≫ f' = d₂ ≫ f)
    (fib : ∀ x : Sp K ⟶ X, x ≫ f = 𝟙 _ → Finite (Fib d₂ x)) : CorrespondenceCombination₂ f' f where
  ι := Unit
  C := fun _ => C
  d₁ := fun _ => d₁
  d₂ := fun _ => d₂
  ov := fun _ => ov
  a := fun _ => 1
  fib := fun _ => fib

theorem CorrespondenceCombination₂.combination_countVector_one {C : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (ov : d₁ ≫ f' = d₂ ≫ f) (fib)
    (x : Sp K ⟶ X) : (CorrespondenceCombination₂.one d₁ d₂ ov fib).cv x = correspondenceCountVector d₁ d₂ x := by
  show ∑ _i : Unit, (1 : ℤ) • correspondenceCountVector d₁ d₂ x = correspondenceCountVector d₁ d₂ x
  simp

theorem CorrespondenceCombination₂.op_one {Λ : Type} [CommRing Λ] {b : ℤ} {C : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂]
    (ov : d₁ ≫ f' = d₂ ≫ f) (fib) {T} (h : NearbyCycles.IsPullPushOperator Λ d₁ d₂ b T) : (CorrespondenceCombination₂.one d₁ d₂ ov fib).IsCombinationOperator Λ b T :=
  ⟨fun _ => T, fun _ => h, by show T = ∑ _i : Unit, (1 : ℤ) • T; simp⟩

theorem CorrespondenceCombination₂.op_eq {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) [IsAlgClosed K] [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] [LocallyOfFiniteType f']
    [LocallyOfFiniteType f] {Γ Γ' : CorrespondenceCombination₂ f' f} {b : ℤ} {T T'} (hT : Γ.IsCombinationOperator Λ b T) (hT' : Γ'.IsCombinationOperator Λ b T')
    (h : ∀ x, x ≫ f = 𝟙 _ → Γ.cv x = Γ'.cv x) : T = T' := by
  have := CorrespondenceCombination₂.op_zero hG _ (CorrespondenceCombination₂.op_add hT (CorrespondenceCombination₂.op_smul (-1) hT')) fun x hx => by
    rw [CorrespondenceCombination₂.combination_countVector_add, CorrespondenceCombination₂.combination_countVector_smul, h x hx]; simp
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at this
  exact this

end
end CorrespondenceFibreCount
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace FibreCountComposition
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open CorrespondenceFibreCount

variable {K : Type} [Field K] {X'' X' X : SmallScheme₂}

def fibEquiv {C C' P : SmallScheme₂} {d₁ : C ⟶ X'} {d₂ : C ⟶ X} {d₂' : C' ⟶ X'} {q' : P ⟶ C'} {q : P ⟶ C}
    (hp : IsPullback q' q d₂' d₁) (x : Sp K ⟶ X) :
    Fib (q ≫ d₂) x ≃ Σ z : Fib d₂ x, Fib d₂' (z.1 ≫ d₁) where
  toFun w := ⟨⟨w.1 ≫ q, by rw [Category.assoc]; exact w.2⟩, ⟨w.1 ≫ q', by simp only [Category.assoc, hp.w]⟩⟩
  invFun s := ⟨hp.lift s.2.1 s.1.1 s.2.2, by rw [← Category.assoc, hp.lift_snd]; exact s.1.2⟩
  left_inv w := Subtype.ext (hp.hom_ext (by simp) (by simp))
  right_inv s := by
    obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := s
    have e1 : hp.lift z' z hz' ≫ q = z := hp.lift_snd _ _ _
    dsimp only
    refine Sigma.ext (Subtype.ext e1) ?_
    exact (Subtype.heq_iff_coe_eq fun y => by dsimp only; rw [e1]).2 (hp.lift_fst _ _ _)

theorem correspondenceCountVector_comp {X'' : SmallScheme₂} {C C' P : SmallScheme₂} {d₁ : C ⟶ X'} {d₂ : C ⟶ X} {d₁' : C' ⟶ X''} {d₂' : C' ⟶ X'}
    {q' : P ⟶ C'} {q : P ⟶ C} (hp : IsPullback q' q d₂' d₁) (x : Sp K ⟶ X) [Finite (Fib d₂ x)]
    (hf : ∀ z : Fib d₂ x, Finite (Fib d₂' (z.1 ≫ d₁))) :
    correspondenceCountVector (q' ≫ d₁') (q ≫ d₂) x = Finsupp.linearCombination ℤ (correspondenceCountVector d₁' d₂') (correspondenceCountVector d₁ d₂ x) := by
  have := Fintype.ofFinite (Fib d₂ x)
  have hI : ∀ z : Fib d₂ x, Fintype (Fib d₂' (z.1 ≫ d₁)) := fun z => @Fintype.ofFinite _ (hf z)
  have := Fintype.ofEquiv _ (fibEquiv (d₂ := d₂) hp x).symm
  have hm := map_correspondenceCountVector d₁ d₂ x (Finsupp.linearCombination ℤ (correspondenceCountVector d₁' d₂')).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul] at hm
  rw [hm]
  rw [correspondenceCountVector, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Equiv.sum_comp (fibEquiv (d₂ := d₂) hp x).symm,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [correspondenceCountVector, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun z' _ => ?_
  simp only [fibEquiv, Equiv.coe_fn_symm_mk, ← Category.assoc, hp.lift_fst]

theorem pt_of {C : SmallScheme₂} {f' : X' ⟶ Sp K} {f : X ⟶ Sp K} {d₁ : C ⟶ X'} {d₂ : C ⟶ X} (ov : d₁ ≫ f' = d₂ ≫ f)
    {x : Sp K ⟶ X} (hx : x ≫ f = 𝟙 _) (z : Fib d₂ x) : (z.1 ≫ d₁) ≫ f' = 𝟙 _ := by
  rw [Category.assoc, ov, ← Category.assoc, z.2, hx]

theorem lc_sum {α M : Type} [AddCommGroup M] {ι : Type} [Fintype ι] (a : ι → ℤ) (v : ι → α → M) (w : α →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun y => ∑ j, a j • v j y) w = ∑ j, a j • Finsupp.linearCombination ℤ (v j) w := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

variable {f'' : X'' ⟶ Sp K} {f' : X' ⟶ Sp K} {f : X ⟶ Sp K}

def CorrespondenceCombination.comp (Γ : CorrespondenceCombination₂ f' f) (Γ' : CorrespondenceCombination₂ f'' f') : CorrespondenceCombination₂ f'' f where
  ι := Γ.ι × Γ'.ι
  C := fun p => pullback (Γ'.d₂ p.2) (Γ.d₁ p.1)
  d₁ := fun p => pullback.fst _ _ ≫ Γ'.d₁ p.2
  d₂ := fun p => pullback.snd _ _ ≫ Γ.d₂ p.1
  fin := fun p => by
    have : IsFinite (pullback.snd (Γ'.d₂ p.2) (Γ.d₁ p.1)) :=
      MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback _ _) (inferInstanceAs (IsFinite (Γ'.d₂ p.2)))
    infer_instance
  et := fun p => by
    have : Etale (pullback.snd (Γ'.d₂ p.2) (Γ.d₁ p.1)) :=
      MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback _ _) (inferInstanceAs (Etale (Γ'.d₂ p.2)))
    infer_instance
  ov := fun p => by simp only [Category.assoc]; rw [Γ'.ov, pullback.condition_assoc, Γ.ov]
  a := fun p => Γ.a p.1 * Γ'.a p.2
  fib := fun p x hx => by
    have := Γ.fib p.1 x hx
    have : ∀ z : Fib (Γ.d₂ p.1) x, Finite (Fib (Γ'.d₂ p.2) (z.1 ≫ Γ.d₁ p.1)) :=
      fun z => Γ'.fib p.2 _ (pt_of (Γ.ov p.1) hx z)
    exact Finite.of_equiv _ (fibEquiv (d₂ := Γ.d₂ p.1) (IsPullback.of_hasPullback _ _) x).symm

theorem CorrespondenceCombination.combination_countVector_comp (Γ : CorrespondenceCombination₂ f' f) (Γ' : CorrespondenceCombination₂ f'' f') {x : Sp K ⟶ X} (hx : x ≫ f = 𝟙 _) :
    (CorrespondenceCombination.comp Γ Γ').cv x = Finsupp.linearCombination ℤ Γ'.cv (Γ.cv x) := by
  show ∑ p : Γ.ι × Γ'.ι, (Γ.a p.1 * Γ'.a p.2) • correspondenceCountVector (pullback.fst (Γ'.d₂ p.2) (Γ.d₁ p.1) ≫ Γ'.d₁ p.2)
    (pullback.snd (Γ'.d₂ p.2) (Γ.d₁ p.1) ≫ Γ.d₂ p.1) x =
    Finsupp.linearCombination ℤ (fun y => ∑ j, Γ'.a j • correspondenceCountVector (Γ'.d₁ j) (Γ'.d₂ j) y) (∑ i, Γ.a i • correspondenceCountVector (Γ.d₁ i) (Γ.d₂ i) x)
  simp only [map_sum, map_zsmul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Γ.fib i x hx
  rw [lc_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [correspondenceCountVector_comp (IsPullback.of_hasPullback _ _) x fun z => Γ'.fib j _ (pt_of (Γ.ov i) hx z), mul_smul]

theorem CorrespondenceCombination.op_comp {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) [IsAlgClosed K] [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X]
    [LocallyOfFiniteType f'] [LocallyOfFiniteType f] {b : ℤ} {Γ : CorrespondenceCombination₂ f' f} {Γ' : CorrespondenceCombination₂ f'' f'} {T T'}
    (h : Γ.IsCombinationOperator Λ b T) (h' : Γ'.IsCombinationOperator Λ b T') : (CorrespondenceCombination.comp Γ Γ').IsCombinationOperator Λ b (T ∘ₗ T') := by
  obtain ⟨Ts, hTs, rfl⟩ := h
  obtain ⟨Ts', hTs', rfl⟩ := h'
  refine ⟨fun p => Ts p.1 ∘ₗ Ts' p.2, fun p => (hG K f' f).2.1 (Γ.d₁ p.1) (Γ.d₂ p.1) (Γ'.d₁ p.2) (Γ'.d₂ p.2) _ _
    (IsPullback.of_hasPullback _ _) b _ _ (hTs p.1) (hTs' p.2), ?_⟩
  show (∑ i, Γ.a i • Ts i) ∘ₗ (∑ j, Γ'.a j • Ts' j) = ∑ p : Γ.ι × Γ'.ι, (Γ.a p.1 * Γ'.a p.2) • (Ts p.1 ∘ₗ Ts' p.2)
  ext y
  rw [Fintype.sum_prod_type]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_zsmul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem eq_id_of_isHk_id {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {b : ℤ} {T} (h : NearbyCycles.IsPullPushOperator Λ (𝟙 Y) (𝟙 Y) b T) :
    T = LinearMap.id := by
  obtain ⟨P, φ, hφ, τ, htr, rfl⟩ := h
  ext z
  simp only [LinearMap.comp_apply, EtaleCohomologyTheory.puL_id, LinearMap.id_apply]
  obtain ⟨w, rfl⟩ := (hφ.acyc b b (zero_add b)).2 z
  have hBC : EtaleCohomologyTheory.IsBC φ φ (EtaleCohomologyTheory.DerivedArrowOver.u (𝟙 Y)) (EtaleCohomologyTheory.DerivedArrowOver.id P) := by
    refine ⟨IsPullback.id_vert (𝟙 Y), EtaleCohomologyTheory.DerivedArrowOver.cst_isCartesianOfDegree _, EtaleCohomologyTheory.DerivedArrowOver.id_isCartesianOfDegree _, ?_⟩
    have gen : ∀ (fg : Y ⟶ Y) (h₁ h₂ : 𝟙 Y ≫ 𝟙 Y = fg),
        φ.comp (EtaleCohomologyTheory.DerivedArrowOver.id P) fg 0 h₁ = (EtaleCohomologyTheory.DerivedArrowOver.u (𝟙 Y)).comp φ fg 0 h₂ := by
      intro fg h₁ h₂
      obtain rfl : fg = 𝟙 Y := h₁.symm.trans (Category.id_comp _)
      simp only [EtaleCohomologyTheory.DerivedArrowOver.u]; rw [EtaleCohomologyTheory.DerivedArrowOver.comp_id, EtaleCohomologyTheory.DerivedArrowOver.cst_id, EtaleCohomologyTheory.DerivedArrowOver.id_comp]
    exact gen _ _ _
  have hτ : τ.comp (EtaleCohomologyTheory.DerivedArrowOver.id P) (𝟙 Y) 0 = (EtaleCohomologyTheory.DerivedArrowOver.u (𝟙 Y)).comp τ (𝟙 Y) 0 := by
    simp only [EtaleCohomologyTheory.DerivedArrowOver.u]; rw [EtaleCohomologyTheory.DerivedArrowOver.comp_id, EtaleCohomologyTheory.DerivedArrowOver.cst_id, EtaleCohomologyTheory.DerivedArrowOver.id_comp]
  have key := htr φ (EtaleCohomologyTheory.DerivedArrowOver.id P) hBC Unit (fun _ => 𝟙 Y) (fun _ => Category.id_comp _)
    (fun x => ⟨(), ⟨x, rfl⟩, fun _ _ => rfl⟩) τ hτ b w
  simp only [EtaleCohomologyTheory.DerivedArrowOver.u] at key
  rw [Fintype.sum_unique, EtaleCohomologyTheory.DerivedArrowOver.cst_id, EtaleCohomologyTheory.DerivedArrowOver.id_act_c3] at key
  simp only [EtaleCohomologyTheory.trL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [LinearEquiv.symm_apply_apply]
  exact key

end FibreCountComposition
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace FibreCountIsomorphism
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open CorrespondenceFibreCount FibreCountComposition
open IwahoriModel (Rank)

variable {K : Type} [Field K]

def isoFibreEquivUnit {C X : SmallScheme₂} (d : C ⟶ X) [IsIso d] (x : Sp K ⟶ X) : Fib d x ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨x ≫ inv d, by simp⟩
  left_inv t := by
    obtain ⟨z, rfl⟩ := t
    exact Subtype.ext (by simp)
  right_inv _ := rfl

theorem correspondenceCountVector_of_isIso {C X' X : SmallScheme₂} (d' : C ⟶ X') (d : C ⟶ X) [IsIso d] (x : Sp K ⟶ X) :
    correspondenceCountVector d' d x = Finsupp.single (x ≫ inv d ≫ d') 1 := by
  rw [correspondenceCountVector, ← finsum_comp_equiv (isoFibreEquivUnit d x).symm, finsum_eq_sum_of_fintype, Fintype.sum_unique]
  show Finsupp.single ((x ≫ inv d) ≫ d') 1 = _
  rw [Category.assoc]

theorem fin_iso {C X : SmallScheme₂} (d : C ⟶ X) [IsIso d] (x : Sp K ⟶ X) : Finite (Fib d x) :=
  Finite.of_equiv Unit (isoFibreEquivUnit d x).symm

theorem inj_iso {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) [IsAlgClosed K] {X : SmallScheme₂} [IsQuasiCompactSeparated X] (f : X ⟶ Sp K)
    [LocallyOfFiniteType f] {C : SmallScheme₂} (d₁ d₂ : C ⟶ X) [IsIso d₁] [IsIso d₂] (ov : d₁ ≫ f = d₂ ≫ f) {b : ℤ}
    {T : EtaleHypercohomology (done Λ X) b →ₗ[Λ] EtaleHypercohomology (done Λ X) b} (hT : NearbyCycles.IsPullPushOperator Λ d₁ d₂ b T) : Function.Injective T := by
  obtain ⟨S, hS, -⟩ := (hG K f f).1 d₂ d₁ b
  obtain ⟨I, hI, -⟩ := (hG K f f).1 (𝟙 X) (𝟙 X) b
  have hI' := eq_id_of_isHk_id hI
  subst hI'
  have h1 := CorrespondenceCombination.op_comp hG (CorrespondenceCombination₂.op_one (f' := f) (f := f) d₂ d₁ ov.symm (fun x _ => fin_iso d₁ x) hS)
    (CorrespondenceCombination₂.op_one (f' := f) (f := f) d₁ d₂ ov (fun x _ => fin_iso d₂ x) hT)
  have h2 := CorrespondenceCombination₂.op_one (f' := f) (f := f) (𝟙 X) (𝟙 X) rfl (fun x _ => fin_iso (𝟙 X) x) hI
  have key := CorrespondenceCombination₂.op_eq hG h1 h2 fun x hx => by
    rw [CorrespondenceCombination.combination_countVector_comp _ _ hx, CorrespondenceCombination₂.combination_countVector_one, CorrespondenceCombination₂.combination_countVector_one, correspondenceCountVector_of_isIso, correspondenceCountVector_of_isIso]
    simp [CorrespondenceCombination₂.cv, CorrespondenceCombination₂.one, correspondenceCountVector_of_isIso]
  intro y y' hy
  have := congrArg S hy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, key] at this
  exact this

variable [Rank]

theorem aeval_map {R S : Type} [CommRing R] [CommRing S] (Φ : R →+* S) (s : ℕ → R) (P : MvPolynomial ℕ ℤ) :
    Φ (MvPolynomial.aeval s P) = MvPolynomial.aeval (Φ ∘ s) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem map_genericHeckeElement {R S : Type} [CommRing R] [CommRing S] (Φ : R →+* S) (l : ℕ) (s : ℕ → R) :
    Φ (genericHeckeElement₂ l s) = genericHeckeElement₂ l (Φ ∘ s) := by
  simp only [genericHeckeElement₂, map_mul, map_prod, map_sub, map_pow, map_natCast, map_one, aeval_map]

theorem genericHeckeElement_congr {R : Type} [CommRing R] (l : ℕ) {s s' : ℕ → R} (h : ∀ j ≤ 2 * Rank.r, s j = s' j) :
    genericHeckeElement₂ l s = genericHeckeElement₂ l s' := by
  simp only [genericHeckeElement₂, UnitarySimilitudeShimura.CC.Pres_aeval]
  rw [UnitarySimilitudeShimura.CC.hpoly_congr h]

end FibreCountIsomorphism
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace DoubleCosetNaturality

theorem doubleCosetOperator_map {G B B' : Type} [Group G] [AddCommGroup B] [AddCommGroup B'] (H₁ H₂ : Subgroup G) (g : G)
    (hfin : (MulAction.orbit H₁ (g : G ⧸ H₂)).Finite) (φ : B' →+ B) (F : G → B') (x : G) :
    doubleCosetOperator₄ H₁ H₂ g (fun y => φ (F y)) x = φ (doubleCosetOperator₄ H₁ H₂ g F x) := by
  unfold doubleCosetOperator₄
  rw [AddMonoidHom.map_finsum_mem _ _ hfin]

def postcompInvariantFunction {G B B' : Type} [Group G] [AddCommGroup B] [AddCommGroup B'] (H : Subgroup G) (φ : B' →+ B)
    (g : RightInvariantFunctions₄ H B') : RightInvariantFunctions₄ H B :=
  ⟨fun y => φ (g.1 y), fun y k hk => by
    show φ (g.1 (y * k)) = φ (g.1 y)
    rw [(g.2 : IsRightInvariantUnder H g.1) y k hk]⟩

section
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E}
  {l : ℕ} {hl : l ≠ 0}

theorem orb_prod (h : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) :
    (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).Finite := by
  have hf : ∀ a, (MulAction.orbit (ParahoricSubgroup (v a) l hl ∅) ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)).Finite :=
    fun a => (h E (v a) l hl (hd a) ∅).2.1 sAll 1
  have : ∀ a, Finite (MulAction.orbit (ParahoricSubgroup (v a) l hl ∅) ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)) :=
    fun a => (hf a).to_subtype
  refine (Set.finite_range (fun c : ∀ a, (MulAction.orbit (ParahoricSubgroup (v a) l hl ∅)
    ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)) =>
      (((fun a => (c a).1.out) : GG v) : GG v ⧸ prL v l hl sAll))).subset ?_
  rintro _ ⟨k, rfl⟩
  have hk : ∀ a, k.1 a ∈ ParahoricSubgroup (v a) l hl ∅ := fun a => (Subgroup.mem_pi _).mp k.2 a (Set.mem_univ a)
  refine ⟨fun a => ⟨((k.1 a : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll), ⟨⟨k.1 a, hk a⟩, ?_⟩⟩, ?_⟩
  · show ((k.1 a * 1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll) = _
    rw [mul_one]
  · show _ = ((k.1 * 1 : GG v) : GG v ⧸ prL v l hl sAll)
    rw [mul_one, QuotientGroup.eq]
    refine (Subgroup.mem_pi _).mpr fun a _ => ?_
    show (((k.1 a : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)).out⁻¹ * k.1 a ∈ ParahoricSubgroup (v a) l hl sAll
    exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _)

end

section
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E}
  {l : ℕ} {hl : l ≠ 0} {A A' : Type} [AddCommGroup A] [AddCommGroup A']

theorem atP_doubleCosetOperator_map {a : ι} {H₁ H₂ : Subgroup (LocalGL₃ (v a))} {g : LocalGL₃ (v a)}
    (hfin : (MulAction.orbit H₁ (g : LocalGL₃ (v a) ⧸ H₂)).Finite) (φ : A' →+ A) (F : GG v → A') (x : GG v) :
    atP v a (doubleCosetOperator₄ H₁ H₂ g) (fun y => φ (F y)) x = φ (atP v a (doubleCosetOperator₄ H₁ H₂ g) F x) :=
  doubleCosetOperator_map H₁ H₂ g hfin φ _ 1

theorem sphericalOperator_naturality (h : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (M' : HMod v l hl A') (M : HMod v l hl A) (φ : A' →+ A)
    (P : MvPolynomial (ι × ℕ) ℤ) : ∀ (g' : RightInvariantFunctions₄ (prL v l hl ∅) A') (g : RightInvariantFunctions₄ (prL v l hl ∅) A),
    (∀ x, g.1 x = φ (g'.1 x)) → ∀ x, (M.ρT P g).1 x = φ ((M'.ρT P g').1 x) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    intro g' g hg x
    have hc : (MvPolynomial.C n : MvPolynomial (ι × ℕ) ℤ) = ((n : ℤ) : MvPolynomial (ι × ℕ) ℤ) := by simp
    rw [hc, map_intCast, map_intCast]
    simp [hg x]
  | add p q hp hq =>
    intro g' g hg x
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hp g' g hg x, hq g' g hg x]
  | mul_X p n hp =>
    intro g' g hg x
    simp only [map_mul, Module.End.mul_apply]
    refine hp _ _ (fun y => ?_) x
    obtain ⟨a, j⟩ := n
    have e : g.1 = fun y => φ (g'.1 y) := funext hg
    rw [M.hT, M'.hT, e]
    exact atP_doubleCosetOperator_map ((h E (v a) l hl (hd a) ∅).2.1 ∅ _) φ _ y

theorem iwahoriOperator_naturality (h : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (M' : HMod v l hl A') (M : HMod v l hl A) (φ : A' →+ A)
    (P : MvPolynomial (UOperatorIndex ι) ℤ) : ∀ (g' : RightInvariantFunctions₄ (prL v l hl sAll) A') (g : RightInvariantFunctions₄ (prL v l hl sAll) A),
    (∀ x, g.1 x = φ (g'.1 x)) → ∀ x, (M.ρU P g).1 x = φ ((M'.ρU P g').1 x) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    intro g' g hg x
    have hc : (MvPolynomial.C n : MvPolynomial (UOperatorIndex ι) ℤ) = ((n : ℤ) : MvPolynomial (UOperatorIndex ι) ℤ) := by simp
    rw [hc, map_intCast, map_intCast]
    simp [hg x]
  | add p q hp hq =>
    intro g' g hg x
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hp g' g hg x, hq g' g hg x]
  | mul_X p n hp =>
    intro g' g hg x
    simp only [map_mul, Module.End.mul_apply]
    refine hp _ _ (fun y => ?_) x
    have e : g.1 = fun y => φ (g'.1 y) := funext hg
    rw [M.hU, M'.hU, e]
    exact atP_doubleCosetOperator_map ((h E (v n.1) l hl (hd n.1) sAll).2.1 sAll _) φ _ y

theorem pu_naturality (h : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (M' : HMod v l hl A') (M : HMod v l hl A) (φ : A' →+ A)
    (g' : RightInvariantFunctions₄ (prL v l hl sAll) A') (g : RightInvariantFunctions₄ (prL v l hl sAll) A)
    (hg : ∀ x, g.1 x = φ (g'.1 x)) (x : GG v) : (M.pu g).1 x = φ ((M'.pu g').1 x) := by
  have e : g.1 = fun y => φ (g'.1 y) := funext hg
  rw [M.hpu, M'.hpu, e]
  exact doubleCosetOperator_map _ _ 1 (orb_prod h hd) φ _ x

end

section
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E}
  {l : ℕ} {hl : l ≠ 0} {A A' : Type} [AddCommGroup A] [AddCommGroup A']

theorem sum_nat (h : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (M' : HMod v l hl A') (M : HMod v l hl A) (φ : A' →+ A)
    {s : ℕ} (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (R : Fin s → MvPolynomial (UOperatorIndex ι) ℤ)
    (g' : RightInvariantFunctions₄ (prL v l hl ∅) A') (g : RightInvariantFunctions₄ (prL v l hl ∅) A) (hg : ∀ x, g.1 x = φ (g'.1 x)) (x : GG v) :
    ((∑ i, M.ρT (Pc i) ∘ₗ M.pu ∘ₗ M.ρU (R i) ∘ₗ M.pl) g).1 x =
      φ (((∑ i, M'.ρT (Pc i) ∘ₗ M'.pu ∘ₗ M'.ρU (R i) ∘ₗ M'.pl) g').1 x) := by
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine sphericalOperator_naturality h hd M' M φ _ _ _ (fun y => ?_) x
  refine pu_naturality h hd M' M φ _ _ (fun z => ?_) y
  refine iwahoriOperator_naturality h hd M' M φ _ _ _ (fun w => ?_) z
  rw [M.hpl, M'.hpl]
  exact hg w

end

theorem sphericalOperator_eq_sum_comp_iwahoriOperator (h : LevelDoubleCosetDecomposition) (hp : SphericalAlgebraCommutative) (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι]
    [DecidableEq ι] (v : ι → AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (hd : ∀ a, DegOne (v a) l)
    (P : MvPolynomial (ι × ℕ) ℤ) (s : ℕ) (Pc : Fin s → MvPolynomial (ι × ℕ) ℤ) (R : Fin s → MvPolynomial (UOperatorIndex ι) ℤ)
    (hQ : ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (M : HMod v l hl A),
      M.ρT P = ∑ i, M.ρT (Pc i) ∘ₗ M.pu ∘ₗ M.ρU (R i) ∘ₗ M.pl)
    (A : Type) [AddCommGroup A] (M : HMod v l hl A) :
    M.ρT P = ∑ i, M.ρT (Pc i) ∘ₗ M.pu ∘ₗ M.ρU (R i) ∘ₗ M.pl := by
  obtain ⟨M0⟩ := (hp E ι v l hl hd (GG v ⧸ prL v l hl ∅ →₀ ℤ)).1
  obtain ⟨MQ⟩ := (hp E ι v l hl hd (GG v ⧸ prL v l hl ∅ →₀ ℚ)).1
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  let f0 : RightInvariantFunctions₄ (prL v l hl ∅) (GG v ⧸ prL v l hl ∅ →₀ ℤ) :=
    ⟨fun y => Finsupp.single (y : GG v ⧸ prL v l hl ∅) 1, fun y k hk => by
      show Finsupp.single ((y * k : GG v) : GG v ⧸ prL v l hl ∅) 1 = _
      rw [QuotientGroup.mk_mul_of_mem y hk]⟩
  let ψ : (GG v ⧸ prL v l hl ∅ →₀ ℤ) →+ (GG v ⧸ prL v l hl ∅ →₀ ℚ) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  have hψ : Function.Injective ψ := by
    intro a b hab
    ext q
    have := congrArg (fun c => c q) hab
    simpa [ψ] using this
  let φ : (GG v ⧸ prL v l hl ∅ →₀ ℤ) →+ A := Finsupp.liftAddHom fun q => zmultiplesHom A (f.1 q.out)
  have hφ : ∀ y, f.1 y = φ (f0.1 y) := by
    intro y
    show f.1 y = φ (Finsupp.single (y : GG v ⧸ prL v l hl ∅) 1)
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (prL v l hl ∅) y
    rw [hk]
    exact ((f.2 : IsRightInvariantUnder _ f.1) y k k.2).symm
  have key : ∀ y, (M0.ρT P f0).1 y = ((∑ i, M0.ρT (Pc i) ∘ₗ M0.pu ∘ₗ M0.ρU (R i) ∘ₗ M0.pl) f0).1 y := by
    intro y
    apply hψ
    rw [← sphericalOperator_naturality h hd M0 MQ ψ P f0 (postcompInvariantFunction _ ψ f0) (fun _ => rfl) y,
      ← sum_nat h hd M0 MQ ψ Pc R f0 (postcompInvariantFunction _ ψ f0) (fun _ => rfl) y, hQ _ MQ]
  rw [sphericalOperator_naturality h hd M0 M φ P f0 f hφ x, sum_nat h hd M0 M φ Pc R f0 f hφ x, key]

end DoubleCosetNaturality
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace LevelActionRelation
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open CorrespondenceFibreCount FibreCountComposition

variable {K : Type} [Field K] {Q : Type 1} {G : Type} [Group G] {act : Q → G → Q}

structure Lvl (K : Type) [Field K] (Q : Type 1) (G : Type) [Group G] (act : Q → G → Q) : Type 1 where
  X : SmallScheme₂
  f : X ⟶ Sp K
  P : Q → (Sp K ⟶ X)
  pf : ∀ q, P q ≫ f = 𝟙 _
  surj : ∀ x : Sp K ⟶ X, x ≫ f = 𝟙 _ → ∃ q, P q = x
  H : Subgroup G
  inv : ∀ q, ∀ k ∈ H, P (act q k) = P q

def Lvl.e (L : Lvl K Q G act) (p : Q) : G → ((Sp K ⟶ L.X) →₀ ℤ) := fun g => Finsupp.single (L.P (act p g)) 1

def Acts {A : Type} [AddCommGroup A] (Ls Lt : Lvl K Q G act) (φ : RightInvariantFunctions₄ Ls.H A →ₗ[ℤ] RightInvariantFunctions₄ Lt.H A)
    (L : ((Sp K ⟶ Lt.X) →₀ ℤ) →+ ((Sp K ⟶ Ls.X) →₀ ℤ)) : Prop :=
  ∀ (p : Q) (h : ((Sp K ⟶ Ls.X) →₀ ℤ) →+ A) (F : RightInvariantFunctions₄ Ls.H A), F.1 = h ∘ Ls.e p → (φ F).1 = h ∘ L ∘ Lt.e p

def Rep (Λ : Type) [CommRing Λ] (b : ℤ) (Ls Lt : Lvl K Q G act) (T : EtaleHypercohomology (done Λ Ls.X) b →ₗ[Λ] EtaleHypercohomology (done Λ Lt.X) b)
    (L : ((Sp K ⟶ Lt.X) →₀ ℤ) →+ ((Sp K ⟶ Ls.X) →₀ ℤ)) : Prop :=
  ∃ Γ : CorrespondenceCombination₂ Ls.f Lt.f, Γ.IsCombinationOperator Λ b T ∧ ∀ p, Γ.cv (Lt.P p) = L (Finsupp.single (Lt.P p) 1)

def Rel (Λ : Type) [CommRing Λ] (b : ℤ) {A : Type} [AddCommGroup A] (Ls Lt : Lvl K Q G act)
    (T : EtaleHypercohomology (done Λ Ls.X) b →ₗ[Λ] EtaleHypercohomology (done Λ Lt.X) b) (φ : RightInvariantFunctions₄ Ls.H A →ₗ[ℤ] RightInvariantFunctions₄ Lt.H A) : Prop :=
  ∃ L, Rep Λ b Ls Lt T L ∧ Acts Ls Lt φ L

variable {Λ : Type} [CommRing Λ] {b : ℤ} {A : Type} [AddCommGroup A] {Lr Ls Lt : Lvl K Q G act}

theorem e_mem (hm : ∀ q g g', act q (g * g') = act (act q g) g') (L : Lvl K Q G act) (p : Q) :
    L.e p ∈ RightInvariantFunctions₄ L.H ((Sp K ⟶ L.X) →₀ ℤ) := fun x k hk => by
  simp only [Lvl.e, hm, L.inv _ k hk]

theorem rel_add {T T' φ φ'} (h : Rel Λ b (A := A) Ls Lt T φ) (h' : Rel Λ b Ls Lt T' φ') :
    Rel Λ b Ls Lt (T + T') (φ + φ') := by
  obtain ⟨L, ⟨Γ, hΓ, hc⟩, ha⟩ := h
  obtain ⟨L', ⟨Γ', hΓ', hc'⟩, ha'⟩ := h'
  refine ⟨L + L', ⟨Γ.add Γ', CorrespondenceCombination₂.op_add hΓ hΓ', fun p => by rw [CorrespondenceCombination₂.combination_countVector_add, hc, hc']; rfl⟩, fun p h F hF => ?_⟩
  funext x
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, ha p h F hF, ha' p h F hF, Function.comp_apply,
    AddMonoidHom.add_apply, map_add]

theorem rel_smul (c : ℤ) {T φ} (h : Rel Λ b (A := A) Ls Lt T φ) : Rel Λ b Ls Lt (c • T) (c • φ) := by
  obtain ⟨L, ⟨Γ, hΓ, hc⟩, ha⟩ := h
  refine ⟨c • L, ⟨Γ.smul c, CorrespondenceCombination₂.op_smul c hΓ, fun p => by rw [CorrespondenceCombination₂.combination_countVector_smul, hc]; rfl⟩, fun p h F hF => ?_⟩
  funext x
  simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, ha p h F hF, Function.comp_apply,
    AddMonoidHom.smul_apply, map_zsmul]

theorem agree {C : SmallScheme₂} {d₁ : C ⟶ Ls.X} {d₂ : C ⟶ Lt.X} (ov : d₁ ≫ Ls.f = d₂ ≫ Lt.f) {x : Sp K ⟶ Lt.X}
    (hx : x ≫ Lt.f = 𝟙 _) [Finite (Fib d₂ x)] {M : Type} [AddCommGroup M] (g₁ g₂ : ((Sp K ⟶ Ls.X) →₀ ℤ) →+ M)
    (hg : ∀ q, g₁ (Finsupp.single (Ls.P q) 1) = g₂ (Finsupp.single (Ls.P q) 1)) :
    g₁ (correspondenceCountVector d₁ d₂ x) = g₂ (correspondenceCountVector d₁ d₂ x) := by
  rw [map_correspondenceCountVector, map_correspondenceCountVector]
  refine finsum_congr fun z => ?_
  obtain ⟨q, hq⟩ := Ls.surj _ (pt_of ov hx z)
  rw [← hq, hg]

theorem map_countVector_eq_of_eq_on_single (Γ : CorrespondenceCombination₂ Ls.f Lt.f) {x : Sp K ⟶ Lt.X} (hx : x ≫ Lt.f = 𝟙 _) {M : Type} [AddCommGroup M]
    (g₁ g₂ : ((Sp K ⟶ Ls.X) →₀ ℤ) →+ M) (hg : ∀ q, g₁ (Finsupp.single (Ls.P q) 1) = g₂ (Finsupp.single (Ls.P q) 1)) :
    g₁ (Γ.cv x) = g₂ (Γ.cv x) := by
  simp only [CorrespondenceCombination₂.cv, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Γ.fib i x hx
  rw [agree (Γ.ov i) hx g₁ g₂ hg]

theorem rel_comp (hG : NearbyCycles.GenEq Λ) [IsAlgClosed K] [IsQuasiCompactSeparated Ls.X] [IsQuasiCompactSeparated Lt.X] [LocallyOfFiniteType Ls.f]
    [LocallyOfFiniteType Lt.f] {T T' φ φ'} (h : Rel Λ b (A := A) Ls Lt T φ) (h' : Rel Λ b Lr Ls T' φ') :
    Rel Λ b Lr Lt (T ∘ₗ T') (φ ∘ₗ φ') := by
  obtain ⟨L, ⟨Γ, hΓ, hc⟩, ha⟩ := h
  obtain ⟨L', ⟨Γ', hΓ', hc'⟩, ha'⟩ := h'
  refine ⟨L'.comp L, ⟨CorrespondenceCombination.comp Γ Γ', CorrespondenceCombination.op_comp hG hΓ hΓ', fun p => ?_⟩, fun p h F hF => ?_⟩
  · rw [CorrespondenceCombination.combination_countVector_comp Γ Γ' (Lt.pf p), AddMonoidHom.comp_apply, ← hc]
    refine map_countVector_eq_of_eq_on_single Γ (Lt.pf p) (Finsupp.linearCombination ℤ Γ'.cv).toAddMonoidHom L' fun q => ?_
    simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul, hc']
  · rw [LinearMap.comp_apply, ha p (h.comp L') (φ' F) (ha' p h F hF)]
    rfl

theorem rel_eq (hG : NearbyCycles.GenEq Λ) [IsAlgClosed K] [IsQuasiCompactSeparated Ls.X] [IsQuasiCompactSeparated Lt.X] [LocallyOfFiniteType Ls.f]
    [LocallyOfFiniteType Lt.f] (ho : ∀ q, act q 1 = q) (hm : ∀ q g g', act q (g * g') = act (act q g) g') {T T' φ}
    (h : Rel Λ b (A := (Sp K ⟶ Ls.X) →₀ ℤ) Ls Lt T φ) (h' : Rel Λ b Ls Lt T' φ) : T = T' := by
  obtain ⟨L, ⟨Γ, hΓ, hc⟩, ha⟩ := h
  obtain ⟨L', ⟨Γ', hΓ', hc'⟩, ha'⟩ := h'
  refine CorrespondenceCombination₂.op_eq hG hΓ hΓ' fun x hx => ?_
  obtain ⟨p, rfl⟩ := Lt.surj x hx
  rw [hc, hc']
  have e1 := congrFun (ha p (AddMonoidHom.id _) ⟨_, e_mem hm Ls p⟩ rfl) 1
  have e2 := congrFun (ha' p (AddMonoidHom.id _) ⟨_, e_mem hm Ls p⟩ rfl) 1
  simp only [Function.comp_apply, Lvl.e, ho, AddMonoidHom.id_apply] at e1 e2
  rw [← e1, ← e2]

end LevelActionRelation
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace HeckeRelationPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open CorrespondenceFibreCount FibreCountComposition LevelActionRelation
open IwahoriModel (Rank LocalGL₃ DegOne)

variable {K : Type} [Field K] {Q : Type 1} {G : Type} [Group G] {act : Q → G → Q}
variable {Λ : Type} [CommRing Λ] {b : ℤ} {A : Type} [AddCommGroup A] {Ls Lt : Lvl K Q G act}

theorem rel_gen (hm : ∀ q g g', act q (g * g') = act (act q g) g') {Ω : Type} {O : Set Ω} (hO : O.Finite)
    (γ : Ω → G) {C : SmallScheme₂} (d₁ : C ⟶ Ls.X) (d₂ : C ⟶ Lt.X) [IsFinite d₂] [Etale d₂] (ov : d₁ ≫ Ls.f = d₂ ≫ Lt.f)
    {T} (hT : NearbyCycles.IsPullPushOperator Λ d₁ d₂ b T) (hc : ∀ q, IsFiberIndexing d₁ d₂ (Lt.P q) fun c : O => Ls.P (act q (γ c)))
    (φ : RightInvariantFunctions₄ Ls.H A →ₗ[ℤ] RightInvariantFunctions₄ Lt.H A) (hφ : ∀ F x, (φ F).1 x = ∑ᶠ c ∈ O, F.1 (x * γ c)) :
    Rel Λ b Ls Lt T φ := by
  have exists_place_above₆ : ∀ x, x ≫ Lt.f = 𝟙 _ → Finite (Fib d₂ x) := fun x hx => by
    obtain ⟨q, rfl⟩ := Lt.surj x hx
    obtain ⟨e, -⟩ := hc q
    have := hO.to_subtype
    exact Finite.of_equiv _ e.symm
  refine ⟨(Finsupp.linearCombination ℤ (correspondenceCountVector d₁ d₂)).toAddMonoidHom, ⟨CorrespondenceCombination₂.one d₁ d₂ ov exists_place_above₆, CorrespondenceCombination₂.op_one _ _ _ _ hT,
    fun p => ?_⟩, fun p h F hF => ?_⟩
  · rw [CorrespondenceCombination₂.combination_countVector_one]
    simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul]
  · funext x
    have := exists_place_above₆ _ (Lt.pf (act p x))
    obtain ⟨e, he⟩ := hc (act p x)
    simp only [hφ, hF, Function.comp_apply, Lvl.e, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, one_smul, hm]
    rw [← finsum_subtype_eq_finsum_cond, map_correspondenceCountVector]
    have e2 : (fun z : Fib d₂ (Lt.P (act p x)) => h (Finsupp.single (z.1 ≫ d₁) 1)) =
        fun z => (fun c : O => h (Finsupp.single (Ls.P (act (act p x) (γ c))) 1)) (e z) :=
      funext fun z => by rw [he z]
    rw [e2]
    exact (finsum_comp_equiv e).symm

theorem rel_pull (ho : ∀ q, act q 1 = q) (hm : ∀ q g g', act q (g * g') = act (act q g) g') (d : Lt.X ⟶ Ls.X)
    (ov : d ≫ Ls.f = 𝟙 _ ≫ Lt.f) (hd : ∀ q, Lt.P q ≫ d = Ls.P q) {T} (hT : NearbyCycles.IsPullPushOperator Λ d (𝟙 _) b T)
    (φ : RightInvariantFunctions₄ Ls.H A →ₗ[ℤ] RightInvariantFunctions₄ Lt.H A) (hφ : ∀ F, (φ F).1 = F.1) : Rel Λ b Ls Lt T φ := by
  refine rel_gen hm (O := (Set.univ : Set Unit)) Set.finite_univ (fun _ => 1) d (𝟙 _) ov hT (fun q => ?_) φ
    fun F x => ?_
  · have e : Fib (𝟙 Lt.X) (Lt.P q) ≃ ↥(Set.univ : Set Unit) :=
      ⟨fun _ => ⟨(), trivial⟩, fun _ => ⟨Lt.P q, Category.comp_id _⟩,
        fun t => Subtype.ext (by simpa using t.2.symm), fun _ => rfl⟩
    refine ⟨e, fun t => ?_⟩
    have : t.1 = Lt.P q := by simpa using t.2
    rw [this, hd, ho]
  · rw [hφ, finsum_mem_univ, finsum_eq_sum_of_fintype]
    simp

theorem rel_id [IsAlgClosed K] (hG : NearbyCycles.GenEq Λ) [IsQuasiCompactSeparated Lt.X] [LocallyOfFiniteType Lt.f] (ho : ∀ q, act q 1 = q)
    (hm : ∀ q g g', act q (g * g') = act (act q g) g') : Rel Λ b (A := A) Lt Lt LinearMap.id LinearMap.id := by
  obtain ⟨T, hT, -⟩ := (hG K Lt.f Lt.f).1 (𝟙 Lt.X) (𝟙 Lt.X) b
  have := eq_id_of_isHk_id hT
  subst this
  exact rel_pull ho hm (𝟙 _) (by simp) (fun q => Category.comp_id _) hT _ fun F => rfl

theorem rel_poly [IsAlgClosed K] (hG : NearbyCycles.GenEq Λ) {L : Lvl K Q G act} [IsQuasiCompactSeparated L.X] [LocallyOfFiniteType L.f]
    (ho : ∀ q, act q 1 = q) (hm : ∀ q g g', act q (g * g') = act (act q g) g') {σ : Type}
    (ρ : MvPolynomial σ ℤ →+* Module.End ℤ (RightInvariantFunctions₄ L.H A)) (ρc : MvPolynomial σ ℤ →+* Module.End Λ (EtaleHypercohomology (done Λ L.X) b))
    (hX : ∀ s, Rel Λ b L L (ρc (.X s)) (ρ (.X s))) (F : MvPolynomial σ ℤ) : Rel Λ b L L (ρc F) (ρ F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    have e1 : ρ (MvPolynomial.C c) = c • 1 := by
      rw [zsmul_one]; exact eq_intCast (ρ.comp MvPolynomial.C) c
    have e2 : ρc (MvPolynomial.C c) = c • 1 := by
      rw [zsmul_one]; exact eq_intCast (ρc.comp MvPolynomial.C) c
    rw [e1, e2]
    exact rel_smul c (rel_id hG ho hm)
  | add p q hp hq =>
    rw [map_add, map_add]
    exact rel_add hp hq
  | mul_X p s hp =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact rel_comp hG hp (hX s)

end HeckeRelationPolynomial
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace HeckeActionOnCohomology
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open CorrespondenceFibreCount FibreCountComposition LevelActionRelation HeckeRelationPolynomial
open IwahoriModel (Rank LocalGL₃ DegOne)
variable [Rank]

section
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → AutomorphyLiftingStatement.Pl E} {l : ℕ}
  {hl : l ≠ 0} {K : Type} [Field K] {XI X₀ : SmallScheme₂} {fI : XI ⟶ Sp K} {f₀ : X₀ ⟶ Sp K} {π : XI ⟶ X₀}
  {U : UOperatorIndex ι → SelfCorrespondenceOver fI} {T : ι → ℕ → SelfCorrespondenceOver f₀}

def L1 (kt : IwahoriGenericFibreData v l hl fI f₀ π U T) : Lvl K kt.Q (GG v) kt.act where
  X := XI
  f := fI
  P q := (kt.pt q).1
  pf q := (kt.pt q).2
  surj x hx := by
    obtain ⟨q, hq⟩ := kt.surj ⟨x, hx⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  H := prL v l hl sAll
  inv q k hk := congrArg Subtype.val (kt.inv q k hk)

def L0 (kt : IwahoriGenericFibreData v l hl fI f₀ π U T) (hπ : π ≫ f₀ = fI) : Lvl K kt.Q (GG v) kt.act where
  X := X₀
  f := f₀
  P q := (kt.pt q).1 ≫ π
  pf q := by rw [Category.assoc, hπ]; exact (kt.pt q).2
  surj x hx := kt.surjOnBasePoints ⟨x, hx⟩
  H := prL v l hl ∅
  inv q k hk := kt.inv₀ q k hk

theorem finite_orbit_prL_quotient (hC : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) :
    (MulAction.orbit (prL v l hl ∅) ((1 : GG v) : GG v ⧸ prL v l hl sAll)).Finite := by
  let Φ : GG v ⧸ prL v l hl sAll → ∀ a, LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll :=
    fun c => Quotient.liftOn' c (fun g a => (g a : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)) (fun g g' h => funext fun a => by
      rw [QuotientGroup.leftRel_apply] at h
      exact QuotientGroup.eq.2 ((Subgroup.mem_pi _).1 h a (Set.mem_univ a)))
  have hinj : Function.Injective Φ := by
    intro c c' h
    induction c using QuotientGroup.induction_on with | H g => ?_
    induction c' using QuotientGroup.induction_on with | H g' => ?_
    refine QuotientGroup.eq.2 ((Subgroup.mem_pi _).2 fun a _ => ?_)
    exact QuotientGroup.eq.1 (congrFun h a)
  have hfin : (Set.pi Set.univ fun a => MulAction.orbit (ParahoricSubgroup (v a) l hl ∅)
      ((1 : LocalGL₃ (v a)) : LocalGL₃ (v a) ⧸ ParahoricSubgroup (v a) l hl sAll)).Finite :=
    Set.Finite.pi fun a => (hC E (v a) l hl (hd a) ∅).2.1 sAll 1
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro _ ⟨k, rfl⟩ a _
  exact ⟨⟨k.1 a, (Subgroup.mem_pi _).1 k.2 a (Set.mem_univ a)⟩, rfl⟩

variable {Λ : Type} [CommRing Λ] {b : ℤ} {A : Type} [AddCommGroup A]

theorem rel_iwahoriOperator_of_isHk (hC : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (kt : IwahoriGenericFibreData v l hl fI f₀ π U T) (M : HMod v l hl A) (g : UOperatorIndex ι)
    {Tg} (hTg : NearbyCycles.IsPullPushOperator Λ (U g).d₁ (U g).d₂ b Tg) : Rel Λ b (L1 kt) (L1 kt) Tg (M.ρU (.X g)) := by
  have i1 : @IsFinite (U g).C (L1 kt).X (U g).d₂ := (U g).fin
  have i2 : @Etale (U g).C (L1 kt).X (U g).d₂ := (U g).et
  exact rel_gen kt.act_mul ((hC E (v g.1) l hl (hd g.1) sAll).2.1 sAll _) (fun c => Pi.mulSingle g.1 c.out)
    (Ls := L1 kt) (Lt := L1 kt) (U g).d₁ (U g).d₂ (U g).ov hTg (kt.cntU g) _ fun F x => by
      have := congrFun (M.hU g F) x
      simp only [atP, opU, doubleCosetOperator₄, one_mul] at this
      exact this

theorem rel_sphericalOperator_of_isHk (hC : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (kt : IwahoriGenericFibreData v l hl fI f₀ π U T) (hπ : π ≫ f₀ = fI)
    (M : HMod v l hl A) (a : ι) (j : ℕ) (h1 : 1 ≤ min j (2 * Rank.r)) {Tj}
    (hTj : NearbyCycles.IsPullPushOperator Λ (T a (min j (2 * Rank.r))).d₁ (T a (min j (2 * Rank.r))).d₂ b Tj) :
    Rel Λ b (L0 kt hπ) (L0 kt hπ) Tj (M.ρT (.X (a, j))) := by
  have i1 : @IsFinite (T a (min j (2 * Rank.r))).C (L0 kt hπ).X (T a (min j (2 * Rank.r))).d₂ := (T a _).fin
  have i2 : @Etale (T a (min j (2 * Rank.r))).C (L0 kt hπ).X (T a (min j (2 * Rank.r))).d₂ := (T a _).et
  exact rel_gen kt.act_mul ((hC E (v a) l hl (hd a) ∅).2.1 ∅ _) (fun c => Pi.mulSingle a c.out)
    (Ls := L0 kt hπ) (Lt := L0 kt hπ) (T a _).d₁ (T a _).d₂ (T a _).ov hTj
    (fun q => kt.cntT a _ q h1 (min_le_right _ _)) _ fun F x => by
      have := congrFun (M.hT a j F) x
      simp only [atP, opT, doubleCosetOperator₄, one_mul] at this
      exact this

theorem rel_pullback (kt : IwahoriGenericFibreData v l hl fI f₀ π U T) (hπ : π ≫ f₀ = fI) (M : HMod v l hl A) {Pst}
    (h : NearbyCycles.IsPullPushOperator Λ π (𝟙 XI) b Pst) : Rel Λ b (L0 kt hπ) (L1 kt) Pst M.pl :=
  rel_pull kt.act_one kt.act_mul (Ls := L0 kt hπ) (Lt := L1 kt) π (by rw [Category.id_comp]; exact hπ)
    (fun q => rfl) h M.pl M.hpl

theorem rel_pushforward (hC : LevelDoubleCosetDecomposition) (hd : ∀ a, DegOne (v a) l) (kt : IwahoriGenericFibreData v l hl fI f₀ π U T) (hπ : π ≫ f₀ = fI) [IsFinite π]
    [Etale π] (M : HMod v l hl A) {Pdn} (h : NearbyCycles.IsPullPushOperator Λ (𝟙 XI) π b Pdn) : Rel Λ b (L1 kt) (L0 kt hπ) Pdn M.pu := by
  have i1 : @IsFinite XI (L0 kt hπ).X π := ‹_›
  have i2 : @Etale XI (L0 kt hπ).X π := ‹_›
  exact rel_gen kt.act_mul (finite_orbit_prL_quotient hC hd) (fun c => c.out) (Ls := L1 kt) (Lt := L0 kt hπ) (𝟙 XI) π
    (by show 𝟙 XI ≫ fI = π ≫ f₀; rw [Category.id_comp]; exact hπ.symm) h kt.cntP M.pu fun F x => congrFun (M.hpu F) x

theorem sphericalOperator_X_zero (M : HMod v l hl A) (a : ι) : M.ρT (.X (a, 0)) = 1 := by
  refine LinearMap.ext fun F => Subtype.ext (funext fun x => ?_)
  rw [M.hT]
  simp only [atP, opT, Nat.zero_min, DoubleCosetCorrespondence.lam_zero, Module.End.one_apply]
  rw [DoubleCosetCorrespondence.dcOp_one_apply_one _ _ fun k hk => ?_]
  · rw [Pi.mulSingle_one, mul_one]
  · rw [Pi.mulSingle_one, mul_one]
    exact F.2 x _ ((Subgroup.mulSingle_mem_pi _ _).2 fun _ => hk)

end

def evalCommutingOperators {σ : Type} {M : Type*} [AddCommGroup M] {Λ : Type} [CommRing Λ] [Module Λ M] (TU : σ → Module.End Λ M)
    (hc : ∀ g h, TU g * TU h = TU h * TU g) : MvPolynomial σ ℤ →+* Module.End Λ M :=
  letI : CommRing (Algebra.adjoin ℤ (Set.range TU)) :=
    Algebra.adjoinCommRingOfComm ℤ (by rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ -; exact hc g h)
  (Algebra.adjoin ℤ (Set.range TU)).val.toRingHom.comp
    (MvPolynomial.aeval (R := ℤ) fun g => (⟨TU g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : Algebra.adjoin ℤ (Set.range TU))).toRingHom

theorem evalCommutingOperators_X {σ : Type} {M : Type*} [AddCommGroup M] {Λ : Type} [CommRing Λ] [Module Λ M] (TU : σ → Module.End Λ M)
    (hc : ∀ g h, TU g * TU h = TU h * TU g) (g : σ) : evalCommutingOperators TU hc (.X g) = TU g := by
  simp [evalCommutingOperators]

end HeckeActionOnCohomology
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryVanishing
namespace HeckeIdentityTransfer
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open CorrespondenceFibreCount FibreCountComposition LevelActionRelation HeckeRelationPolynomial HeckeActionOnCohomology FibreCountIsomorphism
open IwahoriModel (Rank LocalGL₃ DegOne)
variable [Rank]

theorem rel_sum {K : Type} [Field K] [IsAlgClosed K] {Q : Type 1} {G : Type} [Group G] {act : Q → G → Q}
    {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) {b : ℤ} {A : Type} [AddCommGroup A] {L : Lvl K Q G act} [IsQuasiCompactSeparated L.X]
    [LocallyOfFiniteType L.f] (ho : ∀ q, act q 1 = q) (hm : ∀ q g g', act q (g * g') = act (act q g) g')
    {ι : Type} (s : Finset ι) (T : ι → Module.End Λ (EtaleHypercohomology (done Λ L.X) b)) (φ : ι → Module.End ℤ (RightInvariantFunctions₄ L.H A))
    (h : ∀ i, Rel Λ b L L (T i) (φ i)) : Rel Λ b L L (∑ i ∈ s, T i) (∑ i ∈ s, φ i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := rel_smul (0 : ℤ) (rel_id (A := A) (b := b) hG ho hm (Lt := L))
    simpa only [zero_smul, Finset.sum_empty] using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact rel_add (h a) ih

theorem inj_prod {M : Type*} [AddCommGroup M] {Λ : Type} [CommRing Λ] [Module Λ M] {R : Type} [CommRing R]
    (ρ : R →+* Module.End Λ M) {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i, Function.Injective (ρ (f i))) :
    Function.Injective (ρ (∏ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one]
    exact Function.injective_id
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, Module.End.mul_eq_comp, LinearMap.coe_comp]
    exact (h a).comp ih

theorem core {K : Type} [Field K] [IsAlgClosed K] {Q : Type 1} {G : Type} [Group G] {act : Q → G → Q}
    {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) {b : ℤ} (La Lb : Lvl K Q G act) [IsQuasiCompactSeparated La.X] [IsQuasiCompactSeparated Lb.X]
    [LocallyOfFiniteType La.f] [LocallyOfFiniteType Lb.f] (ho : ∀ q, act q 1 = q)
    (hm : ∀ q g g', act q (g * g') = act (act q g) g') {σ τ : Type}
    (ρU : MvPolynomial σ ℤ →+* Module.End ℤ (RightInvariantFunctions₄ La.H ((Sp K ⟶ Lb.X) →₀ ℤ)))
    (ρT : MvPolynomial τ ℤ →+* Module.End ℤ (RightInvariantFunctions₄ Lb.H ((Sp K ⟶ Lb.X) →₀ ℤ)))
    (pu : RightInvariantFunctions₄ La.H ((Sp K ⟶ Lb.X) →₀ ℤ) →ₗ[ℤ] RightInvariantFunctions₄ Lb.H ((Sp K ⟶ Lb.X) →₀ ℤ))
    (pl : RightInvariantFunctions₄ Lb.H ((Sp K ⟶ Lb.X) →₀ ℤ) →ₗ[ℤ] RightInvariantFunctions₄ La.H ((Sp K ⟶ Lb.X) →₀ ℤ))
    (cU : MvPolynomial σ ℤ →+* Module.End Λ (EtaleHypercohomology (done Λ La.X) b))
    (cT : MvPolynomial τ ℤ →+* Module.End Λ (EtaleHypercohomology (done Λ Lb.X) b))
    (Pdn : EtaleHypercohomology (done Λ La.X) b →ₗ[Λ] EtaleHypercohomology (done Λ Lb.X) b) (Pst : EtaleHypercohomology (done Λ Lb.X) b →ₗ[Λ] EtaleHypercohomology (done Λ La.X) b)
    (rU : ∀ s, Rel Λ b La La (cU (.X s)) (ρU (.X s))) (rT : ∀ s, Rel Λ b Lb Lb (cT (.X s)) (ρT (.X s)))
    (rPu : Rel Λ b La Lb Pdn pu) (rPl : Rel Λ b Lb La Pst pl) {s : ℕ} (P : MvPolynomial τ ℤ)
    (Pc : Fin s → MvPolynomial τ ℤ) (R : Fin s → MvPolynomial σ ℤ)
    (hid : ρT P = ∑ i, ρT (Pc i) ∘ₗ pu ∘ₗ ρU (R i) ∘ₗ pl) (x : EtaleHypercohomology (done Λ Lb.X) b)
    (hz : ∀ i, Pdn (cU (R i) (Pst x)) = 0) : cT P x = 0 := by
  have rI := rel_poly hG ho hm ρU cU rU
  have rT' := rel_poly hG ho hm ρT cT rT
  have rR := rel_sum hG (L := Lb) ho hm Finset.univ (fun i => cT (Pc i) ∘ₗ Pdn ∘ₗ cU (R i) ∘ₗ Pst)
    (fun i => ρT (Pc i) ∘ₗ pu ∘ₗ ρU (R i) ∘ₗ pl) fun i => rel_comp hG (rT' _) (rel_comp hG rPu (rel_comp hG (rI _) rPl))
  have rR' : Rel Λ b Lb Lb (∑ i, cT (Pc i) ∘ₗ Pdn ∘ₗ cU (R i) ∘ₗ Pst) (ρT P) := by rw [hid]; exact rR
  have heq := rel_eq hG ho hm (rT' P) rR'
  rw [heq, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hz i, map_zero]

theorem operators_commute_of_rel {K : Type} [Field K] [IsAlgClosed K] {Q : Type 1} {G : Type} [Group G] {act : Q → G → Q}
    {Λ : Type} [CommRing Λ] (hG : NearbyCycles.GenEq Λ) {b : ℤ} (La : Lvl K Q G act) [IsQuasiCompactSeparated La.X] [LocallyOfFiniteType La.f]
    (ho : ∀ q, act q 1 = q) (hm : ∀ q g g', act q (g * g') = act (act q g) g') {σ : Type}
    (ρU : MvPolynomial σ ℤ →+* Module.End ℤ (RightInvariantFunctions₄ La.H ((Sp K ⟶ La.X) →₀ ℤ)))
    (TU : σ → Module.End Λ (EtaleHypercohomology (done Λ La.X) b)) (rU : ∀ s, Rel Λ b La La (TU s) (ρU (.X s))) (g h : σ) :
    TU g * TU h = TU h * TU g := by
  have e : ρU (.X g) * ρU (.X h) = ρU (.X h) * ρU (.X g) := by
    rw [← map_mul, mul_comm (MvPolynomial.X g), map_mul]
  have h1 := rel_comp hG (rU g) (rU h)
  have h2 := rel_comp hG (rU h) (rU g)
  have h1' : Rel Λ b La La (TU g ∘ₗ TU h) (ρU (.X h) * ρU (.X g)) := by rw [← e]; exact h1
  exact rel_eq hG ho hm h1' h2

theorem cancel {M : Type*} [AddCommGroup M] {Λ : Type} [CommRing Λ] [Module Λ M] {R : Type} [CommRing R]
    (ρ : R →+* Module.End Λ M) {ι : Type} [Fintype ι] (l e k : ℕ) (hlu : IsUnit (l : Λ)) (f : ι → R)
    (h : ∀ i, Function.Injective (ρ (f i))) (w : R) (x : M) (h0 : ρ ((l : R) ^ e * (∏ i, f i) ^ k * w) x = 0) :
    ρ w x = 0 := by
  have injP : Function.Injective (ρ (∏ a, f a) ^ k) := by
    rw [Module.End.coe_pow]
    exact (inj_prod ρ _ _ h).iterate k
  have injL : Function.Injective (((l : Module.End Λ M)) ^ e) := fun y y' hy => by
    rw [← Nat.cast_pow, Module.End.natCast_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul Λ,
      ← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow] at hy
    exact (hlu.pow e).smul_left_cancel.mp hy
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, Module.End.mul_apply, Module.End.mul_apply] at h0
  apply injP
  apply injL
  rw [map_zero, map_zero]
  exact h0

theorem phi_val {ι R : Type} [Fintype ι] [CommRing R] (l e k N : ℕ) (t : ι → ℕ → R) :
    (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ℕ => t p.1 (min p.2 (2 * Rank.r)))
      ((l : MvPolynomial (ι × ℕ) ℤ) ^ e * (∏ a, .X (a, 2 * Rank.r)) ^ k * (∏ a, genericHeckeElement₂ l fun j => .X (a, j)) ^ N) =
      (l : R) ^ e * (∏ a, t a (2 * Rank.r)) ^ k * (∏ a, genericHeckeElement₂ l (t a)) ^ N := by
  have hΦg : ∀ a, (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ℕ => t p.1 (min p.2 (2 * Rank.r)))
      (genericHeckeElement₂ l fun j => .X (a, j)) = genericHeckeElement₂ l (t a) := fun a => by
    rw [map_genericHeckeElement]
    exact genericHeckeElement_congr l fun j hj => by simp [min_eq_left hj]
  have hΦ2 : ∀ a, (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ℕ => t p.1 (min p.2 (2 * Rank.r)))
      (.X (a, 2 * Rank.r)) = t a (2 * Rank.r) := fun a => by simp
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_natCast, map_prod, map_prod]
  simp only [hΦg, hΦ2]

end HeckeIdentityTransfer

variable [IwahoriModel.Rank]
open EtaleCohomologyTheory (SmallScheme₂ Sp IsQuasiCompactSeparated EtaleHypercohomology done)
open IwahoriModel (Rank)

set_option maxHeartbeats 800000 in
open CorrespondenceFibreCount FibreCountComposition LevelActionRelation HeckeRelationPolynomial HeckeActionOnCohomology FibreCountIsomorphism HeckeIdentityTransfer in
theorem endAbs_of (hC : LevelDoubleCosetDecomposition) (hS : SphericalAlgebraCommutative) (hF : HFin) : EndAbs := by
  intro Λ _ E _ _ ι _ _ v l hl K _ _ XI X₀ q1 q0 fI f₀ i1 i0 π _ _ U T kt b hG hd hπ hlu hiso
  obtain ⟨M1⟩ := (hS E ι v l hl hd ((Sp K ⟶ XI) →₀ ℤ)).1
  obtain ⟨M⟩ := (hS E ι v l hl hd ((Sp K ⟶ X₀) →₀ ℤ)).1
  choose TU hTU _ using fun g => (hG K fI fI).1 (U g).d₁ (U g).d₂ b
  have hcomm : ∀ g h, TU g * TU h = TU h * TU g :=
    @operators_commute_of_rel _ K _ _ _ _ _ _ Λ _ hG b (L1 kt) q1 i1 kt.act_one kt.act_mul _ M1.ρU TU fun g => rel_iwahoriOperator_of_isHk hC hd kt M1 g (hTU g)
  have hX : ∀ g, evalCommutingOperators TU hcomm (.X g) = TU g := evalCommutingOperators_X TU hcomm
  refine ⟨evalCommutingOperators TU hcomm, fun g => (hX g).symm ▸ hTU g, ?_⟩
  generalize evalCommutingOperators TU hcomm = cU at hX ⊢
  intro N hN hyp R _ ρ t ht0 hT
  obtain ⟨Pst, hPst, -⟩ := (hG K f₀ fI).1 π (𝟙 XI) b
  obtain ⟨Pdn, hPdn, -⟩ := (hG K fI f₀).1 (𝟙 XI) π b
  have rPl := rel_pullback kt hπ M hPst
  have rPu := rel_pushforward hC hd kt hπ M hPdn
  obtain ⟨P, φ, hφ, τ, htr, hPe⟩ := hPdn
  refine LinearMap.ext fun x => ?_
  obtain ⟨m, hm⟩ := hyp φ hφ τ htr (Pst x)
  obtain ⟨e, k, s, Pc, r, hid⟩ := hF E ι v l hl hd m N hN
  have hz : ∀ i, Pdn (cU (r i * (∏ g, .X g) ^ m * clearedRootDifferenceProduct ι l ^ N) (Pst x)) = 0 := fun i => by
    rw [hPe, LinearMap.comp_apply, EtaleCohomologyTheory.puL_id]; exact hm (r i)
  have rT : ∀ p : ι × ℕ, Rel Λ b (L0 kt hπ) (L0 kt hπ) (ρ (t p.1 (min p.2 (2 * Rank.r)))) (M.ρT (.X p)) := fun p => by
    obtain ⟨a, j⟩ := p
    by_cases hj : 1 ≤ min j (2 * Rank.r)
    · exact rel_sphericalOperator_of_isHk hC hd kt hπ M a j hj (hT a _ hj (min_le_right _ _))
    · have hj0 : j = 0 := by have := IwahoriModel.Rank.pos; omega
      subst hj0
      have e1 : ρ (t a (min 0 (2 * Rank.r))) = 1 := by rw [Nat.zero_min, ht0, map_one]
      have e2 := sphericalOperator_X_zero M a
      have iQ0 : IsQuasiCompactSeparated (L0 kt hπ).X := q0
      have iF0 : LocallyOfFiniteType (L0 kt hπ).f := i0
      have e3 : Rel Λ b (A := (Sp K ⟶ X₀) →₀ ℤ) (L0 kt hπ) (L0 kt hπ) LinearMap.id LinearMap.id :=
        rel_id hG kt.act_one kt.act_mul
      exact e1.symm ▸ e2.symm ▸ e3
  have h0 := @core _ K _ _ _ _ _ _ Λ _ hG b (L1 kt) (L0 kt hπ) q1 q0 i1 i0 kt.act_one kt.act_mul _ _ M.ρU M.ρT M.pu M.pl cU
    (ρ.comp (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ℕ => t p.1 (min p.2 (2 * Rank.r)))) Pdn Pst
    (fun g => (hX g).symm ▸ rel_iwahoriOperator_of_isHk hC hd kt M g (hTU g))
    (fun p => by
      have e1 : (ρ.comp (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ℕ => t p.1 (min p.2 (2 * Rank.r)))) (.X p) =
        ρ (t p.1 (min p.2 (2 * Rank.r))) := congrArg ρ (MvPolynomial.eval₂Hom_X' _ _ _)
      exact e1.symm ▸ rT p) rPu rPl s _ Pc _ (hid _ M) x hz
  have h1 : ρ ((l : R) ^ e * (∏ a, t a (2 * Rank.r)) ^ k * (∏ a, genericHeckeElement₂ l (t a)) ^ N) x = 0 := by
    rw [← phi_val]; exact h0
  have h1r : 1 ≤ 2 * Rank.r := by have := IwahoriModel.Rank.pos; omega
  have injT : ∀ a, Function.Injective (ρ (t a (2 * Rank.r))) := fun a => by
    have := (hiso a).1
    have := (hiso a).2
    exact inj_iso hG f₀ (T a (2 * Rank.r)).d₁ (T a (2 * Rank.r)).d₂ (T a _).ov (hT a _ h1r le_rfl)
  exact cancel ρ l e k hlu _ injT _ x h1

end UnitaryVanishing
end
end
