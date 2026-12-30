import Gln.Results.AllFields.Lifts.AlongModels

set_option autoImplicit false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ epsAt)
open AutomorphicTensorProduct (Isob dualI)
open LocalLanglandsTheory (realParameter complexParameter localLFactorInv localEpsilonFactor)

theorem prod_sum {ι α β : Type} [Fintype ι] (B : ι → Multiset α) (f : α → Multiset β) (g : β → ℂ) :
    (((∑ i, B i).bind f).map g).prod = ∏ i, (((B i).bind f).map g).prod := by
  rw [sum_bind]
  exact (congrArg Multiset.prod (map_sum (Multiset.mapAddMonoidHom g) _ _)).trans (Multiset.prod_sum _ _)

variable {F : Type} [Field F] [NumberField F] {n m : ℕ} {k : Fld} [NumberField k] {σ : k ≃+* F} {ψ : Fam F n} {A B Y : Isob k} {u : Set ℝ}

theorem rank_sum {ι : Type} [Fintype ι] (B : ι → Isob k) : AutomorphicTensorProduct.rank (∑ i, B i) = ∑ i, AutomorphicTensorProduct.rank (B i) :=
  map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom AutomorphicTensorProduct.CF.rk)) B _

theorem twist_twist (A : Isob k) (x y : ℝ) : (A.map (normTwist x)).map (normTwist y) = A.map (normTwist (x + y : ℝ)) := by
  rw [Multiset.map_map, ofReal_add]
  exact Multiset.map_congr rfl fun π _ => LFunctionPoles.twist_twist _ _ π

theorem twist_zero (A : Isob k) : A.map (normTwist (0 : ℝ)) = A := (Multiset.map_congr rfl fun π _ => LFunctionPoles.twist_zero π).trans (Multiset.map_id' A)

theorem exponents_twist (e : Exponents A u) (x : ℝ) : Exponents (A.map (normTwist x)) ((· + x) '' u) := fun _ p => by
  obtain ⟨π, j, rfl⟩ := Multiset.mem_map.1 p
  obtain ⟨y, hy, w⟩ := e π j
  refine ⟨y + x, ⟨y, hy, rfl⟩, ?_⟩
  show ((π.f.twAbs x).twAbs (-(y + x) : ℝ)).Unitary
  rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, ← ofReal_add, show x + -(y + x) = -y by ring]

theorem exponents_dual (e : Exponents A u) : Exponents (dualI A) (Neg.neg '' u) := fun _ p => by
  obtain ⟨π, j, rfl⟩ := Multiset.mem_map.1 p
  obtain ⟨y, hy, w⟩ := e π j
  have := w.dual
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.dual_twAbs, ← ofReal_neg] at this
  exact ⟨-y, ⟨y, hy, rfl⟩, this⟩

theorem unit_product (q : FunctorialOperations.IsProduct A B Y) {x y : ℝ} (a : AutomorphicTensorProduct.Unit (A.map (normTwist x))) (b : AutomorphicTensorProduct.Unit (B.map (normTwist y))) : AutomorphicTensorProduct.Unit (Y.map (normTwist (x + y : ℝ))) :=
  twist_twist Y x y ▸ ((((products k _).1 _).2 _).2 ((q.twist x).symm.twist y)).2 b a

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem factors_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {φ : ∀ i, Fam F (d i)} {B : ι → Isob k} (h : ∀ i, Has σ (φ i) (B i)) (p : Has σ ψ (∑ i, B i)) (X v s) :
    InverseLocalLFactor₂ X ψ v s = ∏ i, InverseLocalLFactor₂ X (φ i) v s ∧ (X.c = 1 → epsAt ε X ψ v s = ∏ i, epsAt ε X (φ i) v s) := by
  have l := locals L p
  have l' i := locals L (h i)
  rcases v with v | w
  · exact ⟨(congrFun (l.finite X v).1 s).trans ((prod_sum B _ _).trans (Finset.prod_congr rfl fun i _ => (congrFun ((l' i).finite X v).1 s).symm)),
      fun c => (congrFun ((l.finite X v).2 c) s).trans ((prod_sum B _ _).trans (Finset.prod_congr rfl fun i _ => (congrFun (((l' i).finite X v).2 c) s).symm))⟩
  rcases (w.comap σ.toRingHom).isReal_or_isComplex with r | r
  · exact ⟨(l.real X w ⟨_, r⟩ s rfl).1.trans ((prod_sum B _ _).trans (Finset.prod_congr rfl fun i _ => ((l' i).real X w ⟨_, r⟩ s rfl).1.symm)),
      fun c => ((l.real X w ⟨_, r⟩ s rfl).2 c).trans ((prod_sum B _ _).trans (Finset.prod_congr rfl fun i _ => (((l' i).real X w ⟨_, r⟩ s rfl).2 c).symm))⟩
  · exact ⟨(l.complex X w ⟨_, r⟩ s rfl).1.trans ((prod_sum B _ _).trans (Finset.prod_congr rfl fun i _ => ((l' i).complex X w ⟨_, r⟩ s rfl).1.symm)),
      fun c => ((l.complex X w ⟨_, r⟩ s rfl).2 c).trans ((prod_sum B _ _).trans (Finset.prod_congr rfl fun i _ => (((l' i).complex X w ⟨_, r⟩ s rfl).2 c).symm))⟩

theorem factors_twist {χ : Fam F m} {x : ℝ} (h : Has σ ψ A) (p : Has σ χ (A.map (normTwist x))) (X v s) : InverseLocalLFactor₂ X χ v s = InverseLocalLFactor₂ X ψ v (s + x) := by
  have l := locals L p
  have l' := locals L h
  have S := Grand.shift_twist A x
  rcases v with v | w
  · rw [(l.finite X v).1, (l'.finite X v).1]
    exact (S.factors s).1 _
  rcases (w.comap σ.toRingHom).isReal_or_isComplex with r | r
  · rw [(l.real X w ⟨_, r⟩ _ rfl).1, (l'.real X w ⟨_, r⟩ _ rfl).1, S.2.1]
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ =>
      congrArg (WeilDeligneTheory.locR.Linv a.1) (show s + ((a.2 + x : ℝ) : ℂ) = s + x + a.2 by push_cast; ring)))
  · rw [(l.complex X w ⟨_, r⟩ _ rfl).1, (l'.complex X w ⟨_, r⟩ _ rfl).1, S.2.2]
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ =>
      congrArg (fun z => (Gammaℂ (z + (a.1.natAbs : ℂ) / 2))⁻¹) (show s + (a.2 + x) = s + x + a.2 by ring)))

theorem operations (F : Type) [Field F] [NumberField F] : Operations ε rec F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F
  refine ⟨fun ι _ d φ u I => ?_, fun n ψ u x I => ?_, fun n ψ I => ?_, fun n ψ u I => ?_, fun n n' ψ ψ' I I' => ?_⟩
  · choose B h e using fun i => has_of L σ (I i)
    refine ⟨one_of_has L ((rank_sum B).trans (Finset.sum_congr rfl fun i _ => has_rank L (h i))) (sum_iff h), fun n ψ s => ?_⟩
    have p := (sum_iff h ψ).1 s
    have J := (isobaric_iff L p u).2 fun π j => (Multiset.mem_sum.1 j).elim fun i j => e i π j.2
    refine ⟨J, factors_sum L h p, ?_⟩
    rintro rfl T t
    exact (poles_iff L p ((isobaric_zero L p).1 J) _).2
      ((Finset.sum_congr rfl fun i _ => (poles_iff L (h i) ((isobaric_zero L (h i)).1 (I i)) _).1 (t i)).trans (sum_bind B _).symm)
  · obtain ⟨A, h, e⟩ := has_of L σ I
    refine ⟨one_of_has L (Y := A.map (normTwist x)) ((congrArg Multiset.sum (Multiset.map_map ..)).trans (has_rank L h)) (twist_iff h x), fun χ t => ?_⟩
    have p := (twist_iff h x χ).1 t
    refine ⟨(twist_iff p _ ψ).2 ?_, (isobaric_iff L p _).2 (exponents_twist e x), factors_twist L h p⟩
    rwa [twist_twist, add_neg_cancel, twist_zero]
  · obtain ⟨A, h, -⟩ := has_of L σ I
    have q := poles_iff L h ((isobaric_zero L h).1 I)
    exact ⟨_, (q _).2 rfl, fun T => (q T).1⟩
  · obtain ⟨A, h, e⟩ := has_of L σ I
    exact ⟨one_of_has L (Y := dualI A) ((congrArg Multiset.sum (Multiset.map_map ..)).trans (has_rank L h)) (dual_iff L h),
      fun χ t => (isobaric_iff L ((dual_iff L h χ).1 t) _).2 (exponents_dual e)⟩
  · obtain ⟨A, h, -⟩ := has_of L σ I
    obtain ⟨B, h', -⟩ := has_of L σ I'
    obtain ⟨⟨Y, q, -⟩, r⟩ := (products k A).1 B
    have t := tensor_has L h h' q
    refine ⟨one_of_has L (((r Y).2 q).1.trans (congrArg₂ (· * ·) (has_rank L h) (has_rank L h'))) t, fun χ => ⟨⟨fun c => ?_, fun ⟨J, b, b', f, f', g⟩ => ?_⟩, fun x x' c J J' => ?_⟩⟩
    · have p := (t χ).1 c
      exact ⟨isobaric_univ L p, _, _, (frob_iff h _).2 (.of_forall fun _ => rfl), (frob_iff h' _).2 (.of_forall fun _ => rfl),
        (frob_iff p _).2 (((eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).2 ((r Y).1.1 q)).mono fun _ e => e.symm)⟩
    · obtain ⟨Z, p, -⟩ := has_of L σ J
      refine (tensor_iff_exists_isProduct L h h' χ).2 ⟨Z, p, (r Z).1.2 ((eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).1 ?_)⟩
      filter_upwards [(frob_iff h _).1 f, (frob_iff h' _).1 f', (frob_iff p _).1 g] with v x y z
      rw [← x, ← y, ← z]
      rfl
    · refine (isobaric_one L ((t χ).1 c) _).2 ?_
      rw [neg_add]
      exact unit_product q ((isobaric_one L h x).1 J) ((isobaric_one L h' x').1 J')

end SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels

theorem SectionsAndComplements.Close.FunctorialLifts.a_operations : SectionsAndComplements.Close.FunctorialLifts.A_models → SectionsAndComplements.Close.FunctorialLifts.A_operations := fun _ _ _ _ L F _ _ => SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels.operations L F
