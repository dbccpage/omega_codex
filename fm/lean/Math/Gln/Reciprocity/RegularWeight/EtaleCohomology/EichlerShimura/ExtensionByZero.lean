import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.OperatorCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Unramifiedness
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.Statement
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.IntegralPoints
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.GenericPieceAcyclic
open NearbyCycles MiddleDegreeVanishing ProjectiveProperBaseChange
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def tGen (A : IntegralModel₂ O K) : ClosedPair A.M :=
  ⟨(ClosedPair.univ A.M).T, (ClosedPair.univ A.M).T' ∪ A.sp, (ClosedPair.univ A.M).cT, (ClosedPair.univ A.M).cT'.union A.isClosed_sp₂⟩
def sGen (A : IntegralModel₂ O K) : TruncationPiece A.M :=
  ⟨A.sp, A.isClosed_sp₂, ⟨A.spᶜ, A.isClosed_sp₂.isOpen_compl⟩, disjoint_compl_right, ClosedPair.univ A.M⟩
theorem triple_generic_all_special (A : IntegralModel₂ O K) : TruncationPiece.IsPieceTriple (TruncationPiece.cut (tGen A)) (TruncationPiece.all A.M) (TruncationPiece.cut (spP A)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, (Set.empty_union _).symm, fun _ _ h => h.elim, fun _ _ _ => Set.mem_univ _⟩
theorem hs_sub {l : ℕ} [CharZero K] (hm : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (A : IntegralModel₂ O K)
    (hp : IsProj A.f) (b : ℤ) : Subsingleton (HS Λ A (TruncationPiece.cut (tGen A)) b) := by
  obtain ⟨h₁, h₂, -⟩ := hm O K hl hL
  obtain ⟨-, -, hge, -⟩ := h₁ A
  have hb : Bdd (A.Ψ Λ) := ⟨0, hge⟩
  have p := pcApi Λ
  obtain ⟨-, c₁⟩ := p.isoF (sGen A) (tGen A) hb rfl rfl rfl
  have hbo : Bdd ((sGen A).ob (A.Ψ Λ)) := ⟨0, (p.bdd (sGen A) 0 hge).1⟩
  have hv : VanOn ((sGen A).ob (A.Ψ Λ)) A.sp := (p.out (sGen A) (A.Ψ Λ)).1
  obtain ⟨As, i, fs, sq, -, hi⟩ := SpecialFibreClosedSubscheme.exists_specialFibre_closedImmersion (trVal O K hL).2 A
  have ac := (acycMap_specialFibre_incl A hp (h₂ A (qp_of_isProj A hp)) i fs sq).acyc (DerivedArrowOver.cart_isCartesianOfDegree i _) hbo
  have hz : IsZero ((derivedEtalePullback Λ i).obj ((sGen A).ob (A.Ψ Λ))) :=
    hv.res_isZero i fun w => by rw [← hi]; exact ⟨w, rfl⟩
  have s₀ : Subsingleton (EtaleHypercohomology ((sGen A).ob (A.Ψ Λ)) b) := by
    have := subsingleton_cohomology_of_isZero₃ hz b
    exact (ac b b (zero_add b)).1.subsingleton
  exact (SpecialFibreClosedSubscheme.acyc c₁ b).2.subsingleton
end EichlerShimuraIwahori.GenericPieceAcyclic
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles MiddleDegreeVanishing EichlerShimuraIwahori.GenericPieceAcyclic
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem pSp_of (hm : ModelProperties Λ l) (hd : OperatorDiagonal Λ l) : PSp Λ l := by
  intro O K _ _ _ _ _ hl hL A hp b
  obtain ⟨-, -, del, hex, -⟩ := hd O K hl hL
  obtain ⟨e₁, e₂, -⟩ := hex A _ _ _ (triple_generic_all_special A) b
  have z₀ := hs_sub hm hl hL A hp b
  have z₁ := hs_sub hm hl hL A hp (b + 1)
  refine ⟨fun x y hxy => ?_, fun y => (e₂ y).1 (Subsingleton.elim _ _)⟩
  have h0 : dgo Λ A (TruncationPiece.all A.M) (TruncationPiece.cut (spP A)) b (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨w, hw⟩ := (e₁ (x - y)).1 h0
  rw [Subsingleton.elim w 0, map_zero] at hw
  exact sub_eq_zero.1 hw.symm
end EichlerShimuraIwahori.V
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace EichlerShimuraIwahori.LimitCohomologyOperator
variable {l : ℕ} [Fact l.Prime] {C X' X : UnitarySimilitudeShimura.SmallScheme₃}

def opT (d₁ : C ⟶ X') (d₂ : C ⟶ X) (i : ℕ) : IntegralAdicCohomology l X' i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i :=
  (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr d₂ (Zn l n) i) ∘ₗ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull d₁ (Zn l n) i)

theorem opT_coe_apply (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (i n : ℕ) (x : IntegralAdicCohomology l X' i) :
    (opT d₁ d₂ i x).1 n = ConstantSheafCohomology.tr d₂ (Zn l n) i (ConstantSheafCohomology.pull d₁ (Zn l n) i (x.1 n)) := by
  change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr d₂ (Zn l n) i) _).1 n = _
  rw [IntegralAdicCohomology.tr_apply, IntegralAdicCohomology.pull_apply]

theorem opT_levelCohomologyEquiv (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (i n : ℕ) :
    ∃ T : EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X') i →ₗ[ZMod (l ^ (n + 1))] EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) i,
      NearbyCycles.IsPullPushOperator (ZMod (l ^ (n + 1))) d₁ d₂ i T ∧
      ∀ x : IntegralAdicCohomology l X' i, levelCohomologyEquiv X (n + 1) i ((opT d₁ d₂ i x).1 (n + 1)) = T (levelCohomologyEquiv X' (n + 1) i (x.1 (n + 1))) := by
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral d₂ (done (ZMod (l ^ (n + 1))) C)
  obtain ⟨τ, hτ, -⟩ := exists_isTr d₂ hφ
  refine ⟨trL hφ τ i ∘ₗ puL _ d₁ i, ⟨P, φ, hφ, τ, hτ, rfl⟩, fun x => ?_⟩
  rw [opT_coe_apply, levelCohomologyEquiv_tr _ _ _ hφ hτ, levelCohomologyEquiv_pull]
  rfl
end EichlerShimuraIwahori.LimitCohomologyOperator
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions
noncomputable section
namespace EichlerShimuraIwahori.CohomologyOperatorTransfer
open EichlerShimuraIwahori.LimitCohomologyOperator
variable {l : ℕ} [Fact l.Prime] {X' X : UnitarySimilitudeShimura.SmallScheme₃}

theorem transfer [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (f' : X' ⟶ UnitarySimilitudeShimura.Sp Qb) (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) [LocallyOfFiniteType f']
    [LocallyOfFiniteType f] {ι : Type} [Fintype ι] (C : ι → UnitarySimilitudeShimura.SmallScheme₃) (d₁ : ∀ a, C a ⟶ X') (d₂ : ∀ a, C a ⟶ X)
    [∀ a, IsFinite (d₂ a)] [∀ a, Etale (d₂ a)] (r : ι → ℤ) (hw : ∀ a, d₁ a ≫ f' = d₂ a ≫ f)
    (hcnt : ∀ (x' : UnitarySimilitudeShimura.Sp Qb ⟶ X') (x : UnitarySimilitudeShimura.Sp Qb ⟶ X), x ≫ f = 𝟙 _ →
      ∑ a, r a * (Nat.card {z : UnitarySimilitudeShimura.Sp Qb ⟶ C a // z ≫ d₁ a = x' ∧ z ≫ d₂ a = x} : ℤ) = 0) (i : ℕ) :
    ∑ a, r a • opT (l := l) (d₁ a) (d₂ a) i = 0 := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun m => ?_)
  change ((∑ a, r a • opT (l := l) (d₁ a) (d₂ a) i) x).1 m = (0 : IntegralAdicCohomology l X i).1 m
  cases m with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
    exact Subsingleton.elim _ _
  | succ n =>
    apply (levelCohomologyEquiv X (n + 1) i).injective
    have hT := fun a => opT_levelCohomologyEquiv (l := l) (d₁ a) (d₂ a) i n
    choose T hT1 hT2 using hT
    have key := (NearbyCycles.genEqM (ZMod (l ^ (n + 1))) Qb f' f).2.2 ι C d₁ d₂ r hw hcnt i T hT1
    have key' := LinearMap.congr_fun key (levelCohomologyEquiv X' (n + 1) i (x.1 (n + 1)))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at key'
    have e : ((∑ a, r a • opT (l := l) (d₁ a) (d₂ a) i) x).1 (n + 1) =
        ∑ a, r a • (opT (l := l) (d₁ a) (d₂ a) i x).1 (n + 1) := by
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => rfl
    rw [e, map_sum]
    simp only [map_zsmul, hT2]
    rw [key']
    simp
end EichlerShimuraIwahori.CohomologyOperatorTransfer
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions
noncomputable section
namespace EichlerShimuraIwahori.PullbackTraceAsOperator
open EichlerShimuraIwahori.LimitCohomologyOperator
variable {l : ℕ} [Fact l.Prime]

def pullbackOnLimit {X Y : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ Y) (i : ℕ) : IntegralAdicCohomology l Y i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i := IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i
def trT {X Y : UnitarySimilitudeShimura.SmallScheme₃} (c : X ⟶ Y) (i : ℕ) : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l Y i := IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i

theorem opT_eq_comp {C X' X : UnitarySimilitudeShimura.SmallScheme₃} (d₁ : C ⟶ X') (d₂ : C ⟶ X) (i : ℕ) :
    opT (l := l) d₁ d₂ i = trT d₂ i ∘ₗ pullbackOnLimit d₁ i := rfl

theorem compT {X'' X' X C C' C'' : UnitarySimilitudeShimura.SmallScheme₃} [IsQuasiCompactSeparated X''] [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (f'' : X'' ⟶ UnitarySimilitudeShimura.Sp Qb) (f' : X' ⟶ UnitarySimilitudeShimura.Sp Qb)
    (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) [LocallyOfFiniteType f''] [LocallyOfFiniteType f'] [LocallyOfFiniteType f]
    (d₁ : C ⟶ X') (d₂ : C ⟶ X) (d₁' : C' ⟶ X'') (d₂' : C' ⟶ X') [IsFinite d₂] [Etale d₂] [IsFinite d₂'] [Etale d₂']
    (q' : C'' ⟶ C') (q : C'' ⟶ C) (hpb : IsPullback q' q d₂' d₁) [IsFinite (q ≫ d₂)] [Etale (q ≫ d₂)] (i : ℕ) :
    opT (l := l) d₁ d₂ i ∘ₗ opT d₁' d₂' i = opT (q' ≫ d₁') (q ≫ d₂) i := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun m => ?_)
  change (opT (l := l) d₁ d₂ i (opT d₁' d₂' i x)).1 m = (opT (l := l) (q' ≫ d₁') (q ≫ d₂) i x).1 m
  cases m with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
    exact Subsingleton.elim _ _
  | succ n =>
    apply (levelCohomologyEquiv X (n + 1) i).injective
    obtain ⟨T, hT, eT⟩ := opT_levelCohomologyEquiv (l := l) d₁ d₂ i n
    obtain ⟨T', hT', eT'⟩ := opT_levelCohomologyEquiv (l := l) d₁' d₂' i n
    obtain ⟨T'', hT'', eT''⟩ := opT_levelCohomologyEquiv (l := l) (q' ≫ d₁') (q ≫ d₂) i n
    have h2 := (NearbyCycles.genEqM (ZMod (l ^ (n + 1))) Qb f' f).2.1 d₁ d₂ d₁' d₂' q' q hpb i T T' hT hT'
    have h3 := ((NearbyCycles.genEqM (ZMod (l ^ (n + 1))) Qb f'' f).1 (q' ≫ d₁') (q ≫ d₂) i).unique hT'' h2
    rw [eT, eT', eT'', h3]
    rfl

theorem tr_id_eq_linearMap_id {X : UnitarySimilitudeShimura.SmallScheme₃} (y : X ⟶ UnitarySimilitudeShimura.Sp Qb) [LocallyOfFiniteType y] (n i : ℕ) :
    ConstantSheafCohomology.tr (𝟙 X) (Zn l n) i = LinearMap.id := by
  have h := ConstantSheafCohomology.tr_pull y (𝟙 X) (exists_traceMap_finiteEtale_zmod (l := l) (𝟙 X) n) 1 (fun p _ => by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨p, Category.comp_id p⟩, fun x => Subtype.ext (by have := x.2; simp only [Category.comp_id] at this; exact this)⟩) i
  rw [ConstantSheafCohomology.pull_id, LinearMap.comp_id, Nat.cast_one, one_smul] at h
  exact h

theorem traceOnLimit_id {X : UnitarySimilitudeShimura.SmallScheme₃} (y : X ⟶ UnitarySimilitudeShimura.Sp Qb) [LocallyOfFiniteType y] (i : ℕ) :
    trT (l := l) (𝟙 X) i = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr (𝟙 X) (Zn l n) i) x).1 n = x.1 n
  rw [IntegralAdicCohomology.tr_apply, tr_id_eq_linearMap_id y]; rfl

theorem pullbackOnLimit_id {X : UnitarySimilitudeShimura.SmallScheme₃} (i : ℕ) : pullbackOnLimit (l := l) (𝟙 X) i = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (𝟙 X) (Zn l n) i) x).1 n = x.1 n
  rw [IntegralAdicCohomology.pull_apply, ConstantSheafCohomology.pull_id]; rfl

theorem pullbackOnLimit_comp {X Y Z : UnitarySimilitudeShimura.SmallScheme₃} (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) :
    pullbackOnLimit (l := l) (a ≫ b) i = pullbackOnLimit a i ∘ₗ pullbackOnLimit b i := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (a ≫ b) (Zn l n) i) x).1 n =
    ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull a (Zn l n) i) ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull b (Zn l n) i) x)).1 n
  rw [IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, ConstantSheafCohomology.pull_comp]; rfl

theorem pull_as_op {C X' : UnitarySimilitudeShimura.SmallScheme₃} (y : C ⟶ UnitarySimilitudeShimura.Sp Qb) [LocallyOfFiniteType y] (d₁ : C ⟶ X') (i : ℕ) :
    pullbackOnLimit (l := l) d₁ i = opT d₁ (𝟙 C) i := by
  rw [opT_eq_comp, traceOnLimit_id y, LinearMap.id_comp]

theorem tr_as_op {C X : UnitarySimilitudeShimura.SmallScheme₃} (d₂ : C ⟶ X) (i : ℕ) : trT (l := l) d₂ i = opT (𝟙 C) d₂ i := by
  rw [opT_eq_comp, pullbackOnLimit_id, LinearMap.comp_id]
end EichlerShimuraIwahori.PullbackTraceAsOperator
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori.PullbackPointCard
variable {S C' C Y Z : Scheme.{0}}

def pullbackPointEquiv (g : C' ⟶ Y) (h : C ⟶ Y) (e : C' ⟶ Z) (x : S ⟶ C) (x' : S ⟶ Z) :
    {z : S ⟶ pullback g h // z ≫ pullback.fst g h ≫ e = x' ∧ z ≫ pullback.snd g h = x} ≃
      {c : S ⟶ C' // c ≫ e = x' ∧ c ≫ g = x ≫ h} where
  toFun z := ⟨z.1 ≫ pullback.fst g h, by rw [Category.assoc]; exact z.2.1, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, z.2.2]⟩
  invFun c := ⟨pullback.lift c.1 x c.2.2, by rw [pullback.lift_fst_assoc]; exact c.2.1, pullback.lift_snd _ _ _⟩
  left_inv z := Subtype.ext (pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd, z.2.2]))
  right_inv c := Subtype.ext (by change pullback.lift _ _ _ ≫ _ = _; rw [pullback.lift_fst])

theorem card_pullback_points (g : C' ⟶ Y) (h : C ⟶ Y) (e : C' ⟶ Z) (x : S ⟶ C) (x' : S ⟶ Z) :
    Nat.card {z : S ⟶ pullback g h // z ≫ pullback.fst g h ≫ e = x' ∧ z ≫ pullback.snd g h ≫ 𝟙 C = x} =
      Nat.card {c : S ⟶ C' // c ≫ e = x' ∧ c ≫ g = x ≫ h} := by
  simp only [Category.comp_id]
  exact Nat.card_congr (pullbackPointEquiv g h e x x')

theorem card_pullback_self_fibre (g : C ⟶ Y) (x x' : S ⟶ C) :
    Nat.card {z : S ⟶ pullback g g // z ≫ pullback.fst g g ≫ 𝟙 C = x' ∧ z ≫ pullback.snd g g ≫ 𝟙 C = x} =
      if x' ≫ g = x ≫ g then 1 else 0 := by
  rw [card_pullback_points]
  split_ifs with hx
  · rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨x', by simp, hx⟩, fun c => Subtype.ext (by simpa using c.2.1)⟩
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun c => hx (by have h1 := c.2.1; have h2 := c.2.2; simp only [Category.comp_id] at h1; rw [← h1]; exact h2)⟩
end EichlerShimuraIwahori.PullbackPointCard
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori.GenericFibrePoints
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} (T : Tower C I)

def ptX (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : T.Pt) : Sp Qb ⟶ GeometricLevelVariety T K :=
  pullback.lift (T.pt K P).1 (𝟙 _) (by rw [(T.pt K P).2]; simp)

variable {T}
theorem ptX_comp_fst (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : T.Pt) :
    ptX T K P ≫ pullback.fst (T.f K) (spectrumMap₂ (algebraMap k Qb)) = (T.pt K P).1 := by
  rw [ptX, pullback.lift_fst]

theorem ptX_comp_yK (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : T.Pt) : ptX T K P ≫ yK T K = 𝟙 _ := pullback.lift_snd _ _ _

theorem ptX_comp_tK {g : UnitarySimilitudeGroupType B C} {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (h : Adm T g K' K) (P : T.Pt) :
    ptX T K' P ≫ tK T g K' K h = ptX T K (T.act P g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, tK, bcMap, pullback.lift_fst, ptX, pullback.lift_fst_assoc, ptX, pullback.lift_fst]
    exact T.pt_t _ _ _ _ _ _ P
  · rw [Category.assoc, tK, bcMap, pullback.lift_snd, ptX, pullback.lift_snd_assoc, ptX, pullback.lift_snd]
    simp

theorem exists_eq_ptX {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : T.sm K) (x : Sp Qb ⟶ GeometricLevelVariety T K) (hx : x ≫ yK T K = 𝟙 _) :
    ∃ P, x = ptX T K P := by
  have h1 : (x ≫ pullback.fst _ _) ≫ T.f K = spectrumMap₂ (algebraMap k Qb) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (x ≫ yK T K) ≫ _ = _
    rw [hx, Category.id_comp]
  obtain ⟨P, hP⟩ := T.pt_surj K hK ⟨x ≫ pullback.fst _ _, h1⟩
  refine ⟨P, pullback.hom_ext ?_ ?_⟩
  · rw [ptX, pullback.lift_fst, hP]
  · rw [ptX, pullback.lift_snd]; exact hx

theorem ptX_eq_iff {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : T.sm K) (P P' : T.Pt) :
    ptX T K P = ptX T K P' ↔ ∃ a ∈ K, P' = T.act P a := by
  rw [← T.pt_eq K P P' hK]
  constructor
  · intro h
    apply Subtype.ext
    have := congrArg (fun f => f ≫ pullback.fst (T.f K) (spectrumMap₂ (algebraMap k Qb))) h
    simp only [ptX_comp_fst] at this
    exact this
  · intro h
    unfold ptX
    congr 1
    rw [h]
end EichlerShimuraIwahori.GenericFibrePoints
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.LevelCosetCount
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EichlerShimuraIwahori.GenericFibrePoints
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C}

abbrev LevelQuotient₂ (M : IwahoriLevelModel T E₀ K ψ v c) : Type := ↥K ⧸ (M.K'.subgroupOf K)
def rep (M : IwahoriLevelModel T E₀ K ψ v c) (q : LevelQuotient₂ M) : UnitarySimilitudeGroupType B C := (q.out : UnitarySimilitudeGroupType B C)
theorem rep_mem (M : IwahoriLevelModel T E₀ K ψ v c) (q : LevelQuotient₂ M) : rep M q ∈ K := q.out.2

theorem admissible_of_mem_level (M : IwahoriLevelModel T E₀ K ψ v c) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) : Adm T a M.K' M.K' :=
  ⟨M.smK', M.smK', fun b hb => by simpa using M.nor a⁻¹ (inv_mem ha) b hb⟩

theorem rep_iff (M : IwahoriLevelModel T E₀ K ψ v c) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) (q : LevelQuotient₂ M) :
    (rep M q)⁻¹ * a ∈ M.K' ↔ q = QuotientGroup.mk (⟨a, ha⟩ : ↥K) := by
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  rfl

theorem gen_pt (M : IwahoriLevelModel T E₀ K ψ v c) (P : T.Pt) : (M.ptI P).gen = ptX T M.K' P ≫ M.π := M.ptI_gen P

theorem act_eq (M : IwahoriLevelModel T E₀ K ψ v c) (P : T.Pt) {a a' : UnitarySimilitudeGroupType B C} (ha : a ∈ K) (ha' : a' ∈ K) :
    ptX T M.K' (T.act P a) = ptX T M.K' (T.act P a') ↔ a⁻¹ * a' ∈ M.K' := by
  rw [ptX_eq_iff M.smK']
  constructor
  · rintro ⟨b, hb, e⟩
    rw [← T.act_mul] at e
    have hg : (a * b)⁻¹ * a' ∈ K := K.mul_mem (K.inv_mem (K.mul_mem ha (M.le hb))) ha'
    have h1 : T.act (T.act P (a * b)) ((a * b)⁻¹ * a') = T.act P (a * b) := by
      rw [← T.act_mul, mul_inv_cancel_left, e]
    have h2 := M.free _ _ hg h1
    have : a' = a * b := (inv_mul_eq_one.1 h2).symm
    rw [this, inv_mul_cancel_left]; exact hb
  · intro h
    exact ⟨a⁻¹ * a', h, by rw [← T.act_mul, mul_inv_cancel_left]⟩

theorem finite_levelQuotient (M : IwahoriLevelModel T E₀ K ψ v c) (P₀ : T.Pt) : Finite (LevelQuotient₂ M) := by
  have := M.fin
  have hf := EtaleCohomologyTheory.finite_geometric_fiber_of_isFinite M.π (ptX T M.K' P₀ ≫ M.π)
  refine Finite.of_injective (fun q : LevelQuotient₂ M => (⟨ptX T M.K' (T.act P₀ (rep M q)), by
    rw [← gen_pt, ← gen_pt, (M.ptI_eq P₀ (T.act P₀ (rep M q))).2 ⟨rep M q, rep_mem M q, rfl⟩]⟩ :
      {x : Sp Qb ⟶ GeometricLevelVariety T M.K' // x ≫ M.π = ptX T M.K' P₀ ≫ M.π})) fun q q' h => ?_
  have h' := (act_eq M P₀ (rep_mem M q) (rep_mem M q')).1 (congrArg Subtype.val h)
  rw [rep_iff M (rep_mem M q') q] at h'
  rw [h']
  exact QuotientGroup.out_eq' q'

theorem cnt_I1 (M : IwahoriLevelModel T E₀ K ψ v c) [Fintype (LevelQuotient₂ M)] (hG : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : M.S.X.Pt → _))
    (P : T.Pt) (x' : Sp Qb ⟶ GeometricLevelVariety T M.K') :
    (if x' ≫ M.π = ptX T M.K' P ≫ M.π then (1 : ℤ) else 0) =
      ∑ q : LevelQuotient₂ M, if ptX T M.K' P ≫ tK T (rep M q) M.K' M.K' (admissible_of_mem_level M (rep_mem M q)) = x' then (1 : ℤ) else 0 := by
  simp only [ptX_comp_tK]
  by_cases h : x' ≫ M.π = ptX T M.K' P ≫ M.π
  · rw [if_pos h]
    have hs : x' ≫ yK T M.K' = 𝟙 _ := by
      have e := M.ovπ
      change x' ≫ pullback.snd _ _ = _
      rw [← e, ← Category.assoc, h, Category.assoc, e]; exact ptX_comp_yK _ _
    obtain ⟨P', rfl⟩ := exists_eq_ptX M.smK' x' hs
    have e1 : M.ptI P = M.ptI P' := hG (by rw [gen_pt, gen_pt, h])
    obtain ⟨a, ha, rfl⟩ := (M.ptI_eq P P').1 e1
    rw [Finset.sum_eq_single (QuotientGroup.mk ⟨a, ha⟩ : LevelQuotient₂ M)]
    · rw [if_pos]; exact (act_eq M P (rep_mem M _) ha).2 ((rep_iff M ha _).2 rfl)
    · intro q _ hq; rw [if_neg]; intro e; exact hq ((rep_iff M ha q).1 ((act_eq M P (rep_mem M q) ha).1 e))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun q _ => if_neg fun e => h ?_).symm
    rw [← e, ← gen_pt, ← gen_pt]
    have := (M.ptI_eq P (T.act P (rep M q))).2 ⟨_, rep_mem M q, rfl⟩
    rw [this]
end EichlerShimuraIwahori.LevelCosetCount
end
end
