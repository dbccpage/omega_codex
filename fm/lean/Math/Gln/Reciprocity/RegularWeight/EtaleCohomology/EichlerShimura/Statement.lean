import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open scoped NumberField TensorProduct Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.V
open UnitarySimilitudeShimura
def IwahoriSet {E : Fld} [NumberField E] (w : Pl E) (N : ℕ) : Set (GL (Fin N) (Ew E w)) :=
  {g | g ∈ IntegralGLSet w N ∧ ∀ i j : Fin N, j < i → Valued.v (g.val i j) < 1}
def IwahoriDoubleCoset₂ {E : Fld} [NumberField E] (w : Pl E) (N j : ℕ) : Set (GL (Fin N) (Ew E w)) :=
  {g | ∃ a ∈ IwahoriSet w N, ∃ b ∈ IwahoriSet w N, ∃ ϖ : Ew E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    g.val = a.val * Matrix.diagonal (fun i : Fin N => if i.val < j then 1 else ϖ⁻¹) * b.val}
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N}
def IsIwahoriLevelAt (E₀ : Fld) (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) : Prop :=
  (∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ) ∧ ∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1) ∧
  (∀ δ, AtW w δ → IsIntegralLocalMatrix₂ (cw ψ δ) → IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → (∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1) → δ ∈ K) ∧
  ∀ (a : ℚ) δ, Valued.v (a : Ew k w) = 1 → IsOppositeCentral E₀ w a δ → δ ∈ K
def IwahoriHeckeFunction (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) (c : UnitarySimilitudeGroupType B C) (j : ℕ) (b : Bool) (δ : UnitarySimilitudeGroupType B C) : ℤ :=
  upW K ψ ((IwahoriDoubleCoset₂ w N j).indicator 1) (δ * (c ^ (if b then 1 else 0))⁻¹)
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
structure IwahoriLevelModel (T : Tower C I) (E₀ : Fld) (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) (v : Over k w)
    (c : UnitarySimilitudeGroupType B C) where
  tr : Trait (ClosureValuationRing v.P) Qb
  ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P)
  Bd : ℕ
  S : ExtremeCellSystem (O := ClosureValuationRing v.P) (K := Qb) ν (N - 1) Bd
  proj : EtaleCohomologyTheory.IsProj S.X.f
  sm : SmoothOfRelativeDimension (N - 1) S.X.fG
  eJ : S.J ≃ Fin (N - 1)
  eG : S.Gn ≃ Fin (N + 1) × Bool
  st : ∀ j, S.st j = eG.symm (⟨(eJ j).val + 1, by have := (eJ j).isLt; omega⟩, false)
  K' : Subgroup (UnitarySimilitudeGroupType B C)
  smK' : T.sm K'
  le : K' ≤ K
  nor : ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K'
  π : bc (T.f K') (algebraMap k Qb) ⟶ S.X.G
  ovπ : π ≫ S.X.fG = pullback.snd _ _
  [fin : IsFinite π]
  [et : Etale π]
  ptI : T.Pt → S.X.Pt
  ptI_gen : ∀ p, (ptI p).gen = pullback.lift (T.pt K' p).1 (𝟙 _) (by rw [(T.pt K' p).2]; simp) ≫ π
  ptI_surj : Function.Surjective ptI
  ptI_eq : ∀ p p', ptI p = ptI p' ↔ ∃ a ∈ K, p' = T.act p a
  free : ∀ p a, a ∈ K → T.act p a = p → a = 1
  hk : ∀ g p, (S.U g).hk (Finsupp.single (ptI p) 1) =
    ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, IwahoriHeckeFunction K ψ c (eG g).1 (eG g).2 δ.out • Finsupp.single (ptI (T.act p δ.out)) 1
  tw : ∀ g : G, g ∈ loc k v.P → SemilinearAutomorphism S.X
  tw_gal : ∀ (g : G) hg, galMap (T.f K') (algebraMap k Qb) (g : Qb →+* Qb) ≫ π = π ≫ (tw g hg).τG
  twistCondition : ∀ (g : G) hg, S.Ok (tw g hg)
  fr : ∀ (g : G) hg, IsFrob k v.P g⁻¹ → (∃ p r, (tw g hg).Fr p r ∧ p ^ r = qw w) ∧ ∀ d ∈ S.Cl, ∃ i : Fin N,
    S.CellTwistedOperatorRelation (tw g hg) d (eG.symm (i.succ, false)) (eG.symm (i.castSucc, true)) ((qw w : ℤ) ^ (N - 1 - (i : ℕ)))
  ine : ∀ (g : G) hg, g ∈ Ine v.P → (tw g hg).Fr (ringChar (ResidueField (ClosureValuationRing v.P))) 0 ∧ ∀ x, (tw g hg).IsImagePoint x x
end
def eichlerShimuraOperator {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (N q : ℕ) (U : ℕ → Bool → Module.End ℚ_[l] V) (g : Module.End ℚ_[l] V) :
    Module.End ℚ_[l] V := ((List.range N).map fun i => U (i + 1) false * g - ((q : ℚ_[l]) ^ (N - 1 - i)) • U i true).prod
def ProdUOperators {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (N : ℕ) (U : ℕ → Bool → Module.End ℚ_[l] V) : Module.End ℚ_[l] V :=
  ((List.range (N + 1)).map fun j => U j false * U j true).prod
def KillsOrdinaryPart {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (W : Submodule ℚ_[l] V) (u F : Module.End ℚ_[l] V) : Prop :=
  ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ i < Q.natDegree, ‖Q.coeff i‖ < 1) ∧ ∀ x ∈ W, F (aeval u Q x) = 0
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N}
def PIw {T : Tower C I} {E₀ : Fld} {l : ℕ} [Fact l.Prime] (X : Pack T E₀ l) : Prop :=
  ∀ (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (v : Over k w) (c : UnitarySimilitudeGroupType B C), IsIwahoriLevelAt E₀ K ψ →
    IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → Nonempty (IwahoriLevelModel T E₀ K ψ v c) → (l : Zb) ∉ v.P → ∀ i,
    (∀ g ∈ loc k v.P, IsFrob k v.P g⁻¹ → ∃ B : ℕ, KillsOrdinaryPart (subgroupFixedVectors K (X.R i))
      (ProdUOperators N fun j b => hk K (X.R i) (IwahoriHeckeFunction K ψ c j b)) (eichlerShimuraOperator N (qw w) (fun j b => hk K (X.R i) (IwahoriHeckeFunction K ψ c j b)) (X.ρ i g) ^ B)) ∧
    ∀ g ∈ Ine v.P ⊓ Gal k, ∃ B : ℕ, KillsOrdinaryPart (subgroupFixedVectors K (X.R i)) (ProdUOperators N fun j b => hk K (X.R i) (IwahoriHeckeFunction K ψ c j b)) ((X.ρ i g - 1) ^ B)
end
def IwahoriEichlerShimuraPackage : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N)
  (T : Tower C I) (l : ℕ) [Fact l.Prime] (W : Coh l), WeilCoh W → W.Cris → (∃ K, T.sm K) →
  ∃ X : Pack T E₀ l, PIw X
end EichlerShimuraIwahori.V
end
end
section
open scoped Matrix NumberField
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriSubgroupCompactOpen
open UnitarySimilitudeShimura
variable {E : Fld} [NumberField E] {w : Pl E} {N : ℕ}

abbrev intg (w : Pl E) : Subring (Ew E w) := (Valued.v : Valuation (Ew E w) _).integer

def integersMaximalIdeal (w : Pl E) : Ideal (intg w) where
  carrier := {x | Valued.v (x : Ew E w) < 1}
  add_mem' := fun {a b} ha hb => by
    show Valued.v ((a : Ew E w) + b) < 1
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by
    show Valued.v ((0 : intg w) : Ew E w) < 1
    simp
  smul_mem' := fun c x hx => by
    show Valued.v ((c : Ew E w) * x) < 1
    rw [Valuation.map_mul]
    have hc : Valued.v (c : Ew E w) ≤ 1 := c.2
    calc Valued.v (c : Ew E w) * Valued.v (x : Ew E w) ≤ 1 * Valued.v (x : Ew E w) := by gcongr
      _ < 1 := by rw [one_mul]; exact hx

def toO (g : Matrix (Fin N) (Fin N) (Ew E w)) (h : IsIntegralLocalMatrix₂ g) : Matrix (Fin N) (Fin N) (intg w) :=
  fun i j => ⟨g i j, h i j⟩

theorem toIntegers_mul (g g' : Matrix (Fin N) (Fin N) (Ew E w)) (h : IsIntegralLocalMatrix₂ g) (h' : IsIntegralLocalMatrix₂ g') (h'' : IsIntegralLocalMatrix₂ (g * g')) :
    toO (g * g') h'' = toO g h * toO g' h' := by
  ext i j
  simp [toO, Matrix.mul_apply]

abbrev residueMatrixMap (w : Pl E) (N : ℕ) := (Ideal.Quotient.mk (integersMaximalIdeal w)).mapMatrix (m := Fin N)

theorem tri_iff (g : Matrix (Fin N) (Fin N) (Ew E w)) (h : IsIntegralLocalMatrix₂ g) :
    (∀ i j : Fin N, j < i → Valued.v (g i j) < 1) ↔ (residueMatrixMap w N (toO g h)).BlockTriangular id := by
  constructor
  · intro H i j hij
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (H i j hij)
  · intro H i j hij
    have := H hij
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem low_mul {g g' : GLw w N} (hg : g ∈ IntegralGLSet w N) (hg' : g' ∈ IntegralGLSet w N)
    (h1 : ∀ i j : Fin N, j < i → Valued.v (g.val i j) < 1) (h2 : ∀ i j : Fin N, j < i → Valued.v (g'.val i j) < 1)
    (h3 : IsIntegralLocalMatrix₂ (g * g').val) : ∀ i j : Fin N, j < i → Valued.v ((g * g').val i j) < 1 := by
  rw [tri_iff _ h3]
  have e : toO (g * g').val h3 = toO g.val hg.1 * toO g'.val hg'.1 := by
    rw [← toIntegers_mul]; rfl
  rw [e, map_mul]
  exact ((tri_iff _ hg.1).1 h1).mul ((tri_iff _ hg'.1).1 h2)

theorem low_inv {g : GLw w N} (hg : g ∈ IntegralGLSet w N) (h1 : ∀ i j : Fin N, j < i → Valued.v (g.val i j) < 1) :
    ∀ i j : Fin N, j < i → Valued.v ((g⁻¹).val i j) < 1 := by
  rw [tri_iff _ hg.2]
  have hAB : residueMatrixMap w N (toO g.val hg.1) * residueMatrixMap w N (toO (g⁻¹).val hg.2) = 1 := by
    have h1' : IsIntegralLocalMatrix₂ (g.val * (g⁻¹).val) := by
      rw [Units.mul_inv]
      intro i j
      rw [Matrix.one_apply]
      split_ifs <;> simp
    rw [← map_mul, ← toIntegers_mul _ _ _ _ h1']
    have : toO (g.val * (g⁻¹).val) h1' = 1 := by
      ext i j
      simp only [toO]
      rw [Units.mul_inv]
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> rfl
    rw [this, map_one]
  have := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse hAB)
  rw [← Matrix.inv_eq_right_inv hAB]
  exact Matrix.blockTriangular_inv_of_blockTriangular ((tri_iff _ hg.1).1 h1)

variable (w N) in
def iwahoriSubgroupGL : Subgroup (GLw w N) where
  carrier := V.IwahoriSet w N
  one_mem' := ⟨(LocalHeckeLift.mem_kos _).1 (one_mem _), fun i j hij => by
    rw [Units.val_one, Matrix.one_apply_ne (Fin.ne_of_gt hij)]; simp⟩
  mul_mem' := fun {g g'} hg hg' => by
    have k := (LocalHeckeLift.mem_kos _).1 (mul_mem ((LocalHeckeLift.mem_kos _).2 hg.1) ((LocalHeckeLift.mem_kos _).2 hg'.1))
    exact ⟨k, low_mul hg.1 hg'.1 hg.2 hg'.2 k.1⟩
  inv_mem' := fun {g} hg => by
    have k := (LocalHeckeLift.mem_kos _).1 (inv_mem ((LocalHeckeLift.mem_kos _).2 hg.1))
    exact ⟨k, low_inv hg.1 hg.2⟩

theorem mem_iwahoriSubgroupGL (g : GLw w N) : g ∈ iwahoriSubgroupGL w N ↔ g ∈ V.IwahoriSet w N := Iff.rfl

theorem iwahoriSubgroupGL_le_kos : iwahoriSubgroupGL w N ≤ KOs w N := fun g hg => (LocalHeckeLift.mem_kos _).2 hg.1

theorem ent_cont (i j : Fin N) : Continuous fun g : GLw w N => (g : Matrix (Fin N) (Fin N) (Ew E w)) i j :=
  Units.continuous_val.matrix_elem i j

theorem coe_iwahoriSubgroupGL_eq_inter : (iwahoriSubgroupGL w N : Set (GLw w N)) =
    (KOs w N : Set (GLw w N)) ∩ ⋂ i : Fin N, ⋂ j : Fin N, {g | j < i → Valued.v (g.val i j) < 1} := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, LocalHeckeLift.mem_kos]
  rfl

theorem ball_open : IsOpen {x : Ew E w | Valued.v x < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball (Ew E w) 1

theorem ball_closed : IsClosed {x : Ew E w | Valued.v x < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using Valued.isClosed_ball (Ew E w) 1

theorem isOpen_iwahoriSubgroupGL : IsOpen (iwahoriSubgroupGL w N : Set (GLw w N)) := by
  rw [coe_iwahoriSubgroupGL_eq_inter]
  refine (by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open : IsOpen (KOs w N : Set (GLw w N))).inter (isOpen_iInter_of_finite fun (i : Fin N) => isOpen_iInter_of_finite fun (j : Fin N) => ?_)
  by_cases h : j < i
  · simpa [h] using ball_open.preimage (ent_cont i j)
  · simp [h]

theorem isCompact_iwahoriSubgroupGL : IsCompact (iwahoriSubgroupGL w N : Set (GLw w N)) := by
  rw [coe_iwahoriSubgroupGL_eq_inter]
  refine (by rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact : IsCompact (KOs w N : Set (GLw w N))).inter_right (isClosed_iInter fun (i : Fin N) => isClosed_iInter fun (j : Fin N) => ?_)
  by_cases h : j < i
  · simpa [h] using ball_closed.preimage (ent_cont i j)
  · simp [h]

end IwahoriSubgroupCompactOpen
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori.IwahoriGaloisCompatibility
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

abbrev SmallLevel (M : IwahoriLevelModel T E₀ K ψ v c) : SmallLevel₂ T := ⟨M.K', M.smK'⟩

def Phi (M : IwahoriLevelModel T E₀ K ψ v c) (i : ℕ) : (EtaleCohomologyTheory.W l).H M.S.X.G i →ₗ[ℚ_[l]] TowerCohomology₂ T (EtaleCohomologyTheory.W l) i :=
  ofK T (EtaleCohomologyTheory.W l) i (SmallLevel M) ∘ₗ (EtaleCohomologyTheory.W l).pull M.π i

theorem Phi_gal (M : IwahoriLevelModel T E₀ K ψ v c) (i : ℕ) (g : G) (hg : g ∈ loc k v.P) (y : (EtaleCohomologyTheory.W l).H M.S.X.G i) :
    rho (EtaleCohomologyTheory.weilCoh l) g (Phi M i y) = Phi M i ((EtaleCohomologyTheory.W l).pull (M.tw g hg).τG i y) := by
  change rho (EtaleCohomologyTheory.weilCoh l) g (ofK T (EtaleCohomologyTheory.W l) i (SmallLevel M) ((EtaleCohomologyTheory.W l).pull M.π i y)) =
    ofK T (EtaleCohomologyTheory.W l) i (SmallLevel M) ((EtaleCohomologyTheory.W l).pull M.π i ((EtaleCohomologyTheory.W l).pull (M.tw g hg).τG i y))
  rw [towerGaloisAction_ofLevel]
  congr 1
  have e : (EtaleCohomologyTheory.W l).pull (galMap (T.f M.K') (algebraMap k Qb) (g : Qb →+* Qb)) i ∘ₗ (EtaleCohomologyTheory.W l).pull M.π i =
      (EtaleCohomologyTheory.W l).pull M.π i ∘ₗ (EtaleCohomologyTheory.W l).pull (M.tw g hg).τG i := by
    rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, M.tw_gal, (EtaleCohomologyTheory.weilCoh l).pull_comp]
  exact LinearMap.congr_fun e y
end EichlerShimuraIwahori.IwahoriGaloisCompatibility
end
end
