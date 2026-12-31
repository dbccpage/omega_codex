import Gln.Results.AllFields.NormalCone.Statement
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionStatement
import Gln.Results.Clauses.EtaleCohomology.Mixed.Devissage

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace ToSmooth

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {A B : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]}

theorem cyclotomic_ne_zero (g : Gal(CharactersWithLocalConditions.Qb/k)) : cyclotomic k ℓ g ≠ 0 := PadicInt.coe_ne_zero.2 (Units.ne_zero _)

theorem tate_sq (h : A.IsSubquotient B) (m : ℤ) : (negTateTwist A m).IsSubquotient (negTateTwist B m) := by
  obtain ⟨W, W', p, top, ker, act⟩ := h
  exact ⟨W, W', p, top, ker, fun g x hx => ⟨W.smul_mem ((cyclotomic k ℓ g)⁻¹ ^ m) (act g x hx).1,
    (map_smul p ((cyclotomic k ℓ g)⁻¹ ^ m) (B.act g x)).trans (congrArg ((cyclotomic k ℓ g)⁻¹ ^ m • ·) (act g x hx).2)⟩⟩

theorem tate_tate (A : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) (a b : ℤ) : negTateTwist (negTateTwist A a) b = negTateTwist A (a + b) := by
  refine congrArg (OperatorSpace.mk A.V) (funext fun g => ?_)
  change (cyclotomic k ℓ g)⁻¹ ^ b • (cyclotomic k ℓ g)⁻¹ ^ a • A.act g = (cyclotomic k ℓ g)⁻¹ ^ (a + b) • A.act g
  rw [smul_smul, zpow_add₀ (inv_ne_zero (cyclotomic_ne_zero g)), mul_comm]

theorem tate_zero (A : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) : negTateTwist A 0 = A := by
  refine congrArg (OperatorSpace.mk A.V) (funext fun g => ?_)
  change (cyclotomic k ℓ g)⁻¹ ^ (0 : ℤ) • A.act g = A.act g
  rw [zpow_zero, one_smul]

theorem divisors (ex : St_DeformExists) (law : St_Deform) (step : St_Step) (filt : St_Filt) (tow : TowerLimitLaws) (rel : St_Rels) (k : CharactersWithLocalConditions.Fld) [NumberField k] (m : ℕ) :
    ∀ {O : Scheme.{0}} (f : O ⟶ Spec (.of k)) (D : Fin m → O.IdealSheafData) (V : O.Opens), IsSeparatedOfFiniteType f → IsIntegral O → IsCrossing f D → IsComplement D V →
      ∃ (O' : Scheme.{0}) (g : O' ⟶ Spec (.of k)), IsSeparatedOfFiniteType g ∧ IsIntegral O' ∧ Smooth g ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (negTateTwist (relative f V ℓ i) m).IsSubquotient (cohomology g ℓ (i + m)) := by
  induction m with
  | zero =>
    intro O f D V hf hO cross comp
    obtain rfl : V = ⊤ := TopologicalSpace.Opens.ext (Set.compl_empty_iff.1 (comp.trans (Set.iUnion_of_empty _)))
    refine ⟨O, f, hf, hO, law.smooth f 0 D cross, fun ℓ _ i => ?_⟩
    obtain ⟨e, he⟩ := ((tow _ ℓ).iso ((rel k ℓ).top f i).1).1
    obtain ⟨e', he'⟩ := ((rel k ℓ).top f i).2
    rw [Nat.cast_zero, tate_zero]
    exact filt.trans (filt.inj _ he e.injective) (filt.inj _ he' e'.injective)
  | succ m ih =>
    intro O f D V' hf hO cross comp
    obtain ⟨W, p, s, hW, de⟩ := ex k f m D cross
    obtain ⟨_, _⟩ := law.affine f m D p s de
    let V : O.Opens := ⟨(⋃ a : Fin m, ((D a.succ).support : Set O))ᶜ, (isClosed_iUnion_of_finite fun a : Fin m => (D a.succ).support.isClosed).isOpen_compl⟩
    have hV : IsComplement (fun a : Fin m => D a.succ) V := compl_compl _
    have hV' : IsComplement (fun a : Fin m => (D a.succ).comap p) (p ⁻¹ᵁ V) := by
      refine (congrArg (p ⁻¹' ·) hV).trans (Set.preimage_iUnion.trans (Set.iUnion_congr fun a => ?_))
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    have ⟨_, _, _⟩ := hf
    obtain ⟨O', g, hg, hO', sm, h⟩ := ih (p ≫ f) _ _ ⟨inferInstance, inferInstance, inferInstance⟩ hW (law.crossing f m D p s de) hV'
    refine ⟨O', g, hg, hO', sm, fun ℓ _ i => ?_⟩
    rw [Nat.cast_succ, add_comm (m : ℤ), ← tate_tate, show i + (m + 1) = i + 1 + m by omega]
    exact filt.trans (tate_sq (step k ℓ f m D p s V' V i hf de comp hV) m) (h ℓ (i + 1))

end ToSmooth

open ToSmooth in
theorem toSmooth (aff : St_Aff) (emb : St_Embed) (shift : St_Shift) (cross : St_Crossing) (ex : St_DeformExists) (law : St_Deform) (step : St_Step)
    (filt : St_Filt) (tow : TowerLimitLaws) (rel : St_Rels) (exc : ExcisionOverField) : St_ToSmooth := by
  intro k _ X f U hf
  obtain ⟨M, m, _, _, hm⟩ := aff k f hf
  have := hf.2.1
  obtain ⟨A, a, N, t, W, ha, hW, he⟩ := emb k (m ≫ f) (m ⁻¹ᵁ U)
  obtain ⟨O, π, n, D, hO, proj, iso, cr, comp⟩ := cross k a N t W ha hW
  have sm := ha.smooth
  have := ha.isAffineHom
  have : Smooth a := SmoothOfRelativeDimension.smooth N a
  have := Devissage₂.isProper proj
  obtain ⟨O', g, hg, hO', sg, h⟩ := divisors ex law step filt tow rel k n (π ≫ a) D _ ⟨inferInstance, inferInstance, inferInstance⟩ hO cr comp
  refine ⟨O', g, n, hg, hO', sg, fun ℓ _ i => ?_⟩
  rw [Nat.add_right_comm]
  refine filt.trans (tate_sq ?_ n) (h ℓ (i + 1))
  obtain ⟨v, hv, bv⟩ := shift k ℓ (m ≫ f) (m ⁻¹ᵁ U) a N t W ha he i
  have h₁ := (rel k ℓ).pull m rfl U (m ⁻¹ᵁ U) i le_rfl (f := f)
  have h₃ := (rel k ℓ).pull π rfl W (π ⁻¹ᵁ W) (i + 1) le_rfl (f := a)
  have i₃ := exc k ℓ a π W ⟨inferInstance, inferInstance, inferInstance⟩ proj iso (i + 1)
  have hom := ((tow _ ℓ).comp ((tow _ ℓ).comp h₁ hv).1 h₃).1
  exact filt.inj _ ((tow _ ℓ).map hom) ((tow _ ℓ).inj hom fun n => (i₃ n).1.comp ((bv n).1.comp (hm ℓ U i n).1))

end MainClauses.ArithmeticGeometry.Mixed
