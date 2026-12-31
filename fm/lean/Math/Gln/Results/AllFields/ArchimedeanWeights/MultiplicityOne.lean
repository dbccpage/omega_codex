import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanWeights.MultiplicityOneStatement
import Gln.Results.AllFields.ArchimedeanWeights.MultiplicityOneAlgebra
import Gln.Results.AllFields.ArchimedeanWeights.StandardModule
import Gln.Results.AllFields.ArchimedeanWeights.LoweringOperator
import Gln.Results.AllFields.EigenvalueQuarter.Main
import Gln.Results.AllFields.RestrictedTensorProducts.Main

set_option autoImplicit false

open NumberField Matrix Complex Module
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G blockScalarDiagonal)
open AutomorphicRepresentation (Rep UnitaryMatrices rt finiteAdelicInclusion)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding Subquotient₂ Induces Joint IrreducibleGKModule HasNonzeroGKModuleMap Op globalOperatorAction)
open Place

namespace Line
section
variable {𝕜 H X : Type} [RCLike 𝕜] [Group H] [AddCommGroup X] [Module ℂ X] {n : ℕ} {j : GL (Fin n) 𝕜 →* H} {V W : Submodule ℂ (H → ℂ)}

theorem iwasawa (g : GL (Fin n) 𝕜) : ∃ b : GL (Fin n) 𝕜, ∃ κ ∈ UnitaryMatrices n 𝕜, b.val.BlockTriangular id ∧ g = b * κ :=
  (AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g).imp fun _ h => h.imp fun _ q => ⟨(mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm).2 q.1, q.2⟩

theorem iwasawa_rot (g : GL (Fin 2) ℝ) : ∃ (b : GL (Fin 2) ℝ) (θ : ℝ), b.val.BlockTriangular id ∧ g = b * rot θ := by
  obtain ⟨b, κ, m, t, rfl⟩ := iwasawa g
  have d := congrArg det (mem_maximalCompact_iff₉.1 m)
  rw [det_mul, det_transpose, det_one, mul_self_eq_one_iff] at d
  obtain d | d := d
  · obtain ⟨θ, rfl⟩ := exists_rot (mem_maximalCompact_iff₉.1 m) d
    exact ⟨b, θ, t, rfl⟩
  · obtain ⟨θ, e⟩ := exists_rot (o := blockScalarDiagonal 1 (-1) * κ) (by
      rw [Units.val_mul, transpose_mul, mul_assoc, ← mul_assoc κ.val, mem_maximalCompact_iff₉.1 m, one_mul, mem_maximalCompact_iff₉.1 reflection_mem]) (by
      rw [Units.val_mul, det_mul, d, reflection_val, det_fin_two_of]
      norm_num)
    have s : (blockScalarDiagonal 1 (-1) * blockScalarDiagonal 1 (-1) : GL (Fin 2) ℝ) = 1 := Units.ext (by
      rw [Units.val_mul, reflection_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two])
    refine ⟨b * blockScalarDiagonal 1 (-1), θ, t.mul ?_, by rw [← e, mul_assoc, ← mul_assoc _ _ κ, s, one_mul]⟩
    rw [reflection_val]
    intro i j l
    fin_cases i <;> fin_cases j <;> simp at l ⊢

theorem thin {a : _ → End ℂ X} {L : X →ₗ[ℂ] H → ℂ} (inj : Function.Injective L) (mem : ∀ x, L x ∈ V) (eqv : ∀ o x, L (a o x) = FlathDecomposition.act j o (L x))
    {M χ} (mo : Modelled j V M) (hM : M ⊆ ArchimedeanLanglandsParameter.principalSeries χ) {R : _ → ℂ → Prop}
    (iw : ∀ g, ∃ (b : GL (Fin n) 𝕜) (κ : UnitaryMatrices n 𝕜) (c : ℂ), b.val.BlockTriangular id ∧ R (.inl κ) c ∧ g = b * κ.1) : Thin a R := by
  intro x m ne
  obtain ⟨B, hB, z⟩ := mo.back _ (mem x) fun q => ne (inj (q.trans (map_zero L).symm))
  have e (o u) : B (L (a o u)) = FlathDecomposition.act (.id _) o (B (L u)) := by
    rw [eqv]
    obtain κ | Y := o
    · exact (hB _ (mem u)).2.1 κ.1 κ.2
    · exact (hB _ (mem u)).2.2 Y
  have v (g) : ∃ C, ∀ u ∈ typed a R, B (L u) g = C * B (L u) 1 := by
    obtain ⟨b, κ, c, t, r, rfl⟩ := iw g
    refine ⟨_ * c, fun u q => ((hM (hB _ (mem u)).1).2.2 b κ t).trans ((congrArg _ ?_).trans (mul_assoc ..).symm)⟩
    have := e (.inl κ) u
    rw [q _ c r, map_smul, map_smul] at this
    exact (congrArg (B (L u)) (one_mul κ.1)).symm.trans (congrFun this 1).symm
  have o : B (L x) 1 ≠ 0 := fun q => z (funext fun g => by
    obtain ⟨C, h⟩ := v g
    rw [h x m, q, mul_zero, Pi.zero_apply])
  refine ⟨LinearMap.ker (B ∘ₗ L), fun p u q => (e p u).trans ?_, z, fun u q => ⟨B (L u) 1 / B (L x) 1, ?_⟩⟩
  · rw [show B (L u) = 0 from q]
    obtain κ | Y := p
    · rfl
    · exact funext fun _ => deriv_const ..
  · rw [LinearMap.mem_ker, map_sub, map_smul]
    funext g
    obtain ⟨C, h⟩ := v g
    show B (L u) g - _ * B (L x) g = 0
    rw [h x m, h u q]
    field_simp
    ring

theorem component {a : _ → End ℂ (Subquotient₂ W V)} (le : W ≤ V) (i : Induces W V (FlathDecomposition.act j) a) {c : IrreducibleGKModule 𝕜 n} (m : HasNonzeroGKModuleMap j W V c.N c.Q) :
    ∃ b : _ → End ℂ (Subquotient₂ c.N c.Q), FlathDecomposition.Simple b ∧ FlathDecomposition.Occurs b a := by
  obtain ⟨b, h⟩ := (FlathDecomposition.localInf 𝕜 n).1 c.N c.Q ⟨c.irr.2.1, c.smooth⟩ c.irr.1 c.irr.2.2.1.le
  exact ⟨b, ((FlathDecomposition.localInf 𝕜 n).2 c b h).1, (FlathDecomposition.liftMaps 𝕜 n H j W V c.N c.Q a b le c.irr.2.2.1.le i h).1 m⟩

omit [Group H] in
theorem exists_lift (o : W = ⊥) : ∃ L : Subquotient₂ W V →ₗ[ℂ] H → ℂ, Function.Injective L ∧ ∀ f : V, L (Submodule.mkQ _ f) = f.1 := by
  subst o
  exact ⟨Submodule.liftQ _ V.subtype fun _ => id, LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun _ => id), fun _ => rfl⟩
end

variable {F : Type} [Field F] [NumberField F]

def type (k : RealPlace F → ℤ) : ∀ p, Op (F := F) 2 p → ℂ → Prop
  | .inl _ => fun _ _ => False
  | .inr (.inl w) => fun o c => ∃ θ, o = .inl ⟨rot θ, rot_mem θ⟩ ∧ c = exp (k w * θ * I)
  | .inr (.inr _) => fun o c => ∃ κ, o = .inl κ ∧ c = 1

theorem weighted {k : RealPlace F → ℤ} {φ : G F 2 → ℂ} (h : Weighted k φ) : ∀ p o c, type k p o c → globalOperatorAction p o φ = c • φ := by
  rintro (v | w | w) o c r
  · exact r.elim
  · obtain ⟨θ, rfl, rfl⟩ := r
    exact h.1 w θ
  · obtain ⟨κ, rfl, rfl⟩ := r
    exact (funext (h.2.1 w κ.1 κ.2)).trans (one_smul ..).symm
end Line
open Line

theorem s_line (b : St_basic) (_s : St_spectral) : St_line := by
  intro F _ _ π u k φ m ψ m' ne h h'
  obtain ⟨a, ind, J⟩ := FlathDecomposition.asGlobal FlathDecomposition.restrict FlathDecomposition.generate F 2 π
  obtain ⟨-, ⟨c, -, re, co⟩, -⟩ := (FlathDecomposition.result.2 F).1 2 π
  obtain ⟨L, inj, hL⟩ := exists_lift (V := π.V) u.1.2.1
  have mem (x) : L x ∈ π.V := by
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (hL f).symm ▸ f.2
  have eqv (p o x) : L (a p o x) = globalOperatorAction p o (L x) := by
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨_, e⟩ := ind p o f
    rw [e, hL, hL]
  have ty (x) (q : Weighted k (L x)) (p) : x ∈ typed (a p) (type k p) := fun o c r => inj (by rw [eqv, weighted q p o c r, map_smul])
  have := simple (R := type k) J (Set.finite_range Sum.inr) ?_ ((Submodule.span ℂ (Set.range fun y => rt (finiteAdelicInclusion y) φ)).comap L) (fun z => ne ?_) (fun p _ x q => ty x ?_ p) ?_
    (Submodule.mkQ _ ⟨ψ, m'⟩) fun p _ => ty _ ((hL _).symm ▸ h') p
  · rwa [Submodule.mem_comap, hL] at this
  · rintro _ ⟨w | w, rfl⟩
    · obtain ⟨⟨s, r⟩, -⟩ := pure u w.1.embedding
      obtain ⟨_, _, _, _, _, -, -, -, mo⟩ := atRe u w s r
      obtain ⟨d, si, oc⟩ := component π.irr.2.2.1.le (ind (.inr (.inl w))) (re w)
      refine Thin.projects (i := .inr (.inl w)) (thin inj mem (eqv (.inr (.inl w))) mo (fun _ => And.left) fun g => ?_) J si oc
      obtain ⟨t, θ, p, e⟩ := iwasawa_rot g
      exact ⟨t, ⟨_, rot_mem θ⟩, _, p, ⟨θ, rfl, rfl⟩, e⟩
    · obtain ⟨⟨s, r⟩, -⟩ := pure u w.1.embedding
      obtain ⟨_, _, _, -, mo⟩ := atCo u w s r
      obtain ⟨d, si, oc⟩ := component π.irr.2.2.1.le (ind (.inr (.inr w))) (co w)
      refine Thin.projects (i := .inr (.inr w)) (thin inj mem (eqv (.inr (.inr w))) mo subset_rfl fun g => ?_) J si oc
      obtain ⟨t, κ, q, p, e⟩ := iwasawa g
      exact ⟨t, ⟨κ, q⟩, 1, p, ⟨_, rfl, rfl⟩, e⟩
  · have e : Submodule.mkQ _ ⟨φ, m⟩ = (0 : Subquotient₂ π.W π.V) := z.le (by
      rw [Submodule.mem_comap, hL]
      exact Submodule.subset_span ⟨1, (congrArg (rt · φ) (map_one finiteAdelicInclusion)).trans (FlathDecomposition.Groups.rightTranslate_one₂ φ)⟩)
    exact (hL ⟨φ, m⟩).symm.trans ((congrArg L e).trans (map_zero L))
  · exact (Submodule.span_le (p := Join.weightSpace k)).2 (by
      rintro _ ⟨y, rfl⟩
      exact Join.weight_stable (b F 2 two_pos) h y) q
  · rintro (v | w) q o x hx
    · rw [Submodule.mem_comap, eqv]
      refine (Submodule.span_le (p := (Submodule.span ℂ (Set.range fun y => rt (finiteAdelicInclusion y) φ)).comap (LinearMap.funLeft ℂ ℂ (· * RamanujanSelberg.finitePlaceEmbedding v o)))).2 ?_ hx
      rintro _ ⟨y, rfl⟩
      refine Submodule.subset_span ⟨FlathDecomposition.Groups.finiteAdelicEmbedding v o * y, ?_⟩
      show rt (finiteAdelicInclusion _) φ = rt (RamanujanSelberg.finitePlaceEmbedding v o) (rt (finiteAdelicInclusion y) φ)
      rw [map_mul, FlathDecomposition.Groups.rightTranslate_mul, FlathDecomposition.Groups.adelicInclusion_finiteAdelicEmbedding v o]
    · exact (q ⟨w, rfl⟩).elim

end MainClauses.ArithmeticGeometry.Congruence
