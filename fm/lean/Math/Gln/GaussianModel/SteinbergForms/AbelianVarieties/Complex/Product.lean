import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Lattice
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroupLaw

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {V W U ι κ μ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U] [Fintype ι] [Fintype κ] [Fintype μ]
  {H : Matrix ι ι ℂ} {K K' : Matrix κ κ ℂ}

theorem herm_fromBlocks (x y) : herm (fromBlocks H 0 0 K) x y = herm H (x ∘ .inl) (y ∘ .inl) + herm K (x ∘ .inr) (y ∘ .inr) := by
  simp [herm, dotProduct, fromBlocks_mulVec]

namespace Torus
variable (A : Torus V ι) (B : Torus W κ) (C : Torus U μ)

theorem span_of_dense {s : Set (ι → ℂ)} (d : Dense s) : Submodule.span ℝ s = ⊤ :=
  top_unique fun z _ => closure_minimal Submodule.subset_span (Submodule.closed_of_finiteDimensional _) (d z)

def prod : Torus (V × W) (ι ⊕ κ) where
  emb := { toFun a := Sum.elim (A.emb a.1) (B.emb a.2), map_add' _ _ := by ext (_ | _) <;> simp, map_smul' _ _ := by ext (_ | _) <;> simp }
  finite := by have := A.finite; have := B.finite; infer_instance
  finrank_eq := by have := A.finite; have := B.finite; simp [A.finrank_eq, B.finrank_eq, mul_add]
  span_eq := span_of_dense (Homeomorph.sumArrowHomeomorphProdArrow.symm.surjective.denseRange.comp (A.denseRange_emb.prodMap B.denseRange_emb) (Homeomorph.continuous _))

@[simp] theorem prod_emb (a) : (A.prod B).emb a = Sum.elim (A.emb a.1) (B.emb a.2) := rfl

instance [a : A.HasCM] [b : B.HasCM] : (A.prod B).HasCM where
  exists_end := by
    obtain ⟨u, χ, e, i⟩ := a.1
    obtain ⟨v, ψ, f, j⟩ := b.1
    obtain ⟨k, n⟩ := ((Set.finite_range fun x : _ × _ => Sum.elim χ (star χ) x.1 - Sum.elim ψ (star ψ) x.2).preimage Nat.cast_injective.injOn).exists_notMem
    refine ⟨u.prodMap (v + k • .id), Sum.elim χ (ψ · + k), by simp [e, f, add_mul], ?_⟩
    convert (i.sumElim ((add_left_injective (k : ℂ)).comp j) fun x y e => n ⟨(x, y), sub_eq_of_eq_add' e⟩).comp (Equiv.sumSumSumComm ..).injective
    ext ((_ | _) | _ | _) <;> simp
  exists_class := by
    obtain ⟨H, d, p, r⟩ := a.2
    obtain ⟨K, e, q, s⟩ := b.2
    have h : (fromBlocks H 0 0 K).IsHermitian := p.1.fromBlocks (by simp) q.1
    refine ⟨_, d.fromBlocks e, posDef_of_herm h fun x n => ?_, h, fun a b => ?_⟩
    · rw [herm_fromBlocks, Complex.add_re]
      by_cases z : x ∘ .inl = 0
      · exact add_pos_of_nonneg_of_pos (re_herm_nonneg p _) (re_herm_pos q fun e => n (funext (Sum.rec (congrFun z) (congrFun e))))
      · exact add_pos_of_pos_of_nonneg (re_herm_pos p z) (re_herm_nonneg q _)
    · obtain ⟨⟨x, e⟩, y, f⟩ := And.intro (r.2 a.1 b.1) (s.2 a.2 b.2)
      exact ⟨x + y, by simp [← e, ← f, form, herm_fromBlocks]⟩

def scale (Ω : ι → ℂˣ) : Torus V ι where
  emb := { toFun a i := Ω i * A.emb a i, map_add' _ _ := by ext; simp [mul_add], map_smul' _ _ := by ext; simp }
  finite := A.finite
  finrank_eq := A.finrank_eq
  span_eq := span_of_dense (DenseRange.comp (g := fun (z : ι → ℂ) i => Ω i * z i)
    (Function.Surjective.denseRange fun z => ⟨fun i => (Ω i : ℂ)⁻¹ * z i, by simp⟩) A.denseRange_emb (by fun_prop))

@[simp] theorem scale_emb (Ω a i) : (A.scale Ω).emb a i = Ω i * A.emb a i := rfl

variable {A B} in
theorem Rational.pull (r : B.Rational K) {P : Matrix κ ι ℂ} {u : V → W} (h : ∀ a, B.emb (u a) = P *ᵥ A.emb a) : A.Rational (Pᴴ * K * P) :=
  ⟨isHermitian_conjTranspose_mul_mul P r.1, fun a b => by simpa only [form, herm_conj_mul, h] using r.2 (u a) (u b)⟩

instance [a : A.HasCM] (Ω) : (A.scale Ω).HasCM where
  exists_end := let ⟨u, χ, e, i⟩ := a.1; ⟨u, χ, by simp [e, mul_left_comm], i⟩
  exists_class := by
    classical
    obtain ⟨H, d, p, r⟩ := a.2
    refine ⟨_, fun i j n => ?_, p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ?_),
      r.pull (P := diagonal fun i => (Ω i : ℂ)⁻¹) (u := id) fun a => by ext; simp [mulVec_diagonal]⟩
    · simp [d n]
    · simp [Pi.isUnit_iff]

namespace Hom
open Classical

@[simps] protected def id : A.Hom A := ⟨.id, 1, by simp⟩
@[simps] def scalar (q : ℚ) : A.Hom A := ⟨q • .id, (q : Qbar) • 1, fun a => by ext; simp [smul_one_eq_diagonal, Rat.smul_def]⟩
@[simps] def fst : (A.prod B).Hom A := ⟨.fst .., fromCols 1 0, by simp [fromCols_map]⟩
@[simps] def snd : (A.prod B).Hom B := ⟨.snd .., fromCols 0 1, by simp [fromCols_map]⟩
@[simps] def inl : A.Hom (A.prod B) := ⟨.inl .., fromRows 1 0, by simp [fromRows_map]⟩
@[simps] def inr : B.Hom (A.prod B) := ⟨.inr .., fromRows 0 1, by simp [fromRows_map]⟩

variable {A B C}

@[simps] def comp (ψ : B.Hom C) (φ : A.Hom B) : A.Hom C := ⟨ψ.map ∘ₗ φ.map, ψ.mat * φ.mat, by simp [emb_map, Matrix.map_mul]⟩
@[simps] def add (φ ψ : A.Hom B) : A.Hom B := ⟨φ.map + ψ.map, φ.mat + ψ.mat, by simp [emb_map, Matrix.map_add, add_mulVec]⟩

@[ext] theorem ext {φ ψ : A.Hom B} (h : φ.map = ψ.map) : φ = ψ := by
  have : φ.mat = ψ.mat := Matrix.map_injective toC.injective (A.matrix_ext fun a => by simp only [← emb_map, h])
  cases φ; cases ψ; congr

theorem form_cls (φ : A.Hom B) (K a b) : A.form (φ.cls K) a b = B.form K (φ.map a) (φ.map b) := by simp only [form, cls, herm_conj_mul, emb_map]
theorem pull_apply (φ : A.Hom B) (F a) : φ.pull F a = (Germ.ofMatrix φ.mat).pull (F (φ.map a)) := ((Germ.ofMatrix φ.mat).pull_eq _).symm

end Hom
end Torus
end SteinbergForms.Abelian
