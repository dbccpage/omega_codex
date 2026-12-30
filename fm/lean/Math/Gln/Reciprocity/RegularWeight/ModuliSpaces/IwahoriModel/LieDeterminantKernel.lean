import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralEchelonForm
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂

def ColumnSpan {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Submodule R (Fin N → R) :=
  LinearMap.range (Matrix.mulVecLin A)

def DetCoker : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (N : ℕ)
  (A : Matrix (Fin N) (Fin N) R) (g : R),
  Nonempty (((Fin N → R) ⧸ ColumnSpan A) ≃ₗ[R] (Fin N → R ⧸ Ideal.span {g})) →
  ∃ u : Rˣ, A.det = u * g ^ N

def KerCot : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    Nonempty (((Fin c.D.N → c.𝒪) ⧸
        ColumnSpan (B.inc.mapMatrix (LinearMap.toMatrix e e' (Dφ.restrict hmap)))) ≃ₗ[c.𝒪]
      (Fin c.D.N → c.𝒪 ⧸ Ideal.span {(((((0 : c.𝒪) ::ₘ (F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x).map
        fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪)}))

theorem kerMono_of (dc : DetCoker) (kc : KerCot) : KerMono := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hiso⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨u, hu⟩ := dc c.𝒪 _ _ _ hiso
  refine ⟨x, u, hx, ?_⟩
  rw [← B.inc_val, RingHom.map_det]
  exact congrArg (fun a : c.𝒪 => (a : c.Ω)) hu

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open Matrix

theorem det_assoc_of_span {R : Type} [CommRing R] [IsDomain R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι R) (h1 : ∀ v, ∃ w, S *ᵥ v = T *ᵥ w) (h2 : ∀ v, ∃ w, T *ᵥ v = S *ᵥ w) :
    ∃ u : Rˣ, S.det = u * T.det := by
  choose f hf using h1
  choose g hg using h2
  let X : Matrix ι ι R := Matrix.of fun i j => f (Pi.single j 1) i
  let Y : Matrix ι ι R := Matrix.of fun i j => g (Pi.single j 1) i
  have hX : S = T * X := by
    ext i j
    have := congrFun (hf (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [this]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, X]
  have hY : T = S * Y := by
    ext i j
    have := congrFun (hg (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [this]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y]
  by_cases hS : S.det = 0
  · have hT : T.det = 0 := by rw [hY, Matrix.det_mul, hS, zero_mul]
    exact ⟨1, by rw [hS, hT, mul_zero]⟩
  · have hXY : Y.det * X.det = 1 := by
      apply mul_left_cancel₀ hS
      calc S.det * (Y.det * X.det) = (S * Y * X).det := by rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
        _ = S.det := by rw [← hY, ← hX]
        _ = S.det * 1 := (mul_one _).symm
    refine ⟨⟨X.det, Y.det, by rw [mul_comm, hXY], hXY⟩, ?_⟩
    rw [Units.val_mk, mul_comm, ← Matrix.det_mul, ← hX]

theorem detCoker_holds : DetCoker := by
  intro R _ _ _ N A g ⟨e⟩
  let I : Ideal R := Ideal.span {g}
  let qg : (Fin N → R) →ₗ[R] (Fin N → R ⧸ I) := LinearMap.pi fun i => I.mkQ ∘ₗ LinearMap.proj i
  have qg_ap : ∀ v i, qg v i = Submodule.Quotient.mk (v i) := fun _ _ => rfl
  have qg_surj : Function.Surjective qg := fun z =>
    ⟨fun i => (Submodule.mkQ_surjective I (z i)).choose,
      funext fun i => (Submodule.mkQ_surjective I (z i)).choose_spec⟩
  have qg_zero : ∀ y, qg y = 0 → ∃ w, y = g • w := by
    intro y h
    have hm : ∀ i, ∃ a, a * g = y i := fun i =>
      Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 (by rw [← qg_ap, h]; rfl))
    choose a ha using hm
    exact ⟨a, funext fun i => by simp [← ha i, mul_comm]⟩
  have qg_smul : ∀ w, qg (g • w) = 0 := by
    intro w; funext i
    rw [qg_ap]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))
  let qA := (ColumnSpan A).mkQ
  obtain ⟨F, hF⟩ := Module.projective_lifting_property qg (e.toLinearMap ∘ₗ qA) qg_surj
  obtain ⟨G, hG⟩ := Module.projective_lifting_property (e.toLinearMap ∘ₗ qA) qg
    (e.surjective.comp (Submodule.mkQ_surjective _))
  have hF' : ∀ x, qg (F x) = e (qA x) := fun x => LinearMap.congr_fun hF x
  have hG' : ∀ y, e (qA (G y)) = qg y := fun y => LinearMap.congr_fun hG y
  have hA : ∀ c, qA (A *ᵥ c) = 0 := fun c =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
  let Φ := LinearMap.toMatrix' F
  let Ψ := LinearMap.toMatrix' G
  have hΦ : ∀ x, Φ *ᵥ x = F x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hΨ : ∀ x, Ψ *ᵥ x = G x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  let S1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R := Matrix.fromBlocks A Ψ 0 1
  let S2 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R := Matrix.fromBlocks 1 0 Φ (g • 1)
  have d1 : S1.det = A.det := by simp [S1]
  have d2 : S2.det = g ^ N := by simp [S2, Matrix.det_fromBlocks_zero₁₂]
  have h1 : ∀ v, ∃ w, S1 *ᵥ v = S2 *ᵥ w := by
    intro v
    set c := v ∘ Sum.inl
    set y := v ∘ Sum.inr
    set x := A *ᵥ c + G y
    have hq : qg (y - F x) = 0 := by
      rw [map_sub, hF', map_add, hA, zero_add, hG', sub_self]
    obtain ⟨w, hw⟩ := qg_zero _ hq
    refine ⟨Sum.elim x w, ?_⟩
    simp only [S1, S2, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, hΦ, hΨ]
    rw [← (sub_eq_iff_eq_add').1 hw]
  have h2 : ∀ v, ∃ w, S2 *ᵥ v = S1 *ᵥ w := by
    intro v
    set x := v ∘ Sum.inl
    set w := v ∘ Sum.inr
    set y := F x + g • w
    have hq : qA (x - G y) = 0 := by
      apply e.injective
      rw [map_sub, map_sub, hG', ← hF', map_add, qg_smul, add_zero, sub_self, map_zero]
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
    refine ⟨Sum.elim c y, ?_⟩
    simp only [S1, S2, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, hΦ, hΨ]
    have hc' : A *ᵥ c = x - G y := hc
    rw [hc', sub_add_cancel]
  obtain ⟨u, hu⟩ := det_assoc_of_span S1 S2 h1 h2
  exact ⟨u, by rw [← d1, hu, d2]⟩

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂

def KerCotT : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    Nonempty (((Fin c.D.N → c.𝒪) ⧸
        ColumnSpan (Matrix.transpose (B.inc.mapMatrix (LinearMap.toMatrix e e' (Dφ.restrict hmap))))) ≃ₗ[c.𝒪]
      (Fin c.D.N → c.𝒪 ⧸ Ideal.span {(((((0 : c.𝒪) ::ₘ (F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x).map
        fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪)}))


theorem kerMono_of_T (kc : KerCotT) : KerMono := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hiso⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨u, hu⟩ := detCoker_holds c.𝒪 _ _ _ hiso
  refine ⟨x, u, hx, ?_⟩
  rw [Matrix.det_transpose] at hu
  rw [← B.inc_val, RingHom.map_det]
  exact congrArg (fun a : c.𝒪 => (a : c.Ω)) hu

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂ Matrix

theorem cokernel_baseChange {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    Nonempty ((S ⊗[R] ((Fin N → R) ⧸ ColumnSpan A)) ≃ₗ[S]
      ((Fin N → S) ⧸ ColumnSpan ((algebraMap R S).mapMatrix A))) := by
  let e1 := TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := R) S R S (ColumnSpan A)
  let e2 := TensorProduct.piScalarRight R S S (Fin N)
  have key : (LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor S S
      ((ColumnSpan A).subtype.restrictScalars R))).map (e2 : S ⊗[R] (Fin N → R) →ₗ[S] (Fin N → S)) =
      ColumnSpan ((algebraMap R S).mapMatrix A) := by
    apply le_antisymm
    · rintro _ ⟨t, ⟨u, rfl⟩, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | tmul s v =>
        obtain ⟨v, c, hc⟩ := v
        refine ⟨fun j => c j • s, ?_⟩
        funext i
        simp only [Matrix.mulVecLin_apply] at hc
        simp [e2, ← hc, Matrix.mulVec, dotProduct, Algebra.smul_def, Finset.sum_mul, mul_assoc]
    · rintro _ ⟨v, rfl⟩
      have hcol : ∀ j, (algebraMap R S).mapMatrix A *ᵥ Pi.single j 1 ∈
          (LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor S S
            ((ColumnSpan A).subtype.restrictScalars R))).map (e2 : S ⊗[R] (Fin N → R) →ₗ[S] (Fin N → S)) := by
        intro j
        refine ⟨(1 : S) ⊗ₜ (A *ᵥ Pi.single j 1),
          ⟨(1 : S) ⊗ₜ ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, by simp⟩, ?_⟩
        funext i
        simp [e2, Algebra.smul_def]
      have hv : (algebraMap R S).mapMatrix A *ᵥ v = ∑ j, v j • ((algebraMap R S).mapMatrix A *ᵥ Pi.single j 1) := by
        simp only [Matrix.mulVec_single_one]
        funext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      show (algebraMap R S).mapMatrix A *ᵥ v ∈ _
      rw [hv]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcol j)
  exact ⟨e1.trans (Submodule.Quotient.equiv _ _ e2 key)⟩

def KerCotB : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    (letI := B.inc.toAlgebra; Nonempty ((c.𝒪 ⊗[B.O] ((Fin c.D.N → B.O) ⧸
        ColumnSpan (LinearMap.toMatrix e e' (Dφ.restrict hmap)))) ≃ₗ[c.𝒪]
      (Fin c.D.N → c.𝒪 ⧸ Ideal.span {(((((0 : c.𝒪) ::ₘ (F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x).map
        fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪)})))

theorem kerCot_of_B (kc : KerCotB) : KerCot := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hiso⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  let _ := B.inc.toAlgebra
  obtain ⟨f⟩ := hiso
  obtain ⟨g⟩ := cokernel_baseChange (S := c.𝒪) (LinearMap.toMatrix e e' (Dφ.restrict hmap))
  exact ⟨x, hx, ⟨g.symm.trans f⟩⟩

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂

def KernelCotangentTranspose : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    (letI := B.inc.toAlgebra; Nonempty ((c.𝒪 ⊗[B.O] ((Fin c.D.N → B.O) ⧸
        ColumnSpan (Matrix.transpose (LinearMap.toMatrix e e' (Dφ.restrict hmap))))) ≃ₗ[c.𝒪]
      (Fin c.D.N → c.𝒪 ⧸ Ideal.span {(((((0 : c.𝒪) ::ₘ (F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x).map
        fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 : c.𝒪)})))


theorem kernel_cotangent_of_transpose (kc : KernelCotangentTranspose) : KerCotT := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hiso⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  let _ := B.inc.toAlgebra
  obtain ⟨f⟩ := hiso
  obtain ⟨g⟩ := cokernel_baseChange (S := c.𝒪) (Matrix.transpose (LinearMap.toMatrix e e' (Dφ.restrict hmap)))
  exact ⟨x, hx, ⟨g.symm.trans f⟩⟩

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.LieDeterminantCokernel
open IwahoriModel.IwahoriLevelModel₂

def polyWithZeroRoot {R : Type} [CommRing R] (s : Multiset R) : Polynomial R :=
  (((0 : R) ::ₘ s).map fun a => Polynomial.X - Polynomial.C a).prod

theorem polyWithZeroRoot_monic {R : Type} [CommRing R] (s : Multiset R) : (polyWithZeroRoot s).Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a

theorem polyWithZeroRoot_eval_zero {R : Type} [CommRing R] (s : Multiset R) : (polyWithZeroRoot s).eval 0 = 0 := by
  simp [polyWithZeroRoot]

theorem polyWithZeroRoot_eval2_zero {R : Type} [CommRing R] (s : Multiset R) : (polyWithZeroRoot s).eval₂ (RingHom.id R) 0 = 0 := by
  simpa [Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using polyWithZeroRoot_eval_zero s

def ZeroSectionCotangent (R : Type) [CommRing R] (f : Polynomial R) (h : f.eval₂ (RingHom.id R) 0 = 0) : Type := by
  letI := (AdjoinRoot.lift (RingHom.id R) 0 h).toAlgebra
  exact TensorProduct (AdjoinRoot f) R (KaehlerDifferential R (AdjoinRoot f))

instance zeroSectionCotangent_addCommGroup (R : Type) [CommRing R] (f : Polynomial R) (h : f.eval₂ (RingHom.id R) 0 = 0) :
    AddCommGroup (ZeroSectionCotangent R f h) := by
  letI := (AdjoinRoot.lift (RingHom.id R) 0 h).toAlgebra
  unfold ZeroSectionCotangent; infer_instance

instance omZ_mod (R : Type) [CommRing R] (f : Polynomial R) (h : f.eval₂ (RingHom.id R) 0 = 0) :
    Module R (ZeroSectionCotangent R f h) := by
  letI := (AdjoinRoot.lift (RingHom.id R) 0 h).toAlgebra
  unfold ZeroSectionCotangent; infer_instance

theorem zeroSectionCotangent_equiv_quotient (R : Type) [CommRing R] (f : Polynomial R) (hm : f.Monic) (h0 : f.eval 0 = 0)
    (h : f.eval₂ (RingHom.id R) 0 = 0) :
    Nonempty (ZeroSectionCotangent R f h ≃ₗ[R] (R ⧸ Ideal.span {f.derivative.eval 0})) :=
  IwahoriModel.IwahoriLevelModel₂.MonogenicCotangentSpace.omegaMono_holds R f hm h0

theorem pi_zeroSectionCotangent_equiv {R : Type} [CommRing R] (N : ℕ) (s : Multiset R) (X : Type) [AddCommGroup X] [Module R X]
    (f : X ≃ₗ[R] (Fin N → ZeroSectionCotangent R (polyWithZeroRoot s) (polyWithZeroRoot_eval2_zero s))) :
    Nonempty (X ≃ₗ[R] (Fin N → R ⧸ Ideal.span {(polyWithZeroRoot s).derivative.eval 0})) := by
  obtain ⟨w⟩ := zeroSectionCotangent_equiv_quotient R (polyWithZeroRoot s) (polyWithZeroRoot_monic s) (polyWithZeroRoot_eval_zero s) (polyWithZeroRoot_eval2_zero s)
  exact ⟨f.trans (LinearEquiv.piCongrRight fun _ => w)⟩

def KernelCotangentZeroSection : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    (letI := B.inc.toAlgebra; Nonempty ((c.𝒪 ⊗[B.O] ((Fin c.D.N → B.O) ⧸
        ColumnSpan (Matrix.transpose (LinearMap.toMatrix e e' (Dφ.restrict hmap))))) ≃ₗ[c.𝒪]
      (Fin c.D.N → ZeroSectionCotangent c.𝒪 (polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x)) (polyWithZeroRoot_eval2_zero _))))

theorem kernelCotangentTranspose_of_zeroSection (kc : KernelCotangentZeroSection) : KernelCotangentTranspose := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hiso⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨x, hx, ?_⟩
  let _ := B.inc.toAlgebra
  obtain ⟨f⟩ := hiso
  exact pi_zeroSectionCotangent_equiv _ _ _ f

end IwahoriModel.LieDeterminantCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open IwahoriModel.LieDeterminantCokernel

def MatrixKernelIn {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (Mod : Type) [AddCommGroup Mod]
    [Module R Mod] : Submodule R (Fin N → Mod) where
  carrier := {v | ∀ i, ∑ j, A i j • v j = 0}
  add_mem' := fun {a b} ha hb i => by simp only [Set.mem_ofPred_eq] at *; simp [smul_add, Finset.sum_add_distrib, ha i, hb i]
  zero_mem' := fun i => by simp
  smul_mem' := fun r v hv i => by
    simp only [Set.mem_ofPred_eq] at *
    simp only [Pi.smul_apply, smul_comm (A i _) r, ← Finset.smul_sum, hv i, smul_zero]

def MatrixKernelIn.map {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) {Mod Mod' : Type} [AddCommGroup Mod]
    [Module R Mod] [AddCommGroup Mod'] [Module R Mod'] (g : Mod →ₗ[R] Mod') (v : MatrixKernelIn A Mod) : MatrixKernelIn A Mod' :=
  ⟨fun j => g (v.1 j), fun i => by
    have := v.2 i
    simp only [← map_smul, ← map_sum] at *
    rw [show (∑ j, A i j • v.1 j) = 0 from this, map_zero]⟩

def NatKer {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (W : Type) [AddCommGroup W]
    [Module R W] : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], MatrixKernelIn A Mod ≃ₗ[R] (W →ₗ[R] Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (g : Mod →ₗ[R] Mod') (v : MatrixKernelIn A Mod), Φ Mod' (MatrixKernelIn.map A g v) = g ∘ₗ Φ Mod v

def CokernelYoneda : Prop := ∀ (R : Type) [CommRing R] (N : ℕ) (A : Matrix (Fin N) (Fin N) R) (W : Type) [AddCommGroup W]
  [Module R W], NatKer A W → Nonempty (((Fin N → R) ⧸ ColumnSpan A.transpose) ≃ₗ[R] W)

def InfKer : Prop := ∀ (R : Type) [CommRing R] (g g' : ℕ) (X : AbS R g) (Y : AbS R g') (d : X.Lie) (d' : Y.Lie)
  (φ : Hom X Y) (D : d.V →ₗ[R] d'.V), Lie.IsDifferentialOf d d' φ D →
  ∀ (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (h : I * I = ⊥),
    (∀ a : I ⊗[R] d.V, Hom.app φ _ (d.τ T I h a) = d'.τ T I h (D.lTensor I a)) ∧
    ∀ x : X.P T, P.map X (Ideal.Quotient.mkₐ R I) x = 0 → Hom.app φ _ x = 0 →
      ∃ a : I ⊗[R] d.V, d.τ T I h a = x ∧ D.lTensor I a = 0

def KerCotMod : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatKer (B.inc.mapMatrix (LinearMap.toMatrix e e' (Dφ.restrict hmap)))
      (Fin c.D.N → ZeroSectionCotangent c.𝒪 (polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x)) (polyWithZeroRoot_eval2_zero _))

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel
open IwahoriModel.IwahoriLevelModel₂ IwahoriModel.LieDeterminantCokernel

theorem lieDetKer_of_kerMono (pd : PolyDer) (km : KerMono) : LieDetKer := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, u, hx, hdet⟩ := km c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  rw [hdet]
  set G := F.filter fun y => 0 < zv c ν M (c.l.col y) with hG
  have h0 : (0 : c.𝒪) ∈ 0 ::ₘ G.val.map x := Multiset.mem_cons_self _ _
  have hne : (0 : c.𝒪) ∉ (0 ::ₘ G.val.map x).erase 0 := by
    rw [Multiset.erase_cons_head]
    intro hm
    obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 hm
    have hy' := Finset.mem_filter.1 hy
    exact (hx y hy'.1 hy'.2).1 hy0
  rw [additiveValuation_unit_mul_derivative_pow hν pd _ u _ h0 hne, Multiset.erase_cons_head, Multiset.map_map]
  congr 1
  have hs : ∀ y ∈ G, (fun a : c.𝒪 => ν a.1) (x y) = zv c ν M (c.l.col y) := by
    intro y hy
    have hy' := Finset.mem_filter.1 hy
    exact (hx y hy'.1 hy'.2).2
  rw [show (G.val.map ((fun a : c.𝒪 => ν a.1) ∘ x)).sum = ∑ y ∈ G, (fun a : c.𝒪 => ν a.1) (x y) from rfl,
    Finset.sum_congr rfl hs, hG]
  apply Finset.sum_filter_of_ne
  intro y _ hy
  exact lt_of_le_of_ne (zv_valuation_nonneg c ν M _) (Ne.symm hy)

theorem lieDetKer_of (pd : PolyDer) (dc : DetCoker) (kc : KerCot) : LieDetKer :=
  lieDetKer_of_kerMono pd (kerMono_of dc kc)

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel
open IwahoriModel.IwahoriLevelModel₂ IwahoriModel.LieDeterminantCokernel

theorem lieDetKer_of_kerCot (kc : KerCot) : LieDetKer :=
  lieDetKer_of polyDer_holds detCoker_holds kc

theorem lieDetKer_of_kerCotT (kc : KerCotT) : LieDetKer :=
  lieDetKer_of_kerMono polyDer_holds (kerMono_of_T kc)

theorem lieDetKer_of_kerCotB (kc : KerCotB) : LieDetKer :=
  lieDetKer_of_kerCot (kerCot_of_B kc)

theorem lieDetKer_of_kernelCotangentZeroSection (kc : KernelCotangentZeroSection) : LieDetKer :=
  lieDetKer_of_kerCotT (kernel_cotangent_of_transpose (kernelCotangentTranspose_of_zeroSection kc))

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open IwahoriModel.LieDeterminantCokernel

theorem kerCotT_of_mod (kc : KerCotMod) (cy : CokernelYoneda) : KerCotT := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨x, hx, ?_⟩
  obtain ⟨w⟩ := cy c.𝒪 _ _ _ hn
  exact pi_zeroSectionCotangent_equiv _ _ _ w

theorem lieDetKer_of_mod (kc : KerCotMod) (cy : CokernelYoneda) : LieDetKer :=
  IwahoriModel.lieDetKer_of_kerCotT (kerCotT_of_mod kc cy)

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂

section
variable {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)

def cokernelGenerators : Fin N → ((Fin N → R) ⧸ ColumnSpan A.transpose) := fun i => Submodule.Quotient.mk (Pi.single i 1)

theorem cokernelGenerators_mem : cokernelGenerators A ∈ MatrixKernelIn A ((Fin N → R) ⧸ ColumnSpan A.transpose) := by
  intro i
  have hs : ∑ j, A i j • (ColumnSpan A.transpose).mkQ (Pi.single j 1) =
      (ColumnSpan A.transpose).mkQ (∑ j, A i j • Pi.single j 1) := by
    rw [map_sum]; simp only [map_smul]
  show ∑ j, A i j • (ColumnSpan A.transpose).mkQ (Pi.single j 1) = 0
  rw [hs, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨Pi.single i 1, ?_⟩
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

def finLinearCombination₂ {W : Type} [AddCommGroup W] [Module R W] (t : Fin N → W) : (Fin N → R) →ₗ[R] W :=
  ∑ i, (LinearMap.proj i : (Fin N → R) →ₗ[R] R).smulRight (t i)

theorem finLinearCombination_apply₂ {W : Type} [AddCommGroup W] [Module R W] (t : Fin N → W) (r : Fin N → R) :
    finLinearCombination₂ t r = ∑ i, r i • t i := by
  simp [finLinearCombination₂]

def liftK {W : Type} [AddCommGroup W] [Module R W] (t : MatrixKernelIn A W) : ((Fin N → R) ⧸ ColumnSpan A.transpose) →ₗ[R] W :=
  (ColumnSpan A.transpose).liftQ (finLinearCombination₂ t.1) (by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, finLinearCombination_apply₂]
    calc ∑ i, (A.transpose.mulVecLin u) i • t.1 i = ∑ j, u j • ∑ i, A j i • t.1 i := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      _ = 0 := by simp [t.2 _])

theorem liftK_gen {W : Type} [AddCommGroup W] [Module R W] (t : MatrixKernelIn A W) (i : Fin N) :
    liftK A t (cokernelGenerators A i) = t.1 i := by
  simp [liftK, cokernelGenerators, finLinearCombination_apply₂, Pi.single_apply]

theorem cokernelYoneda_holds : CokernelYoneda := by
  intro R _ N A W _ _ hn
  obtain ⟨Φ, hΦ⟩ := hn
  let s : MatrixKernelIn A ((Fin N → R) ⧸ ColumnSpan A.transpose) := ⟨cokernelGenerators A, cokernelGenerators_mem A⟩
  let f : W →ₗ[R] ((Fin N → R) ⧸ ColumnSpan A.transpose) := Φ _ s
  let t : MatrixKernelIn A W := (Φ W).symm LinearMap.id
  let g := liftK A t
  have hgs : MatrixKernelIn.map A g s = t := by
    apply Subtype.ext; funext i; exact liftK_gen A t i
  have hgf : g ∘ₗ f = LinearMap.id := by
    rw [← hΦ _ W g s, hgs]; exact (Φ W).apply_symm_apply _
  have hft : MatrixKernelIn.map A f t = s := by
    apply (Φ _).injective
    rw [hΦ W _ f t, (Φ W).apply_symm_apply]; rfl
  have hfg : f ∘ₗ g = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    have h1 := congrArg (fun v : MatrixKernelIn A ((Fin N → R) ⧸ ColumnSpan A.transpose) => v.1 i) hft
    have h2 := liftK_gen A t i
    simp only [MatrixKernelIn.map] at h1
    simp only [cokernelGenerators] at h1 h2
    simp only [LinearMap.comp_apply, LinearMap.coe_single, Submodule.mkQ_apply, LinearMap.id_apply]
    rw [show g (Submodule.Quotient.mk (Pi.single i 1)) = t.1 i from h2]
    exact h1
  exact ⟨LinearEquiv.ofLinearMap g f hgf hfg⟩
end

section
theorem infKer_holds : InfKer := by
  intro R _ g g' X Y d d' φ D hD T _ _ I h
  have key : ∀ a : I ⊗[R] d.V, Hom.app φ _ (d.τ T I h a) = d'.τ T I h (D.lTensor I a) := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul i v => rw [LinearMap.lTensor_tmul]; exact hD T I h i v
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  refine ⟨key, fun x hx hφ => ?_⟩
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.1 ((d.range T I h x).2 hx)
  refine ⟨a, rfl, d'.inj T I h ?_⟩
  rw [← key, hφ, map_zero]

variable [Rank]

theorem kerCotT_of_kerCotMod (kc : KerCotMod) : KerCotT := kerCotT_of_mod kc cokernelYoneda_holds

theorem lieDetKer_of_kerCotMod (kc : KerCotMod) : LieDetKer := lieDetKer_of_mod kc cokernelYoneda_holds
end

section
variable {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)

theorem cokernel_hom_ext {W : Type} [AddCommGroup W] [Module R W] (f g : ((Fin N → R) ⧸ ColumnSpan A.transpose) →ₗ[R] W)
    (h : ∀ i, f (cokernelGenerators A i) = g (cokernelGenerators A i)) : f = g := by
  apply Submodule.linearMap_qext
  apply LinearMap.pi_ext'
  intro i
  apply LinearMap.ext_ring
  simpa [cokernelGenerators] using h i

def cokernelUniversalElement : MatrixKernelIn A ((Fin N → R) ⧸ ColumnSpan A.transpose) := ⟨cokernelGenerators A, cokernelGenerators_mem A⟩

theorem liftK_map {W : Type} [AddCommGroup W] [Module R W] (g : ((Fin N → R) ⧸ ColumnSpan A.transpose) →ₗ[R] W) :
    liftK A (MatrixKernelIn.map A g (cokernelUniversalElement A)) = g :=
  cokernel_hom_ext A _ _ fun i => by rw [liftK_gen]; rfl

theorem liftK_nat {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] (g : W →ₗ[R] W')
    (v : MatrixKernelIn A W) : liftK A (MatrixKernelIn.map A g v) = g ∘ₗ liftK A v :=
  cokernel_hom_ext A _ _ fun i => by rw [liftK_gen, LinearMap.comp_apply, liftK_gen]; rfl

theorem liftK_add {W : Type} [AddCommGroup W] [Module R W] (v v' : MatrixKernelIn A W) :
    liftK A (v + v') = liftK A v + liftK A v' :=
  cokernel_hom_ext A _ _ fun i => by rw [liftK_gen, LinearMap.add_apply, liftK_gen, liftK_gen]; rfl

theorem liftK_smul {W : Type} [AddCommGroup W] [Module R W] (r : R) (v : MatrixKernelIn A W) :
    liftK A (r • v) = r • liftK A v :=
  cokernel_hom_ext A _ _ fun i => by rw [liftK_gen, LinearMap.smul_apply, liftK_gen]; rfl

def cokernelHomEquiv (W : Type) [AddCommGroup W] [Module R W] :
    MatrixKernelIn A W ≃ₗ[R] (((Fin N → R) ⧸ ColumnSpan A.transpose) →ₗ[R] W) where
  toFun v := liftK A v
  map_add' := liftK_add A
  map_smul' := liftK_smul A
  invFun g := MatrixKernelIn.map A g (cokernelUniversalElement A)
  left_inv v := Subtype.ext (funext fun i => liftK_gen A v i)
  right_inv g := liftK_map A g

theorem natKer_of_equiv_cokernel (W : Type) [AddCommGroup W] [Module R W] (w : ((Fin N → R) ⧸ ColumnSpan A.transpose) ≃ₗ[R] W) :
    NatKer A W := by
  refine ⟨fun Mod _ _ => (cokernelHomEquiv A Mod).trans (LinearEquiv.arrowCongr w (LinearEquiv.refl R Mod)), ?_⟩
  intro Mod Mod' _ _ _ _ g v
  apply LinearMap.ext
  intro x
  simp only [LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, LinearMap.comp_apply]
  show liftK A (MatrixKernelIn.map A g v) _ = g (liftK A v _)
  rw [liftK_nat]; rfl

variable [Rank]

theorem kerCotMod_of_T (kc : KerCotT) : KerCotMod := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, ⟨w⟩⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨w'⟩ := zeroSectionCotangent_equiv_quotient c.𝒪 _ (polyWithZeroRoot_monic ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x))
    (polyWithZeroRoot_eval_zero _) (polyWithZeroRoot_eval2_zero _)
  exact ⟨x, hx, natKer_of_equiv_cokernel _ _ (w.trans (LinearEquiv.piCongrRight fun _ => w'.symm))⟩
end

end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂

section
def NatKerE {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (W : Type) [AddCommGroup W]
    [Module R W] : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], MatrixKernelIn A Mod ≃ (W →ₗ[R] Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (g : Mod →ₗ[R] Mod') (v : MatrixKernelIn A Mod), Φ Mod' (MatrixKernelIn.map A g v) = g ∘ₗ Φ Mod v

theorem nonempty_cokernel_equiv_of_natKerE {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (W : Type) [AddCommGroup W]
    [Module R W] (hn : NatKerE A W) : Nonempty (((Fin N → R) ⧸ ColumnSpan A.transpose) ≃ₗ[R] W) := by
  obtain ⟨Φ, hΦ⟩ := hn
  let f : W →ₗ[R] ((Fin N → R) ⧸ ColumnSpan A.transpose) := Φ _ (cokernelUniversalElement A)
  let t : MatrixKernelIn A W := (Φ W).symm LinearMap.id
  let g := liftK A t
  have hgs : MatrixKernelIn.map A g (cokernelUniversalElement A) = t := by
    apply Subtype.ext; funext i; exact liftK_gen A t i
  have hgf : g ∘ₗ f = LinearMap.id := by
    rw [← hΦ _ W g (cokernelUniversalElement A), hgs]; exact (Φ W).apply_symm_apply _
  have hft : MatrixKernelIn.map A f t = cokernelUniversalElement A := by
    apply (Φ _).injective
    rw [hΦ W _ f t, (Φ W).apply_symm_apply]; rfl
  have hfg : f ∘ₗ g = LinearMap.id := by
    refine cokernel_hom_ext A _ _ fun i => ?_
    have h1 := congrArg (fun v : MatrixKernelIn A ((Fin N → R) ⧸ ColumnSpan A.transpose) => v.1 i) hft
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [show g (cokernelGenerators A i) = t.1 i from liftK_gen A t i]
    exact h1
  exact ⟨LinearEquiv.ofLinearMap g f hgf hfg⟩

def restrictLinearAlong {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {Mod Mod' : Type} [AddCommGroup Mod] [Module R Mod]
    [AddCommGroup Mod'] [Module R Mod'] (g : Mod →ₗ[R] Mod') :
    letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι; Mod →ₗ[S] Mod' :=
  letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
  { toFun := g, map_add' := g.map_add, map_smul' := fun b m => g.map_smul (ι b) m }

abbrev TensorMapKernel {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {V V' : Type} [AddCommGroup V] [Module S V]
    [AddCommGroup V'] [Module S V'] (f : V →ₗ[S] V') (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Type :=
  letI := Module.compHom Mod ι
  ↥(LinearMap.ker (f.lTensor Mod))

def TensorMapKernel.map {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {V V' : Type} [AddCommGroup V] [Module S V]
    [AddCommGroup V'] [Module S V'] (f : V →ₗ[S] V') {Mod Mod' : Type} [AddCommGroup Mod] [Module R Mod]
    [AddCommGroup Mod'] [Module R Mod'] (g : Mod →ₗ[R] Mod') (a : TensorMapKernel ι f Mod) : TensorMapKernel ι f Mod' :=
  letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
  ⟨(restrictLinearAlong ι g).rTensor V a.1, by
    have h : f.lTensor Mod a.1 = 0 := a.2
    show f.lTensor Mod' ((restrictLinearAlong ι g).rTensor V a.1) = 0
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, h, map_zero]⟩

def NatTKer {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {V V' : Type} [AddCommGroup V] [Module S V]
    [AddCommGroup V'] [Module S V'] (f : V →ₗ[S] V') (W : Type) [AddCommGroup W] [Module R W] : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], TensorMapKernel ι f Mod ≃ (W →ₗ[R] Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (g : Mod →ₗ[R] Mod') (a : TensorMapKernel ι f Mod), Φ Mod' (TensorMapKernel.map ι f g a) = g ∘ₗ Φ Mod a

def TensorKernelMatrix : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (ι : S →+* R) (N : ℕ) (V V' : Type)
  [AddCommGroup V] [Module S V] [AddCommGroup V'] [Module S V'] (e : Module.Basis (Fin N) S V)
  (e' : Module.Basis (Fin N) S V') (f : V →ₗ[S] V'),
  ∃ Ψ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], MatrixKernelIn (ι.mapMatrix (LinearMap.toMatrix e e' f)) Mod ≃ TensorMapKernel ι f Mod,
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (g : Mod →ₗ[R] Mod') (v : MatrixKernelIn (ι.mapMatrix (LinearMap.toMatrix e e' f)) Mod),
      Ψ Mod' (MatrixKernelIn.map _ g v) = TensorMapKernel.map ι f g (Ψ Mod v)

theorem natKerE_of {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {N : ℕ} {V V' : Type} [AddCommGroup V]
    [Module S V] [AddCommGroup V'] [Module S V'] (e : Module.Basis (Fin N) S V) (e' : Module.Basis (Fin N) S V')
    (f : V →ₗ[S] V') (W : Type) [AddCommGroup W] [Module R W] (tk : TensorKernelMatrix) (hn : NatTKer ι f W) :
    NatKerE (ι.mapMatrix (LinearMap.toMatrix e e' f)) W := by
  obtain ⟨Ψ, hΨ⟩ := tk S R ι N V V' e e' f
  obtain ⟨Φ, hΦ⟩ := hn
  refine ⟨fun Mod _ _ => (Ψ Mod).trans (Φ Mod), ?_⟩
  intro Mod Mod' _ _ _ _ g v
  simp only [Equiv.trans_apply]
  rw [hΨ, hΦ]

variable [Rank]

def KernelCotangentTensor : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatTKer B.inc (Dφ.restrict hmap)
      (Fin c.D.N → ZeroSectionCotangent c.𝒪 (polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x)) (polyWithZeroRoot_eval2_zero _))

theorem kerCotT_pureTripleTensor (tk : TensorKernelMatrix) (kc : KernelCotangentTensor) : KerCotT := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨x, hx, ?_⟩
  obtain ⟨w⟩ := nonempty_cokernel_equiv_of_natKerE _ _ (natKerE_of B.inc e e' (Dφ.restrict hmap) _ tk hn)
  exact pi_zeroSectionCotangent_equiv _ _ _ w

theorem lieDetKer_pureTripleTensor (tk : TensorKernelMatrix) (kc : KernelCotangentTensor) : LieDetKer :=
  IwahoriModel.lieDetKer_of_kerCotT (kerCotT_pureTripleTensor tk kc)
end

section
section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {N : ℕ} {V : Type} [AddCommGroup V] [Module S V]
  (e : Module.Basis (Fin N) S V) (Mod : Type) [AddCommGroup Mod] [Module R Mod]

def tensorBasisCoordinates : letI := Module.compHom Mod ι; (Mod ⊗[S] V) ≃ₗ[S] (Fin N → Mod) :=
  letI := Module.compHom Mod ι
  (TensorProduct.congr (LinearEquiv.refl S Mod) e.equivFun).trans (TensorProduct.piScalarRight S S Mod (Fin N))

theorem tensorCoordinates_tmul (m : Mod) (v : V) :
    letI := Module.compHom Mod ι; tensorBasisCoordinates ι e Mod (m ⊗ₜ v) = fun i => ι (e.repr v i) • m := by
  letI := Module.compHom Mod ι
  funext i
  simp [tensorBasisCoordinates, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  rfl
end

theorem tensorCoordinates_lTensor {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {N : ℕ} {V V' : Type} [AddCommGroup V]
    [Module S V] [AddCommGroup V'] [Module S V'] (e : Module.Basis (Fin N) S V) (e' : Module.Basis (Fin N) S V')
    (f : V →ₗ[S] V') (Mod : Type) [AddCommGroup Mod] [Module R Mod] :
    letI := Module.compHom Mod ι
    ∀ a : Mod ⊗[S] V, tensorBasisCoordinates ι e' Mod (f.lTensor Mod a) =
      fun i => ∑ j, (ι.mapMatrix (LinearMap.toMatrix e e' f)) i j • tensorBasisCoordinates ι e Mod a j := by
  letI := Module.compHom Mod ι
  intro a
  induction a using TensorProduct.induction_on with
  | zero => funext i; simp
  | tmul m v =>
    rw [LinearMap.lTensor_tmul, tensorCoordinates_tmul, tensorCoordinates_tmul]
    funext i
    rw [← LinearMap.toMatrix_mulVec_repr e e' f]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_smul, mul_smul, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add]
    funext i
    simp [smul_add, Finset.sum_add_distrib]

theorem tensorCoordinates_naturality {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {N : ℕ} {V : Type} [AddCommGroup V]
    [Module S V] (e : Module.Basis (Fin N) S V) {Mod Mod' : Type} [AddCommGroup Mod] [Module R Mod]
    [AddCommGroup Mod'] [Module R Mod'] (g : Mod →ₗ[R] Mod') :
    letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
    ∀ a : Mod ⊗[S] V, tensorBasisCoordinates ι e Mod' ((restrictLinearAlong ι g).rTensor V a) = fun i => g (tensorBasisCoordinates ι e Mod a i) := by
  letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
  intro a
  induction a using TensorProduct.induction_on with
  | zero => funext i; simp
  | tmul m v =>
    rw [LinearMap.rTensor_tmul, tensorCoordinates_tmul, tensorCoordinates_tmul]
    funext i
    exact (g.map_smul _ _).symm
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    funext i
    simp

def matrixKerEquivTensorKer {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {N : ℕ} {V V' : Type} [AddCommGroup V]
    [Module S V] [AddCommGroup V'] [Module S V'] (e : Module.Basis (Fin N) S V) (e' : Module.Basis (Fin N) S V')
    (f : V →ₗ[S] V') (Mod : Type) [AddCommGroup Mod] [Module R Mod] :
    MatrixKernelIn (ι.mapMatrix (LinearMap.toMatrix e e' f)) Mod ≃ TensorMapKernel ι f Mod :=
  letI := Module.compHom Mod ι
  { toFun := fun v => ⟨(tensorBasisCoordinates ι e Mod).symm v.1, by
      show f.lTensor Mod _ = 0
      apply (tensorBasisCoordinates ι e' Mod).injective
      rw [tensorCoordinates_lTensor, map_zero, LinearEquiv.apply_symm_apply]
      funext i; exact v.2 i⟩
    invFun := fun a => ⟨tensorBasisCoordinates ι e Mod a.1, fun i => by
      have h : f.lTensor Mod a.1 = 0 := a.2
      have := congrFun (tensorCoordinates_lTensor ι e e' f Mod a.1) i
      rw [h, map_zero] at this
      exact this.symm⟩
    left_inv := fun v => Subtype.ext (LinearEquiv.apply_symm_apply _ _)
    right_inv := fun a => Subtype.ext (LinearEquiv.symm_apply_apply _ _) }

theorem tensorKernelMatrix_holds : TensorKernelMatrix := by
  intro S R _ _ ι N V V' _ _ _ _ e e' f
  refine ⟨fun Mod _ _ => matrixKerEquivTensorKer ι e e' f Mod, ?_⟩
  intro Mod Mod' _ _ _ _ g v
  letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
  apply Subtype.ext
  apply (tensorBasisCoordinates ι e Mod').injective
  show tensorBasisCoordinates ι e Mod' ((tensorBasisCoordinates ι e Mod').symm _) = tensorBasisCoordinates ι e Mod' ((restrictLinearAlong ι g).rTensor V ((tensorBasisCoordinates ι e Mod).symm v.1))
  rw [LinearEquiv.apply_symm_apply, tensorCoordinates_naturality, LinearEquiv.apply_symm_apply]
  rfl

variable [Rank]

theorem kerCotT_of_kernelCotangentTensor (kc : KernelCotangentTensor) : KerCotT := kerCotT_pureTripleTensor tensorKernelMatrix_holds kc

theorem lieDetKer_of_kernelCotangentTensor (kc : KernelCotangentTensor) : LieDetKer := lieDetKer_pureTripleTensor tensorKernelMatrix_holds kc
end

end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂

section
abbrev Tors {R : Type} [CommRing R] (g : R) (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Type :=
  {m : Mod // g • m = 0}

def Tors.map {R : Type} [CommRing R] (g : R) {Mod Mod' : Type} [AddCommGroup Mod] [Module R Mod]
    [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod') (m : Tors g Mod) : Tors g Mod' :=
  ⟨h m.1, by rw [← map_smul, m.2, map_zero]⟩

section
variable {R : Type} [CommRing R] (g : R) {N : ℕ}

theorem one_tors : g • (1 : R ⧸ Ideal.span {g}) = 0 := by
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem gen_tors (i : Fin N) : g • (Pi.single i 1 : Fin N → R ⧸ Ideal.span {g}) = 0 := by
  funext j
  by_cases h : j = i
  · subst h; simp [one_tors]
  · simp [Pi.single_eq_of_ne h]

theorem single_mk (i : Fin N) (r : R) :
    (Pi.single i (Ideal.Quotient.mk (Ideal.span {g}) r) : Fin N → R ⧸ Ideal.span {g}) = r • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [Algebra.smul_def]
  · simp [Pi.single_eq_of_ne h]

def quotientLiftOfTorsion (Mod : Type) [AddCommGroup Mod] [Module R Mod] (m : Tors g Mod) : (R ⧸ Ideal.span {g}) →ₗ[R] Mod :=
  (Ideal.span {g}).liftQ (LinearMap.toSpanSingleton R Mod m.1) (by
    intro r hr
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp [mul_smul, m.2])

theorem quotientLiftOfTorsion_mk (Mod : Type) [AddCommGroup Mod] [Module R Mod] (m : Tors g Mod) (r : R) :
    quotientLiftOfTorsion g Mod m (Ideal.Quotient.mk _ r) = r • m.1 := by
  simp [quotientLiftOfTorsion]; rfl

def torRep (Mod : Type) [AddCommGroup Mod] [Module R Mod] :
    ((Fin N → R ⧸ Ideal.span {g}) →ₗ[R] Mod) ≃ (Fin N → Tors g Mod) where
  toFun h := fun i => ⟨h (Pi.single i 1), by rw [← map_smul, gen_tors, map_zero]⟩
  invFun t := ∑ i, (quotientLiftOfTorsion g Mod (t i)).comp (LinearMap.proj i)
  left_inv h := by
    apply LinearMap.pi_ext
    intro i q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, quotientLiftOfTorsion_mk, single_mk, map_smul]
    · intro j _ hj; rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero]
    · simp
  right_inv t := by
    funext i
    apply Subtype.ext
    show (∑ j, (quotientLiftOfTorsion g Mod (t j)).comp (LinearMap.proj j)) (Pi.single i 1) = (t i).1
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
        show (1 : R ⧸ Ideal.span {g}) = Ideal.Quotient.mk _ 1 from rfl, quotientLiftOfTorsion_mk, one_smul]
    · intro j _ hj; rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero]
    · simp

theorem torRep_nat {Mod Mod' : Type} [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
    (h : Mod →ₗ[R] Mod') (k : (Fin N → R ⧸ Ideal.span {g}) →ₗ[R] Mod) :
    torRep g Mod' (h ∘ₗ k) = fun i => Tors.map g h (torRep g Mod k i) := rfl
end

def NatFirst {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {V V' : Type} [AddCommGroup V] [Module S V]
    [AddCommGroup V'] [Module S V'] (f : V →ₗ[S] V') (N : ℕ) (g : R) : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], TensorMapKernel ι f Mod ≃ (Fin N → Tors g Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (h : Mod →ₗ[R] Mod') (a : TensorMapKernel ι f Mod), Φ Mod' (TensorMapKernel.map ι f h a) = fun i => Tors.map g h (Φ Mod a i)

theorem torRep_symm_nat {R : Type} [CommRing R] (g : R) {N : ℕ} {Mod Mod' : Type} [AddCommGroup Mod]
    [Module R Mod] [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod') (t : Fin N → Tors g Mod) :
    (torRep g Mod').symm (fun i => Tors.map g h (t i)) = h ∘ₗ (torRep g Mod).symm t := by
  apply (torRep g Mod').injective
  rw [Equiv.apply_symm_apply, torRep_nat, Equiv.apply_symm_apply]

theorem natTKer_of_first {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {V V' : Type} [AddCommGroup V]
    [Module S V] [AddCommGroup V'] [Module S V'] (f : V →ₗ[S] V') (N : ℕ) (g : R) (W : Type) [AddCommGroup W]
    [Module R W] (w : W ≃ₗ[R] (Fin N → R ⧸ Ideal.span {g})) (hn : NatFirst ι f N g) : NatTKer ι f W := by
  obtain ⟨Φ, hΦ⟩ := hn
  refine ⟨fun Mod _ _ => (Φ Mod).trans ((torRep g Mod).symm.trans
    (LinearEquiv.arrowCongr w.symm (LinearEquiv.refl R Mod)).toEquiv), ?_⟩
  intro Mod Mod' _ _ _ _ h a
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  rw [hΦ, torRep_symm_nat]
  apply LinearMap.ext
  intro y
  simp [LinearEquiv.arrowCongr_apply]

variable [Rank]

def KerCotFirst : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatFirst B.inc (Dφ.restrict hmap) c.D.N
      ((polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x)).derivative.eval 0)

theorem kernelCotangentTensor_of_first (kc : KerCotFirst) : KernelCotangentTensor := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := kc c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨w'⟩ := zeroSectionCotangent_equiv_quotient c.𝒪 _ (polyWithZeroRoot_monic ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x))
    (polyWithZeroRoot_eval_zero _) (polyWithZeroRoot_eval2_zero _)
  exact ⟨x, hx, natTKer_of_first _ _ _ _ _ (LinearEquiv.piCongrRight fun _ => w') hn⟩

theorem kerCotT_of_first (kc : KerCotFirst) : KerCotT := kerCotT_of_kernelCotangentTensor (kernelCotangentTensor_of_first kc)

theorem lieDetKer_of_first (kc : KerCotFirst) : LieDetKer := lieDetKer_of_kernelCotangentTensor (kernelCotangentTensor_of_first kc)
end

end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {V V' : Type} [AddCommGroup V] [Module S V]
  [AddCommGroup V'] [Module S V'] (f : V →ₗ[S] V') (A : Module.End S V) (c0 : S)

abbrev PlusKer (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Type :=
  letI := Module.compHom Mod ι
  ↥(LinearMap.ker (f.lTensor Mod) ⊓ LinearMap.ker ((A - c0 • (1 : Module.End S V)).lTensor Mod))

def NatPlus (N : ℕ) (g : R) : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], PlusKer ι f A c0 Mod ≃ (Fin N → Tors g Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (h : Mod →ₗ[R] Mod') (a : PlusKer ι f A c0 Mod) (b : PlusKer ι f A c0 Mod'),
      (letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι; b.1 = (restrictLinearAlong ι h).rTensor V a.1) →
      Φ Mod' b = fun i => Tors.map g h (Φ Mod a i)

theorem natFirst_of_plus (E : SimpleEigenData (S := S) V) (E' : SimpleEigenData (S := S) V') (hmap : ∀ x ∈ E.P, f x ∈ E'.P) (N : ℕ)
    (g : R) (hn : NatPlus ι f E.A E.c0 N g) : NatFirst ι (f.restrict hmap) N g := by
  obtain ⟨Φ, hΦ⟩ := hn
  refine ⟨fun Mod _ _ => letI := Module.compHom Mod ι; (E.kerEquiv Mod E' f hmap).toEquiv.trans (Φ Mod), ?_⟩
  intro Mod Mod' _ _ _ _ h a
  letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  apply hΦ
  show E.P.subtype.lTensor Mod' ((restrictLinearAlong ι h).rTensor E.P a.1) = (restrictLinearAlong ι h).rTensor V (E.P.subtype.lTensor Mod a.1)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
open Polynomial
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂

def PlusEig : Prop := ∀ (c : Ctx) (B : c.B) (p : c.P) (M : c.M B p) (d : M.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V),
  (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) →
  ∃ q : B.O[X], aeval (Dv c.D.a) ((X - C (B.s₀ (c.D.τ c.D.a))) * q) = 0 ∧ IsUnit (q.eval (B.s₀ (c.D.τ c.D.a)))

def KerCotPlus : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatPlus B.inc Dφ (Dv c.D.a) (B.s₀ (c.D.τ c.D.a)) c.D.N
      ((polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x)).derivative.eval 0)

theorem kerCotFirst_of_plus (pe : PlusEig) (kp : KerCotPlus) : KerCotFirst := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := kp c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨q, hq, hu⟩ := pe c B p M d Dv h1
  obtain ⟨q', hq', hu'⟩ := pe c B p' M' d' Dv' h2
  exact ⟨x, hx, natFirst_of_plus B.inc Dφ ⟨Dv c.D.a, _, q, hq, hu⟩ ⟨Dv' c.D.a, _, q', hq', hu'⟩ hmap _ _ hn⟩

theorem lieDetKer_of_plus (pe : PlusEig) (kp : KerCotPlus) : LieDetKer :=
  lieDetKer_of_first (kerCotFirst_of_plus pe kp)
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical
open Polynomial
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ NumberField

theorem unit_of_notMem (c : Ctx) (B : c.B) (x : 𝓞 c.k) (hx : x ∉ c.w.asIdeal) : IsUnit (B.s₀ x) := by
  have hP : (IsLocalRing.maximalIdeal c.𝒪).comap c.s = c.w.asIdeal := by
    symm
    apply Ideal.IsMaximal.eq_of_le c.w.isMaximal
    · intro h
      have h1 : (1 : 𝓞 c.k) ∈ (IsLocalRing.maximalIdeal c.𝒪).comap c.s := h ▸ Submodule.mem_top
      simp at h1
    · intro y hy; exact c.ov y hy
  have hs : IsUnit (c.s x) := by
    by_contra h
    exact hx (by rw [← hP, Ideal.mem_comap]; exact (IsLocalRing.mem_maximalIdeal _).2 h)
  have : c.s x = B.inc (B.s₀ x) := (RingHom.congr_fun B.s_eq x).symm
  rw [this] at hs
  exact isUnit_of_map_unit B.inc _ hs

theorem a_quad (c : Ctx) : ((c.D.a : c.D.O)) ^ 2 - (c.D.t₀ : c.D.O) * c.D.a + (c.D.m₀ : c.D.O) = 0 := by
  have hc : ∀ g : c.D.O, g * (c.D.a : c.D.O) = c.D.a * g := fun g => (Subring.mem_center_iff.1 c.D.a.2 g)
  rw [← c.D.a_tr, ← c.D.a_mul_star, add_mul, hc (star (c.D.a : c.D.O)), pow_two]
  abel

theorem plusEig_holds : PlusEig := by
  intro c B p M d Dv _
  refine ⟨X - C (B.s₀ (c.D.τ c.D.a')), ?_, ?_⟩
  · have e1 : B.s₀ (c.D.τ c.D.a) + B.s₀ (c.D.τ c.D.a') = (c.D.t₀ : B.O) := by
      rw [← map_add, ← map_add, UnitaryShimuraModels.Dat.a', add_sub_cancel, map_intCast, map_intCast]
    have e2 : B.s₀ (c.D.τ c.D.a) * B.s₀ (c.D.τ c.D.a') = (c.D.m₀ : B.O) := by
      have : c.D.a * c.D.a' = (c.D.m₀ : c.D.Z) := by
        apply Subtype.ext
        simp only [UnitaryShimuraModels.Dat.a', Subring.coe_mul]
        push_cast
        rw [← c.D.a_mul_star]
        congr 1
        rw [← c.D.a_tr]; abel
      rw [← map_mul, ← map_mul, this, map_intCast, map_intCast]
    have hp : (X - C (B.s₀ (c.D.τ c.D.a))) * (X - C (B.s₀ (c.D.τ c.D.a'))) =
        X ^ 2 - C (c.D.t₀ : B.O) * X + C (c.D.m₀ : B.O) := by
      rw [← e1, ← e2, C_add, C_mul]; ring
    rw [hp]
    have h0 := congrArg Dv (a_quad c)
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] at h0
    simpa [map_intCast] using h0
  · simp only [eval_sub, eval_X, eval_C]
    rw [← map_sub]
    exact unit_of_notMem c B c.D.dis c.l.dis_notMem

theorem kerCotFirst_of_plus' (kp : KerCotPlus) : KerCotFirst := kerCotFirst_of_plus plusEig_holds kp

theorem lieDetKer_of_plus' (kp : KerCotPlus) : LieDetKer := lieDetKer_of_plus plusEig_holds kp
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
