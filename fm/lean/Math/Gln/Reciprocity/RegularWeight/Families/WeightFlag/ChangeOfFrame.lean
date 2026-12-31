import Gln.Reciprocity.RegularWeight.Families.WeightFlag.CoordinateDerivatives
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.Families.Classicality.ZeroFormQuotient
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Reciprocity.RegularWeight.Families.WeightFlag.WeightBasis
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem polynomialMulMatrix_row_finite (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (J : CosetMonomialIndex L s S × κ') :
    {Lk | polynomialMulMatrix qU J Lk ≠ 0}.Finite :=
  (polynomialMulMatrixRowSupport qU J).finite_toSet.subset fun Lk h => by
    by_contra h'
    exact h (polynomialMulMatrix_eq_zero_of_notMem qU J Lk h')

open Classical in
theorem polynomialMulMatrix_mul_eq_one (hid : ∀ c : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * cosetMonomialValue L s S B l p) 0) → c = 0)
    (U : Pt L s S → Matrix κ κ' B) (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B)
    (hU : ∀ p k k', U p k k' = MvPolynomial.eval (pointCoords p) (qU p.1 k k'))
    (V : Pt L s S → Matrix κ' κ B) (qV : Cos L s → κ' → κ → MvPolynomial (PositiveRootVariables L S) B)
    (hV : ∀ p k k', V p k k' = MvPolynomial.eval (pointCoords p) (qV p.1 k k')) (hVU : ∀ p, V p * U p = 1)
    (J J' : CosetMonomialIndex L s S × κ') :
    adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun Lk => polynomialMulMatrix qU J Lk * polynomialMulMatrix qV Lk J') = if J' = J then 1 else 0 := by
  set I := Ideal.span {algebraMap A B ϖ}
  obtain ⟨j, k'⟩ := J
  have h1 := rows_comp ϖ (cosetMonomialValue L s S B) id (rows_polynomialMulMatrix ϖ U qU hU j k') (polynomialMulMatrix qV) (fun p k'' k => V p k'' k)
    (fun p Lk k'' => isLimSum_polynomialMulMatrix I V qV hV Lk.1 Lk.2 k'' p)
    (null_comp I (isNull_polynomialMulMatrix I qU (j, k')) (polynomialMulMatrix qV) fun x => polynomialMulMatrix_row_finite qV x)
  have h2 : Rows ϖ (cosetMonomialValue L s S B) (fun p k'' => ∑ k, V p k'' k * (U (id p) k k' * cosetMonomialValue L s S B j (id p)))
      (fun J' : CosetMonomialIndex L s S × κ' => if J' = (j, k') then (1 : B) else 0) := by
    refine ⟨IsNull.of_support {(j, k')} fun J' h => ?_, fun p k'' => ?_⟩
    · rw [if_neg fun e => h (Finset.mem_singleton.2 e)]
    · have e : ∑ k, V p k'' k * (U (id p) k k' * cosetMonomialValue L s S B j (id p)) = (V p * U p) k'' k' * cosetMonomialValue L s S B j p := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [id]; ring
      beta_reduce
      rw [e, hVU, Matrix.one_apply]
      refine MonomialIdentityTheorem.lim_congr (isLimSum_of_support {j} fun l hl => ?_) (fun _ => rfl) ?_
      · rw [if_neg fun e => hl (Finset.mem_singleton.2 (Prod.ext_iff.1 e).1), zero_mul]
      · simp [Prod.ext_iff]
  have := congrFun (MonomialIdentityTheorem.rows_unique ϖ (cosetMonomialValue L s S B) hid h1 h2) J'
  rw [this]
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {B : Type} [CommRing B] (I : Ideal B) [IsAdicComplete I B]

theorem swap_comp {X Y : Type} {D : X → B} (hD : IsNull I D) (H : X → Y → B) (μ : Y → B)
    (hH : ∀ i, IsNull I (fun l => H i l * μ l)) :
    adicSum₂ I (fun i => D i * adicSum₂ I (fun l => H i l * μ l)) =
      adicSum₂ I (fun l => adicSum₂ I (fun i => D i * H i l) * μ l) := by
  have h2 : IsNull I (fun q : X × Y => D q.1 * (H q.1 q.2 * μ q.2)) := PhiModuleTheory.D.NullFamilyProducts.prod_null I hD hH
  calc adicSum₂ I (fun i => D i * adicSum₂ I (fun l => H i l * μ l))
      = adicSum₂ I (fun i => adicSum₂ I (fun l => D i * (H i l * μ l))) :=
        congrArg _ (funext fun i => (nsum_mul_left_of_isNull (hH i) (D i)).symm)
    _ = adicSum₂ I (fun l => adicSum₂ I (fun i => D i * (H i l * μ l))) := by
        rw [PhiModuleTheory.D.NullFamilyProducts.nsum_nsum_rows_eq I h2, PhiModuleTheory.D.NullFamilyProducts.nsum_nsum_cols_eq I h2]
    _ = adicSum₂ I (fun l => adicSum₂ I (fun i => D i * H i l) * μ l) := congrArg _ (funext fun l => by
        rw [← adicSum_mul_right₂ I (PhiModuleTheory.D.NullFamilyProducts.null_mul_right I hD _)]
        exact congrArg _ (funext fun i => by ring))

theorem nsum_ite_eq_mul {X : Type} [DecidableEq X] (μ : X → B) (x : X) :
    adicSum₂ I (fun y => (if y = x then (1 : B) else 0) * μ y) = μ x := by
  rw [nsum_eq_sum_of_support_subset {x} fun y hy => by rw [if_neg fun e => hy (Finset.mem_singleton.2 e), zero_mul]]
  simp
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  (I : Ideal B) [IsAdicComplete I B] {κ κ' : Type} [Fintype κ] [Fintype κ']

def newFrameCoordinates (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) : (CosetMonomialIndex L s S × κ → B) →ₗ[A] (CosetMonomialIndex L s S × κ' → B) where
  toFun μ J := adicSum₂ I (fun Lk => polynomialMulMatrix qU J Lk * μ Lk)
  map_add' μ μ' := funext fun J => by
    simp only [Pi.add_apply, mul_add]
    exact nsum_add_of_isNull (isNull_polynomialMulMatrix_mul I qU J μ) (isNull_polynomialMulMatrix_mul I qU J μ')
  map_smul' a μ := funext fun J => by
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
    rw [← nsum_mul_left_of_isNull (isNull_polynomialMulMatrix_mul I qU J μ)]
    exact congrArg _ (funext fun Lk => by ring)

open Classical in
theorem frm_left (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B)
    (qV : Cos L s → κ' → κ → MvPolynomial (PositiveRootVariables L S) B)
    (hVU : ∀ Lk Lk', adicSum₂ I (fun J => polynomialMulMatrix qV Lk J * polynomialMulMatrix qU J Lk') = if Lk' = Lk then 1 else 0)
    (μ : CosetMonomialIndex L s S × κ → B) : newFrameCoordinates (A := A) I qV (newFrameCoordinates (A := A) I qU μ) = μ := funext fun Lk => by
  change adicSum₂ I (fun J => polynomialMulMatrix qV Lk J * adicSum₂ I (fun Lk' => polynomialMulMatrix qU J Lk' * μ Lk')) = μ Lk
  rw [swap_comp I (isNull_polynomialMulMatrix I qV Lk) (polynomialMulMatrix qU) μ (fun J => isNull_polynomialMulMatrix_mul I qU J μ)]
  simp only [hVU]
  exact nsum_ite_eq_mul I μ Lk

open Classical in
def frmEq (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (qV : Cos L s → κ' → κ → MvPolynomial (PositiveRootVariables L S) B)
    (hUV : ∀ J J', adicSum₂ I (fun Lk => polynomialMulMatrix qU J Lk * polynomialMulMatrix qV Lk J') = if J' = J then 1 else 0)
    (hVU : ∀ Lk Lk', adicSum₂ I (fun J => polynomialMulMatrix qV Lk J * polynomialMulMatrix qU J Lk') = if Lk' = Lk then 1 else 0) :
    (CosetMonomialIndex L s S × κ → B) ≃ₗ[A] (CosetMonomialIndex L s S × κ' → B) :=
  LinearEquiv.ofLinear (newFrameCoordinates I qU) (newFrameCoordinates I qV) (LinearMap.ext fun ν => frm_left I qV qU hUV ν)
    (LinearMap.ext fun μ => frm_left I qU qV hVU μ)

open Classical in
theorem frm_apply (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B)
    (qV : Cos L s → κ' → κ → MvPolynomial (PositiveRootVariables L S) B) hUV hVU (μ : CosetMonomialIndex L s S × κ → B) (J : CosetMonomialIndex L s S × κ') :
    frmEq (A := A) I qU qV hUV hVU μ J = adicSum₂ I (fun Lk => polynomialMulMatrix qU J Lk * μ Lk) := rfl

open Classical in
theorem frm_symm_apply (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B)
    (qV : Cos L s → κ' → κ → MvPolynomial (PositiveRootVariables L S) B) hUV hVU (ν : CosetMonomialIndex L s S × κ' → B) (Lk : CosetMonomialIndex L s S × κ) :
    (frmEq (A := A) I qU qV hUV hVU).symm ν Lk = adicSum₂ I (fun J => polynomialMulMatrix qV Lk J * ν J) := rfl
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

section
variable {B : Type} [CommRing B] (I : Ideal B) [IsAdicComplete I B]

theorem nsum_eq_zero_of_forall_eq_zero₂ {X : Type} {g : X → B} (h : ∀ x, g x = 0) : adicSum₂ I g = 0 := by
  rw [nsum_eq_sum_of_support_subset (∅ : Finset X) fun x _ => h x, Finset.sum_empty]

variable {X β' : Type} [Fintype β'] {n : ℕ} (T : X × (Fin n × β') → X × (Fin n × β') → B)
  (htri : ∀ J J', J'.2.1 < J.2.1 → T J J' = 0)
include htri

theorem blk_stab (ν : X × (Fin n × β') → B) (r : ℕ) (hν : ∀ J', r ≤ (J'.2.1 : ℕ) → ν J' = 0)
    (J : X × (Fin n × β')) (hJ : r ≤ (J.2.1 : ℕ)) : adicSum₂ I (fun J' => T J J' * ν J') = 0 := by
  refine nsum_eq_zero_of_forall_eq_zero₂ I fun J' => ?_
  by_cases hlt : J'.2.1 < J.2.1
  · rw [htri J J' hlt, zero_mul]
  · rw [hν J' (hJ.trans (Fin.not_lt.1 hlt)), mul_zero]

theorem blk_diag (r : Fin n) (Kd : X × β' → X × β' → B)
    (hdiag : ∀ j b l b', T (j, (r, b)) (l, (r, b')) = Kd (j, b) (l, b'))
    (ν : X × (Fin n × β') → B) (hν : ∀ J', (r : ℕ) + 1 ≤ (J'.2.1 : ℕ) → ν J' = 0) (j : X) (b : β')
    (hn : IsNull I (fun J' => T (j, (r, b)) J' * ν J'))
    (hn2 : IsNull I (fun lb : X × β' => Kd (j, b) lb * ν (lb.1, (r, lb.2)))) :
    adicSum₂ I (fun J' => T (j, (r, b)) J' * ν J') = adicSum₂ I (fun lb : X × β' => Kd (j, b) lb * ν (lb.1, (r, lb.2))) := by
  classical
  rw [FrameChangeMatrices.nsum_prod_fintype I _ hn, FrameChangeMatrices.nsum_prod_fintype I _ hn2, Fintype.sum_prod_type]
  have e : ∀ (a' : Fin n) (b' : β'), adicSum₂ I (fun l => T (j, (r, b)) (l, (a', b')) * ν (l, (a', b'))) =
      if a' = r then adicSum₂ I (fun l => Kd (j, b) (l, b') * ν (l, (r, b'))) else 0 := by
    intro a' b'
    split_ifs with h
    · subst h
      exact congrArg _ (funext fun l => by rw [hdiag])
    · refine nsum_eq_zero_of_forall_eq_zero₂ I fun l => ?_
      rcases lt_or_gt_of_ne h with h | h
      · rw [htri (j, (r, b)) (l, (a', b')) h, zero_mul]
      · rw [hν (l, (a', b')) (by simp only; exact h), mul_zero]
  simp only [e]
  rw [Finset.sum_comm]
  simp
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

def distributionFiltrationIdeal {A : Type} [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] (k i : ℕ) : Ideal B :=
  Ideal.span {algebraMap A B ϖ ^ k} ⊔ (𝔪 ^ i).map (algebraMap A B)

structure BlockTriangularActionData {A Δ : Type} [CommRing A] [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B] [Algebra A B]
    {X0 β' : Type} {n : ℕ} (dg : X0 → ℕ) (M : ProfiniteCoefficientModule A Δ) (ε' : M.X ≃ₗ[A] (X0 × (Fin n × β') → B))
    (P : Fin n → ProfiniteCoefficientModule A Δ) (εP : ∀ a, (P a).X ≃ₗ[A] (X0 × β' → B))
    (T : Δ → X0 × (Fin n × β') → X0 × (Fin n × β') → B) (Kd : Fin n → Δ → X0 × β' → X0 × β' → B)
    (C : ℕ) : Prop where
  act : ∀ δ x J, ε' (M.act δ x) J = adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun J' => T δ J J' * ε' x J')
  tri : ∀ δ J J', J'.2.1 < J.2.1 → T δ J J' = 0
  diag : ∀ δ a j b l b', T δ (j, (a, b)) (l, (a, b')) = Kd a δ (j, b) (l, b')
  tn : ∀ δ J, IsNull (Ideal.span {algebraMap A B ϖ}) (T δ J)
  coordActEqSum : ∀ a δ y jb, εP a ((P a).act δ y) jb = adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun lb => Kd a δ jb lb * εP a y lb)
  kn : ∀ a δ jb, IsNull (Ideal.span {algebraMap A B ϖ}) (Kd a δ jb)
  f1 : ∀ i x, x ∈ M.F (i + C) → ∀ J, ε' x J ∈ distributionFiltrationIdeal ϖ 𝔪 B (i - dg J.1) i
  f2 : ∀ i x, (∀ J, ε' x J ∈ distributionFiltrationIdeal ϖ 𝔪 B (i + C - dg J.1) (i + C)) → x ∈ M.F i
  pf : ∀ a i y, y ∈ (P a).F i ↔ ∀ jb, εP a y jb ∈ distributionFiltrationIdeal ϖ 𝔪 B (i - dg jb.1) i

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {X0 β' : Type} [Fintype β'] {n : ℕ} {dg : X0 → ℕ} {M : ProfiniteCoefficientModule A Δ} {ε' : M.X ≃ₗ[A] (X0 × (Fin n × β') → B)}
  {P : Fin n → ProfiniteCoefficientModule A Δ} {εP : ∀ a, (P a).X ≃ₗ[A] (X0 × β' → B)}
  {T : Δ → X0 × (Fin n × β') → X0 × (Fin n × β') → B} {Kd : Fin n → Δ → X0 × β' → X0 × β' → B} {C : ℕ}

variable (ε') in
def nSub (r : ℕ) : Submodule A M.X where
  carrier := {x | ∀ J : X0 × (Fin n × β'), r ≤ (J.2.1 : ℕ) → ε' x J = 0}
  add_mem' hx hy J hJ := by simp [hx J hJ, hy J hJ]
  zero_mem' J _ := by simp
  smul_mem' c x hx J hJ := by simp [hx J hJ]

theorem nSub_stable (hS : BlockTriangularActionData ϖ 𝔪 dg M ε' P εP T Kd C) (r : ℕ) : IsStableSubmodule₅ M (nSub ε' r) := fun δ x hx J hJ => by
  rw [hS.act]
  exact blk_stab _ (T δ) (hS.tri δ) _ r hx J hJ

theorem blockSubmodule_mono {r r' : ℕ} (h : r ≤ r') : nSub ε' r ≤ nSub ε' r' := fun _ hx J hJ => hx J (h.trans hJ)

theorem eq_zero_of_mem_blockSubmodule_zero (x : M.X) (hx : x ∈ nSub ε' 0) : x = 0 :=
  ε'.injective (by rw [map_zero]; exact funext fun J => hx J (Nat.zero_le _))

theorem mem_blockSubmodule_top (x : M.X) : x ∈ nSub ε' n := fun J hJ => absurd J.2.1.2 (Nat.not_lt.2 hJ)

open Classical in
variable (n β') in
def extendByZeroFromBlock (r : Fin n) : (X0 × β' → B) →ₗ[A] (X0 × (Fin n × β') → B) where
  toFun ν J := if J.2.1 = r then ν (J.1, J.2.2) else 0
  map_add' ν ν' := funext fun J => by by_cases h : J.2.1 = r <;> simp [h]
  map_smul' c ν := funext fun J => by by_cases h : J.2.1 = r <;> simp [h]

variable (ε' εP) in
def pieceSection (r : Fin n) : (P r).X →ₗ[A] M.X := ε'.symm.toLinearMap ∘ₗ extendByZeroFromBlock (n := n) (β' := β') (X0 := X0) (B := B) (A := A) r ∘ₗ (εP r).toLinearMap

open Classical in
theorem sig_coord (r : Fin n) (y : (P r).X) (J : X0 × (Fin n × β')) :
    ε' (pieceSection ε' εP r y) J = if J.2.1 = r then εP r y (J.1, J.2.2) else 0 := by
  simp [pieceSection, extendByZeroFromBlock]

theorem sig_mem (r : Fin n) (y : (P r).X) : pieceSection ε' εP r y ∈ nSub ε' (r + 1) := fun J hJ => by
  rw [sig_coord, if_neg fun h => by rw [h] at hJ; omega]

theorem sig_blk (r : Fin n) (y : (P r).X) (j : X0) (b : β') : ε' (pieceSection ε' εP r y) (j, (r, b)) = εP r y (j, b) := by
  rw [sig_coord, if_pos rfl]
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {X0 β' : Type} [Fintype β'] {n : ℕ} {dg : X0 → ℕ} {M : ProfiniteCoefficientModule A Δ} {ε' : M.X ≃ₗ[A] (X0 × (Fin n × β') → B)}
  {P : Fin n → ProfiniteCoefficientModule A Δ} {εP : ∀ a, (P a).X ≃ₗ[A] (X0 × β' → B)}
  {T : Δ → X0 × (Fin n × β') → X0 × (Fin n × β') → B} {Kd : Fin n → Δ → X0 × β' → X0 × β' → B} {C : ℕ}
  (hS : BlockTriangularActionData ϖ 𝔪 dg M ε' P εP T Kd C)
include hS

theorem sig_equiv (r : Fin n) (δ : Δ) (y : (P r).X) :
    M.act δ (pieceSection ε' εP r y) - pieceSection ε' εP r ((P r).act δ y) ∈ nSub ε' r := by
  rintro ⟨j, r', b⟩ hJ
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  rcases eq_or_ne r' r with h | h
  · subst h
    rw [hS.act, sig_blk, hS.coordActEqSum]
    rw [blk_diag _ (T δ) (hS.tri δ) r' (Kd r' δ) (hS.diag δ r') _ (fun J' hJ' => sig_mem r' y J' hJ') j b
      (PhiModuleTheory.D.NullFamilyProducts.null_mul_right _ (hS.tn δ _) _) (PhiModuleTheory.D.NullFamilyProducts.null_mul_right _ (hS.kn r' δ (j, b)) _)]
    exact congrArg _ (funext fun lb => by rw [sig_blk])
  · have h1 : (r : ℕ) + 1 ≤ (r' : ℕ) := by
      have : (r : ℕ) ≠ r' := fun e => h (Fin.ext e.symm)
      simp only at hJ
      omega
    rw [nSub_stable hS (r + 1) δ _ (sig_mem r y) (j, r', b) h1, sig_coord, if_neg h]

theorem sig_fill (r : Fin n) (x : M.X) (hx : x ∈ nSub ε' (r + 1)) :
    x - pieceSection ε' εP r ((εP r).symm (fun lb => ε' x (lb.1, (r, lb.2)))) ∈ nSub ε' r := by
  rintro ⟨j, r', b⟩ hJ
  rw [map_sub, Pi.sub_apply, sub_eq_zero, sig_coord]
  split_ifs with h
  · subst h
    simp
  · have : (r : ℕ) ≠ r' := fun e => h (Fin.ext e.symm)
    simp only at hJ
    exact hx _ (by simp only; omega)

theorem sig_inj (r : Fin n) (y : (P r).X) (h : pieceSection ε' εP r y ∈ nSub ε' r) : y = 0 :=
  (εP r).injective (by
    rw [map_zero]
    exact funext fun jb => by rw [← sig_blk r y jb.1 jb.2]; exact h _ le_rfl)

theorem sig_F (r : Fin n) (i : ℕ) (y : (P r).X) (hy : y ∈ (P r).F (i + C)) : pieceSection ε' εP r y ∈ M.F i :=
  hS.f2 i _ fun J => by
    rw [sig_coord]
    split_ifs
    · exact (hS.pf r (i + C) y).1 hy (J.1, J.2.2)
    · exact zero_mem _

theorem sig_strict (r : Fin n) (i : ℕ) (y : (P r).X) (m : M.X) (hm : m ∈ M.F (i + C))
    (h : m - pieceSection ε' εP r y ∈ nSub ε' r) : y ∈ (P r).F i :=
  (hS.pf r i y).2 fun ⟨j, b⟩ => by
    have e := h (j, (r, b)) le_rfl
    rw [map_sub, Pi.sub_apply, sub_eq_zero, sig_blk] at e
    have h2 := hS.f1 i m hm (j, (r, b))
    rw [e] at h2
    exact h2

theorem act_pieceSection_zero (r : Fin n) (h0 : (r : ℕ) = 0) (δ : Δ) (y : (P r).X) :
    M.act δ (pieceSection ε' εP r y) = pieceSection ε' εP r ((P r).act δ y) :=
  sub_eq_zero.1 (eq_zero_of_mem_blockSubmodule_zero _ (h0 ▸ sig_equiv hS r δ y))
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {X0 β' : Type} [Fintype β'] {n : ℕ} {dg : X0 → ℕ} {M : ProfiniteCoefficientModule A Δ} {ε' : M.X ≃ₗ[A] (X0 × (Fin n × β') → B)}
  {P : Fin n → ProfiniteCoefficientModule A Δ} {εP : ∀ a, (P a).X ≃ₗ[A] (X0 × β' → B)}
  {T : Δ → X0 × (Fin n × β') → X0 × (Fin n × β') → B} {Kd : Fin n → Δ → X0 × β' → X0 × β' → B} {C : ℕ}
  (hS : BlockTriangularActionData ϖ 𝔪 dg M ε' P εP T Kd C)
include hS

def mkHom (r : ℕ) : ProfiniteCoefficientModule.Hom M (stableQuotientFiltered M (nSub ε' r) (nSub_stable hS r)) :=
  ⟨(nSub ε' r).mkQ, fun _ _ => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩

theorem exists_shortExact_pieceSection_zero (r : Fin n) (h0 : (r : ℕ) = 0) :
    ∃ ι : ProfiniteCoefficientModule.Hom (P r) M, ProfiniteCoefficientModule.Ses ι (mkHom hS 1) ∧ ∀ x, ι.1 x = pieceSection ε' εP r x := by
  refine ⟨⟨pieceSection ε' εP r, fun δ v => (act_pieceSection_zero hS r h0 δ v).symm, fun i => ⟨i + C, fun v hv => sig_F hS r i v hv⟩⟩,
    ⟨?_, Submodule.mkQ_surjective _, ?_, fun i => ⟨i + C, fun v hv => sig_strict hS r i v _ hv (by simp)⟩,
      fun i => ⟨i, fun w hw => ?_⟩⟩, fun _ => rfl⟩
  · refine (_root_.injective_iff_map_eq_zero (pieceSection ε' εP r)).2 fun y hy => sig_inj hS r y ?_
    change pieceSection ε' εP r y = 0 at hy
    rw [hy]
    exact zero_mem _
  · ext x
    change (∃ y, pieceSection ε' εP r y = x) ↔ x ∈ LinearMap.ker (nSub ε' 1).mkQ
    rw [Submodule.ker_mkQ]
    constructor
    · rintro ⟨y, rfl⟩
      have := sig_mem (ε' := ε') (εP := εP) r y
      rwa [h0] at this
    · intro hx
      refine ⟨(εP r).symm (fun lb => ε' x (lb.1, (r, lb.2))), (sub_eq_zero.1 (eq_zero_of_mem_blockSubmodule_zero (ε' := ε') _ ?_)).symm⟩
      have := sig_fill hS r x (by rw [h0]; exact hx)
      rwa [h0] at this
  · obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hv, rfl⟩

theorem shortExact_filtration_quotients (r : Fin n) :
    ProfiniteCoefficientModule.ShortExactExists (P r) (stableQuotientFiltered M (nSub ε' r) (nSub_stable hS r)) (stableQuotientFiltered M (nSub ε' (r + 1)) (nSub_stable hS (r + 1))) := by
  refine ⟨⟨(nSub ε' r).mkQ ∘ₗ pieceSection ε' εP r, fun δ v => ?_, fun i => ⟨i + C, fun v hv =>
      ⟨_, sig_F hS r i v hv, rfl⟩⟩⟩,
    ⟨Submodule.mapQ (nSub ε' r) (nSub ε' (r + 1)) LinearMap.id (blockSubmodule_mono (Nat.le_succ _)), fun δ v => ?_,
      fun i => ⟨i, fun v hv => ?_⟩⟩, ?_, ?_, ?_, fun i => ⟨i + C, fun v hv => ?_⟩, fun i => ⟨i, fun w hw => ?_⟩⟩
  · change Submodule.Quotient.mk (pieceSection ε' εP r ((P r).act δ v)) = Submodule.Quotient.mk (M.act δ (pieceSection ε' εP r v))
    exact (Submodule.Quotient.eq _).2 (by rw [← neg_sub]; exact neg_mem (sig_equiv hS r δ v))
  · induction v using Submodule.Quotient.induction_on
    rfl
  · obtain ⟨m, hm, rfl⟩ := hv
    exact ⟨m, hm, rfl⟩
  · exact (_root_.injective_iff_map_eq_zero ((nSub ε' r).mkQ ∘ₗ pieceSection ε' εP r)).2 fun y hy =>
      sig_inj hS r y ((Submodule.Quotient.mk_eq_zero _).1 hy)
  · intro w
    induction w using Submodule.Quotient.induction_on with
    | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
  · ext w
    induction w using Submodule.Quotient.induction_on with
    | H x =>
    change (∃ y, Submodule.Quotient.mk (pieceSection ε' εP r y) = Submodule.Quotient.mk (p := nSub ε' r) x) ↔
      Submodule.Quotient.mk (p := nSub ε' (r + 1)) x = 0
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      have h1 := blockSubmodule_mono (Nat.le_succ _) ((Submodule.Quotient.eq _).1 hy)
      have h2 := Submodule.sub_mem _ (sig_mem (εP := εP) r y) h1
      rwa [sub_sub_cancel] at h2
    · intro hx
      exact ⟨_, ((Submodule.Quotient.eq _).2 (sig_fill hS r x hx)).symm⟩
  · obtain ⟨m, hm, e⟩ := hv
    exact sig_strict hS r i v m hm ((Submodule.Quotient.eq _).1 e)
  · obtain ⟨m, hm, rfl⟩ := hw
    exact ⟨Submodule.Quotient.mk m, ⟨m, hm, rfl⟩, rfl⟩
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem quo_subsing {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S)
    (hS : ∀ x, x ∈ S) : Subsingleton (stableQuotientFiltered M S h).X := by
  refine ⟨fun a b => ?_⟩
  change M.X ⧸ S at a b
  induction a using Submodule.Quotient.induction_on with
  | H x =>
  induction b using Submodule.Quotient.induction_on with
  | H y => exact (Submodule.Quotient.eq _).2 (hS _)

section
variable {A Δ : Type} [CommRing A] [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {X0 β' : Type} [Fintype β'] {n : ℕ} {dg : X0 → ℕ} {M : ProfiniteCoefficientModule A Δ} {ε' : M.X ≃ₗ[A] (X0 × (Fin n × β') → B)}
  {P : Fin n → ProfiniteCoefficientModule A Δ} {εP : ∀ a, (P a).X ≃ₗ[A] (X0 × β' → B)}
  {T : Δ → X0 × (Fin n × β') → X0 × (Fin n × β') → B} {Kd : Fin n → Δ → X0 × β' → X0 × β' → B} {C : ℕ}
  (hS : BlockTriangularActionData ϖ 𝔪 dg M ε' P εP T Kd C)
include hS

theorem chainM : ChainOf M (fun X => ∃ a, X = P a) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, fun _ => M, fun _ => M, rfl, ⟨fun x y => ε'.injective (funext fun J => J.2.1.elim0)⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  refine ⟨n, fun j => if j = 0 then M else stableQuotientFiltered M (nSub ε' j) (nSub_stable hS j),
    fun j => if h : j < n then P ⟨j, h⟩ else M, if_pos rfl, ?_, fun j hj => ⟨⟨j, hj⟩, dif_pos hj⟩,
    fun j hj => Or.inr ?_⟩
  · simp only [if_neg (Nat.pos_iff_ne_zero.1 hn)]
    exact quo_subsing M _ _ fun x => mem_blockSubmodule_top x
  · simp only [dif_pos hj, if_neg (Nat.succ_ne_zero j)]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      obtain ⟨ι, hι, -⟩ := exists_shortExact_pieceSection_zero hS ⟨0, hj⟩ rfl
      exact ⟨ι, mkHom hS 1, hι⟩
    · rw [if_neg (Nat.pos_iff_ne_zero.1 h0)]
      exact shortExact_filtration_quotients hS ⟨j, hj⟩

theorem chainQ (a₀ : Fin n) (h0 : (a₀ : ℕ) = 0) :
    ChainOf (stableQuotientFiltered M (nSub ε' 1) (nSub_stable hS 1)) (fun X => ∃ a, a ≠ a₀ ∧ X = P a) := by
  classical
  have hn : 1 ≤ n := by have := a₀.2; omega
  refine ⟨n - 1, fun j => stableQuotientFiltered M (nSub ε' (j + 1)) (nSub_stable hS (j + 1)),
    fun j => if h : j + 1 < n then P ⟨j + 1, h⟩ else M, rfl, ?_, fun j hj => ?_, fun j hj => Or.inr ?_⟩
  · exact quo_subsing M _ _ fun x J hJ => mem_blockSubmodule_top x J (by omega)
  · have h1 : j + 1 < n := by omega
    exact ⟨⟨j + 1, h1⟩, fun e => by rw [← e] at h0; simp at h0, dif_pos h1⟩
  · have h1 : j + 1 < n := by omega
    simp only [dif_pos h1]
    exact shortExact_filtration_quotients hS ⟨j + 1, h1⟩
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem mat3 {B κ β : Type} [CommRing B] [Fintype β] (G : Matrix κ β B) (W : Matrix β β B)
    (G' : Matrix β κ B) (k'' x : κ) (e : B) :
    ∑ b, G k'' b * ∑ b', W b b' * (G' b' x * e) = (G * W * G') k'' x * e := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β κ : Type} [Fintype β] [Fintype κ]

def frameChangeKernelRow (qG' : Cos L s → β → κ → MvPolynomial (PositiveRootVariables L S) B) (K : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
    (J : CosetMonomialIndex L s S × κ) (k : CosetMonomialIndex L s S × β) : B :=
  adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun Lb => polynomialMulMatrix qG' J Lb * K Lb k)

def newFrameKernel (qG' : Cos L s → β → κ → MvPolynomial (PositiveRootVariables L S) B) (qG : Cos L s → κ → β → MvPolynomial (PositiveRootVariables L S) B)
    (K : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (J J' : CosetMonomialIndex L s S × κ) : B :=
  adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun k => frameChangeKernelRow ϖ qG' K J k * polynomialMulMatrix qG k J')

variable (G : Pt L s S → Matrix κ β B) (qG : Cos L s → κ → β → MvPolynomial (PositiveRootVariables L S) B)
  (hG : ∀ p x y, G p x y = MvPolynomial.eval (pointCoords p) (qG p.1 x y))
  (G' : Pt L s S → Matrix β κ B) (qG' : Cos L s → β → κ → MvPolynomial (PositiveRootVariables L S) B)
  (hG' : ∀ p x y, G' p x y = MvPolynomial.eval (pointCoords p) (qG' p.1 x y))
  (a : Pt L s S → Pt L s S) (W : Pt L s S → Matrix β β B) (K : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
  (hKn : ∀ Lb, IsNull (Ideal.span {algebraMap A B ϖ}) (K Lb))
  (hR : Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) a W K)

include hG' hKn hR in
theorem rows_rK (J : CosetMonomialIndex L s S × κ) :
    Rows ϖ (cosetMonomialValue L s S B) (fun p k'' => ∑ b, W p k'' b * (G' (a p) b J.2 * cosetMonomialValue L s S B J.1 (a p))) (frameChangeKernelRow ϖ qG' K J) :=
  rows_comp ϖ (cosetMonomialValue L s S B) a (rows_polynomialMulMatrix ϖ G' qG' hG' J.1 J.2) K W (fun p Lk k'' => hR p Lk.1 Lk.2 k'')
    (isNull_adicSum_finiteSupport_mul _ (polynomialMulMatrixRowSupport qG' J) (fun Lb h => polynomialMulMatrix_eq_zero_of_notMem qG' J Lb h) K hKn)

include hG hG' hKn hR in
theorem rows_newFrameKernel (J : CosetMonomialIndex L s S × κ) :
    Rows ϖ (cosetMonomialValue L s S B) (fun p k'' => (G p * W p * G' (a p)) k'' J.2 * cosetMonomialValue L s S B J.1 (a p))
      (newFrameKernel ϖ qG' qG K J) := by
  have h := rows_comp ϖ (cosetMonomialValue L s S B) id (rows_rK ϖ G' qG' hG' a W K hKn hR J) (polynomialMulMatrix qG) G
    (fun p Lk k'' => isLimSum_polynomialMulMatrix _ G qG hG Lk.1 Lk.2 k'' p)
    (null_comp _ (rows_rK ϖ G' qG' hG' a W K hKn hR J).1 (polynomialMulMatrix qG) fun x => polynomialMulMatrix_row_finite qG x)
  refine MonomialIdentityTheorem.null_congr h.1 (fun _ => rfl) |> fun h1 => ⟨h1, fun p k'' => ?_⟩
  exact MonomialIdentityTheorem.lim_congr (h.2 p k'') (fun _ => rfl) (mat3 (G p) (W p) (G' (a p)) k'' J.2 _)
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace MonomialIdentityTheorem
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.ClassicalSpaceComparison ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.GoodLowerTriangular

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem classical_eq_zero_of_vanishes_on_coset [Infinite O] {s : ℕ} {T : Finset L.Emb} (lam : L.Emb → Fin L.m → ℤ)
    (hτ : ∀ e, L.τ e L.ϖp ≠ 0) {h : PointFunctionSpace L s T O} (hh : h ∈ classicalSpace lam s T) (x : Cos L s)
    (h0 : ∀ y, h (ptOf x y) = 0) (p : Pt L s T) : h p = 0 := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hh
  have hQ : fibrePolynomial lam x a = 0 := MvPolynomial.funext fun y => by
    rw [eval_fibrePolynomial, map_zero]; exact h0 _
  have hAu : ∀ e : T, IsUni (omap O L.m ((L.τ e).mapMatrix x.rep)) :=
    fun e => uni_map' _ (uni_map' _ x.rep_uni)
  have hWu : ∀ e : T, IsUni ((omap O L.m ((L.τ e).mapMatrix x.rep))⁻¹ * omap O L.m (pointMatrixIntegral p e)) :=
    fun e => uni_mul (uni_inv (hAu e)) (uni_map' _ (pointMatrixIntegral_uni p e))
  have hϖ : ∀ e : T, ((L.τ e L.ϖp : O) : F) ≠ 0 := fun e h' => hτ e (Subtype.ext h')
  let z : T × UnipotentCoordinates.PositiveRoot L.m → F := fun q =>
    ((omap O L.m ((L.τ q.1).mapMatrix x.rep))⁻¹ * omap O L.m (pointMatrixIntegral p q.1)) q.2.1.1 q.2.1.2 /
      ((L.τ q.1 L.ϖp : O) : F) ^ (s * ((q.2.1.2 : ℕ) - q.2.1.1))
  have key : ∀ e : T, omap O L.m ((L.τ e).mapMatrix x.rep) *
      ScaledUnipotentMatrix ((L.τ e L.ϖp : O) : F) s (fun q => z (e, q)) = omap O L.m (pointMatrixIntegral p e) := by
    intro e
    rw [show (fun q => z (e, q)) = fun q : UnipotentCoordinates.PositiveRoot L.m =>
        ((omap O L.m ((L.τ e).mapMatrix x.rep))⁻¹ * omap O L.m (pointMatrixIntegral p e)) q.1.1 q.1.2 /
          ((L.τ e L.ϖp : O) : F) ^ (s * ((q.1.2 : ℕ) - q.1.1)) from rfl,
      exists_umat_eq_unitriangular (hϖ e) s (hWu e), ← Matrix.mul_assoc, uni_mul_inv (hAu e), Matrix.one_mul]
  have hE := congrArg (MvPolynomial.eval₂Hom O.subtype z) hQ
  rw [fibrePolynomial_map, map_zero] at hE
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ← hE]
  change O.subtype ((a.sum fun c r => r • clFn lam s T c) p) = _
  simp only [Finsupp.sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, clFn, map_prod, MvPolynomial.eval₂Hom_comp_C,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← minorMonomial_mapMatrix₂]
  congr 1
  exact (key e).symm

theorem inf_of {s : ℕ} (hh : PhiModuleTheory.D.Hyp L s) (e : L.Emb) : Infinite O :=
  Infinite.of_injective _ (pow_injective_of_not_isUnit (hh.hτu e) (hh.hτ e))

theorem fib_all {s : ℕ} {T : Finset L.Emb} (lam : L.Emb → Fin L.m → ℤ) (hh : PhiModuleTheory.D.Hyp L s)
    {h : PointFunctionSpace L s T O} (hm : h ∈ classicalSpace lam s T) (x : Cos L s) (h0 : ∀ y, h (ptOf x y) = 0)
    (p : Pt L s T) : h p = 0 := by
  by_cases hE : Nonempty L.Emb
  · have := inf_of hh hE.some
    exact classical_eq_zero_of_vanishes_on_coset lam hh.hτ hm x h0 p
  · have hT : IsEmpty T := ⟨fun e => hE ⟨e.1⟩⟩
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hm
    have hc : ∀ (ch : ∀ e : T, Mono (wMult (lam e))) (q : Pt L s T), clFn lam s T ch q = 1 :=
      fun ch q => Finset.prod_of_isEmpty _
    have := h0 fun e => isEmptyElim e
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc] at this ⊢
    exact this
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem eq_zero_of_sum_smul_basQ_eq_zero (lam : L.Emb → Fin L.m → ℤ) (hh : PhiModuleTheory.D.Hyp L s) {β₁ : Type} [Fintype β₁]
    (bs : Module.Basis β₁ O (classicalSpace lam s S)) (c : Cos L s) (α : β₁ → O)
    (hα : ∑ b₁, α b₁ • classicalBasisPolynomial lam bs b₁ c = 0) : α = 0 := by
  have hmem : (∑ b₁, α b₁ • (bs b₁ : PointFunctionSpace L s S O)) ∈ classicalSpace lam s S :=
    Submodule.sum_mem _ fun b₁ _ => Submodule.smul_mem _ _ (bs b₁).2
  have hz := fib_all lam hh hmem c fun y => by
    have := congrArg (MvPolynomial.eval fun v : PhiModuleTheory.D.PositiveRootVariables L S => y v.1 v.2) hα
    rw [map_sum, map_zero] at this
    simp only [MvPolynomial.smul_eval] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← this]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← eval_classicalBasisPolynomial lam bs b₁ (ptOf c y)]
    rfl
  refine funext (Fintype.linearIndependent_iff.1 bs.linearIndependent α ?_)
  apply Subtype.ext
  funext p
  have := hz p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ZeroMemClass.coe_zero, Pi.zero_apply]
  exact this
end

end MonomialIdentityTheorem
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.O.MonomialIdentityTheorem

theorem satLev : SatLev := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ β β₁ _ _ _ _ lam RA bs P KP εP p ϖO hh hinj hp hϖO hdiv hlam hK hD
  refine ⟨?_, ann_eq ϖ 𝔪 B β β₁ lam bs P KP εP ϖO hh hinj hϖO hdiv hK hD⟩
  classical
  have := hh.fin
  have := Fintype.ofFinite (Cos L s)
  have hsol : ∀ (c : Cos L s) (b₁ : β₁), ∃ d : O, d ≠ 0 ∧ ∃ W : (PositiveRootVariables L S →₀ ℕ) → O, ∀ b',
      ∑ m ∈ (classicalBasisPolynomial lam bs b' c).support, (classicalBasisPolynomial lam bs b' c).coeff m * W m = if b' = b₁ then d else 0 :=
    fun c b₁ => solve (fun b => classicalBasisPolynomial lam bs b c) (eq_zero_of_sum_smul_basQ_eq_zero lam hh bs c) b₁
  choose d hd0 W hW using hsol
  obtain ⟨n, hn⟩ := hp (∏ cb : Cos L s × β₁, d cb.1 cb.2)
    (Finset.prod_ne_zero_iff.2 fun cb _ => hd0 cb.1 cb.2)
  have hq : ∀ c b₁, ∃ q : O, (p : O) ^ n = d c b₁ * q := fun c b₁ =>
    dvd_trans (Finset.dvd_prod_of_mem (fun cb : Cos L s × β₁ => d cb.1 cb.2) (Finset.mem_univ (c, b₁))) hn
  choose q hq using hq
  refine ⟨n, fun w => ⟨εP.symm (fun lb => ∑ b₁, algebraMap O B (q lb.1.1 b₁ * W lb.1.1 b₁ lb.1.2) *
    w (lb.1.1, b₁, lb.2)), fun cb T hT => ?_⟩⟩
  obtain ⟨c, b₁', b⟩ := cb
  rw [rows_unique ϖ (cosetMonomialValue L s S B) (ident hh hK.cpl hinj hϖO hdiv) hT (rows_dEv ϖ B lam bs (c, b₁', b)),
    LinearEquiv.apply_symm_apply]
  have := hK.cpl
  set Q := classicalBasisPolynomial lam bs b₁' c with hQdef
  have hS : ∀ lb ∉ (Q.support.image fun m => (c, m)).image fun l => (l, b),
      polynomialCoeffFamily B Q c b lb * (fun lb : CosetMonomialIndex L s S × β => ∑ b₁, algebraMap O B (q lb.1.1 b₁ * W lb.1.1 b₁ lb.1.2) *
        w (lb.1.1, b₁, lb.2)) lb = 0 := by
    rintro ⟨l, b''⟩ hl
    by_cases hb : b'' = b
    · subst hb
      rw [polynomialCoeffFamily_eq_zero Q c b'' b'' l (fun h => hl (Finset.mem_image.2 ⟨l, h, rfl⟩)), zero_mul]
    · simp only [polynomialCoeffFamily, hb, and_false, if_false, zero_mul]
  rw [pair, nsum_eq_sum_of_support_subset _ hS, Finset.sum_image (fun l _ l' _ h => (Prod.ext_iff.1 h).1),
    Finset.sum_image (fun m _ m' _ h => congrArg Prod.snd h)]
  have hterm : ∀ m ∈ Q.support, polynomialCoeffFamily B Q c b ((c, m), b) *
      (∑ b₁, algebraMap O B (q c b₁ * W c b₁ m) * w (c, b₁, b)) =
      ∑ b₁, algebraMap O B (q c b₁) * w (c, b₁, b) * algebraMap O B (Q.coeff m * W c b₁ m) := by
    intro m _
    simp only [polynomialCoeffFamily, and_self, if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum]
  rw [Finset.sum_eq_single b₁']
  · rw [hW c b₁' b₁', if_pos rfl, mul_comm, ← mul_assoc, ← map_mul, ← hq, map_pow,
      map_natCast]
  · intro b₁ _ hne
    rw [hW c b₁ b₁', if_neg (Ne.symm hne), map_zero, mul_zero]
  · simp

end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β β' : Type} [Fintype β] [Fintype β'] {n : ℕ}
  (hid : ∀ c : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * cosetMonomialValue L s S B l p) 0) → c = 0)
  (G : Pt L s S → Matrix (Fin n × β') β B) (qG : Cos L s → Fin n × β' → β → MvPolynomial (PositiveRootVariables L S) B)
  (hG : ∀ p x y, G p x y = MvPolynomial.eval (pointCoords p) (qG p.1 x y))
  (G' : Pt L s S → Matrix β (Fin n × β') B) (qG' : Cos L s → β → Fin n × β' → MvPolynomial (PositiveRootVariables L S) B)
  (hG' : ∀ p x y, G' p x y = MvPolynomial.eval (pointCoords p) (qG' p.1 x y))
  (a : Pt L s S → Pt L s S) (W : Pt L s S → Matrix β β B) (K : CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B)
  (hKn : ∀ Lb, IsNull (Ideal.span {algebraMap A B ϖ}) (K Lb))
  (hR : Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) a W K)

include hid hG hG' hKn hR in
theorem newFrameKernel_eq_zero_of_lt (hlow : ∀ p (a' a₁ : Fin n) b' b, a' < a₁ → (G p * W p * G' (a p)) (a', b') (a₁, b) = 0)
    (J : CosetMonomialIndex L s S × (Fin n × β')) (a' : Fin n) (b' : β') (h : a' < J.2.1) (l : CosetMonomialIndex L s S) :
    newFrameKernel ϖ qG' qG K J (l, (a', b')) = 0 := by
  have hr := rows_newFrameKernel ϖ G qG hG G' qG' hG' a W K hKn hR J
  have := hid (fun l => newFrameKernel ϖ qG' qG K J (l, (a', b'))) (MonomialIdentityTheorem.null_sec hr.1 (a', b')) fun p =>
    MonomialIdentityTheorem.lim_congr (hr.2 p (a', b')) (fun _ => rfl) (by beta_reduce; rw [hlow p a' J.2.1 b' J.2.2 h, zero_mul])
  exact congrFun this l

include hid hG hG' hKn hR in
theorem newFrameKernel_diag (Kd : CosetMonomialIndex L s S × β' → CosetMonomialIndex L s S × β' → B) (Wd : Pt L s S → Matrix β' β' B)
    (hKdn : ∀ jb, IsNull (Ideal.span {algebraMap A B ϖ}) (Kd jb))
    (hRd : Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) a Wd Kd) (r : Fin n)
    (hdiag : ∀ p b' b, (G p * W p * G' (a p)) (r, b') (r, b) = Wd p b' b)
    (j : CosetMonomialIndex L s S) (b : β') (l : CosetMonomialIndex L s S) (b' : β') :
    newFrameKernel ϖ qG' qG K (j, (r, b)) (l, (r, b')) = Kd (j, b) (l, b') := by
  have hr := rows_newFrameKernel ϖ G qG hG G' qG' hG' a W K hKn hR (j, (r, b))
  have := hid (fun l => newFrameKernel ϖ qG' qG K (j, (r, b)) (l, (r, b')) + (-1) * Kd (j, b) (l, b'))
    ((MonomialIdentityTheorem.null_sec hr.1 (r, b')).add ((MonomialIdentityTheorem.null_sec (hKdn (j, b)) b').mul_left (-1))) fun p =>
    MonomialIdentityTheorem.lim_congr ((hr.2 p (r, b')).add ((hRd p j b b').mul_left (-1)))
      (fun _ => by simp only [Pi.add_apply]; ring) (by beta_reduce; rw [hdiag p b' b]; ring)
  have h := congrFun this l
  simp only [Pi.zero_apply] at h
  linear_combination h

include hG hG' hKn hR in
theorem action_eq_sum_newFrameKernel (ν : CosetMonomialIndex L s S × (Fin n × β') → B) (J : CosetMonomialIndex L s S × (Fin n × β')) :
    adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun Lb => polynomialMulMatrix qG' J Lb * adicSum₂ (Ideal.span {algebraMap A B ϖ})
      (fun k => K Lb k * adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun J' => polynomialMulMatrix qG k J' * ν J'))) =
    adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun J' => newFrameKernel ϖ qG' qG K J J' * ν J') := by
  set I := Ideal.span {algebraMap A B ϖ}
  rw [swap_comp I (isNull_polynomialMulMatrix I qG' J) K _ fun Lb => PhiModuleTheory.D.NullFamilyProducts.null_mul_right I (hKn Lb) _]
  exact swap_comp I (rows_rK ϖ G' qG' hG' a W K hKn hR J).1 (polynomialMulMatrix qG) ν fun k => isNull_polynomialMulMatrix_mul I qG k ν
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {A : Type} [CommRing A] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B] [Algebra A B]

theorem distributionFiltrationIdeal_antitone {k k' i i' : ℕ} (hk : k' ≤ k) (hi : i' ≤ i) : distributionFiltrationIdeal ϖ 𝔪 B k i ≤ distributionFiltrationIdeal ϖ 𝔪 B k' i' :=
  sup_le_sup (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hk))
    (Ideal.map_mono (Ideal.pow_le_pow_right hi))

variable [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem memI {X : Type} (s : Finset X) (T μ : X → B) (hs : ∀ x ∉ s, T x = 0) {Q : Ideal B}
    (h : ∀ x, T x ≠ 0 → μ x ∈ Q) : adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun x => T x * μ x) ∈ Q := by
  rw [nsum_eq_sum_of_support_subset s fun x hx => by rw [hs x hx, zero_mul]]
  refine Ideal.sum_mem _ fun x _ => ?_
  by_cases hT : T x = 0
  · rw [hT, zero_mul]; exact zero_mem _
  · exact Ideal.mul_mem_left _ _ (h x hT)

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb} [Algebra O B]
  {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem sum_polynomialMulMatrix_mem_filtration_sub_degree (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) {C1 : ℕ}
    (hC1 : ∀ c k k', ∀ m ∈ (qU c k k').support, weightedDegree (wv L S) m ≤ C1) (μ : CosetMonomialIndex L s S × κ → B)
    (d : κ → ℕ) {D : ℕ} (hd : ∀ k, d k ≤ D) (i C : ℕ) (hC : C1 + D ≤ C)
    (hμ : ∀ Lk, μ Lk ∈ distributionFiltrationIdeal ϖ 𝔪 B (i + C - (monomialWeightedDegree₂ L s S Lk.1 + d Lk.2)) (i + C)) (J : CosetMonomialIndex L s S × κ') :
    adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun Lk => polynomialMulMatrix qU J Lk * μ Lk) ∈ distributionFiltrationIdeal ϖ 𝔪 B (i - monomialWeightedDegree₂ L s S J.1) i :=
  memI ϖ (polynomialMulMatrixRowSupport qU J) _ _ (fun Lk h => polynomialMulMatrix_eq_zero_of_notMem qU J Lk h) fun Lk h => by
    have := (degree_bounds_of_polynomialMulMatrix_ne_zero hC1 h).2
    have := hd Lk.2
    exact distributionFiltrationIdeal_antitone ϖ 𝔪 (by omega) (by omega) (hμ Lk)

theorem sum_polynomialMulMatrix_mem_filtration_of_degree_le (qV : Cos L s → κ' → κ → MvPolynomial (PositiveRootVariables L S) B) {C2 : ℕ}
    (hC2 : ∀ c k k', ∀ m ∈ (qV c k k').support, weightedDegree (wv L S) m ≤ C2) (ν : CosetMonomialIndex L s S × κ' → B)
    (i C : ℕ) (hC : C2 ≤ C) (hν : ∀ J, ν J ∈ distributionFiltrationIdeal ϖ 𝔪 B (i + C - monomialWeightedDegree₂ L s S J.1) (i + C))
    (Lk : CosetMonomialIndex L s S × κ) (e : ℕ) (he : monomialWeightedDegree₂ L s S Lk.1 ≤ e) :
    adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun J => polynomialMulMatrix qV Lk J * ν J) ∈ distributionFiltrationIdeal ϖ 𝔪 B (i - e) i :=
  memI ϖ (polynomialMulMatrixRowSupport qV Lk) _ _ (fun J h => polynomialMulMatrix_eq_zero_of_notMem qV Lk J h) fun J h => by
    have := (degree_bounds_of_polynomialMulMatrix_ne_zero hC2 h).2
    exact distributionFiltrationIdeal_antitone ϖ 𝔪 (by omega) (by omega) (hν J)
end

theorem cos_fin {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb} {β γ : Type}
    [Finite β] [Finite γ] (d : β → ℕ) (h : ∀ N, {jb : CosetMonomialIndex L s S × β | monomialWeightedDegree₂ L s S jb.1 + d jb.2 ≤ N}.Finite) :
    Finite (Cos L s × β × γ) := by
  rcases isEmpty_or_nonempty β with hb | hne
  · exact Finite.of_injective (fun x => x.2.1) fun x _ _ => isEmptyElim x.2.1
  · obtain ⟨b0⟩ := hne
    have hf := (h (d b0)).to_subtype
    have : Finite (Cos L s) := Finite.of_injective
      (fun c => (⟨((c, 0), b0), by simp [monomialWeightedDegree₂, weightedDegree]⟩ : {jb : CosetMonomialIndex L s S × β | monomialWeightedDegree₂ L s S jb.1 + d jb.2 ≤ d b0}))
      fun c c' e => by simpa using congrArg (fun x : {jb : CosetMonomialIndex L s S × β | monomialWeightedDegree₂ L s S jb.1 + d jb.2 ≤ d b0} => x.1.1.1) e
    infer_instance

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem exists_changeOfFrame_series {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
    {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
    {β β' : Type} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β'] {n : ℕ} {d : β → ℕ}
    {deg : CosetMonomialIndex L s S × β → ℕ} {W : L.IwahoriTorusMonoid → Pt L s S → Matrix β β B} {K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B}
    {M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} {ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)}
    {G : Pt L s S → Matrix (Fin n × β') β B} {G' : Pt L s S → Matrix β (Fin n × β') B}
    {Wd : Fin n → L.IwahoriTorusMonoid → Pt L s S → Matrix β' β' B} {Kd : Fin n → L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β' → CosetMonomialIndex L s S × β' → B}
    {P : Fin n → ProfiniteCoefficientModule A L.IwahoriTorusMonoid} {εP : ∀ a, (P a).X ≃ₗ[A] (CosetMonomialIndex L s S × β' → B)}
    (hid : ∀ c : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * cosetMonomialValue L s S B l p) 0) → c = 0)
    (hdeg : ∀ jb, deg jb = monomialWeightedDegree₂ L s S jb.1 + d jb.2) (hK : Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) deg K)
    (hDM : IsDistributionModule ϖ 𝔪 deg K M ε)
    (hRep : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (W γ) (K γ))
    (hP : ∀ a, Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β') (fun jb => monomialWeightedDegree₂ L s S jb.1) (Kd a) ∧
      IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) (Kd a) (P a) (εP a) ∧
      ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (Wd a γ) (Kd a γ))
    (hinv : ∀ p, G p * G' p = 1 ∧ G' p * G p = 1)
    (htri : ∀ (γ : L.IwahoriTorusMonoid) p a' a b' b, (a' < a → (G p * W γ p * G' (ptAct γ.1 p)) (a', b') (a, b) = 0) ∧
      (G p * W γ p * G' (ptAct γ.1 p)) (a, b') (a, b) = Wd a γ p b' b)
    (qG : Cos L s → Fin n × β' → β → MvPolynomial (PositiveRootVariables L S) B)
    (hG : ∀ p x y, G p x y = MvPolynomial.eval (pointCoords p) (qG p.1 x y))
    (qG' : Cos L s → β → Fin n × β' → MvPolynomial (PositiveRootVariables L S) B)
    (hG' : ∀ p x y, G' p x y = MvPolynomial.eval (pointCoords p) (qG' p.1 x y)) :
    ∃ (ε' : M.X ≃ₗ[A] (CosetMonomialIndex L s S × (Fin n × β') → B))
      (T : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × (Fin n × β') → CosetMonomialIndex L s S × (Fin n × β') → B) (C : ℕ),
      BlockTriangularActionData ϖ 𝔪 (monomialWeightedDegree₂ L s S) M ε' P εP T Kd C ∧
      ∀ x Lk, ε x Lk = adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun J => polynomialMulMatrix qG Lk J * ε' x J) := by
  have : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B := hK.cpl
  set I := Ideal.span {algebraMap A B ϖ}
  have hUV := fun J J' => polynomialMulMatrix_mul_eq_one ϖ hid G' qG' hG' G qG hG (fun p => by convert (hinv p).1) J J'
  have hVU := fun Lk Lk' => polynomialMulMatrix_mul_eq_one ϖ hid G qG hG G' qG' hG' (fun p => by convert (hinv p).2) Lk Lk'
  set Φ := frmEq (A := A) I qG' qG hUV hVU
  have hback : ∀ x k, ε x k = adicSum₂ I (fun J' => polynomialMulMatrix qG k J' * (ε.trans Φ) x J') := fun x k => by
    have e := frm_symm_apply (A := A) I qG' qG hUV hVU (Φ (ε x)) k
    rw [LinearEquiv.symm_apply_apply] at e
    rw [LinearEquiv.trans_apply, ← e]
  have hlev : ∀ N, {jb : CosetMonomialIndex L s S × β | monomialWeightedDegree₂ L s S jb.1 + d jb.2 ≤ N}.Finite := fun N =>
    (hK.lev N).subset fun jb h => by
      change deg jb ≤ N
      rw [hdeg]
      exact h
  have hf1 : Finite (Cos L s × β × (Fin n × β')) := cos_fin d hlev
  have hf2 : Finite (Cos L s × (Fin n × β') × β) :=
    Finite.of_equiv _ ((Equiv.refl (Cos L s)).prodCongr (Equiv.prodComm β (Fin n × β')))
  obtain ⟨C1, hC1⟩ := degBound qG' hf1
  obtain ⟨C2, hC2⟩ := degBound qG hf2
  set D := Finset.univ.sup d
  have hd : ∀ b, d b ≤ D := fun b => Finset.le_sup (Finset.mem_univ b)
  have hKn := fun δ => PhiModuleTheory.D.NullFamilyProducts.ker_row_null hK δ
  refine ⟨ε.trans Φ, fun δ => newFrameKernel ϖ qG' qG (K δ), C1 + D + C2, ⟨fun δ x J => ?_, fun δ J J' h => ?_,
    fun δ a j b l b' => ?_, fun δ J => ?_, fun a δ y jb => (hP a).2.1.act δ y jb,
    fun a δ jb => PhiModuleTheory.D.NullFamilyProducts.ker_row_null (hP a).1 δ jb, fun i x hx J => ?_, fun i x hx => ?_,
    fun a i y => (hP a).2.1.fil i y⟩, hback⟩
  · change adicSum₂ I (fun Lk => polynomialMulMatrix qG' J Lk * ε (M.act δ x) Lk) = _
    simp only [hDM.act, pair, hback x]
    exact action_eq_sum_newFrameKernel ϖ G qG hG G' qG' hG' (ptAct δ.1) (W δ) (K δ) (hKn δ) (hRep δ) _ J
  · exact newFrameKernel_eq_zero_of_lt ϖ hid G qG hG G' qG' hG' (ptAct δ.1) (W δ) (K δ) (hKn δ) (hRep δ)
      (fun p a' a₁ b' b h => (htri δ p a' a₁ b' b).1 h) J J'.2.1 J'.2.2 h J'.1
  · exact newFrameKernel_diag ϖ hid G qG hG G' qG' hG' (ptAct δ.1) (W δ) (K δ) (hKn δ) (hRep δ) (Kd a δ) (Wd a δ)
      (PhiModuleTheory.D.NullFamilyProducts.ker_row_null (hP a).1 δ) ((hP a).2.2 δ) a (fun p b' b => (htri δ p a a b' b).2) j b l b'
  · exact (rows_newFrameKernel ϖ G qG hG G' qG' hG' (ptAct δ.1) (W δ) (K δ) (hKn δ) (hRep δ) J).1
  · change adicSum₂ I (fun Lk => polynomialMulMatrix qG' J Lk * ε x Lk) ∈ _
    exact sum_polynomialMulMatrix_mem_filtration_sub_degree ϖ 𝔪 qG' hC1 (ε x) d hd i (C1 + D + C2) (by omega) (fun Lk => by
      rw [← hdeg]; exact (hDM.fil (i + (C1 + D + C2)) x).1 hx Lk) J
  · refine (hDM.fil i x).2 fun Lk => ?_
    rw [hback]
    exact sum_polynomialMulMatrix_mem_filtration_of_degree_le ϖ 𝔪 qG hC2 _ i (C1 + D + C2) (by omega) hx Lk (deg Lk) (by rw [hdeg]; omega)

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem null_comp_inj {B : Type} [CommRing B] {I : Ideal B} {X Y : Type} {g : Y → B} (hg : IsNull I g)
    {f : X → Y} (hf : Function.Injective f) : IsNull I (fun x => g (f x)) :=
  fun N => (hg N).preimage hf.injOn

theorem blk_pick {B : Type} [CommRing B] (I : Ideal B) [IsAdicComplete I B] {X0 β' : Type} [Fintype β'] {n : ℕ}
    (a₀ : Fin n) (R : X0 × (Fin n × β') → B) (μ : X0 × β' → B) (hR : IsNull I R) :
    adicSum₂ I (fun J => R J * (if J.2.1 = a₀ then μ (J.1, J.2.2) else 0)) =
      adicSum₂ I (fun lb => R (lb.1, (a₀, lb.2)) * μ lb) := by
  have h2 : IsNull I (fun lb : X0 × β' => R (lb.1, (a₀, lb.2)) * μ lb) :=
    PhiModuleTheory.D.NullFamilyProducts.null_mul_right I (null_comp_inj hR (f := fun lb : X0 × β' => (lb.1, (a₀, lb.2)))
      fun x y e => by simpa [Prod.ext_iff] using e) _
  rw [nsum_prod_fintype I _ (PhiModuleTheory.D.NullFamilyProducts.null_mul_right I hR _), nsum_prod_fintype I _ h2, Fintype.sum_prod_type,
    Finset.sum_eq_single a₀]
  · simp
  · intro a' _ ha
    exact Finset.sum_eq_zero fun b' _ => nsum_eq_zero_of_forall_eq_zero₂ I fun l => by simp [ha]
  · intro h
    exact absurd (Finset.mem_univ a₀) h

end FrameChangeMatrices

open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D FrameChangeMatrices in
theorem gaugeFlag : GaugeFlag := by
  intro F _ O L s S A _ ϖ 𝔪 B _ _ _ β β' _ _ _ _ n d deg W K M ε G G' Wd Kd P εP hid hdeg hK hDM hRep hP
    hpoly hinv htri
  have h1 : ∀ (x : Fin n × β') (y : β) (c : Cos L s), ∃ q : MvPolynomial (PositiveRootVariables L S) B, ∀ p : Pt L s S,
      p.1 = c → G p x y = MvPolynomial.eval (fun w => algebraMap O B (p.2 w.1 w.2)) q := fun x y => (hpoly x y).1
  choose qG0 hqG0 using h1
  have h2 : ∀ (y : β) (x : Fin n × β') (c : Cos L s), ∃ q : MvPolynomial (PositiveRootVariables L S) B, ∀ p : Pt L s S,
      p.1 = c → G' p y x = MvPolynomial.eval (fun w => algebraMap O B (p.2 w.1 w.2)) q := fun y x => (hpoly x y).2
  choose qG'0 hqG'0 using h2
  have : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B := hK.cpl
  obtain ⟨ε', T, C, hS, hback⟩ := exists_changeOfFrame_series hid hdeg hK hDM hRep hP hinv htri (fun c x y => qG0 x y c)
    (fun p x y => hqG0 x y p.1 p rfl) (fun c y x => qG'0 y x c) (fun p y x => hqG'0 y x p.1 p rfl)
  refine ⟨chainM hS, fun a₀ ha₀ => ?_⟩
  have h0 : (a₀ : ℕ) = 0 := Nat.le_zero.1 (ha₀ ⟨0, a₀.pos⟩)
  obtain ⟨ι, hses, hι⟩ := exists_shortExact_pieceSection_zero hS a₀ h0
  refine ⟨stableQuotientFiltered M (nSub ε' 1) (nSub_stable hS 1), ι, mkHom hS 1, hses, fun x j T' hT => ?_, chainQ hS a₀ h0⟩
  have hr := rows_polynomialMulMatrix ϖ G (fun c x y => qG0 x y c) (fun p x y => hqG0 x y p.1 p rfl) j.1 j.2
  have hT2 : Rows ϖ (cosetMonomialValue L s S B) (fun p b' => G p (a₀, b') j.2 * cosetMonomialValue L s S B j.1 p)
      (fun lb => polynomialMulMatrix (fun c x y => qG0 x y c) (j.1, j.2) (lb.1, (a₀, lb.2))) :=
    ⟨null_comp_inj hr.1 (f := fun lb : CosetMonomialIndex L s S × β' => (lb.1, (a₀, lb.2))) fun x y e => by
      simpa [Prod.ext_iff] using e, fun p b' => hr.2 p (a₀, b')⟩
  have hTe := MonomialIdentityTheorem.rows_unique ϖ (cosetMonomialValue L s S B) hid hT hT2
  rw [hι, hback, hTe]
  simp only [sig_coord]
  exact blk_pick _ a₀ _ _ (isNull_polynomialMulMatrix _ _ _)

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

def conjugatedClassicalAction (hh : Hyp L s) (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) (γ : L.IwahoriTorusMonoid) (p : Pt L s D) :
    spanV D lam O →ₗ[O] spanV D lam O :=
  translationOnMonomialSpan lam (ChangeOfWeight.LoCm.pointMatrixIntegral p) (ChangeOfWeight.LoCm.pointMatrixIntegral_uni p) ∘ₗ
    (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm.toLinearMap ∘ₗ
      ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s D hU γ ∘ₗ
        (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).toLinearMap ∘ₗ
          translationOnMonomialSpan lam (pointMatrixIntegralInv (ptAct γ.1 p)) (isUni_pinv _)

def untwistedMonomialSum (γ : L.IntegralMatrix₂) (p : Pt L s D) (x : EmbeddingMonomialIndex L D lam → O) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) F :=
  ∑ c, ((x c : O) : F) • ∑ c', cauchyBinetCoeff lam (lowB γ p) c c' • classicalMonomialPoly F lam c'

theorem map_subtype_sum_smul_monP (x : EmbeddingMonomialIndex L D lam → O) :
    map O.subtype (∑ c, x c • classicalMonomialPoly O lam c) = ∑ c, ((x c : O) : F) • classicalMonomialPoly F lam c := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, map_classicalMonomialPoly, ← smul_eq_C_mul]
  rfl

theorem eval_unitriangular_classicalMonomialPoly {M : D → Matrix (Fin L.m) (Fin L.m) F} (hM : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (M e)) (c : EmbeddingMonomialIndex L D lam) :
    eval (fun v => M v.1 v.2.1.1 v.2.1.2) (classicalMonomialPoly F lam c) = ∏ e : D, minorMonomial (wMult (lam e)) (c e) (M e) := by
  rw [eval_classicalMonomialPoly]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact congrArg _ (unitriangularOfCoords_upperEntries (hM e))

theorem Kop_coe (hh : Hyp L s) (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) (γ : L.IwahoriTorusMonoid) (p : Pt L s D)
    (w : spanV D lam O) : (conjugatedClassicalAction lam hh hlam hU γ p w : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) =
      unipotentTupleLeftTranslation (ChangeOfWeight.LoCm.pointMatrixIntegral p) (((monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm
        (ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s D hU γ
          (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu (translationOnMonomialSpan lam (pointMatrixIntegralInv (ptAct γ.1 p)) (isUni_pinv _) w))) :
            spanV D lam O) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) := rfl

theorem res_symm (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) (f : ChangeOfWeight.LoCm.classicalSpace lam s D) :
    resPt s (((monomialSpanEquivClassicalSpace (s := s) (D := D) lam hτ hτu).symm f : spanV D lam O) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) =
      (f : PointFunctionSpace L s D O) := by
  rw [← phi_apply lam hτ hτu, LinearEquiv.apply_symm_apply]

theorem per_c (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p p'' : Pt L s D) (c : EmbeddingMonomialIndex L D lam) :
    (∏ e : D, minorMonomial (wMult (lam e)) (c e) ((PointMatrix (ptAct γ p) e)⁻¹ * PointMatrix (ptAct γ p'') e)) * dTop lam γ p'' =
      ∑ c', cauchyBinetCoeff lam (lowB γ p) c c' * ∏ e : D, minorMonomial (wMult (lam e)) (c' e) ((PointMatrix p e)⁻¹ * PointMatrix p'' e) := by
  rw [topCoeff_eq_prod_character_lowerFactor lam hh hγ p'', ← Finset.prod_mul_distrib, ← prod_monomial_mul_eq_sum_cauchyBinetCoeff]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [mul_comm, ← minorMonomial_mul_lowerTriangular _ _ _ (low_lower hh hγ p'' e), low_step hh hγ p p'' e]

theorem untwisting_identity (hh : Hyp L s) (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) (γ : L.IwahoriTorusMonoid) (p : Pt L s D)
    (x : EmbeddingMonomialIndex L D lam → O) (hw : ∑ c, x c • classicalMonomialPoly O lam c ∈ spanV D lam O) :
    map O.subtype (conjugatedClassicalAction lam hh hlam hU γ p ⟨_, hw⟩ : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) =
      C (algebraicWeightAtPoint lam γ.1 p * (dTop lam γ.1 p)⁻¹) * untwistedMonomialSum lam γ.1 p x := by
  rw [← sub_eq_zero]
  refine dens (ι := D) (fun ⟨e⟩ => infinite_of _ (hh.hτ e) (hh.hτu e))
    (fun e => (PointMatrix p e)⁻¹ * omap O L.m ((L.τ e).mapMatrix p.1.rep))
    (fun e => ChangeOfWeight.LowerUpperIntegrality.uni_mul (ChangeOfWeight.LowerUpperIntegrality.uni_inv (pointMatrix_isUnitriangular p e)) (uni_map' _ (uni_map' _ p.1.rep_uni)))
    (fun e : D => ((L.τ e L.ϖp : O) : F)) (fun e h0 => hh.hτ e (Subtype.ext h0)) s _ fun x' => ?_
  let p'' : Pt L s D := (p.1, fun e r => x' (e, r))
  have hG : ∀ e : D, (PointMatrix p e)⁻¹ * omap O L.m ((L.τ e).mapMatrix p.1.rep) *
      scaledUnitriangular (fun e : D => ((L.τ e L.ϖp : O) : F)) s (fun w => ((x' w : O) : F)) e = (PointMatrix p e)⁻¹ * PointMatrix p'' e :=
    fun e => by
      show _ = (PointMatrix p e)⁻¹ * omap O L.m (ChangeOfWeight.LoCm.pointMatrixIntegral p'' e)
      rw [omap_pointMatrixIntegral p'' e, mul_assoc]
  simp only [hG]
  rw [map_sub, map_mul, eval_C, Kop_coe, eval_map_leftTranslation_pointMatrix, res_symm, clAct_apply, phi_apply,
    coe_translationOnMonomialSpan, Subring.coe_mul, restrict_leftTranslation_pointMatrixInv, map_subtype_sum_smul_monP]
  simp only [untwistedMonomialSum, map_sum, smul_eval, eval_unitriangular_classicalMonomialPoly lam (pointMatrix_inv_mul_isUnitriangular (ptAct γ.1 p) (ptAct γ.1 p'')),
    eval_unitriangular_classicalMonomialPoly lam (pointMatrix_inv_mul_isUnitriangular p p'')]
  have hER : (∑ c, ((x c : O) : F) * ∏ e : D, minorMonomial (wMult (lam e)) (c e)
      ((PointMatrix (ptAct γ.1 p) e)⁻¹ * PointMatrix (ptAct γ.1 p'') e)) * dTop lam γ.1 p'' =
      ∑ c, ((x c : O) : F) * ∑ c', cauchyBinetCoeff lam (lowB γ.1 p) c c' *
        ∏ e : D, minorMonomial (wMult (lam e)) (c' e) ((PointMatrix p e)⁻¹ * PointMatrix p'' e) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, per_c lam hh γ.2 p p'' c]
  have hr := ratio_const lam hh hU hlam γ.2 p'' p
  have h0 := d0_ne lam hh hU γ.2 p
  change algebraicWeightAtPoint lam γ.1 p'' * _ - algebraicWeightAtPoint lam γ.1 p * (dTop lam γ.1 p)⁻¹ * _ = 0
  rw [← hER]
  field_simp
  linear_combination (∑ c, ((x c : O) : F) * ∏ e : D, minorMonomial (wMult (lam e)) (c e)
      ((PointMatrix (ptAct γ.1 p) e)⁻¹ * PointMatrix (ptAct γ.1 p'') e)) * hr

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem map_comp {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (ν : D → Fin L.m → ℤ)
    (φ : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R) :
    map f (weightedHomogeneousComponent wVar ν φ) = weightedHomogeneousComponent wVar ν (map f φ) := by
  classical
  ext d
  rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_weightedHomogeneousComponent, CompatibilityTheory.MvPolynomial.coeff_weightedHomogeneousComponent, CompatibilityTheory.MvPolynomial.coeff_map]
  split_ifs <;> simp

theorem weightedHomogeneousComponent_classicalMonomialPoly {R : Type} [CommRing R] (ν : D → Fin L.m → ℤ) (c : EmbeddingMonomialIndex L D lam) :
    weightedHomogeneousComponent wVar ν (classicalMonomialPoly R lam c) = if ν = classicalMonomialWeight lam c then classicalMonomialPoly R lam c else 0 := by
  classical
  exact weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (classicalMonomialPoly_isWeightedHomogeneous lam R c))

theorem component_untwistedMonomialSum (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s D) {ν ν' : D → Fin L.m → ℤ}
    (hkw : weightSortKey ν' ≤ weightSortKey ν) (x : EmbeddingMonomialIndex L D lam → O) (hxs : ∀ c, x c ≠ 0 → classicalMonomialWeight lam c = ν) :
    weightedHomogeneousComponent wVar ν' (untwistedMonomialSum lam γ p x) =
      ∑ c, ((x c : O) : F) • (if ν' = classicalMonomialWeight lam c then cauchyBinetCoeff lam (lowB γ p) c c • classicalMonomialPoly F lam c else 0) := by
  classical
  rw [untwistedMonomialSum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_sum]
  by_cases hx : x c = 0
  · simp [hx]
  congr 1
  simp only [map_smul, weightedHomogeneousComponent_classicalMonomialPoly]
  rw [Finset.sum_eq_single c]
  · split_ifs <;> simp
  · intro c' _ hc'
    by_cases hb : cauchyBinetCoeff lam (lowB γ p) c c' = 0
    · simp [hb]
    · have hlt := weightSortKey_lt_of_rowLe lam (rowLe_of_cauchyBinetCoeff_ne_zero lam (low_lower hh hγ p) hb) hc'
      rw [if_neg]
      · simp
      · intro h
        rw [← h, hxs c hx] at hlt
        exact absurd hkw (not_le.2 hlt)
  · simp

theorem weightedHomogeneousComponent_sum_smul_monP (ν' : D → Fin L.m → ℤ) (x : EmbeddingMonomialIndex L D lam → O) :
    weightedHomogeneousComponent wVar ν' (∑ c, ((x c : O) : F) • classicalMonomialPoly F lam c) =
      ∑ c, ((x c : O) : F) • (if ν' = classicalMonomialWeight lam c then classicalMonomialPoly F lam c else 0) := by
  rw [map_sum]
  simp only [map_smul, weightedHomogeneousComponent_classicalMonomialPoly]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
