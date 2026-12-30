import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.KroneckerPowers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
section

open Matrix PadicHodge
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.MatrixFunctionToGL
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
def toGL {N : ℕ} (S : Subgroup (Γ p)) (f : Γ p → Matrix (Fin N) (Fin N) (Qp p)) (u : Γ p) : GL (Fin N) (Qp p) :=
  if h : u ∈ S ∧ f u * f u⁻¹ = 1 ∧ f u⁻¹ * f u = 1 then ⟨f u, f u⁻¹, h.2.1, h.2.2⟩ else 1

variable {N : ℕ} {S : Subgroup (Γ p)} {f : Γ p → Matrix (Fin N) (Fin N) (Qp p)}

theorem toGL_val (hm : ∀ a ∈ S, ∀ b ∈ S, f (a * b) = f a * f b) (h1 : f 1 = 1) {u : Γ p} (hu : u ∈ S) :
    (toGL S f u).val = f u := by
  have a : f u * f u⁻¹ = 1 := by rw [← hm _ hu _ (S.inv_mem hu), mul_inv_cancel, h1]
  have b : f u⁻¹ * f u = 1 := by rw [← hm _ (S.inv_mem hu) _ hu, inv_mul_cancel, h1]
  rw [toGL, dif_pos ⟨hu, a, b⟩]

theorem toGL_isRepL (hS : IsOpen (S : Set (Γ p))) (hm : ∀ a ∈ S, ∀ b ∈ S, f (a * b) = f a * f b) (h1 : f 1 = 1)
    (hc : ContinuousOn f S) : IsRepL S (toGL S f) := by
  refine ⟨hS, fun a ha b hb => Units.ext ?_, hc.congr fun u hu => toGL_val hm h1 hu⟩
  rw [Units.val_mul, toGL_val hm h1 (S.mul_mem ha hb), toGL_val hm h1 ha, toGL_val hm h1 hb, hm a ha b hb]

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_kroneckerPow {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) : Continuous (tupleKroneckerPower d : Matrix ι ι R → _) :=
  continuous_pi fun i => continuous_pi fun j => by
    simp only [tupleKroneckerPower_apply]
    exact continuous_finset_prod _ fun t _ => (continuous_apply (j t)).comp (continuous_apply (i t))

theorem cont_kron {ι κ : Type} : Continuous (fun x : Matrix ι ι R × Matrix κ κ R => kroneckerMap (· * ·) x.1 x.2) :=
  continuous_pi fun i => continuous_pi fun j => by
    simp only [kroneckerMap_apply]
    exact (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)

theorem cont_transpose {ι : Type} : Continuous (fun x : Matrix ι ι R => xᵀ) :=
  continuous_pi fun i => continuous_pi fun j => by
    simp only [transpose_apply]
    exact (continuous_apply i).comp (continuous_apply j)

theorem exists_left_inverse_basis_matrix {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]
    (Γ Γi : Subgroup G) (T : G → Matrix ι ι F) :
    ∃ L : Matrix (Fin (auxSpaceFinrank Γ Γi T)) (Fin (dA Γi T) → ι × ι) F, L * BasisColumnMatrix₂ Γ Γi T = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (BasisColumnMatrix₂ Γ Γi T).mulVecLin
    (LinearMap.ker_eq_bot.2 mm_mulVec_injective)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have e : LinearMap.toMatrix' ((BasisColumnMatrix₂ Γ Γi T).mulVecLin) = BasisColumnMatrix₂ Γ Γi T := LinearMap.toMatrix'_toLin' _
  rw [← e, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

end
end EichlerShimuraIwahori.MatrixFunctionToGL
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.LocalOpenSubgroupContinuity
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction EichlerShimuraIwahori.KroneckerScalarCriterion EichlerShimuraIwahori.NonSeparableElementsSpan EichlerShimuraIwahori.MatrixFunctionToGL
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k K : Fld} {r : Rep n (Ol p)}

variable (p k K) in
def LocalPreimageSubgroup (j : Qb →+* Ql p) : Subgroup (Γ p) := (GaloisIntersection k K).comap (res j)

theorem isOpen_hl [NumberField k] [FiniteDimensional ℚ K] (j : Qb →+* Ql p) : IsOpen (LocalPreimageSubgroup p k K j : Set (Γ p)) :=
  ((isOpen_Gal k).inter (isOpen_Gal K)).preimage (LarsenPink.res_cont j)

theorem res_mem {j : Qb →+* Ql p} {u : Γ p} (hu : u ∈ LocalPreimageSubgroup p k K j) : res j u ∈ GaloisIntersection k K := hu

theorem continuousOn_kroneckerPow_lm {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {s : Set X}
    {f : X → Matrix ι ι (Ql p)} (hf : ContinuousOn f s) (d : ℕ) :
    ContinuousOn (fun u => tupleKroneckerPower d (lm (f u))) s :=
  (continuous_kroneckerPow d).comp_continuousOn (cont_kron.comp_continuousOn (hf.prodMk continuousOn_const))

variable (hr : IsRep (Gal k) r) (j : Qb →+* Ql p)
include hr

theorem cont_rho : ContinuousOn (fun u => rho r (res j u)) (LocalPreimageSubgroup p k K j) :=
  hr.2.comp (LarsenPink.res_cont j).continuousOn fun _ hu => (res_mem hu).1

theorem continuousOn_rho_inv : ContinuousOn (fun u => rho r (res j u)⁻¹) (LocalPreimageSubgroup p k K j) :=
  hr.2.comp ((LarsenPink.res_cont j).inv).continuousOn fun _ hu => (Gal k).inv_mem (res_mem hu).1

theorem cont_T : ContinuousOn (fun u => Tm r (res j u)) (LocalPreimageSubgroup p k K j) :=
  (continuous_kroneckerPow _).comp_continuousOn (cont_kron.comp_continuousOn ((cont_rho hr j).prodMk
    (cont_transpose.comp_continuousOn (continuousOn_rho_inv hr j))))

theorem cont_Y : ContinuousOn (fun u => KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j u)) (LocalPreimageSubgroup p k K j) :=
  continuousOn_kroneckerPow_lm (cont_T hr j) _

theorem tau_eq {L : Matrix (Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)))
    (Fin (dA (CyclotomicKernelSubgroup₂ p k K) (Tm r)) → (Fin (dd n) → Fin n × Fin n) × (Fin (dd n) → Fin n × Fin n)) (Ql p)} (hL : L * BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) = 1)
    {g : G} (hg : g ∈ GaloisIntersection k K) :
    tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) g = L * KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r) g * BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) := by
  rw [Matrix.mul_assoc, kroneckerPowerRep_mul_basisColumnMatrix (repMatrix_mul_galoisIntersection hr) hg, ← Matrix.mul_assoc, hL, Matrix.one_mul]

theorem cont_tau : ContinuousOn (fun u => tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j u)) (LocalPreimageSubgroup p k K j) := by
  obtain ⟨L, hL⟩ := exists_left_inverse_basis_matrix (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)
  refine ContinuousOn.congr (f := fun u => L * KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j u) * BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r))
    ?_ fun u hu => tau_eq hr hL (res_mem hu)
  exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn (cont_Y hr j)

theorem continuousOn_tau_inv : ContinuousOn (fun u => tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j u)⁻¹) (LocalPreimageSubgroup p k K j) := by
  have h := (cont_tau hr j).comp continuous_inv.continuousOn (fun u hu => (LocalPreimageSubgroup p k K j).inv_mem hu)
  refine h.congr fun u _ => ?_
  simp [Function.comp_def, map_inv]

theorem cont_Z : ContinuousOn (fun u => ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j u)) (LocalPreimageSubgroup p k K j) :=
  cont_kron.comp_continuousOn ((cont_tau hr j).prodMk (cont_transpose.comp_continuousOn (continuousOn_tau_inv hr j)))

end
end EichlerShimuraIwahori.LocalOpenSubgroupContinuity
end
