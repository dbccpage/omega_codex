import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Relabelling
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.KunnethProduct

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Kernel

variable {Ω : Lin} [Tensor Ω] {J : Type} [Preorder J] {A E : Cx Ω J} {S : J}

theorem Kernel.h_const {I Λ : Type} [DecidableEq I] (n j) : (const Λ E S : Kernel Ω I Λ).h n j = E.h n S := by
  have t (E : Cx Ω J) : E.In fun _ => ⊤ := fun _ _ => trivial
  have := congrArg (QuasiIsoClass.lift (·.h n S) fun _ _ _ _ _ q => by rw [q.h_eq]) (Cx.cl_one_mul (t E))
  rw [QuasiIsoClass.lift_cl _ _ (t _), QuasiIsoClass.lift_cl _ _ (t _)] at this
  have m {n} {x : E.degrees × E.ι → Ω.M} : (fun p => x p.2) ∈ ((Cx.one Ω J).mul E).sub n S ↔ x ∈ ((const Λ E S : Kernel Ω I Λ).spaces Unit).sub j n () := by
    have e (a) (y : Unit → Ω.M) : y ∈ (if a = n then ⊤ else ⊥ : Ω.Sub Unit) ↔ a ≠ n → y = 0 := by split <;> simp [*]
    simp [e, funext_iff, sub_eq_zero, eq_comm (a := n)]
  exact (h_eq_of_bijective (A := ((const Λ E S : Kernel Ω I Λ).spaces Unit).twist j) (E := (Cx.one Ω J).mul E) (.pull Prod.snd) (by simp)
    (fun n => le_antisymm (map_le_iff.2 fun x h => by simpa only [Lin.Sub.mem_comap, Mat.pull_app] using m.2 h) fun x h => ⟨fun p => x ((), p), m.1 h, by simp⟩)
    (by simp [funext_iff]) n).trans this

theorem Kernel.h_const_mul {I Λ : Type} [DecidableEq I] {G : Cx Ω (Finset I)} {S} (K : Kernel Ω I Λ) (e : ∀ n T, G.sub n (S \ K.coins ∪ T) = G.sub n S) (n j) :
    ((const Λ G S).mul K).h n j = ((K.act G).twist j).h n S := by
  have s : (G.oper.sub S).tens K.sub = (K.eval G S).sub := by ext x; refine .trans ?_ (mem_eval (x := x)).symm; simp [e, and_comm]
  rw [← h_eval]
  exact h_eq_of_bijective (A := (((const Λ G S).mul K).spaces Unit).twist j) (E := ((K.eval G S).spaces Unit).twist j) 1 (fun _ => by simp only [Mat.one_app])
    (fun n => (Lin.Sub.map_one _).trans (congrArg (· ⊓ _ ⊓ _) s)) (fun _ h => (Mat.one_app _).symm.trans h) n

namespace Cx
variable (i : ∀ n m, Indep (A.sub n S) (E.sub m S))
include i

theorem hasSum_h_mul (n) : HasSum (fun a => A.h (n - a) S * E.h a S) ((A.mul E).h n S) := by
  let G : Cx Ω (Finset Empty) := A.comap (fun _ => S) monotone_const
  let K : Kernel Ω Empty Unit := const Unit E S
  have k : Indep (Lin.Sub.pi fun n : G.degrees => A.sub n S) (Lin.Sub.pi fun m : E.degrees => E.sub m S) := by indep
  have := Kernel.hasSum_h_mul (K := const Unit G ∅) (K' := K) k n 0
  rw [h_const_mul _ (fun _ _ => rfl)] at this
  simp only [K, h_const] at this
  rw [h_eq_of_bijective (A := (K.act G).twist 0) (E := A.mul E) (S' := S) 1 (fun _ => by simp [Test.sign, FreeIntComplex.sign, K, G]) (fun n => by ext; simp [K, G]) (by simp)] at this
  exact this

theorem euler_mul : (A.mul E).euler S = A.euler S * E.euler S := by
  have s (E : Cx Ω J) : HasSum (fun n : ℤ => (-1) ^ n * E.h n S) (E.euler S) := by
    rw [euler, finsum_eq_sum _ ((E.finite_h S).subset (Function.support_mul_subset_right ..))]; exact hasSum_sum_of_ne_finset_zero (by simp; tauto)
  have := (s A).mul (s E) (summable_mul_of_summable_norm (s A).summable.norm (s E).summable.norm)
  refine (s _).unique (((Equiv.hasSum_iff ⟨fun p : ℤ × ℤ => (p.1 - p.2, p.2), fun p => (p.1 + p.2, p.2), fun _ => by simp, fun _ => by simp⟩).2 this).prod_fiberwise
    fun n => ((hasSum_h_mul i n).mul_left _).congr_fun fun a => ?_)
  simp [zpow_sub₀]; field

end Cx
end SteinbergForms.Descent
