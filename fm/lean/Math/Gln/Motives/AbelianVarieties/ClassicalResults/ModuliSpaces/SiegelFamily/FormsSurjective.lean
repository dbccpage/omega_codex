import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex MvPolynomial
open AppellHumbert₂ (E Period lat Theta Principal fac)
open scoped Real

namespace FormsOntoTheta
variable {g n d e : ℕ}

theorem eval_smul {ι : Type} {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous e) (c : ℂ) (x : ι → ℂ) :
    eval (c • x) Q = c ^ e * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hQ.degree_eq_sum_deg_support hs]
  ring

theorem fac_pow (w z : E g) : fac ((d : ℂ) • 1) w z ^ e = fac (((e * d : ℕ) : ℂ) • 1) w z := by
  have h : ∀ (c : ℂ) (x : E g), (c • (1 : E g →L[ℂ] E g)) x = c • x := fun _ _ => rfl
  rw [fac, fac, ← Complex.exp_nat_mul]
  simp only [h, inner_smul_right]
  congr 1
  push_cast
  ring

theorem theta_eval (F : Frame g n d) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q.IsHomogeneous e) :
    Theta F.Ω (((e * d : ℕ) : ℂ) • 1) (F.χ ^ e) fun z => eval (F.θ z) Q where
  diff := by
    have h := fun i => (F.theta i).diff
    simp only [eval_eq']
    fun_prop
  shift a v := by
    have h : F.θ (v + lat F.Ω a) = (F.χ a * fac ((d : ℂ) • 1) (lat F.Ω a) v) • F.θ v :=
      funext fun i => (F.theta i).shift a v
    rw [h, eval_smul hQ, mul_pow, fac_pow, Pi.pow_apply]

def ev (F : Frame g n d) (e : ℕ) : homogeneousSubmodule (Fin (n + 1)) ℂ e →ₗ[ℂ] E g → ℂ where
  toFun Q z := eval (F.θ z) Q.1
  map_add' P Q := funext fun z => by simp
  map_smul' c Q := funext fun z => by simp

theorem ker_ev (F : Frame g n d) (e : ℕ) :
    LinearMap.ker (ev F e) = (F.van e).comap (homogeneousSubmodule (Fin (n + 1)) ℂ e).subtype := by
  ext Q
  have h1 : Q ∈ (F.van e).comap (homogeneousSubmodule (Fin (n + 1)) ℂ e).subtype ↔ ∀ z, eval (F.θ z) Q.1 = 0 := by
    rw [Submodule.mem_comap, Frame.van, Submodule.mem_inf, Submodule.restrictScalars_mem, mem_vanishingIdeal_iff,
      Set.forall_mem_range, Submodule.subtype_apply]
    simp only [aeval_eq_eval]
    exact and_iff_right Q.2
  rw [h1, LinearMap.mem_ker, funext_iff]
  rfl

end FormsOntoTheta
open FormsOntoTheta

theorem onto : AppellHumbertInputs → StOnto := by
  rintro ⟨-, -, -, -, -, -, hc⟩ g n d e F f hd he hH hf
  have : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ e) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ e)
  have h1 := (ev F e).finrank_range_add_finrank_ker
  rw [ker_ev, (Submodule.comapSubtypeEquivOfLe (show F.van e ≤ _ from inf_le_left)).finrank_eq, hH] at h1
  have h2 : Module.finrank ℂ (LinearMap.range (ev F e)) = (e * d) ^ g := by omega
  by_contra hne
  let b := Module.finBasisOfFinrankEq ℂ _ h2
  have hb : LinearIndependent ℂ fun i => (b i : E g → ℂ) :=
    b.linearIndependent.map' (LinearMap.range (ev F e)).subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent ℂ (Fin.cons f (fun i => (b i : E g → ℂ)) : Fin ((e * d) ^ g + 1) → E g → ℂ) := by
    refine hb.finCons fun hm => hne ?_
    obtain ⟨Q, hQ⟩ : f ∈ LinearMap.range (ev F e) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).2) hm
    exact ⟨Q.1, Q.2, fun z => (congrFun hQ z).symm⟩
  refine absurd (hc g F.Ω (e * d) _ (F.χ ^ e) _ F.principal (Nat.mul_pos he hd) (fun a => ?_) (fun i => ?_) hli) (by omega)
  · exact pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [F.norm]; exact one_ne_zero))
  · refine Fin.cases hf (fun i => ?_) i
    obtain ⟨Q, hQ⟩ := (b i).2
    rw [Fin.cons_succ, ← hQ]
    exact theta_eval F Q.2

end AbelianMotives.ClassicalResults₂.SiegelFamily
