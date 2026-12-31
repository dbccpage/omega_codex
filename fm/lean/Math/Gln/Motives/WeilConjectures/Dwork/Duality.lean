import Gln.Motives.WeilConjectures.Dwork.TraceFormula

open Finset Classical

noncomputable section
namespace Weil
variable {K σ : Type} [NontriviallyNormedField K] [Fintype σ]

theorem pairing_cut {x y : Form K σ} :
    pairing constantTerm (cut K 𝔸.box x) y = pairing constantTerm x (cut K 𝔻.box y) := by
  simp [pairing, constantTerm, kernel_apply_apply, cut_apply, Box.mem_def, level]
  grind

theorem Lifting.eigenvalues_eq_dual {F : Type*} [Field F] [L : Lifting K F] (G : MvPolynomial σ F) :
    L.eigenvalues 𝔻.box G 𝔻 =
      L.eigenvalues 𝔸.box (-G) 𝔸 ∘ ((lefschetz K F / 𝕋) ^ Fintype.card σ / ·) := by
  have h := L.lifts G
  rw [h.neg.eigenvalues_eq]
  ext p
  refine .symm <| mult_eq_of_pairing (n := Fintype.card σ) (j := deg(p))
    (h.neg.riesz 𝔸 · |>.1) (h.riesz 𝔻 · |>.1) ((pairing constantTerm).domRestrict₁₂ _ _)
    (fun e ↦ ⟨?left, ?right⟩) (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?adjoint) (by simp)
  case left | right =>
    refine fun x zero ↦ forms_ext.2 fun I card a mem ↦ ?_
    suffices dual : Pi.single Iᶜ (Pi.single (-a) 1) ∈ forms (robba K) _ _ by
      simpa [LinearMap.domRestrict₁₂_apply, pairing, constantTerm_single, Pi.single_apply,
        apply_ite, ite_apply, smul_eq_zero_iff_eq] using zero ⟨_, dual⟩
    refine single_mem_forms (mem_step.2 ⟨single_mem_kothe, ?_⟩) ?_
    ·
      simpa [Pi.single_apply] using! fun v ↦ by grind [level, mem v, Pi.neg_apply, mem_compl]
    ·
      grind [card_add_card_compl]
  case adjoint =>
    choose mem _ using mem_forms.1 hx
    choose mem' levels using mem_forms.1 hy
    have disc (I) : IsOverconvergent (y I) :=
      ⟨mem' I, fun a ne v ↦ show 0 ≤ a v by grind [level, (levels I a ne).1 v]⟩
    have cut_right (z) : pairing constantTerm x (cut K 𝔻.box z) = pairing constantTerm x z := by
      rw [← pairing_cut, cut_eq_self hx]
    constructor
    ·
      simpa [LinearMap.domRestrict₁₂_apply, φ, pairing_cut, cut_eq_self hy, cut_right,
        neg_add_eq_sub, field, NeZero.ne] using
        pairing_twist _ (Nat.card F : K) fun I J ↦
          (h.isExp 1 0 h).constantTerm_kernel (n := Nat.card F) (disc J) (mem I)
    ·
      simpa [LinearMap.domRestrict₁₂_apply, pairing_cut, cut_eq_self hy, cut_right] using
        pairing_koszul _ fun v I J ↦ (disc J).constantTerm_nabla (P := -L.lift G) (mem I) v

end Weil
