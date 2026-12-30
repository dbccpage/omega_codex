import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.Defs
import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.EquationUnit

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {M : Amb K P} {A I : Bool → K.Mod Unit} {X Z W : K.Mod Unit} {Θ m c : ℝ}

theorem le_dim_glued (h : 𝒦.Scale m) (f : 𝒦.Frame M) (hΘ : 1 ≤ Θ) (deg : ∀ i, 4 * Θ ≤ M.deg i) (v : ∀ i, 𝒦.Vanishing M Θ i (I i))
    (a : ∀ i, A i ≤ M.source) (near : ∀ i, 𝒦.length M (A !i) (A i ⊔ 𝒦.jet M (2 * Θ)) ≤ c) :
    𝒦.dim M Θ (A true) + 𝒦.dim M Θ (A false) ≤ 𝒦.dim M Θ ((A false ⊔ I true ⊔ 𝒦.zero M Θ) ⊓ (A true ⊔ I false)) +
      𝒦.dim M Θ ((A false ⊔ I false ⊔ 𝒦.zero M Θ) ⊓ (A true ⊔ I true)) + 2 * c + 2 := by
  have l (i) := (v i).le
  have key (i) : 𝒦.dim M Θ (A true ⊔ A false ⊔ (I true ⊔ I false)) + 𝒦.dim M Θ (A i) ≤
      𝒦.dim M Θ (A i ⊔ I true) + 𝒦.dim M Θ (A i ⊔ I false) + c + 1 := by
    have s := 𝒦.dim_submodular M Θ (A i ⊔ I true) (A i ⊔ I false)
    rw [← sup_sup_distrib_left] at s
    rw [show A true ⊔ A false = A (!i) ⊔ A i by cases i <;> simp [sup_comm], sup_assoc, 𝒦.dim_sup_eq M Θ (A !i) (A i ⊔ (I true ⊔ I false))]
    have jet := (f.jet_le_vanishing v hΘ deg).trans (show 21 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 by linarith [h.tiny 2])
    have j := sup_le (l true) (l false)
    generalize I true ⊔ I false = J at *
    linarith [near i, 𝒦.dim_le_dim M Θ (le_inf le_sup_left le_sup_left : A i ≤ (A i ⊔ I true) ⊓ (A i ⊔ I false)),
      𝒦.length_le_add M (A !i) (𝒦.jet M (2 * Θ)) (A i ⊔ J ⊔ 𝒦.zero M Θ),
      𝒦.length_mono M (le_refl (𝒦.jet M (2 * Θ))) (sup_le_sup_right (le_sup_right : J ≤ A i ⊔ J) (𝒦.zero M Θ)),
      𝒦.length_mono M (le_refl (A !i)) (show A i ⊔ 𝒦.jet M (2 * Θ) ≤ 𝒦.jet M (2 * Θ) ⊔ (A i ⊔ J ⊔ 𝒦.zero M Θ) from
        sup_le (le_sup_of_le_right (le_sup_of_le_left le_sup_left)) le_sup_left)]
  have p := 𝒦.dim_modular M Θ (A false ⊔ I true) (A true ⊔ I false)
  have q := 𝒦.dim_modular M Θ (A false ⊔ I false) (A true ⊔ I true)
  rw [sup_sup_sup_comm, sup_comm (A false) (A true)] at p q
  rw [sup_comm (I false) (I true)] at q
  linarith [key true, key false]

theorem Data.Solves.dim_inf_le (s : 𝒦.Solves M 1 1 Θ X Z W) (v : M.Valid) (hΘ : Θ ≤ 𝒦.H) (x : X ≤ M.source) :
    𝒦.dim M Θ ((Z ⊔ 𝒦.zero M Θ) ⊓ X) ≤ 𝒦.dim M Θ W + 𝒦.η := by
  obtain ⟨l, -, c⟩ := s
  simp only [mul_one, Amb.one_source, inf_comm X] at l c
  linarith [𝒦.dim_le_add M Θ ((Z ⊔ 𝒦.zero M Θ) ⊓ X) W,
    𝒦.length_mono M (le_refl ((Z ⊔ 𝒦.zero M Θ) ⊓ X)) (show W ⊔ 𝒦.zero M 𝒦.H ≤ W ⊔ 𝒦.zero M Θ by gcongr)]

end RankTwoForms.Lift.Kit
