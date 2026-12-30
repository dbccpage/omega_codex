import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.NearlyCompleteLattices
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Charts

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Presents
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology Finset
open RankTwoForms.Integers.Frames (Flat)
variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} [Fintype α] {𝓢 : Surface K P} {X : Frame K P} {M N U V : K.Mod Unit} {A : P → K.Sub Unit}
  (p : Presents 𝓢 X M A) {w : Weight P}

theorem act_preact (U) : p.φ.act (p.φ.submodulePreimage U) = U := by
  have : p.φ.act (sub ⊤) = ⊤ := by rw [act_sub, show p.φ.image ⊤ = ⊤ from p.φ.surjective_iff.1 p.bijective.2, Lax.map_top]
  rw [Lax.map_top] at this
  simpa [this] using act_inf_preact p.φ ⊤ U

theorem surjective : Function.Surjective p.φ.act := fun U => ⟨_, p.act_preact U⟩
theorem le_iff : p.φ.act U ≤ p.φ.act V ↔ U ≤ V := act_le_act_iff p.bijective.1
theorem within_iff : p.φ.act U ≲ p.φ.act V ↔ U ≲ V := act_within_act_iff p.bijective.1
theorem len_eq (U V : K.Mod Unit) (v : U ≲ V := by within) : len (p.φ.act U) (p.φ.act V) = len U V := len_act p.bijective.1 U V

theorem act_univ (Y : α → K.Mod Unit) : (univ.sup fun a => p.φ.act (Y a)) = p.φ.act (univ.sup Y) := (apply_sup_eq_sup_comp _ (act_sup _) (act_bot _)).symm

variable (h : w = 𝓢.w ∨ w = 𝓢.g)
include h

theorem ae : ∀ᶠ z in w.ae, X.kernel z = p.φ.preimage (A z) := by
  obtain rfl | rfl := h; exacts [(eventually_sup.1 p.kernel).1, (eventually_sup.1 p.kernel).2]

theorem lenShare_eq (N U : K.Mod Unit) (m : P → ℝ) (v : U ≲ N := by within) (b : Bdd m := by fun_prop) :
    w.lenShare (vanish (p.φ.act N) A m) (p.φ.act U) = w.lenShare (vanish N X.kernel m) U := by
  have := v.act p.φ
  refine w.congr_ae ((p.ae h).mono fun z e => ?_) (bdd_len _ _) (bdd_len _ _)
  rw [vanish, vanish, e, ← p.len_eq U _, act_sup, ← preact_sub, p.act_preact, act_twist]

theorem flat_iff {Y : α → K.Mod Unit} {ρ δ θ} : Flat w A ρ δ θ (fun a => p.φ.act (Y a)) ↔ Flat w X.kernel ρ δ θ Y := by
  rw [Flat, p.surjective.forall, p.act_univ, ← act_twist]
  refine forall_congr' fun U => imp_congr_ctx p.le_iff fun l => ?_
  have := p.lenShare_eq h U (univ.sup Y) (fun _ => 0) ⟨θ, l⟩
  simp only [Weight.lenShare, vanish, twist_zero] at this
  simp only [this, fun a => p.len_eq (Y a) U ((Within.of_le (le_sup (mem_univ a))).trans ⟨θ, l⟩)]

omit h

theorem exists_chart {ψ : K.Map Unit Unit} (e : ψ.act (ball 0) = p.φ.act N) : ∃ φ : K.Map Unit Unit, φ.act (ball 0) = N ∧
    (∀ U, ψ.submodulePreimage (p.φ.act U) = φ.submodulePreimage U) ∧ ∀ᶠ z in 𝓢.g.ae, ψ.preimage (A z) = φ.preimage (X.kernel z) := by
  obtain ⟨φ, rfl⟩ := (Lin.Map.isUnit_iff.2 p.bijective).dvd (a := ψ)
  rw [act_mul] at e
  refine ⟨φ, (p.le_iff.1 e.le).antisymm (p.le_iff.1 e.ge), fun U => eq_of_forall_le_iff fun V => ?_, (p.ae (.inr rfl)).mono fun z e => ?_⟩
  · rw [← act_le_iff, ← act_le_iff, act_mul, p.le_iff]
  · ext; simp [e]

end RankTwoForms.Congruence.Fibre.Presents
