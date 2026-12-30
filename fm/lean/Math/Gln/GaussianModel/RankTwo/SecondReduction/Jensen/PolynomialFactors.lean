import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Defs

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Lattices
open Congruence.Rows (Factors)

variable {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop} {T : Set Site} {jets : G → K.Mod Unit → K.Mod Unit → ℝ}
  {v ε l : ℝ} {R : Fld → K.Sub Unit}

variable (𝓕) in
def Proper : Prop := ∀ {l R}, 𝓕 l R → 0 ≤ l ∧ ∃ ϱ > 0, ∀ a, 1 - rk (R a) = ϱ

def Evaluation.ScalesBezoutBoundCost (E : Evaluation p 𝓕 T jets v ε) (S : Set Site) (l c : ℝ) (R : Fld → K.Sub Unit) : Prop := 0 ≤ c ∧
  ∀ (w) (s : Finset G) (a : G → Fld) (Z : G → K.Sub Unit), 0 ≤ w → w + l ≤ v → (∀ g ∈ s, On S (Z g) ∧ E.V (a g) ≤ Z g) →
    exc (E.P w) (s.inf fun g => Z g ⊔ R (a g)) ≤ c * exc (E.P (w + l)) (s.inf Z)

theorem Evaluation.scalesBezoutBoundCost_of_absorbs (E : Evaluation p 𝓕 T jets v ε) {S : Set Site} (c : S.Countable) (le : E.sites ⊆ S) (off : ∀ a, On Sᶜ (R a))
    (h : Absorbs E.sites ε v E.P E.V l R) : E.ScalesBezoutBoundCost S l (1 - rk (R 0) + ε / l) R := by
  obtain ⟨U, on, rank, sum⟩ := h
  obtain ⟨A, cA, onA⟩ := exists_on_family R
  obtain ⟨B, cB, onB⟩ := exists_on U
  obtain ⟨σ, fix, d⟩ := exists_perm_disjoint (S := E.sites ∪ A \ S) (A := S \ E.sites) (E.countable.union (cA.mono Set.sdiff_subset)) cB (c.mono Set.sdiff_subset)
    (by clear * -; grind)
  have onU : On Sᶜ (perm σ U) := On.mono (On.image (On.inter onB on) σ) <| by
    rintro _ ⟨x, ⟨b, n⟩, rfl⟩ m
    exact d.notMem_of_mem_left ⟨m, fun m => n (σ.injective (fix _ (.inl m)) ▸ m)⟩ ⟨x, b, rfl⟩
  refine ⟨(rk_nonneg U).trans (rank 0), fun w s a Z w0 fit z => ?_⟩
  have fixed {X : K.Sub Unit} (h : On E.sites X) : perm σ X = X := On.fixed (On.inl h) fix
  have fixR (a) : perm σ (R a) = R a := On.fixed (On.inr (On.inter (onA a) (off a))) fix
  have sum := (perm σ).mono (sum w (s.image a) w0 fit)
  simp only [Hom.map_sup, Hom.map_inf, Hom.map_finsetInf, fixR, fixed (E.on_P _), fixed (E.on_V _), inf_image, Function.comp_def] at sum
  have onZ : On S (s.inf Z) := Class.finsetInf _ fun g m => (z g m).1
  have le' : s.inf Z ⊓ perm σ U ⊔ s.inf (fun g => E.V (a g) ⊔ R (a g)) ≤ s.inf fun g => Z g ⊔ R (a g) := by
    refine Finset.le_inf fun g m => ?_
    grw [inf_le_left, Finset.inf_le m, Finset.inf_le m, (z g m).2]; simp
  calc _ ≤ exc (E.P (w + l) ⊓ perm σ U) (s.inf Z ⊓ perm σ U) := (excess_mono₃ sum le').trans (excess_sup_right_le ..)
    _ = rk U * exc (E.P (w + l)) (s.inf Z) := by
      simpa [mul_comm] using excess_inf_pow₃ (On.indep_compl (On.mono (E.on_P (w + l)) le) onU) (On.indep_compl onZ onU)
    _ ≤ _ := by grw [rank 0]; simp

variable (p T jets) in
theorem cost_exists_factor_bounds (h : Proper 𝓕) (f : Factors 𝓕 l R) : 0 ≤ l ∧ ∃ ϱ : ℝ → ℝ, Continuous ϱ ∧ 0 < ϱ 0 ∧ (∀ a, 1 - rk (R a) = ϱ 0) ∧
    ∀ {v ε} (E : Evaluation p 𝓕 T jets v ε) (S : Set Site) π, S.Countable → E.sites ⊆ S → (∀ a, On Sᶜ (perm π (R a))) → E.ScalesBezoutBoundCost S l (ϱ ε) fun a => perm π (R a) := by
  induction f with
  | one => exact ⟨le_rfl, fun _ => 1, by fun_prop, by simp [Evaluation.ScalesBezoutBoundCost]⟩
  | @mul l l' R R' U σ _ m on on' ih =>
    obtain ⟨l0, ϱ, cont, pos, eq, ih⟩ := ih
    obtain ⟨l0', ϱ', pos', eq'⟩ := h m
    refine ⟨by positivity, fun ε => (ϱ' + ε / l') * ϱ ε, by fun_prop, by positivity, fun a => ?_, fun {v ε} E S π c le off => ?_⟩
    · simp [(On.indep_compl (on a) (on' a)).rk_sup, eq, eq', mul_comm]
    obtain ⟨A, sA, cA, onA⟩ := On.exists_countable_family on
    obtain ⟨B, sB, cB, onB⟩ := On.exists_countable_family on'
    have cAB := (cA.union cB).image π
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint (S := π '' (A ∪ B) \ S) (cAB.mono Set.sdiff_subset) cAB c Set.disjoint_sdiff_right
    have same (a) : perm π (R a ⊔ perm σ (R' a)) = perm (g * π) (R a) ⊔ perm (g * π) (perm σ (R' a)) := by
      rw [← On.fixed (On.inter (On.image (Class.sup _ (On.inl (onA a)) (On.inr (onB a))) π) (off a)) fix]; simp [perm_mul]
    rw [← Set.image_comp, ← Equiv.Perm.coe_mul] at d
    simp only [same]; clear same fix off cAB; generalize g * π = π at d
    have off (a) : On (S ∪ π '' A)ᶜ (perm (π * σ) (R' a)) := by rw [perm_mul]; sites [onB a]
    obtain ⟨p₁, first⟩ := ih E S π c le fun a => by sites [onA a]
    obtain ⟨p₂, last⟩ := E.scalesBezoutBoundCost_of_absorbs (c.union (cA.image π)) (le.trans Set.subset_union_left) off (E.absorbs _ m fun a => by sites [off a])
    simp only [Emb.rk_eq, eq', perm_mul] at p₂ last
    refine ⟨by positivity, fun w s a Z w0 fit z => ?_⟩
    simp only [← sup_assoc]
    grw [last w s a _ w0 (by linarith) fun g m => ⟨Class.sup _ (On.inl (z g m).1) (On.inr (On.image (onA (a g)) π)), le_sup_of_le_left (z g m).2⟩,
      first _ s a Z (by positivity) (by linarith) z, mul_assoc, add_assoc, add_comm l']

end RankTwoForms.Integers.Jensen
