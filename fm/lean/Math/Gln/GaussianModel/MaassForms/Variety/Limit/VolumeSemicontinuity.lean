import Gln.GaussianModel.MaassForms.Variety.Order.Covering
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeUpperBound
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)} {v C : ℝ}

variable (ι) in
theorem exists_countable_conditions_vol_le_iff (C v : ℝ) : ∃ P : ℕ → ∀ (Ω : Lin) [Tensor Ω], Variety Ω ι → ℝ → Sys Ω → Prop,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω ι) (X), 𝓕.Rational X → (∀ i, 𝓕.deg X i ≤ C) →
      (𝓕.vol (𝓕.cls X) ≤ v ↔ ∀ j, ∀ᶠ n in 𝓕.𝒰, P j (Ω n) (𝓕.term n) (𝓕.unit n) (X n)) := 
  (Limit.exists_conditions_imp_vol_cls_le ι C v).imp fun P h I Ω _ _ 𝓕 X x d =>
    ⟨fun l => by simpa using (h I Ω 𝓕 X x).1 1 one_pos (by simpa) (by simpa), (h I Ω 𝓕 X x).2⟩

theorem vol_le_of_terms (x : 𝓕.Rational X) (h : ∀ᶠ n in 𝓕.𝒰, (𝓕.term n).family.Rational (fun _ => X n) ∧
    (∀ i, (𝓕.term n).family.deg (fun _ => X n) i ≤ C * 𝓕.unit n) ∧
      (𝓕.term n).family.vol ((𝓕.term n).family.cls fun _ => X n) ≤ v * 𝓕.unit n ^ Fintype.card ι) : 𝓕.vol (𝓕.cls X) ≤ v := by
  obtain ⟨P, t⟩ := Limit.exists_conditions_imp_vol_cls_le ι C v
  refine (t I Ω 𝓕 X x).2 fun j => h.mono fun n h => ?_
  simpa using ((t _ _ _ _ h.1).1 _ (𝓕.unit_pos n) h.2.1 h.2.2 j).exists

theorem vol_diagonal {X : ℕ → ∀ n, Sys (Ω n)} {u : ℕ → I → ℕ} {a : ι → ℝ} (h : ∀ᶠ m in atTop, (𝓕.scale (u m)).Rational (X m) ∧
    (∀ i, (𝓕.scale (u m)).deg (X m) i ≤ a i) ∧ (𝓕.scale (u m)).vol ((𝓕.scale (u m)).cls (X m)) ≤ v) :
    ∀ᶠ k in 𝓕.slow, letI 𝓖 := 𝓕.scale fun n => u (k n) n; letI Y := fun n => X (k n) n
      𝓖.Rational Y ∧ (∀ i, 𝓖.deg Y i ≤ a i) ∧ 𝓖.vol (𝓖.cls Y) ≤ v := by
  obtain ⟨C, c⟩ := Finite.exists_le a
  obtain ⟨P, t⟩ := exists_countable_conditions_vol_le_iff ι C v
  have e (j) := slow_of_eventually (l := (𝓕.𝒰 : Filter I)) (h.mono fun m h => (t _ _ _ _ h.1 fun i => (h.2.1 i).trans (c i)).1 h.2.2 j)
  filter_upwards [eventually_countable_forall.2 e,
    rational_slow_diagonal (a := a) fun ε e => h.mono fun m h => ⟨h.1, fun i => le_add_of_le_of_nonneg (h.2.1 i) e.le⟩] with k e r
  exact ⟨r.1, r.2, (t _ _ _ _ r.1 fun i => (r.2 i).trans (c i)).2 e⟩

end
end Maass.Varieties
