import Gln.GaussianModel.Foundations.Ultralimits.Main

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Filter Topology
variable {I : Type} {𝒰 : Ultrafilter I} {γ : I → Type} [∀ n, Lattice (γ n)] [∀ n, BoundedOrder (γ n)] [∀ n, RankLattice (γ n)]
  {K : ∀ n, γ n} {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α]

variable (𝒰 K α) in
structure Limit where
  lim : (∀ n, γ n) → α
  surjective : lim.Surjective
  pos (n) : 0 < exc ⊤ (K n)
  tendsto (X Y) : Tendsto (fun n => exc (X n) (Y n ⊔ K n) / exc ⊤ (K n)) 𝒰 (𝓝 (exc (lim X) (lim Y)))

theorem exists_limit (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] {Ω : I → Lin} [∀ n, Ranked (Ω n)] (K : ∀ n, (Ω n).Sub Unit)
    (h : ∀ n, K n < ⊤) : ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (_ : CompleteSpace α), Nonempty (Limit 𝒰 K α) := by
  let S n : Subquot (Ω n) Unit := ⟨K n, ⊤, h n⟩
  let Λ := ultra 𝒰 fun n => (S n).lin
  have e n : exc ⊤ (K n) = (S n).size := excess_of_ge₂ le_top
  have one n (X : (Ω n).Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]
  refine ⟨Lin.Sub (Ultraproduct 𝒰 fun n => (S n).lin) Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun X => Λ.lim fun n => (S n).lax (X n), fun Y => ?_, fun n => e n ▸ (S n).size_pos, fun X Y => (Λ.tendsto_excess₂ ..).congr fun n => ?_⟩⟩
  · obtain ⟨X, rfl⟩ := Λ.surjective Y
    exact ⟨fun n => (S n).raise (X n), by simp⟩
  · rw [e, eq_div_iff (S n).size_pos.ne', mul_comm, ← Subquot.excess_raise, Subquot.raise_lax, Subquot.raise_lax, one, one]
    simp only [exc, S, inf_top_eq]; congr 2; order

namespace Limit
variable (Λ : Limit 𝒰 K α) {X Y : ∀ n, γ n}

theorem le (h : ∀ᶠ n in 𝒰, X n ≤ Y n ⊔ K n) : Λ.lim X ≤ Λ.lim Y :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (Λ.tendsto X Y) (tendsto_nhds_of_eventually_eq (h.mono fun n h => by simp [h])))

theorem mono (h : ∀ n, X n ≤ Y n) : Λ.lim X ≤ Λ.lim Y := Λ.le (.of_forall fun n => le_sup_of_le_left (h n))

@[simp] theorem lim_top : Λ.lim (fun _ => ⊤) = ⊤ := let ⟨_, e⟩ := Λ.surjective ⊤; top_unique (e ▸ Λ.mono fun _ => le_top)

theorem eq_bot (h : ∀ n, X n ≤ K n) : Λ.lim X = ⊥ :=
  let ⟨_, e⟩ := Λ.surjective ⊥; bot_unique (e ▸ Λ.le (.of_forall fun n => le_sup_of_le_right (h n)))

@[simp] theorem lim_bot : Λ.lim (fun _ => ⊥) = ⊥ := Λ.eq_bot fun _ => bot_le

theorem tendsto_rk (X) : Tendsto (fun n => exc (X n) (K n) / exc ⊤ (K n)) 𝒰 (𝓝 (rk (Λ.lim X))) := by simpa using Λ.tendsto X fun _ => ⊥

include Λ in
theorem rk_top : rk (⊤ : α) = 1 := tendsto_nhds_unique (Λ.lim_top ▸ Λ.tendsto_rk _) (by simp [(Λ.pos _).ne'])

theorem lim_sup (X Y : ∀ n, γ n) : Λ.lim (fun n => X n ⊔ Y n) = Λ.lim X ⊔ Λ.lim Y := by
  refine le_antisymm ?_ (sup_le (Λ.mono fun _ => le_sup_left) (Λ.mono fun _ => le_sup_right))
  obtain ⟨Z, e⟩ := Λ.surjective (Λ.lim X ⊔ Λ.lim Y)
  have := le_of_tendsto_of_tendsto' (Λ.tendsto (fun n => X n ⊔ Y n) Z) ((Λ.tendsto X Z).add (Λ.tendsto Y Z)) fun n => by
    rw [← add_div]; exact div_le_div_of_nonneg_right (excess_sup_le₂ ..) (Λ.pos n).le
  rw [e, excess_eq_zero₂.2 le_sup_left, excess_eq_zero₂.2 le_sup_right, add_zero] at this
  exact excess_eq_zero₂.1 (this.antisymm (exc_nonneg ..))

theorem lim_sup_floor (X : ∀ n, γ n) : Λ.lim (fun n => X n ⊔ K n) = Λ.lim X := by rw [lim_sup, Λ.eq_bot (X := K) fun _ => le_rfl, sup_bot_eq]

theorem lim_inf (X Y : ∀ n, γ n) : Λ.lim (fun n => (X n ⊔ K n) ⊓ (Y n ⊔ K n)) = Λ.lim X ⊓ Λ.lim Y := by
  refine le_antisymm (le_inf (Λ.le (.of_forall fun _ => inf_le_left)) (Λ.le (.of_forall fun _ => inf_le_right))) ?_
  obtain ⟨Z, e⟩ := Λ.surjective (Λ.lim X ⊓ Λ.lim Y)
  have := le_of_tendsto_of_tendsto' (Λ.tendsto Z fun n => (X n ⊔ K n) ⊓ (Y n ⊔ K n)) ((Λ.tendsto Z X).add (Λ.tendsto Z Y)) fun n => by
    rw [← add_div]; exact div_le_div_of_nonneg_right ((excess_mono₃ le_rfl le_sup_left).trans (excess_inf_le₂ ..)) (Λ.pos n).le
  rw [e, excess_eq_zero₂.2 inf_le_left, excess_eq_zero₂.2 inf_le_right, add_zero] at this
  exact excess_eq_zero₂.1 (this.antisymm (exc_nonneg ..))

end Limit
end GaussianFoundations.Moduli.Germ
