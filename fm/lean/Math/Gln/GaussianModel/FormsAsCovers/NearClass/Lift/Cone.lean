import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Main

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound Grand GaussianFoundations.Laurent QuaternionForms Finset
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K W τ : Type} [OpField K] [AddCommGroup W] [Module A W] [SetLike τ W] [AddSubgroupClass τ W]
  {σ : A →+* K} {S : Set Site}

theorem Acyclic.quot {f : B →+* A} {U V : ℕ → τ} (u : Acyclic 𝔸 f fun k => (U k : Set W)) (v : Acyclic 𝔸 f fun k => (V k : Set W)) (le : ∀ k, ∀ w ∈ U k, w ∈ V k)
    {c} (m : ∀ T, c T ∈ V #T) (z : ∀ T, kos 𝔸 f c T ∈ U #T) : ∃ b, ∀ T, b T ∈ V #T ∧ c T - kos 𝔸 f b T ∈ U #T := by
  obtain ⟨a, n, e⟩ := u _ z (kos_kos c)
  obtain ⟨b, k, e⟩ := v (c - a) (fun T => sub_mem (m T) (le _ _ (n T))) (by rw [map_sub, e, sub_self])
  exact ⟨b, fun T => ⟨k T, by simpa [e] using n T⟩⟩

namespace Source
variable (N : Source 𝔽 σ S) {a b : 𝔽.nef}

abbrev filtered : Filtered 𝔽 Kᵐᵒᵖ := ⟨ℕ → K, (Module.toModuleEnd Kᵐᵒᵖ (ℕ → K)).comp σ, N.sec, N.act_mem⟩

theorem good (g : 𝔽.nef) : 𝔸.Good N.filtered.mod g := Filtered.good (E := N.filtered) N.exact g

variable (h : ∃ e ∈ 𝒜 (a - b), 𝔽.val e = 1)
include h

theorem sec_le (g) : N.sec (g + b) ≤ N.sec (g + a) := h.elim fun e k _ m => by simpa [k.2] using N.act_mem (g' := g + a) (a := e) (by simpa using k.1) m

theorem rank_cone (g) : (Rk (N.sec (g + a)) (N.sec (g + b))).toReal = (.shift a.1 N.chi - .shift b.1 N.chi : PolyFun G) g := by
  refine eq_sub_of_add_eq ((congrArg _ (N.rank (g + b)).symm).trans (.trans ?_ (N.rank (g + a))))
  rw [← ENNReal.toReal_add (Rk_ne_top (N.fg _) _) (Rk_ne_top (N.fg _) _), Rk.add_of_le (N.sec_le h g) bot_le]

end Source

theorem Lifting.rank_cone {𝕍 : Ambient 𝔽 K} {β ν ℛ} (Y : Lifting 𝕍 β ν ℛ) (N) {a b : 𝔽.nef} (h : ∃ e ∈ 𝒜 (a - b), 𝔽.val e = 1) (g) :
    (Rk ((Y.M N).sec (g + a)) ((Y.M N).sec (g + b))).toReal = ν (.shift g.1 (.shift a.1 N.chi - .shift b.1 N.chi)) / ν point := by
  have e (a : G) : PolyFun.shift g.1 (.shift a N.chi) = .shift (g + a) N.chi := by ext; simp [add_assoc]
  rw [(Y.M N).rank_cone h, Y.chi, map_sub, map_sub, e, e, sub_div]; exact congrArg₂ (fun x y : ℝ => x - y) (inv_mul_eq_div ..) (inv_mul_eq_div ..)

end FormsAsCovers.Near.Lift
