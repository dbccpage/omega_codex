import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Depth
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalCohomologyShift
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Function Filter TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {g h : X.G}

theorem exists_tensor_free {n : ℕ} (M : X.Mod) (d : Fin n → X.G) : ∃ f : (pi fun i => M.twist (d i)) ⟶ M.tensor (X.free d), Bijective f.hom := by
  let e := (finsuppScalarRight X.A X.A M (Fin n) ≪≫ₗ Finsupp.linearEquivFunOnFinite ..).symm
  refine ⟨⟨e, fun {g m} hm => ?_⟩, e.bijective⟩
  have : e m = ∑ i, m i ⊗ₜ Finsupp.single i 1 := (LinearEquiv.symm_apply_eq _).2 (by ext; simp [Finsupp.single_apply])
  refine (congrArg (· ∈ _) this).mpr (sum_mem fun i _ => M.tmul_mem (X.free d) (h := -d i) (mem_pi.1 hm i) ((Submodule.mem_iInf _).2 fun j => ?_) (by simp))
  obtain rfl | n := eq_or_ne i j <;> simp [X.one_mem, *]

variable [IsNoetherianRing X.A]

theorem exists_good_tensor (V : X.Mod) [Module.Finite X.A V] : ∃ B : Finset X.G, ∀ M : X.Mod,
    (∀ x : X.Point, Module.Flat x.Ring (x.Stalk M) ∨ Module.Flat x.Ring (x.Stalk V)) →
    ∀ g, (∀ b ∈ B, M.Good (g + b)) → (M.tensor V).Good g := by
  obtain ⟨j, hj⟩ := exists_goodFrom X
  refine (Nat.decreasingInduction (motive := fun j _ => ∀ (V : X.Mod) [Module.Finite X.A V], ∃ B : Finset X.G, ∀ M : X.Mod,
    (∀ x, X.FlatOn {x} M ∨ X.FlatOn {x} V) → ∀ g, (∀ b ∈ B, M.Good (g + b)) → (M.tensor V).GoodFrom j g) (fun j _ ih V _ => ?_)
    (fun _ _ => ⟨∅, fun _ _ _ _ => hj ..⟩) j.zero_le V).imp fun _ H M flat g good => (H M (by simpa [FlatOn]) g good).good
  obtain ⟨n, d, v, hv, top⟩ := V.exists_generators (S := ⊤) Module.Finite.fg_top
  let p : X.free (fun i => -d i) ⟶ V :=
    ⟨Finsupp.linearCombination X.A v, fun h => sum_mem fun i _ => V.smul_mem' ((Submodule.mem_iInf _).1 h i) (hv i) (by simp)⟩
  have hp : Surjective p.hom := LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination _).trans top)
  have ex := p.hom.exact_subtype_ker_map
  obtain ⟨B, H⟩ := ih (ker p)
  refine ⟨B ∪ univ.image (-d ·), fun M flat g good => ?_⟩
  obtain ⟨e, he⟩ := M.exists_tensor_free (-d ·)
  exact (H M (fun x => (flat x).imp_right fun h => flatOn_of_flat.ker h (.of_surjective hp)) g fun b hb => good b (by simp [hb])).coker
    (f := tensorMap (𝟙 M) (incl _ p.hom.ker)) (f' := tensorMap (𝟙 M) p) ((good_congr e he).1 (good_pi.2 fun i => good_twist.2 (good _ (by simp))))
    (fun x _ => (flat x).elim (·.injOn_lTensor (.of_injective p.hom.ker.injective_subtype) x rfl)
      (·.injOn_lTensor_of_coker (Q := M) (.of_injective p.hom.ker.injective_subtype) (.of_exact ex) (.of_surjective hp) x rfl))
    (lTensor_exact M ex hp) (LinearMap.lTensor_surjective M hp)

theorem eventually_deep_tensor (hh : X.Ample h) {V : X.Mod} (hV : X.Bundle V) (D : ℕ) (g a : X.G) :
    ∀ᶠ r : ℕ in atTop, ∀ M : X.Mod, M.Deep D h g → (M.tensor V).Deep D h (a - r • h) := by
  induction D generalizing V with
  | zero => exact .of_forall fun _ _ _ => deep_zero
  | succ D ih =>
    have := hV.finite
    obtain ⟨n, d, u, H⟩ := V.exists_embedding
    obtain ⟨inj, flat⟩ := H _ hV.flat
    filter_upwards [ih (V := coker u) ⟨inferInstance, flat⟩, eventually_all.2 fun i => eventually_deep hh (D + 1) g (a + d i)] with r ih H M deep
    obtain ⟨e, he⟩ := M.exists_tensor_free d
    have ex := u.hom.exact_map_mkQ_range
    have hp := u.hom.range.mkQ_surjective
    exact deep₁ (f := tensorMap (𝟙 M) u) (f' := tensorMap (𝟙 M) (toQuot _ u.hom.range))
      (.of_on (flat.injOn_lTensor_of_coker (Q := M) inj (.of_exact ex) (.of_surjective hp)) (.of_exact (lTensor_exact M ex hp))
        (.of_surjective (LinearMap.lTensor_surjective M hp)))
      ((deep_congr e (.of_bijective he)).1 (deep_pi fun i => deep_twist.2 (add_sub_right_comm a .. ▸ H i M deep))) (ih M (deep.of_le D.le_succ))

theorem exists_deep_tensor (hh : X.Ample h) {V : X.Mod} (hV : X.Bundle V) (D : ℕ) (g a : X.G) :
    ∃ r : ℕ, ∀ M : X.Mod, M.Deep D h g → (M.tensor V).Deep D h (a - r • h) := (eventually_deep_tensor hh hV D g a).exists

end RamanujanBound.Variety.Mod
