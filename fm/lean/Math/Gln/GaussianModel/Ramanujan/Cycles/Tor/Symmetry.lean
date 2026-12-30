import Gln.GaussianModel.Ramanujan.Cycles.Tor.AcyclicResolutionKey

noncomputable section
namespace RamanujanBound.Variety.Mod
open Function CategoryTheory Tor TensorProduct
variable {k : Type} [Field k] {X : Variety k} (V W : X.Mod)

theorem ker_tensor_comm {R F R' F' : X.Mod} {u : R ⟶ F} {v : F ⟶ V} {u' : R' ⟶ F'} {v' : F' ⟶ W} (s : Short u v) (s' : Short u' v')
    [Module.Flat X.A F] [Module.Flat X.A F'] : Like .univ (ker (tensorMap u (𝟙 W))) (ker (tensorMap u' (𝟙 V))) := by
  have c {P Q : X.Mod} (w : P ⟶ Q) (m) : w.hom.lTensor F' (u'.hom.rTensor P m) = u'.hom.rTensor Q (w.hom.lTensor R' m) := by
    induction m <;> simp_all
  have e (P : X.Mod) : Exact (tensorMap u' (𝟙 P)).hom (tensorMap v' (𝟙 P) ≫ (tensorComm W P).hom).hom := fun m =>
    (TensorProduct.comm X.A W P).map_eq_zero_iff.trans (rTensor_exact P s'.exact s'.surj m)
  obtain ⟨δ, a, b⟩ := snake (f₁ := tensorMap (𝟙 R') u) (f₂ := tensorMap (𝟙 F') u) (f₃ := tensorMap u (𝟙 W)) (π := tensorMap (𝟙 R') v)
    (a := tensorMap u' (𝟙 R)) (b := tensorMap u' (𝟙 F)) (a' := tensorMap v' (𝟙 R) ≫ (tensorComm W R).hom)
    (b' := tensorMap v' (𝟙 F) ≫ (tensorComm W F).hom) (c u)
    (fun (m : F' ⊗[X.A] R) => by induction m with | tmul => rfl | add _ _ p q => simp only [map_add, p, q]) (e R)
    ((TensorProduct.comm X.A W R).surjective.comp (LinearMap.rTensor_surjective R s'.surj))
    (Module.Flat.rTensor_preserves_injective_linearMap (M := F) _ s'.inj) (e F) (lTensor_exact R' s.exact s.surj)
  have r : ∀ w, (∃ z, δ z = w) ↔ u'.hom.rTensor V w = 0 := (LinearMap.lTensor_surjective R' s.surj).forall.2 fun y =>
    (b y).trans ((lTensor_exact F' s.exact s.surj _).symm.trans (c v y).congr_left)
  refine .of_isoOn (lift δ _ fun z => (r _).1 ⟨z, rfl⟩) (.of_bijective ⟨(injective_iff_map_eq_zero _).2 fun z h => ?_,
    fun w => ((r w.1).2 w.2).imp fun _ => Subtype.ext⟩)
  obtain ⟨x, p, q⟩ := (a z).1 (congrArg Subtype.val h)
  obtain rfl : x = 0 := (map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := F') _ s.inj)).1 p
  exact Subtype.ext (q.symm.trans (map_zero _))

theorem ker_tensor_sub {R F R' F' : X.Mod} {u : R ⟶ F} {u' : R' ⟶ F'} (i : Injective u.hom) (i' : Injective u'.hom)
    [Module.Flat X.A F] [Module.Flat X.A F'] : Like .univ (ker (tensorMap u (𝟙 R'))) (ker (tensorMap u' (𝟙 R))) := by
  have e (m : R ⊗[X.A] R') : u.hom.rTensor R' m = 0 ↔ u'.hom.rTensor R (TensorProduct.comm X.A R R' m) = 0 := by
    rw [← map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := F) _ i'),
      ← map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := F') _ i), ← (TensorProduct.comm X.A F F').map_eq_zero_iff]
    exact Eq.congr_left (by induction m with | tmul => rfl | add _ _ p q => simp only [map_add, p, q])
  refine .of_isoOn (subMap (tensorComm R R').hom _ _ fun m => (e m).1)
    (.of_bijective ⟨fun _ _ h => Subtype.ext ((TensorProduct.comm X.A R R').injective (congrArg Subtype.val h)), fun ⟨z, h⟩ => ?_⟩)
  obtain ⟨m, rfl⟩ := (TensorProduct.comm X.A R R').surjective z
  exact ⟨⟨m, (e m).2 h⟩, rfl⟩

theorem tor_one_comm : Like .univ (V.tor W 1) (W.tor V 1) := ker_tensor_comm V W (short_cover V) (short_cover W)

theorem like_tor_syz_left_right (i : ℕ) : Like .univ ((syz V).tor W (i + 1)) (V.tor (syz W) (i + 1)) := by
  induction i generalizing V with
  | zero => exact (tor_one_comm ..).trans (ker_tensor_sub (short_cover W).inj (short_cover V).inj)
  | succ i ih => rw [tor, tor, RightExact.tor_add_two, RightExact.tor_add_two]; exact ih _

theorem tor_comm (V W : X.Mod) (i : ℕ) : Like .univ (V.tor W i) (W.tor V i) := by
  obtain _ | i := i
  · exact .of_iso (tensorComm V W)
  induction i generalizing V with
  | zero => exact tor_one_comm ..
  | succ i ih => rw [tor, tor, RightExact.tor_add_two, RightExact.tor_add_two]; exact (ih _).trans (like_tor_syz_left_right ..).symm

theorem twist_tor (g : X.G) (i : ℕ) : Like .univ ((V.twist g).tor W i) ((V.tor W i).twist g) := by
  obtain ⟨K, e, fl, -, -, -, r⟩ := V.exists_flat_chain
  exact RightExact.like_tor_twist (r _) ((r _).twist g) fl fl ⟨fun n => ((K.obj n).twistTensor W g).hom, fun _ _ => rfl⟩ (fun _ => bijective_id) i

end RamanujanBound.Variety.Mod
