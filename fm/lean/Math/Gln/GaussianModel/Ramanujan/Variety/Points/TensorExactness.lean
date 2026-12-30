import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} (Q : Type) [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q] {S : Set X.Point} {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

section
variable {M' N' P' : Type} [AddCommGroup M'] [Module X.A M'] [AddCommGroup N'] [Module X.A N'] [AddCommGroup P'] [Module X.A P']
  {f' : M' →ₗ[X.A] N'} {g' : N' →ₗ[X.A] P'} {a : M →ₗ[X.A] M'} {b : N →ₗ[X.A] N'} {c : P →ₗ[X.A] P'}

theorem injOn_congr (ha : X.IsoOn S a) (hb : X.InjOn S b) (e : f' ∘ₗ a = b ∘ₗ f) : X.InjOn S f ↔ X.InjOn S f' :=
  ⟨fun h => (e ▸ hb.comp h : X.InjOn S (f' ∘ₗ a)).of_comp_right ha.surj, fun h => (e ▸ h.comp ha.inj : X.InjOn S (b ∘ₗ f)).of_comp⟩

theorem surjOn_congr (ha : X.SurjOn S a) (hb : X.IsoOn S b) (e : f' ∘ₗ a = b ∘ₗ f) : X.SurjOn S f ↔ X.SurjOn S f' :=
  ⟨fun h => (e ▸ hb.surj.comp h : X.SurjOn S (f' ∘ₗ a)).of_comp, fun h => (e ▸ h.comp ha : X.SurjOn S (b ∘ₗ f)).of_comp_left hb.inj⟩

theorem exactOn_congr (ha : X.SurjOn S a) (hb : X.IsoOn S b) (hc : X.InjOn S c) (e : f' ∘ₗ a = b ∘ₗ f) (e' : g' ∘ₗ b = c ∘ₗ g) :
    X.ExactOn S f g ↔ X.ExactOn S f' g' := by
  rw [← ha.exactOn_comp (f := f'), e, hb.exactOn_comp, e', hc.exactOn_comp]

variable (M M') in
def Point.stalkTensorLeft (x : X.Point) : x.Stalk (M ⊗[X.A] M') ≃ₗ[X.A] x.Stalk M ⊗[X.A] M' :=
  IsLocalizedModule.iso x.ideal.primeCompl (AlgebraTensorModule.rTensor X.A M' (LocalizedModule.mkLinearMap x.ideal.primeCompl M))

variable (f f') in
theorem Point.stalkTensorLeft_comp (x : X.Point) : map ((x.stalkMap f).restrictScalars X.A) f' ∘ₗ (x.stalkTensorLeft M M').1 =
    (x.stalkTensorLeft N N').1 ∘ₗ (x.stalkMap (map f f')).restrictScalars X.A := by
  refine IsLocalizedModule.ext x.ideal.primeCompl (LocalizedModule.mkLinearMap _ _)
    (IsLocalizedModule.map_units (AlgebraTensorModule.rTensor X.A N' (LocalizedModule.mkLinearMap x.ideal.primeCompl N))) ?_
  ext m n
  simp [stalkTensorLeft]

private theorem exact_map (x : X.Point) : Exact (map ((x.stalkMap f).restrictScalars X.A) f') (map ((x.stalkMap g).restrictScalars X.A) g') ↔
    Exact (x.stalkMap (map f f')) (x.stalkMap (map g g')) :=
  Exact.iff_of_ladder_linearEquiv (x.stalkTensorLeft_comp f f') (x.stalkTensorLeft_comp g g')

end

theorem injOn_lTensor_iff : X.InjOn S (f.lTensor Q) ↔ X.InjOn S (f.rTensor Q) :=
  injOn_congr (.of_bijective (TensorProduct.comm ..).bijective) (.of_injective (TensorProduct.comm ..).injective) f.rTensor_comp_comm

theorem surjOn_lTensor_iff : X.SurjOn S (f.lTensor Q) ↔ X.SurjOn S (f.rTensor Q) :=
  surjOn_congr (.of_surjective (TensorProduct.comm ..).surjective) (.of_bijective (TensorProduct.comm ..).bijective) f.rTensor_comp_comm

theorem exactOn_lTensor_iff : X.ExactOn S (f.lTensor Q) (g.lTensor Q) ↔ X.ExactOn S (f.rTensor Q) (g.rTensor Q) :=
  exactOn_congr (.of_surjective (TensorProduct.comm ..).surjective) (.of_bijective (TensorProduct.comm ..).bijective)
    (.of_injective (TensorProduct.comm ..).injective) f.rTensor_comp_comm g.rTensor_comp_comm

theorem exactOn_zero_left : X.ExactOn S (0 : Q →ₗ[X.A] M) f ↔ X.InjOn S f := by
  rw [exactOn_iff (by simp), injOn_iff]; simp [eq_comm]

theorem exactOn_zero_right : X.ExactOn S f (0 : N →ₗ[X.A] Q) ↔ X.SurjOn S f := by
  rw [exactOn_iff (by simp), surjOn_iff]; simp

theorem ExactOn.rTensor (h : X.ExactOn S f g) (hg : X.SurjOn S g) : X.ExactOn S (f.rTensor Q) (g.rTensor Q) := fun x m => (exact_map x).1 <|
  rTensor_exact Q (f := (x.stalkMap f).restrictScalars X.A) (g := (x.stalkMap g).restrictScalars X.A) (h x m) (hg x m)

theorem ExactOn.lTensor (h : X.ExactOn S f g) (hg : X.SurjOn S g) : X.ExactOn S (f.lTensor Q) (g.lTensor Q) :=
  (exactOn_lTensor_iff Q).2 (h.rTensor Q hg)

theorem SurjOn.lTensor (h : X.SurjOn S f) : X.SurjOn S (f.lTensor Q) :=
  (ExactOn.of_exact (lTensor_exact Q f.exact_map_mkQ_range (Submodule.mkQ_surjective _))).surj <|
    (surjOn_iff_disjoint.1 h).mono_right (supp_tensor_subset.trans Set.inter_subset_right)

theorem SurjOn.rTensor (h : X.SurjOn S f) : X.SurjOn S (f.rTensor Q) := (surjOn_lTensor_iff Q).1 (h.lTensor Q)

theorem IsoOn.lTensor (h : X.IsoOn S f) : X.IsoOn S (f.lTensor Q) :=
  .mk (by simpa [exactOn_zero_left] using ((exactOn_zero_left M).2 h.inj).lTensor Q h.surj) (h.surj.lTensor Q)

theorem IsoOn.rTensor (h : X.IsoOn S f) : X.IsoOn S (f.rTensor Q) := .mk ((injOn_lTensor_iff Q).1 (h.lTensor Q).inj) (h.surj.rTensor Q)

variable {Q}

theorem ExactOn.lTensor_flat (h : X.ExactOn S f g) (hQ : X.FlatOn S Q) : X.ExactOn S (f.lTensor Q) (g.lTensor Q) := fun x m => by
  have := hQ x m
  have := Module.Flat.trans X.A x.Ring (x.Stalk Q)
  have loc (M : Type) [AddCommGroup M] [Module X.A M] : X.IsoOn {x} (LocalizedModule.mkLinearMap x.ideal.primeCompl M) :=
    .mk (injOn_iff.2 fun _ e _ z => e ▸ x.mk_eq_zero.1 z) <| surjOn_iff.2 fun _ e n => by
      obtain ⟨⟨m, s⟩, h⟩ := IsLocalizedModule.surj x.ideal.primeCompl (LocalizedModule.mkLinearMap _ M) n
      exact ⟨s, e ▸ s.2, m, h.symm⟩
  have iso (M : Type) [AddCommGroup M] [Module X.A M] := ((loc M).lTensor (x.Stalk Q)).comp ((loc Q).rTensor M)
  refine (exactOn_congr (iso M).surj (iso N) (iso P).inj ?_ ?_).2 (.of_exact (Module.Flat.lTensor_exact (x.Stalk Q)
    (f := (x.stalkMap f).restrictScalars X.A) (g := (x.stalkMap g).restrictScalars X.A) (h x m))) x rfl <;> ext <;> simp

theorem InjOn.lTensor (h : X.InjOn S f) (hQ : X.FlatOn S Q) : X.InjOn S (f.lTensor Q) := by
  simpa [exactOn_zero_left] using ((exactOn_zero_left M).2 h).lTensor_flat hQ

theorem InjOn.rTensor (h : X.InjOn S f) (hQ : X.FlatOn S Q) : X.InjOn S (f.rTensor Q) := (injOn_lTensor_iff Q).1 (h.lTensor hQ)

theorem ExactOn.rTensor_flat (h : X.ExactOn S f g) (hQ : X.FlatOn S Q) : X.ExactOn S (f.rTensor Q) (g.rTensor Q) :=
  (exactOn_lTensor_iff Q).1 (h.lTensor_flat hQ)

end RamanujanBound.Variety
