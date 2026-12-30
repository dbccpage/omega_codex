import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.MeanFunctors
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.LocalUnits
import Gln.GaussianModel.Ramanujan.Sheaf.Sum
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Main

namespace RamanujanBound

open CategoryTheory Limits Variety Average.Link

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k K A : Type} [Field k] [Field K] [Fintype A] {X Y : Variety k} {C D : LenCat K} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω}

abbrev GrMod.colour (E : X.Sheaf C) (e : 𝒞 → (E ⟶ E)) (r : ∀ b, SetRules fun B => (e B).app b)
    (l : ∀ b, ∃ c, ∀ B, rank ((e B).app b) ≤ c * 𝒞.mass B) : X.Sheaf (Coloured 𝒞 C) where
  obj b := ⟨E.obj b, fun B => (e B).app b, r b, l b⟩
  act a b := .mk' (fun x => ⟨E.act a b x, fun B => ((e B).comm ..).symm⟩) fun _ _ => Coloured.hom_ext (map_add ..)
  act_of_ne h n := Coloured.hom_ext (E.act_of_ne h n)
  act_one a := Coloured.hom_ext (E.act_one a)
  act_mul c y h q := Coloured.hom_ext (E.act_mul c y h q)

namespace Mean

variable (M : Mean A C D) {E F : A → X.Sheaf C}

abbrev sheaf (E : A → X.Sheaf C) : X.Sheaf D where
  obj b := M.obj fun a => (E a).obj b
  act b c := .mk' (fun x => M.map fun a => (E a).act b c x) (by simp [← M.map_add])
  act_of_ne h n := by simpa [GrMod.act_of_ne _ h n] using (Avg.ofMean M).map_zero
  act_one := by simp
  act_mul c y h e := by simp [GrMod.act_mul _ c y h e, map_comp]

abbrev hom (f : ∀ a, E a ⟶ F a) : M.sheaf E ⟶ M.sheaf F := ⟨fun b => M.map fun a => (f a).app b, by simp [← map_comp]⟩

variable (E) in
abbrev bicone : Bicone fun a => (E a).map (M.T a).toFunctor where
  pt := M.sheaf E
  π a := ⟨fun b => biproduct.π (fun a => (M.T a).obj ((E a).obj b)) a, by simp [map]⟩
  ι a := ⟨fun b => biproduct.ι (fun a => (M.T a).obj ((E a).obj b)) a, by simp [map]⟩
  ι_π a b := by
    obtain rfl | n := eq_or_ne a b
    · ext; simp
    · ext; simp [n]

variable (E) in
theorem total : ∑ a, (M.bicone E).π a ≫ (M.bicone E).ι a = 𝟙 _ := GrMod.hom_ext fun _ => (GrMod.sum_app ..).trans biproduct.total

theorem saturated [IsNoetherianRing X.A] {T} (h : ∀ a, X.SaturatedOn T (E a).el) : X.SaturatedOn T (M.sheaf E).el :=
  (Average.Stage.saturated_pi fun a => GrMod.saturated_mod (h a) (M.T a).toFunctor (FreydMitchellEmbedding D)).of_equiv (.ofBijective _ (GrMod.bijective_sum _ (M.total E)))

variable [IsNoetherianRing Y.A] [Algebra k K] {Γ : Type} [Group Γ] {π : X.Covering Γ} [MulAction Γ Ω] [𝒞.Invariant Γ] {f : Variety.Map Y X}

abbrev chart (Q : π.Patch) (c : A → π.ColChart 𝒞 f C) (h : ∀ a, (c a).P = Q) : π.ColChart 𝒞 f D where
  P := Q
  S := letI U (b a) := (Coloured.map 𝒞 (M.T a).toFunctor).obj ((c a).S.obj b)
    GrMod.colour (M.sheaf fun a => (c a).M) (fun B => M.hom fun a => (c a).e B) (fun b => (Coloured.pi (U b)).rules) fun b => (Coloured.pi (U b)).bounded
  saturated := M.saturated fun a => (c a).saturated
  kills a b x m := .trans (congrArg M.map (funext fun i => (c i).kills a b x (h i ▸ m))) (Avg.ofMean M).map_zero
  scalar b x := (congrArg M.map (funext fun i => (c i).scalar b x)).trans <|
    ((Avg.ofMean M).map_smul (algebraMap k K x) fun i => 𝟙 ((c i).S.obj b).obj).trans (congrArg _ M.map_id)

end Mean

end

end RamanujanBound
