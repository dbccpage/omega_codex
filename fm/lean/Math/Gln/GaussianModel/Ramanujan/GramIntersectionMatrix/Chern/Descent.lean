import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.Ring
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.DirectImages
import Mathlib.Order.Filter.Germ.Basic

namespace RamanujanBound.Chern
open Function CategoryTheory Variety Variety.Test Filter
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {f : Map Y X} {ι : Type}

def Descends (f : Map Y X) : Prop := ∀ a y, Kills (pullPoly f a) y → Kills a (f.pt y)

theorem times_iso {E E' : X.Mod} (h : X.Bundle E) (e : E ≅ E') : (times E : Module.End ℂ (KGroup X)) = times E' :=
  times_congr (coherent h) (flatOn h) ((coherent h).of_equiv (Mod.equiv e)) e.hom (.of_bijective (Mod.equiv e).bijective)

theorem descends_id : Descends (.id X) := fun a y => by
  have : act.comp (pullPoly (.id X)) = act := MvPolynomial.algHom_ext fun E => by simpa using times_iso (E.2.pull _) (Map.pullId E.1)
  rw [Kills, ← AlgHom.comp_apply, this, Map.pt_id]
  exact id

theorem Descends.comp {g : Map W Y} (hf : Descends f) (hg : Descends g) : Descends (f.comp g) := fun a y => by
  have : act.comp (pullPoly (f.comp g)) = act.comp ((pullPoly g).comp (pullPoly f)) := MvPolynomial.algHom_ext fun E => by
    simpa using times_iso (E.2.pull _) (f.pullComp E.1 g)
  rw [Kills, ← AlgHom.comp_apply, this, Map.pt_comp]
  exact fun h => hf _ _ (hg _ _ h)

theorem descends_of_relProj [Finite ι] {w : Y.G →+ ℤ} {t : ι → Y.Form} (H : f.RelProj w t)
    (onto : Surjective (MvPolynomial.eval₂Hom f.ring fun i => (t i).val)) : Descends f := by
  obtain ⟨F, _, large⟩ : ∃ F : Filter Y.G, F.NeBot ∧ ∀ {P : Y.G → Prop}, (∃ N, ∀ δ, N ≤ w δ → P δ) → ∀ᶠ δ in F, P δ :=
    ⟨atTop.comap w, atTop_neBot.comap_of_surj H.surjective, fun ⟨N, h⟩ => (tendsto_comap.eventually_ge_atTop N).mono h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : KGroup Y →ₗ[ℂ] F.Germ (KGroup X), ∀ (M : Y.Mod) [Module.Finite Y.A M], Φ (test M) = .ofFun fun δ => test (f.push (M.twist δ)) := by
    refine ⟨_, linear_test (fun M _ n => Germ.coe_eq.2 ((large (eventually_null H onto M n)).mono fun _ => additive.null)) ?_⟩
    refine fun U M W _ ⟨u, v, i, e, s⟩ => congrArg Germ.ofFun (funext fun δ => ?_)
    have := finite_push H onto (M.twist δ)
    exact additive.exact (f.pushMap (Mod.twistMap u δ)) (f.pushMap (Mod.twistMap v δ)) (on_univ _) (f.pushMap_injective i) (f.pushMap_exact e)
      (f.pushMap_surjective s)
  have proj (E : Bundles X) (s) : Φ (times (f.pull E.1) s) = (Φ s).map (times E.1) := by
    let u : Module.End ℂ (F.Germ (KGroup X)) := ⟨⟨Germ.map (times E.1), by rintro ⟨a⟩ ⟨b⟩; exact congrArg Germ.ofFun (funext fun _ => map_add ..)⟩,
      by rintro z ⟨a⟩; exact congrArg Germ.ofFun (funext fun _ => map_smul ..)⟩
    refine LinearMap.congr_fun (test_ext (φ := Φ ∘ₗ times (f.pull E.1)) (ψ := u ∘ₗ Φ) fun M _ => ?_) s
    have := E.2.finite
    simp only [LinearMap.comp_apply, times_test (E.2.pull f) (V := M) .of_finite, hΦ]
    refine congrArg Germ.ofFun (funext fun δ => ?_)
    have := finite_push H onto (M.twist δ)
    let e := Mod.tensorComm .. ≪≫ Mod.isoOfBijective _ (f.projection_bijective (M.twist δ) E.1) ≪≫ f.pushCongr (Mod.tensorComm .. ≪≫ Mod.twistTensor ..)
    exact ((times_test E.2 .of_finite).trans (additive.of_bijective (on_univ _) e.hom (Mod.equiv e).bijective)).symm
  have key (a) : ∀ s (c : Y.G → KGroup X), Φ s = .ofFun c → Φ (act (pullPoly f a) s) = .ofFun fun δ => act a (c δ) := by
    induction a using MvPolynomial.induction_on with intro s c e
    | C z => simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul, e]; rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha s c e, hb s c e]; rfl
    | mul_X a E h =>
      simp only [map_mul, Module.End.mul_apply, pullPoly_X, act_X]
      exact h _ _ (by rw [proj, e]; rfl)
  intro a y ⟨M, _, m, z⟩
  have := key a _ _ (hΦ M)
  rw [z, map_zero] at this
  obtain ⟨δ, z, m⟩ := ((Germ.coe_eq.1 this).and (large (eventually_mem_supp H m))).exists
  exact ⟨_, finite_push H onto (M.twist δ), m, z.symm⟩

end RamanujanBound.Chern
