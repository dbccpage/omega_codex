import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.LocalFlatnessCriterion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps

noncomputable section
namespace RamanujanBound.Variety
open RegularLocal IsLocalRing TensorProduct Function RingTheory.Sequence
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {x : X.Point} {J : Ideal X.A} {l : List X.Form}

private theorem homog_into (M : X.Mod) (K : Submodule X.A M) [M.Homog K] {g : X.G} {v : M} (h : v ∈ M.deg g) : X.Homog (into K v) :=
  .of_mod <| X.O.homog_of_proj fun d a ha => by simpa [M.proj_smul_right h] using M.proj_mem_of_mem (S := K) ha (d + g)

private theorem exists_denominator (h : x.Equations J l) [X.Homog J] (fg : J.FG) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ a ∈ J, s.val * a ∈ Ideal.ofList (l.map Form.val) := by
  have : X.Homog (.ofList (l.map Form.val)) := X.homog_span (List.forall_mem_map.2 fun s _ => ⟨_, s.mem⟩)
  have colon (M : X.Mod) (S T : Submodule X.A M) [M.Homog S] [M.Homog T] : X.Homog (S.colon T) := inferInstance
  have : X.Homog ((Ideal.ofList (l.map Form.val)).colon J) := colon X.O (Ideal.ofList (l.map Form.val)) J
  obtain ⟨s, m, n⟩ := exists_form (I := (Ideal.ofList (l.map Form.val)).colon J) (J := x.ideal) fun le => by
    obtain ⟨t, rfl⟩ := fg
    choose b n e using fun a : t => h.span a (Ideal.subset_span a.2)
    refine prod_mem (S := x.ideal.primeCompl) (t := .univ) (fun a _ => n a) (le ?_)
    rw [Ideal.colon_span, Submodule.mem_colon]
    exact fun a ha => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem b (Finset.mem_univ ⟨a, ha⟩)) a) (e ⟨a, ha⟩)
  exact ⟨s, n, Submodule.mem_colon.1 m⟩

theorem Map.flatOn_of_isWeaklyRegular [IsNoetherianRing X.A] (f : Map Y X) {S : Set Y.Point} (hY : ∀ y ∈ S, IsNoetherianRing y.Ring)
    (H : ∀ y ∈ S, ∃ l, (f.pt y).Equations (f.pt y).ideal l ∧ IsWeaklyRegular y.Ring ((l.map Form.val).map f.ring)) : f.FlatOn S := by
  intro M N u inj y hy
  obtain ⟨l, eq, r⟩ := H y hy
  have := hY y hy
  let := f.ring.toAlgebra
  have unit (s : X.Form) : IsUnit (algebraMap X.A y.Ring s.val) ↔ s.val ∉ (f.pt y).ideal :=
    (IsLocalization.AtPrime.isUnit_to_map_iff y.Ring y.ideal (f.ring s.val)).trans (f.mem_pt s.mem).not.symm
  have point : TorFree y.Ring (f.pt y).ideal := by
    obtain ⟨s, n, h⟩ := exists_denominator eq (IsNoetherian.noetherian _)
    exact (torFree_iff_of_isUnit y.Ring ((unit s).2 n) (Ideal.span_le.2 (List.forall_mem_map.2 eq.mem)) h).1
      (torFree_ofList ((isWeaklyRegular_map_algebraMap_iff Y.A y.Ring _).1 r))
  have ideal {I : Ideal X.A} : X.Homog I → TorFree y.Ring I := torFree_of_class y.Ring X.Homog fun I _ => by
    by_cases le : I ≤ (f.pt y).ideal
    · by_cases ge : (f.pt y).ideal ≤ I
      · exact .inl (le_antisymm ge le ▸ point)
      obtain ⟨s, m, n⟩ := exists_form ge
      exact .inr ⟨s.val, n, fun u => (unit s).1 u m, inferInstance, homog_into X.O I s.mem⟩
    · obtain ⟨s, m, n⟩ := exists_form le
      exact .inl ((torFree_iff_of_isUnit y.Ring ((unit s).2 n) le_top fun a _ => I.mul_mem_right a m).2 torFree_top)
  have range : TorFree y.Ring u.hom.range := torFree_of_steps (G := {v | ∃ g, v ∈ N.deg g})
    (top_unique (N.le_of_homog fun g _ h _ => Submodule.subset_span ⟨g, h⟩)) fun s hs v ⟨g, h⟩ =>
      have := N.homog_span hs
      ideal (homog_into N _ h)
  have i : Injective (u.hom.lTensor y.Ring) := by
    rw [show u.hom = u.hom.range.subtype ∘ₗ (LinearEquiv.ofInjective u.hom inj).toLinearMap from rfl, LinearMap.lTensor_comp]
    exact range.injective.comp (LinearEquiv.lTensor _ _).injective
  let e (M : X.Mod) : y.Ring ⊗[X.A] M ≃ₗ[y.Ring] y.Stalk (Y.A ⊗[X.A] M) :=
    (AlgebraTensorModule.cancelBaseChange X.A Y.A y.Ring y.Ring M).symm ≪≫ₗ (LocalizedModule.isBaseChange y.ideal.primeCompl _).equiv
  have c : y.stalkMap (u.hom.baseChange Y.A) ∘ₗ (e M).toLinearMap = (e N).toLinearMap ∘ₗ u.hom.baseChange y.Ring := by
    ext m; simp [e, IsBaseChange.equiv_tmul]
  have : Injective (y.stalkMap (u.hom.baseChange Y.A) ∘ₗ (e M).toLinearMap) := c ▸ (e N).injective.comp i
  exact Injective.of_comp_right (g := e M) this (e M).surjective

end RamanujanBound.Variety
