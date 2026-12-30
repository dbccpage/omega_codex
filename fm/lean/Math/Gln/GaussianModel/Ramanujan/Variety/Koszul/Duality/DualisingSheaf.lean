import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace RamanujanBound.Variety.Duality
open CategoryTheory Function RingTheory.Sequence IsLocalRing Filter

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {M : X.Mod} {x : X.Point} {D i : ℕ} {h : X.G}

theorem exists_form (hM : X.Coherent M) (H : Subsingleton (M.DualAt i x)) (hh : X.Ample h) (g : X.G) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ᶠ n : ℕ in atTop, ∀ c ∈ (M.H i).deg (g - n • h), s.val • c = 0 := by
  have := Module.Finite.iff_fg.2 (hM.fg_spanRay_dualCohomology hh i (-g))
  obtain ⟨s, hs, z⟩ := ((M.dualCohomology i).sub ((M.dualCohomology i).spanRay h (-g))).notMem_supp_of_finite.1 fun m =>
    notMem_supp_iff_stalk.2 H (supp_sub _ m)
  obtain ⟨r, a, ha, hx⟩ := (hh x (-s.deg)).exists
  have mem : s.val * a ∈ X.deg (r • h) := X.mul_mem s.mem ha
  refine ⟨⟨_, _, mem⟩, x.isPrime.mul_notMem hs hx, (eventually_ge_atTop r).mono fun n l c hc => ?_⟩
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  refine Mod.eq_zero_of_functionals (g := -g + n • h) (by module) ((M.H i).smul_mem mem hc) fun f hf => ?_
  rw [mul_smul]
  exact congr(Mod.Functional.lin $(congrArg Subtype.val (z ⟨f, Mod.mem_spanDeg hf ⟨n, rfl⟩⟩)) (a • c))

theorem nontrivial_point (hx : IsMax x) : Nontrivial ((X.O.quot x.ideal).DualAt 0 x) := by
  by_contra! H
  let Q := X.O.quot x.ideal
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨s, hs, z⟩ := exists_form (M := Q) .of_finite H hh 0
  obtain ⟨n, z, a, ha, hn⟩ := (z.and (hh x 0)).exists
  have reg {a : X.A} (ha : a ∉ x.ideal) : ∀ q : Q, a • q = 0 → q = 0 := x.ideal.mkQ_surjective.forall.2 fun b e =>
    (Submodule.Quotient.mk_eq_zero _).2 ((x.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 e)).resolve_left ha)
  have iso : X.IsoOn .univ (Q.mul ⟨_, a, ha⟩).hom := .mk (.of_injective ((injective_iff_map_eq_zero _).2 (reg hn))) <| surjOn_iff.2 fun y _ q => by
    by_cases l : x ≤ y
    · exact ⟨a, fun m => hn (hx l m), q, rfl⟩
    · obtain ⟨b, hb, e⟩ := notMem_supp.1 (show y ∉ X.supp (X.A ⧸ x.ideal) by rwa [supp_quot_ring]) q
      exact ⟨b, hb, 0, (map_zero _).trans e.symm⟩
  have one : X.toH Q (x.ideal.mkQ 1) ∈ (Q.H 0).deg 0 := (X.O.toQuot x.ideal ≫ Q.toH).map_mem X.one_mem
  obtain ⟨c, hc⟩ := (Mod.mapH_bijective iso 0).2 (X.toH Q (x.ideal.mkQ 1))
  have e : X.toH Q (s.val • x.ideal.mkQ 1) = 0 := by
    rw [map_smul, ← (Q.H 0).proj_of_mem one, ← (mapH_lsmul a c).symm.trans hc, (Q.H 0).proj_smul ha, smul_comm, zero_add,
      z _ ((Q.H 0).proj_mem ..), smul_zero]
  obtain ⟨t, ht, e⟩ := mem_torsion_iff_forms.1 (toH_eq_zero.1 e) x
  exact x.ideal.one_notMem ((Submodule.Quotient.mk_eq_zero _).1 (reg hs _ (reg ht _ e)))

theorem subsingleton_point (hx : IsMax x) : Subsingleton ((X.O.quot x.ideal).DualAt 1 x) := by
  obtain ⟨s, hs, n⟩ := x.exists_form
  have z := Mod.H_eq_zero_of_cover (M := X.O.quot x.ideal) (i := 1) (fun _ : Unit => s) (fun _ => affine_of_mem (Ideal.le_radical hs))
    (fun y hy => ⟨(), fun m => n (hx (supp_quot_ring.le hy) m)⟩) le_rfl
  have : Subsingleton ((X.O.quot x.ideal).dualCohomology 1) := ⟨fun _ _ => Mod.Functional.ext fun c => by rw [z c, map_zero, map_zero]⟩
  infer_instance

variable [IsRegularLocalRing x.Ring]

theorem exists_cuts (hD : ringKrullDim x.Ring = D) : ∃ s, s.length = D ∧ x.Equations x.ideal s ∧ Cuts X.O (X.O.quot x.ideal) x s := by
  obtain ⟨s, E, l⟩ := x.exists_equations ‹_›
  refine ⟨s, ?_, E, .of_finite, E.regular, _, (X.O.toQuot x.ideal).shifts, x.ideal.mkQ_surjective, fun t ht => ?_, fun a ha => ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal, ← l] at hD
    exact_mod_cast hD
  · exact x.ideal.mkQ_surjective.forall.2 fun a => (Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right a (E.mem t ht))
  · simpa using E.span a ((Submodule.Quotient.mk_eq_zero _).1 ha)

theorem exists_isUnit (hx : IsMax x) (hD : ringKrullDim x.Ring = D) :
    ∃ (ρ : X.O.dualCohomology D →ₗ[X.A] x.Ring) (d : X.G), ∃ w ∈ (X.O.dualCohomology D).deg d, IsUnit (ρ w) := by
  obtain ⟨s, rfl, E, C⟩ := exists_cuts hD
  obtain ⟨-, _, r⟩ := C.top E.mem (nontrivial_point hx) (subsingleton_point hx)
  have := finite_stalk x (C.coherent.coherent_dualCohomology s.length)
  have := Module.finitePresentation_of_finite x.Ring (X.O.DualAt s.length x)
  have e : .ofList ((s.map Form.val).map (algebraMap X.A x.Ring)) = maximalIdeal x.Ring := by
    rw [← Ideal.map_ofList, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact (Ideal.map_mono (Ideal.span_le.2 (List.forall_mem_map.2 E.mem))).antisymm <| Ideal.map_le_iff_le_comap.2 fun a ha =>
      (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl ..).2 (E.span a ha)
  have := RegularLocal.free_of_isWeaklyRegular e ((isWeaklyRegular_map_algebraMap_iff x.Ring _ _).2 r)
  let b := Module.Free.chooseBasis x.Ring (X.O.DualAt s.length x)
  obtain ⟨j⟩ := b.index_nonempty
  let ρ := (b.coord j).restrictScalars X.A ∘ₗ LocalizedModule.mkLinearMap x.ideal.primeCompl (X.O.dualCohomology s.length)
  obtain ⟨⟨w, a⟩, hw⟩ := IsLocalizedModule.surj x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl _) (b j)
  have u : IsUnit (ρ w) := by
    change IsUnit (b.coord j _)
    rw [← hw, Submonoid.smul_def, LinearMap.map_smul_of_tower]
    simpa [Algebra.smul_def] using IsLocalization.map_units x.Ring a
  use ρ
  clear hw
  induction w using (X.O.dualCohomology s.length).induction with
  | mem d w hw => exact ⟨d, w, hw, u⟩
  | add v w hv hw => exact (isUnit_or_isUnit_of_isUnit_add (ρ.map_add v w ▸ u)).elim hv hw

end RamanujanBound.Variety.Duality
