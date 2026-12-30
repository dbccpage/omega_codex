import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Module
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S T : Set X.Point} {x y : X.Point} {M N P Q : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q]
  {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

theorem Point.mk_mem_maximal_smul {m : M} {s : x.ideal.primeCompl} :
    .mk m s ∈ (IsLocalRing.maximalIdeal x.Ring • ⊤ : Submodule x.Ring (x.Stalk M)) ↔ ∃ a ∉ x.ideal, a • m ∈ x.ideal • (⊤ : Submodule X.A M) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.localized'_eq_map _ x.ideal.primeCompl,
    ← Submodule.localized'_top x.Ring x.ideal.primeCompl (LocalizedModule.mkLinearMap _ M), ← Submodule.localized'_smul]
  simp only [Submodule.mem_localized', ← IsLocalizedModule.mk_eq_mk']
  refine ⟨fun ⟨n, h, t, e⟩ => ?_, fun ⟨a, n, h⟩ => ⟨_, h, _, LocalizedModule.mk_cancel_common_left ⟨a, n⟩ s m⟩⟩
  obtain ⟨u, e⟩ := LocalizedModule.mk_eq.1 e
  exact ⟨_, (u * t).2, by rw [← Submonoid.smul_def, mul_smul, ← e]; exact Submodule.smul_mem _ u.1 (Submodule.smul_mem _ s.1 h)⟩

variable [IsNoetherianRing X.A] [Module.Finite X.A M] [Module.Finite X.A N] [Module.Finite X.A P]

variable (x M Q) in
theorem Point.isoOn_stalkMap : X.IsoOn {x} (LocalizedModule.map x.ideal.primeCompl (M := M) (N := Q)) :=
  have := finitePresentation_of_finite X.A M
  .mk (injOn_point.2 fun _ z => ((IsLocalizedModule.eq_zero_iff x.ideal.primeCompl _).1 z).elim fun s e => ⟨s, s.2, e⟩) <| surjOn_point.2 fun u =>
    (IsLocalizedModule.surj x.ideal.primeCompl (LocalizedModule.map _) u).elim fun p e => ⟨p.2, p.2.2, p.1, e.symm⟩

omit [IsNoetherianRing X.A] [Module.Finite X.A M] [Module.Finite X.A N] in
private theorem square : (x.stalkMap f).lcomp X.A (x.Stalk Q) ∘ₗ LocalizedModule.map _ = LocalizedModule.map _ ∘ₗ f.lcomp X.A Q :=
  LinearMap.ext fun u => (x.stalkMap_comp f u).symm

section
variable (Q)

theorem SurjOn.lcomp (s : X.SurjOn S f) : X.InjOn S (f.lcomp X.A Q) := fun x hx =>
  (injOn_congr (x.isoOn_stalkMap N Q) (x.isoOn_stalkMap M Q).inj square).2 (.of_injective (s x hx).injective_linearMapComp_right) x rfl

theorem IsoOn.lcomp (s : X.IsoOn S f) : X.IsoOn S (f.lcomp X.A Q) := .mk (s.surj.lcomp Q) fun x hx =>
  (surjOn_congr (x.isoOn_stalkMap N Q).surj (x.isoOn_stalkMap M Q) square).2
    (.of_surjective ((s.stalkEquiv hx).symm.congrLeft (x.Stalk Q) X.A).surjective) x rfl

theorem ExactOn.lcomp (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.ExactOn S (g.lcomp X.A Q) (f.lcomp X.A Q) := fun x hx =>
  (exactOn_congr (x.isoOn_stalkMap P Q).surj (x.isoOn_stalkMap N Q) (x.isoOn_stalkMap M Q).inj square square).2
    (.of_exact (LinearMap.exact_lcomp_of_exact_of_surjective (x.Stalk Q) (e x hx) (s x hx))) x rfl

theorem FlatOn.surjOn_lcomp (h : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.SurjOn S (f.lcomp X.A Q) := fun x hx => by
  have := h.free hx
  obtain ⟨r, p⟩ := (((e x hx).split_tfae (i x hx) (s x hx)).out 1 2).1 (projective_lifting_property _ _ (s x hx))
  exact (surjOn_congr (x.isoOn_stalkMap N Q).surj (x.isoOn_stalkMap M Q) square).2 (.of_surjective fun u => ⟨u ∘ₗ r, congr(u ∘ₗ $p)⟩) x rfl

end

theorem FlatOn.of_fibres (h : X.FlatOn S N)
    (i : ∀ x ∈ S, ∀ m, f m ∈ x.ideal • (⊤ : Submodule X.A N) → ∃ a ∉ x.ideal, a • m ∈ x.ideal • (⊤ : Submodule X.A M)) :
    X.InjOn S f ∧ X.FlatOn S (N ⧸ f.range) := h.of_retraction fun x hx => by
  have := h.free hx
  have z {M : Type} [AddCommGroup M] [Module X.A M] {m : M} {s} :=
    (SetLike.ext_iff.1 (LinearMap.ker_tensorProductMk (x.Stalk M)) _).trans (x.mk_mem_maximal_smul (m := m) (s := s))
  obtain ⟨r, p⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective (x.stalkMap f)).2 <| by
    refine (injective_iff_map_eq_zero _).2 <| (mk_surjective _ _ _ IsLocalRing.residue_surjective).forall.2 <| x.forall_stalk.2 fun m s e => ?_
    rw [mk_apply, LinearMap.lTensor_tmul, LocalizedModule.map_mk] at e
    obtain ⟨a, ha, p⟩ := z.1 e
    obtain ⟨b, hb, p⟩ := i x hx (a • m) (by rwa [map_smul])
    exact z.2 ⟨_, x.isPrime.mul_notMem hb ha, by rwa [mul_smul]⟩
  have := (surjOn_congr (x.isoOn_stalkMap N M).surj (x.isoOn_stalkMap M M) (square (f := f))).2 (.of_surjective fun u => ⟨u ∘ₗ r, congr(u ∘ₗ $p)⟩)
  simpa [LinearMap.ext_iff] using surjOn_point.1 this .id

omit [Module.Finite X.A N] in
theorem FlatOn.of_surjOn_lcomp (hM : X.FlatOn S M) (hN : X.FlatOn S N) (s : X.SurjOn S (f.lcomp X.A X.A)) :
    X.InjOn S f ∧ X.FlatOn S (N ⧸ f.range) := hN.of_retraction fun x hx => by
  have := finitePresentation_of_finite X.A M
  obtain ⟨t, ht, n, v, c, e⟩ := (hM.flatAt hx).exists_dual
  choose a ha u hu using fun i => surjOn_iff.1 s x hx (c i)
  choose b hb using fun i => Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  refine ⟨(∏ i, a i) * t, x.isPrime.mul_notMem (x.ideal.primeCompl.prod_mem fun i _ => ha i) ht, ∑ i, (b i • u i).smulRight (v i), fun m => ?_⟩
  rw [mul_smul, ← e, Finset.smul_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, hb i, show u i (f m) = a i • c i m from congr($(hu i) m)]; module

end RamanujanBound.Variety
