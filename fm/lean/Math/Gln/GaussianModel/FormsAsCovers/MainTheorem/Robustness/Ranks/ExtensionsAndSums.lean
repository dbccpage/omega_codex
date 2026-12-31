import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.MapsToDeepComplexes

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M M' N N' : GrMod 𝒜 (Spaces R)} {T : ShortComplex (GrMod 𝒜 (Spaces R))} {a b : G} {x : B}

theorem shortExact_app (t : T.ShortExact) (a) : (T.map (GrMod.eval 𝒜 _ a)).ShortExact := t.map_of_exact _

theorem len_short (t : T.ShortExact) (a) : len (T.X₂.obj a) = len (T.X₁.obj a) + len (T.X₃.obj a) := SemiLength.len_add _ (shortExact_app t a)

theorem len_sum (M N : GrMod 𝒜 (Spaces R)) (a) : len ((M ⊞ N).obj a) = len (M.obj a) + len (N.obj a) :=
  len_short (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact a

theorem epi_act_left (t : T.ShortExact) (e : Epi (T.X₂.act a b x)) (m : Mono (T.X₃.act a b x)) : Epi (T.X₁.act a b x) := by
  have := t.mono_f
  refine (epi_iff_surjective_up_to_refinements _).2 fun V v => ?_
  obtain ⟨W, p, _, w, k⟩ := surjective_up_to_refinements_of_epi (T.X₂.act a b x) (v ≫ T.f.app b)
  have : Mono (T.map (GrMod.eval 𝒜 _ a)).f := (shortExact_app t a).mono_f
  obtain ⟨u, (e : u ≫ T.f.app a = w)⟩ := (shortExact_app t a).exact.lift' w (show w ≫ T.g.app a = 0 from zero_of_comp_mono (T.X₃.act a b x) (by
    rw [Category.assoc, ← T.g.comm, ← reassoc_of% k, ← GrMod.comp_app, T.zero]; simp))
  exact ⟨W, p, ‹_›, u, by rw [← cancel_mono (T.f.app b), Category.assoc, Category.assoc, T.f.comm, reassoc_of% e, k]⟩

theorem mono_act_right (t : T.ShortExact) (e : Epi (T.X₁.act a b x)) (m : Mono (T.X₂.act a b x)) : Mono (T.X₃.act a b x) := by
  have := t.epi_g
  refine Preadditive.mono_of_cancel_zero _ fun {V} v z => ?_
  obtain ⟨W, p, _, w, k⟩ := surjective_up_to_refinements_of_epi (T.g.app a) v
  obtain ⟨U, q, _, u, (l : _ = u ≫ T.f.app b)⟩ := (shortExact_app t b).exact.exact_up_to_refinements (w ≫ T.X₂.act a b x)
    (show (_ ≫ _) ≫ T.g.app b = 0 by rw [Category.assoc, T.g.comm, ← reassoc_of% k, z, comp_zero])
  obtain ⟨_, o, _, y, n⟩ := surjective_up_to_refinements_of_epi (T.X₁.act a b x) u
  have : o ≫ q ≫ w = y ≫ T.f.app a := by
    rw [← cancel_mono (T.X₂.act a b x)]; simp only [Category.assoc]; rw [l, reassoc_of% n, T.f.comm]
  refine zero_of_epi_comp (o ≫ q ≫ p) ?_
  simp only [Category.assoc]; rw [k, reassoc_of% this, ← GrMod.comp_app, T.zero]; simp

theorem epi_act (f : M ⟶ N) [Epi f] (_ : Epi (M.act a b x)) : Epi (N.act a b x) := epi_of_epi_fac (f.comm a b x).symm

theorem mono_act (f : M ⟶ N) [Mono f] (_ : Mono (N.act a b x)) : Mono (M.act a b x) := mono_of_mono_fac (f.comm a b x)

theorem zero_of_sum {V} {p : (M ⊞ N).obj a ⟶ V} (l : (biprod.inl : M ⟶ M ⊞ N).app a ≫ p = 0) (r : (biprod.inr : N ⟶ M ⊞ N).app a ≫ p = 0) : p = 0 := by
  simpa [l, r, -biprod.total] using congr($(biprod.total (X := M) (Y := N)).app a ≫ p).symm

theorem epi_act_sum (_ : Epi (M.act a b x)) (_ : Epi (N.act a b x)) : Epi ((M ⊞ N).act a b x) := Preadditive.epi_of_cancel_zero _ fun p z =>
  zero_of_sum (zero_of_epi_comp (M.act a b x) (by rw [reassoc_of% GrMod.Hom.comm, z, comp_zero])) (zero_of_epi_comp (N.act a b x) (by rw [reassoc_of% GrMod.Hom.comm, z, comp_zero]))

theorem rank_sum (f : M ⟶ M') (g : N ⟶ N') (a) : rank ((biprod.map f g).app a) = rank (f.app a) + rank (g.app a) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval 𝒜 (Spaces R) a)
  (rank_congr ((GrMod.eval 𝒜 _ a).mapBiprod M N) ((GrMod.eval 𝒜 _ a).mapBiprod M' N') (by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [Functor.mapBiprod_hom, -GrMod.comp_app, ← GrMod.comp_app])).trans (rank_biprod_map (f.app a) (g.app a))

namespace Setup
variable [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} (s : Setup A R) [s.Good] {η η' : ℝ → ℝ} {ε : ℝ}

theorem exists_zero (pos : ∀ θ ∈ Set.Icc 0 1, 0 ≤ η θ) (M) : ∃ p : s.Probe η M, p.value = 0 := by
  have z a : IsZero ((0 : GrMod 𝒜 (Spaces R)).obj a) := (GrMod.eval 𝒜 _ a).map_isZero (isZero_zero _)
  exact ⟨⟨(0 : 0 ⟶ M), 0, .zero (isZero_zero _), .zero (isZero_zero _), fun θ m => (Kind.gauge_zero (isZero_zero _)).trans_le (pos θ m),
    fun _ _ _ _ => (isZero_zero _).eq_of_src .., fun _ _ => (z _).epi _⟩, by simp [Probe.value, ν_zero, len_of_isZero (z _)]⟩

theorem exists_sum (p : s.Probe η M) (q : s.Probe η' N) : ∃ u : s.Probe (η + η') (M ⊞ N), u.value = p.value + q.value := by
  refine ⟨⟨biprod.map p.u q.u, biprod.desc (p.v ≫ cohMap biprod.inl) (q.v ≫ cohMap biprod.inr), p.band.biprod q.band, p.has.sum q.has,
    p.deep.of_le q.deep fun _ m => m.le_add (.biprod ..), fun X x f z => biprod.hom_ext' _ _ ?_ ?_, fun y m => epi_act_sum (p.onto y m) (q.onto y m)⟩, ?_⟩
  · have := (biprod.inl : p.Z ⟶ p.Z ⊞ q.Z).app _ ≫= z
    rw [← Category.assoc, ← GrMod.comp_app, biprod.inl_desc] at this
    exact (p.spans x _ (by simpa using this)).trans comp_zero.symm
  · have := (biprod.inr : q.Z ⟶ p.Z ⊞ q.Z).app _ ≫= z
    rw [← Category.assoc, ← GrMod.comp_app, biprod.inr_desc] at this
    exact (q.spans x _ (by simpa using this)).trans comp_zero.symm
  · simp only [Probe.value, s.ν_add (.biprod ..) p.has (p.has.sum q.has) q.has, len_sum, rank_sum]; ring

theorem exists_split (t : T.ShortExact) (inv : ∀ y ∈ s.κ.unit, Mono (T.X₃.act (s.a • s.h - y.g) (s.a • s.h) y.x)) (p : s.Probe η T.X₂) :
    ∃ (p₁ : s.Probe ((4 * s.C) • η) T.X₁) (p₃ : s.Probe ((4 * s.C) • η) T.X₃), p.value = p₁.value + p₃.value := by
  have := t.mono_f
  let f := p.u ≫ T.g
  have k := shortExact_kernel (factorThruImage f)
  obtain ⟨u, e⟩ := t.exact.lift' (kernel.ι (factorThruImage f) ≫ p.u) (by
    rw [Category.assoc]; exact (_ ≫= (image.fac f).symm).trans ((kernel.condition_assoc ..).trans zero_comp))
  obtain ⟨q, W, i, π, tri, band, has, deep, comm, _, _⟩ := s.exists_partialMap_to_deepComplex (kernel.ι (factorThruImage f) ≫ p.v) p.band p.has p.deep
    fun y m => epi_act_left k (p.onto y m) (mono_act (image.ι f) (inv y m))
  let j := q.u ≫ kernel.ι (factorThruImage f)
  obtain ⟨u₃, e₃⟩ := cokernel.desc' j f (by simp only [j, f, Category.assoc]; rw [← reassoc_of% e]; simp)
  obtain ⟨v₃, k₃⟩ := cokernel.desc' j (p.v ≫ cohMap π) (by simp only [j, Category.assoc]; rw [reassoc_of% comm, ← cohMap_comp, tri.zero]; simp)
  refine ⟨q.map u, ⟨u₃, v₃, band, has, deep, (p.spans.quot tri q.band.2).mono fun w z => ?_, fun y m => epi_act (cokernel.π j) (p.onto y m)⟩, ?_⟩
  · simpa [z] using congr($(k₃).app (s.a • s.h) ≫ w).symm
  have h₁ : len ((cokernel j).obj (s.b • s.h)) = len (p.Z.obj (s.b • s.h)) - len (q.Z.obj (s.b • s.h)) := by
    rw [← rank_of_epi ((cokernel.π j).app _), rank_cokernel, GrMod.comp_app, rank_of_mono]
  have h₂ : rank (u₃.app (s.a • s.h)) = rank (f.app (s.a • s.h)) := by rw [← rank_epi_comp ((cokernel.π j).app _), ← GrMod.comp_app, e₃]
  have h₃ : rank ((q.u ≫ u).app (s.a • s.h)) = rank ((kernel.ι (factorThruImage f)).app (s.a • s.h) ≫ p.u.app _) := by
    rw [GrMod.comp_app, rank_epi_comp, ← rank_comp_mono _ (T.f.app _), ← GrMod.comp_app, e]; rfl
  have h₄ : rank ((kernel.ι (factorThruImage f)).app (s.a • s.h) ≫ p.u.app _) = rank (kernel.ι (f.app (s.a • s.h)) ≫ p.u.app _) := by
    have z : kernel.ι (factorThruImage f) ≫ f = 0 := (_ ≫= (image.fac f).symm).trans ((kernel.condition_assoc ..).trans zero_comp)
    have : Epi (kernel.lift (f.app (s.a • s.h)) ((kernel.ι (factorThruImage f)).app _) (GrMod.congr_app z _)) :=
      ((exact_iff_len (.mk _ (f.app (s.a • s.h)) (GrMod.congr_app z _))).2 ((len_of_exact (shortExact_app k _).exact).trans
        (congrArg _ ((rank_comp_mono _ ((image.ι f).app _)).symm.trans (congrArg rank (GrMod.congr_app (image.fac f) _)))))).epi_kernelLift
    rw [← rank_epi_comp (kernel.lift (f.app (s.a • s.h)) ((kernel.ι (factorThruImage f)).app _) (GrMod.congr_app z _)), kernel.lift_ι_assoc]
  have h₅ : rank (f.app (s.a • s.h)) = _ - rank (kernel.ι (f.app (s.a • s.h)) ≫ _) := rank_comp_eq (p.u.app _) (T.g.app _)
  simp only [Probe.value, h₁, h₂, h₃, h₄, h₅, s.ν_add tri.isExt q.has p.has has]; ring

theorem exists_lift (f : M ⟶ N) [Epi f] (m : s.Onto M) (n : ∀ y ∈ s.κ.unit, Mono (N.act (s.a • s.h - y.g) (s.a • s.h) y.x)) (p : s.Probe η N) :
    ∃ q : s.Probe η M, p.value ≤ q.value + s.C ^ 3 * (len (M.obj (s.b • s.h)) - len (N.obj (s.b • s.h))) := by
  have := s.C_pos
  let d := biprod.desc f (-p.u)
  have k := shortExact_kernel d
  have e : (kernel.ι d ≫ biprod.fst) ≫ f = (kernel.ι d ≫ biprod.snd) ≫ p.u := by
    simpa [add_neg_eq_zero] using (kernel.ι d ≫= biprod.desc_eq (f := f) (g := -p.u)).symm.trans (kernel.condition d)
  have : Epi (kernel.ι d ≫ biprod.snd) :=
    epi_of_epi_fac (f := kernel.lift d (biprod.lift (pullback.fst f p.u) (pullback.snd f p.u)) (by simp [d, pullback.condition])) (h := pullback.snd f p.u) (by simp)
  refine ⟨⟨kernel.ι d ≫ biprod.fst, (kernel.ι d ≫ biprod.snd) ≫ p.v, p.band, p.has, p.deep,
    p.spans.mono fun w z => zero_of_epi_comp ((kernel.ι d ≫ biprod.snd).app _) ((Category.assoc ..).symm.trans z),
    fun y l => epi_act_left k (epi_act_sum (m y l) (p.onto y l)) (n y l)⟩, ?_⟩
  have l : rank (p.u.app (s.a • s.h)) ≤ rank ((kernel.ι d ≫ biprod.fst).app (s.a • s.h)) := by
    rw [← rank_epi_comp ((kernel.ι d ≫ biprod.snd).app _), ← GrMod.comp_app, ← e]; exact rank_comp_le_left ..
  simp only [Probe.value]
  grw [l, eq_sub_of_add_eq ((len_short k _).symm.trans (len_sum ..))]; linarith only

theorem exists_pull (f : M ⟶ N) (m : s.κ.Inverts M (s.a • s.h)) (n : s.κ.Inverts N (s.a • s.h)) (bound : s.Bounds ((4 * s.C) • η) ε) (p : s.Probe η N) :
    ∃ q : s.Probe ((4 * s.C) • η) M, p.value ≤ q.value + s.C ^ 3 * (s.C + 1) * isoError (f.app (s.a • s.h)) + s.C ^ 3 * isoError (f.app (s.b • s.h)) + 4 * ε := by
  have := s.C_pos
  have t := shortExact_cokernel (image.ι f)
  have onto : s.Onto M := fun y l => have := m y l; inferInstance
  have inj y l : Mono (N.act (s.a • s.h - Form.g y) (s.a • s.h) y.x) := have := n y l; inferInstance
  obtain ⟨p₁, p₃, e⟩ := s.exists_split t (fun y l => mono_act_right t (epi_act (factorThruImage f) (onto y l)) (inj y l)) p
  obtain ⟨q, l⟩ := s.exists_lift (factorThruImage f) onto (fun y l => mono_act (image.ι f) (inj y l)) p₁
  have k a : rank (f.app a) = len ((image f).obj a) := rank_eq_len ((factorThruImage f).app a) ((image.ι f).app a) (GrMod.congr_app (image.fac f) a)
  refine ⟨q, ?_⟩
  grw [e, l, s.value_le_len bound p₃,
    show len (M.obj (s.b • s.h)) - len ((image f).obj (s.b • s.h)) ≤ isoError (f.app (s.b • s.h)) by rw [isoError_eq, ← k]; linarith [rank_le_tgt (f.app (s.b • s.h))],
    show len ((cokernel (image.ι f)).obj (s.a • s.h)) ≤ isoError (f.app (s.a • s.h)) by
      rw [isoError_eq]; linarith [rank_le_src (f.app (s.a • s.h)), len_short t (s.a • s.h), k (s.a • s.h)]]
  linarith only

end Setup

end FormsAsCovers.Summit.Robustness.Ranks
