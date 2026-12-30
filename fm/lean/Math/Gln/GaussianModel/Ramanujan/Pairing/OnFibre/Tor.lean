import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.Homology
import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.RightExactResolution
import Gln.GaussianModel.Ramanujan.Pairing.DerivedProduct
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Symmetry
import Gln.GaussianModel.Ramanujan.Variety.Points.Devissage
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems

noncomputable section
namespace RamanujanBound.Pairing.Value
open CategoryTheory Limits Axes Function TensorProduct Variety Variety.Tor

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] (β : 𝔸.Base X) {I J J' : Ideal X.A}
  {M N : GrMod 𝒜 (ModuleCat.{0} R)} {U V W : X.Mod}

theorem exact_lin {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : S.Exact) : Exact (lin X S.f) (lin X S.g) :=
  (LinearMap.exact_iff.2 (Tot.map_exact h) :)

theorem exact_times {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : Exact ((lin X S.f).rTensor V) ((lin X S.g).rTensor V)) :
    (S.map (β.times R V)).Exact := Tot.exact_of_le fun t z =>
  let ⟨y, e⟩ := (h (β.el _ V t)).1 ((β.elementMap_map S.g t).symm.trans ((congrArg _ z).trans (map_zero _)))
  ⟨(β.el _ V).symm y, (β.el S.X₂ V).injective ((β.elementMap_map S.f _).trans (by simpa))⟩

instance : PreservesFiniteColimits (β.times R V) := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S h =>
  have := h.epi_g
  ⟨exact_times β (rTensor_exact V (exact_lin h.exact) (Tot.map_surjective S.g)), Tot.epi_of_surjective fun t =>
    let ⟨y, e⟩ := LinearMap.rTensor_surjective V (g := lin X S.g) (Tot.map_surjective S.g) (β.el _ V t)
    ⟨(β.el _ V).symm y, (β.el _ V).injective (by simpa)⟩⟩

instance [Module.Flat X.A V] : (β.times R V).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ h => exact_times β (Module.Flat.rTensor_exact V (exact_lin h))

theorem timesMap_comp (u : U ⟶ V) (v : V ⟶ W) : (β.timesMap R (u ≫ v)).app M = (β.timesMap R u).app M ≫ (β.timesMap R v).app M :=
  β.hom_ext (by simp [LinearMap.lTensor_comp_apply])

theorem isIso_timesMap (h : Kills J N) (v : V ⟶ W) (s : Surjective v) (l : v.hom.ker ≤ J • ⊤) : IsIso ((β.timesMap R v).app N) := by
  have := β.epi_timesMap N s
  refine isIso_of_tot _ (fun t z => (β.el N V).injective ?_) (Tot.map_surjective _)
  obtain ⟨y, e⟩ := (lTensor_exact (Tot N) v.hom.exact_subtype_ker_map s (β.el N V t)).1 (by rw [← β.el_timesMap_eq_lTensor, z, map_zero])
  rw [← e, map_zero]; clear e
  induction y with
  | add _ _ a b => simp [a, b]
  | tmul t w =>
    exact Submodule.smul_induction_on (p := (t ⊗ₜ · = 0)) (l w.2) (fun a m _ _ => by rw [← smul_tmul, h a m, zero_tmul]) fun _ _ a b => by
      rw [tmul_add, a, b, add_zero]

variable (M V) in
def elementsTimesBaseEquiv : Tot ((β.times R V).obj M) ≃ₗ[X.A] Tot M ⊗[X.A] V :=
  { β.el M V with map_smul' a t := (β.elementMap_smul (algebraMap X.A B a) t).trans (algebraMap_smul ..) }

theorem lin_timesMap (v : V ⟶ W) :
    lin X ((β.timesMap R v).app M) = (elementsTimesBaseEquiv β M W).symm.toLinearMap ∘ₗ v.hom.lTensor _ ∘ₗ (elementsTimesBaseEquiv β M V).toLinearMap :=
  LinearMap.ext fun t => (LinearEquiv.eq_symm_apply _).2 (β.el_timesMap_eq_lTensor v t)

variable [BigLength R]

section
include β

theorem mono_sheaf (f : M ⟶ N) (h : X.InjOn .univ (lin X f)) : Mono ((sheaf 𝔸 R).map f) :=
  Preadditive.mono_of_isZero_kernel _ (((Serre.isZero_q _).2 (negligible_of_torsion (torsion_kernel fun _ =>
    β.irrelevant_of_points f fun x => injOn_iff.1 h x trivial))).of_iso (PreservesKernel.iso _ f).symm)

theorem isIso_sheaf (f : M ⟶ N) (h : X.IsoOn .univ (lin X f)) : IsIso ((sheaf 𝔸 R).map f) := by
  have := mono_sheaf β f h.inj
  suffices Epi ((sheaf 𝔸 R).map f) from isIso_of_mono_of_epi _
  refine Preadditive.epi_of_isZero_cokernel _ (((Serre.isZero_q _).2 (negligible_of_torsion (torsion_of_irrelevant fun t =>
    β.irrelevant_of_points (0 : _ ⟶ N) (fun x t _ => ?_) (by simp)))).of_iso (PreservesCokernel.iso _ f).symm)
  obtain ⟨t, rfl⟩ := Tot.map_surjective (cokernel.π f) t
  obtain ⟨a, n, m, e⟩ := surjOn_iff.1 h.surj x trivial t
  refine ⟨a, n, ((lin X (cokernel.π f)).map_smul a t).symm.trans ?_⟩
  rw [← e, coe_lin, coe_lin, ← LinearMap.comp_apply, ← Tot.map_comp, cokernel.condition]; simp

end

theorem nonempty_iso_of_like (h : Mod.Like .univ V W) (N) :
    Nonempty ((sheaf 𝔸 R).obj ((β.times R V).obj N) ≅ (sheaf 𝔸 R).obj ((β.times R W).obj N)) :=
  have key {V W : X.Mod} (u : V ⟶ W) (i : X.IsoOn .univ u.hom) := @asIso _ _ _ _ _ <| isIso_sheaf β ((β.timesMap R u).app N) <| by
    rw [lin_timesMap]; exact (IsoOn.of_bijective (LinearEquiv.bijective _)).comp ((i.lTensor _).comp (.of_bijective (LinearEquiv.bijective _)))
  let ⟨_, u, v, a, b⟩ := h
  ⟨(key u a).symm ≪≫ key v b⟩

theorem negligible_times (z : X.Null W) : 𝔸.negligible R ((β.times R W).obj N) := by
  refine negligible_of_torsion (torsion_of_irrelevant ((elementsTimesBaseEquiv β N W).symm.surjective.forall.2 fun t => β.irrelevant ?_))
  induction t with
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | tmul t w => exact fun a m => (z w a m).imp fun _ z => by rw [← map_smul, ← tmul_smul, z]; simp

theorem smul_tensor_eq_zero {T : Type} [AddCommGroup T] [Module X.A T] {a} (h : a ∈ Module.annihilator X.A W) (t : T ⊗[X.A] W) : a • t = 0 := by
  induction t with
  | add _ _ a b => simp [a, b]
  | tmul v w => rw [← tmul_smul, Module.mem_annihilator.1 h, tmul_zero]

variable (J N) in
def FlatOver : Prop := ∀ ⦃U V : X.Mod⦄ (f : U ⟶ V), J ≤ Module.annihilator X.A V → Injective f → X.InjOn .univ (f.hom.lTensor (Tot N))

theorem injOn_of_flatOn {T : Type} [AddCommGroup T] [Module X.A T] (flat : X.FlatOn (X.zeros J) T) (f : U ⟶ V) (l : J ≤ Module.annihilator X.A V)
    (i : Injective f) : X.InjOn .univ (f.hom.lTensor T) := fun x _ => (em (x ∈ X.zeros J)).elim (flat.injOn_lTensor (.of_injective i) x) fun n =>
  let ⟨r, m, o⟩ := SetLike.not_le_iff_exists.1 n
  injOn_iff (S := {x}).2 (fun _ e t _ => ⟨r, e ▸ o, smul_tensor_eq_zero (f.hom.annihilator_le_of_injective i (l m)) t⟩) x rfl

theorem FlatOver.mono_times (h : FlatOver J N) (f : U ⟶ V) (l : J ≤ Module.annihilator X.A V) (i : Injective f) :
    Mono ((sheaf 𝔸 R).map ((β.timesMap R f).app N)) := mono_sheaf β _ <| by
  rw [lin_timesMap]; exact (InjOn.of_injective (LinearEquiv.injective _)).comp ((h f l i).comp (.of_injective (LinearEquiv.injective _)))

theorem FlatOver.shortExact (h : FlatOver J N) {f : U ⟶ V} {g : V ⟶ W} (l : J ≤ Module.annihilator X.A V) (i : Injective f) (e : Exact f g)
    (s : Surjective g) : ((β.timesShort N e.apply_apply_eq_zero).map (sheaf 𝔸 R)).ShortExact :=
  have := β.epi_timesMap N s
  .mk' ((β.exact_timesShort N e s).map _) (h.mono_times β f l i) ((sheaf 𝔸 R).map_epi ((β.timesMap R g).app N))

def FlatOver.kernelIso (h : FlatOver J N) (f : U ⟶ V) (l : J ≤ Module.annihilator X.A U) (l' : J ≤ Module.annihilator X.A V) :
    kernel ((sheaf 𝔸 R).map ((β.timesMap R f).app N)) ≅ (sheaf 𝔸 R).obj ((β.times R (Mod.ker f)).obj N) :=
  let p : U ⟶ Mod.image f := ⟨f.hom.rangeRestrict, f.map_mem⟩
  have := h.mono_times β (V.incl f.hom.range) l' Subtype.val_injective
  have s := h.shortExact β (f := U.incl f.hom.ker) (g := p) l Subtype.val_injective (fun y => by simp [p, Subtype.ext_iff]) f.hom.surjective_rangeRestrict
  kernelIsoOfEq (((sheaf 𝔸 R).congr_map (timesMap_comp β p (V.incl _))).trans (Functor.map_comp ..)) ≪≫ kernelCompMono _ _ ≪≫
    by exact (kernelIsKernel _).conePointUniqueUpToIso s.fIsKernel

omit [Algebra X.A B] in
theorem annihilator_le_tor (V W : X.Mod) (i : ℕ) : Module.annihilator X.A W ≤ Module.annihilator X.A (V.tor W i) :=
  have zero (V : X.Mod) : Module.annihilator X.A W ≤ Module.annihilator X.A (V ⊗[X.A] W) := fun _ m => Module.mem_annihilator.2 (smul_tensor_eq_zero m)
  match i with
  | 0 => zero V
  | 1 => (zero (syz V)).trans (LinearMap.annihilator_le_of_injective _ (Submodule.injective_subtype _))
  | i + 2 => annihilator_le_tor (syz V) W (i + 1)

theorem FlatOver.homology [X.Homog J] (h : FlatOver J N) (kills : Kills J N) {Z : Set X.Point} {n} {P : GradedComplex 𝒜 R} {ε : P.X 0 ⟶ N} (res : Resolves ε)
    (a : ∀ j, 𝔸.acyclic R Z n (P.X j)) (t : Pairing.Tame V Z n) (i : ℕ) :
    Nonempty ((((β.times R V ⋙ sheaf 𝔸 R).mapHomologicalComplex _).obj P).homology (-i) ≅
      (sheaf 𝔸 R).obj ((β.times R (V.tor (X.O.quot J) i)).obj N)) := by
  let one (U : X.Mod) : U ⟶ U.tensor (X.O.quot J) := ⟨(TensorProduct.mk X.A U _).flip (J.mkQ 1), fun m => Mod.tmul_mem _ _ m ⟨1, X.one_mem, rfl⟩ (add_zero _)⟩
  have (U : X.Mod) : IsIso ((β.timesMap R (one U)).app N) :=
    have e u : one U u = (tensorQuotEquivQuotSMul U J).symm (Submodule.mkQ _ u) := (tensorQuotEquivQuotSMul_symm_mk J u).symm
    isIso_timesMap β kills _ (funext e ▸ (LinearEquiv.surjective _).comp (Submodule.mkQ_surjective _)) fun u z =>
      (Submodule.Quotient.mk_eq_zero _).1 ((LinearEquiv.map_eq_zero_iff _).1 ((e u).symm.trans z))
  let ι U := (sheaf 𝔸 R).mapIso (asIso ((β.timesMap R (one U)).app N))
  let η {U V : X.Mod} (u : U ⟶ V) := Functor.whiskerRight (β.timesMap R u) (sheaf 𝔸 R)
  have w (V : X.Mod) M : (η (toCover V)).app M ≫ (η (toBase V)).app M = 0 := ((β.timesShort M (short_cover V).exact.apply_apply_eq_zero).map _).zero
  have s {V : X.Mod} (t : Pairing.Tame V Z n) j : (ShortComplex.mk _ _ (w V (P.X j))).ShortExact :=
    have c := short_cover V
    (β.short (a j) c.inj c.exact c.surj ((t.mono n.le_succ).ker c.surj) t.flat).shortExact
  have (V : X.Mod) : PreservesFiniteColimits (β.times R V ⋙ sheaf 𝔸 R) := comp_preservesFiniteColimits ..
  have (V : X.Mod) : (β.times R (cover V) ⋙ sheaf 𝔸 R).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun _ e => (e.map (β.times R (cover V))).map (sheaf 𝔸 R)
  induction i using Nat.twoStepInduction generalizing V with
  | zero => exact ⟨asIso (res.toObj _) ≪≫ ι V⟩
  | one =>
    refine ⟨(res.nonempty_iso_kernel (w := w V) (s t)).some ≪≫ kernel.mapIso _ _ (ι _) (ι _) ?_ ≪≫ h.kernelIso β (Mod.tensorMap (toCover V) (𝟙 _))
      (Ideal.annihilator_quotient.ge.trans (annihilator_le_tor _ (X.O.quot J) 0)) (Ideal.annihilator_quotient.ge.trans (annihilator_le_tor _ (X.O.quot J) 0))⟩
    dsimp only [ι, η, Functor.mapIso_hom, asIso_hom, Functor.whiskerRight_app]
    rw [← Functor.map_comp, ← Functor.map_comp, ← timesMap_comp, ← timesMap_comp]; rfl
  | more i _ ih =>
    exact ⟨res.shiftIso (w := w V) (s t) (by omega) (by omega) ≪≫ (ih (V := syz V) ((t.mono n.le_succ).ker (short_cover V).surj)).some⟩

variable {β} [IsNoetherianRing X.A] {𝔅 : Type} [BooleanAlgebra 𝔅] (e : β.ColourSections J 𝔅) {l : X.Mod → 𝔅 → ℝ}

variable (N I l) in
structure Agrees : Prop where
  additive : Variety.IsAdditive (X.zeros I) l
  value {y} (g) : y ∈ X.zeros I → ∃ s : X.Form, s.val ∉ y.ideal ∧ Has₀ e ((β.times R (y.sheaf.twist (g + s.deg))).obj N) (l (y.sheaf.twist (g + s.deg)))

theorem on_zeros [Module.Finite X.A W] (h : I ≤ Module.annihilator X.A W) : W.IsCoherentSupportedIn (X.zeros I) :=
  ⟨.of_finite, fun _ m => h.trans (Module.annihilator_le_of_mem_support m)⟩

variable {e} in
theorem Agrees.has (h : Agrees I N e l) (le : J ≤ I) (flat : FlatOver I N) [Module.Finite X.A W] :
    I ≤ Module.annihilator X.A W → Has₀ e ((β.times R W).obj N) (l W) := by
  have kills {W : X.Mod} (a : I ≤ Module.annihilator X.A W) := β.kills_times (fun _ m => Module.mem_annihilator.1 (a (le m))) N
  have key {U V W : X.Mod} [Module.Finite X.A V] (f : U ⟶ V) (g : V ⟶ W) (i : Injective f) (s : Surjective g) (x : Exact f g) (a : I ≤ Module.annihilator X.A V)
      (w : I ≤ Module.annihilator X.A W → Has₀ e ((β.times R W).obj N) (l W)) :
      Has₀ e ((β.times R U).obj N) (l U) ↔ Has₀ e ((β.times R V).obj N) (l V) :=
    have w := w (a.trans (g.hom.annihilator_le_of_surjective s))
    h.additive.exact f g (on_zeros a) i x s ▸
      Has₀.short (short_of_shortExact (flat.shortExact β a i x s)) (kills (a.trans (f.hom.annihilator_le_of_injective i))) (kills a) w
  refine W.devissage_strong (P := fun W => I ≤ Module.annihilator X.A W → Has₀ e ((β.times R W).obj N) (l W))
    (fun W _ z a => h.additive.null z ▸ .zero (kills a) (negligible_times β z)) (fun y _ ih g a => ?_)
    fun U V W _ _ _ f g i s x u w a => (key f g i s x a w).1 (u (a.trans (f.hom.annihilator_le_of_injective i)))
  obtain ⟨s, n, v⟩ := h.value g (a.trans (Ideal.annihilator_quotient (I := y.ideal)).le)
  let f : y.sheaf.twist g ⟶ y.sheaf.twist (g + s.deg) := ⟨LinearMap.lsmul X.A _ s.val, fun m => y.sheaf.smul_mem' s.mem m⟩
  refine (key f (Mod.toQuot _ f.hom.range) ((injective_iff_map_eq_zero f.hom).2 (y.ideal.mkQ_surjective.forall.2 fun b z => ?_))
    (Submodule.mkQ_surjective _) f.hom.exact_map_mkQ_range a (ih _ fun x m => ?_)).2 v
  · exact (Submodule.Quotient.mk_eq_zero _).2 ((y.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero y.ideal).1 z)).resolve_left n)
  replace m := Module.annihilator_le_of_mem_support m
  refine lt_of_le_not_ge (α := X.Point) ((Ideal.annihilator_quotient.ge.trans (LinearMap.annihilator_le_of_surjective _ f.hom.range.mkQ_surjective)).trans m)
    fun l => n (l (m (Module.mem_annihilator.2 (f.hom.range.mkQ_surjective.forall.2 fun b => (Submodule.Quotient.mk_eq_zero _).2 ⟨b, rfl⟩))))

omit [Algebra X.A B] in
theorem exists_like_tor [Module.Finite X.A V] [Module.Finite X.A W] (i : ℕ) : ∃ (U : X.Mod) (_ : Module.Finite X.A U),
    Module.annihilator X.A V ⊔ Module.annihilator X.A W ≤ Module.annihilator X.A U ∧ Mod.Like .univ U (V.tor W i) := by
  obtain ⟨P, u, v, a, b⟩ := Mod.tor_comm V W i
  obtain ⟨U, _, f, c⟩ := (Mod.Like.on (S := .univ) (Mod.Like.of_isoOn u a).symm
    ⟨Mod.coherent_tor .of_finite .of_finite i, by simp⟩).coherent.exists_finite
  refine ⟨U.modIdeal (Module.annihilator X.A V ⊔ Module.annihilator X.A W), inferInstance, fun r m => Module.mem_annihilator.2 <|
    (Submodule.mkQ_surjective _).forall.2 fun _ => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul m trivial),
    U, U.toQuot _, f ≫ u, isoOn_iff.2 ⟨injOn_iff.2 fun x _ m z => ?_, .of_surjective (Submodule.mkQ_surjective _)⟩, a.comp c⟩
  have key {V W : X.Mod} {g : U →ₗ[X.A] V.tor W i} (h : X.IsoOn .univ g) :
      Module.annihilator X.A W • ⊤ ≤ Submodule.torsion' X.A U x.ideal.primeCompl := Submodule.smul_le.2 fun r m t _ =>
    let ⟨s, n, z⟩ := injOn_iff.1 h.inj x trivial (r • t) ((map_smul ..).trans (Module.mem_annihilator.1 (annihilator_le_tor V W i m) _))
    ⟨⟨s, n⟩, z⟩
  obtain ⟨s, z⟩ := ((Submodule.sup_smul ..).trans_le (sup_le (key (b.comp c)) (key (a.comp c)))) ((Submodule.Quotient.mk_eq_zero _).1 z)
  exact ⟨s, s.2, z⟩

variable {s : 𝔸.Setting X} {e : s.ColourSections J 𝔅}

theorem cls_of_flatOn (v : s.Admits J V) (z : X.zeros J ⊆ s.Z) (flat : X.FlatOn s.Z (Tot N)) (h : Agrees J N e l) {E} (ι : (𝔸.of R).obj N ≅ E) :
    s.cls e V E = l V := by
  have := v.finite
  have p : s.Presents ((HomologicalComplex.single _ (.up ℤ) 0).obj N) E := ⟨fun n => by
    have a := s.acyclic_of_flatOn (N := s.N) flat
    obtain rfl | ne := eq_or_ne n 0
    · exact a
    · exact summable_acyclic 0 0 0 0 ((HomologicalComplex.isZero_single_obj_X _ _ _ _ ne).eq_of_src ..) a a, ⟨ι⟩⟩
  have w := Has.of_iso (h.has (W := V) le_rfl (fun _ _ => injOn_of_flatOn (flat.mono z))
    fun a m => Module.mem_annihilator.2 (v.kills a m)) ((HomologicalComplex.singleMapHomologicalComplex (s.times R V) (.up ℤ) 0).app N).symm
  exact ((v.compute e p).2 (w.1.fin.of_iso (v.compute e p).1.some)).trans w.2

theorem cls_of_flatOver [X.Homog J'] (v : s.Admits J V) (kills : Kills J' N) (flat : FlatOver J' N) (h : Agrees (J ⊔ J') N e l) {E}
    (ι : (𝔸.of R).obj N ≅ E) : s.cls e V E = Variety.altSum l (V.tor (X.O.quot J')) := by
  have := v.finite
  obtain ⟨P, f, _, a, le⟩ := (s.enough (R := R) s.flat s.N).out ((HomologicalComplex.single _ (.up ℤ) 0).obj N)
  have := le inferInstance
  obtain ⟨ε, res⟩ := exists_resolves f
  have p : s.Presents P E := ⟨a, ⟨asIso ((𝔸.Q R).map f) ≪≫ ι⟩⟩
  have ks n : Kills J (((s.timesComplex R V).obj P).X n) := s.kills_times v.kills _
  have iso i := (flat.homology s.toBase kills res a v.tame i).some.symm ≪≫ (Serre.homologyIso (sheaf 𝔸 R) (-i)).app ((s.timesComplex R V).obj P)
  have null i (l : s.N < i) : X.Null (V.tor (X.O.quot J') i) :=
    (Variety.Mod.null_iff _).2 (by simpa using RightExact.disjoint_tor (U := .univ) v.tame.dim (Set.mapsTo_univ ..) l)
  have w := Has.of_homology (e := e) (s.N + 1) (x := fun i => l (V.tor (X.O.quot J') i)) ks (fun j o => ?_) fun i _ => ?_
  · rw [Variety.altSum_eq_sum (N := s.N + 1) fun i l => h.additive.null (null i l)]
    exact ((v.compute e p).2 (w.1.fin.of_iso (v.compute e p).1.some)).trans w.2
  · obtain o | o := o
    · obtain ⟨i, rfl⟩ := Int.exists_eq_neg_ofNat (a := j) (by omega)
      exact (Serre.isZero_q _).1 (((Serre.isZero_q _).2 (negligible_times _ (null i (by omega)))).of_iso (iso i).symm)
    · exact ObjectProperty.prop_of_isZero _ (ShortComplex.isZero_homology_of_isZero_X₂ _ ((s.times R V).map_isZero (CochainComplex.isZero_of_isStrictlyLE P 0 j o)))
  · obtain ⟨W, _, a, like⟩ := exists_like_tor (V := V) (W := X.O.quot J') i
    replace a := (sup_le_sup (fun a m => Module.mem_annihilator.2 (v.kills a m)) Ideal.annihilator_quotient.ge).trans a
    exact like.apply_eq h.additive (on_zeros a) ▸ (h.has le_sup_left (fun _ _ f l => flat f (le_sup_right.trans l)) a).of_sheaf (kills_homology (ks _))
      ((nonempty_iso_of_like _ like N).some ≪≫ iso i)

end RamanujanBound.Pairing.Value
