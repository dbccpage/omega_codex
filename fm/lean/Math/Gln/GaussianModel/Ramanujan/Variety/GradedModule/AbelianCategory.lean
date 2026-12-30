import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Limits Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {g : X.G} {ι : Type}

variable (X) in
abbrev toModuleCat : X.Mod ⥤ ModuleCat.{0} X.A where
  obj M := .of _ M
  map u := ModuleCat.ofHom u.hom

abbrev partFunctor (g : X.G) : X.Mod ⥤ ModuleCat.{0} k where
  obj M := .of _ (M.deg g)
  map u := ModuleCat.ofHom (u.part g)

instance : (toModuleCat X).Faithful := ⟨fun e => hom_injective congr(ModuleCat.Hom.hom $e)⟩
instance : (toModuleCat X).Additive where
instance : (partFunctor g).Additive where
instance : (partFunctor g).Linear k where

theorem isZero_iff : IsZero M ↔ Subsingleton M := by
  rw [IsZero.iff_id_eq_zero, subsingleton_iff_forall_eq 0]
  exact ⟨fun e m => congr($e m), fun e => hom_ext e⟩

instance : HasZeroObject X.Mod := ⟨X.O.sub ⊥, isZero_iff.2 inferInstance⟩

theorem comp_eq_zero {u : M ⟶ N} {v : N ⟶ P} (e : Exact u.hom v.hom) : u ≫ v = 0 := hom_ext e.apply_apply_eq_zero
theorem exact_incl (u : M ⟶ N) : Exact (M.incl u.hom.ker).hom u.hom := u.hom.exact_subtype_ker_map
theorem exact_toQuot (u : M ⟶ N) : Exact u.hom (N.toQuot u.hom.range).hom := u.hom.exact_map_mkQ_range

theorem mono_iff (u : M ⟶ N) : Mono u ↔ Function.Injective u.hom := by
  refine ⟨fun _ => (injective_iff_map_eq_zero _).2 fun m hm => ?_, fun i => ⟨fun _ _ e => hom_ext fun m => i congr($e m)⟩⟩
  exact congr($(zero_of_comp_mono u (comp_eq_zero (exact_incl u))) ⟨m, hm⟩)

theorem epi_iff (u : M ⟶ N) : Epi u ↔ Surjective u.hom := by
  refine ⟨fun _ n => (exact_toQuot u n).1 ?_, fun s => ⟨fun _ _ e => hom_ext (s.forall.2 fun m => congr($e m))⟩⟩
  exact congr($(zero_of_epi_comp u (comp_eq_zero (exact_toQuot u))) n)

instance (S : Submodule X.A M) [M.Homog S] : Mono (M.incl S) := (mono_iff _).2 S.injective_subtype
instance (S : Submodule X.A M) [M.Homog S] : Epi (M.toQuot S) := (epi_iff _).2 S.mkQ_surjective
instance (u : M ⟶ N) : Epi (toImage u) := (epi_iff _).2 (toImage_surjective u)

def isKernel {u : M ⟶ N} {v : N ⟶ P} (e : Exact u.hom v.hom) (i : Function.Injective u.hom) : IsLimit (KernelFork.ofι u (comp_eq_zero e)) :=
  have := (mono_iff u).2 i
  KernelFork.IsLimit.ofι' _ _ fun w h => Classical.indefiniteDescription _ (exists_lift w i fun m => (e _).1 congr($h m))

def isCokernel {u : M ⟶ N} {v : N ⟶ P} (e : Exact u.hom v.hom) (s : Surjective v.hom) : IsColimit (CokernelCofork.ofπ v (comp_eq_zero e)) :=
  have := (epi_iff v).2 s
  CokernelCofork.IsColimit.ofπ' _ _ fun w h => Classical.indefiniteDescription _ <| exists_desc w s fun n hn => by
    obtain ⟨m, rfl⟩ := (e n).1 hn
    exact congr($h m)

instance : HasKernels X.Mod := ⟨fun u => ⟨_, isKernel (exact_incl u) Subtype.val_injective⟩⟩
instance : HasCokernels X.Mod := ⟨fun u => ⟨_, isCokernel (exact_toQuot u) (Submodule.mkQ_surjective _)⟩⟩

def isProduct [Finite ι] (F : ι → X.Mod) : IsLimit (Fan.mk (pi F) (piProj F)) :=
  Fan.IsLimit.mk _ (fun s => piLift s.proj) (fun _ _ => rfl) fun _ _ e => hom_ext fun m => funext fun i => congr($(e i) m)

def isCoproduct [DecidableEq ι] (F : ι → X.Mod) : IsColimit (Cofan.mk (sum F) (sumIncl F)) :=
  have e {M : X.Mod} (u : ∀ i, F i ⟶ M) (i) : sumIncl F i ≫ sumDesc u = u i := by ext; simp
  Cofan.IsColimit.mk _ (fun s => sumDesc s.inj) (fun _ => e _) fun _ _ h => sum_ext fun i => (h i).trans (e _ i).symm

instance : HasFiniteProducts X.Mod := ⟨fun _ => ⟨fun F =>
  have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨_, isProduct _⟩
  hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

open Classical in
instance : HasCoproducts.{0} X.Mod := hasCoproducts_of_colimit_cofans _ fun F => isCoproduct F

instance : Abelian X.Mod where
  normalMonoOfMono u h := ⟨_, _, _, isKernel (exact_toQuot u) ((mono_iff u).1 h)⟩
  normalEpiOfEpi u h := ⟨_, _, _, isCokernel (exact_incl u) ((epi_iff u).1 h)⟩

instance : HasFiniteBiproducts X.Mod := Abelian.hasFiniteBiproducts
instance : HasColimits X.Mod := has_colimits_of_hasCoequalizers_and_coproducts

def kernelIso (u : M ⟶ N) : kernel u ≅ ker u := limit.isoLimitCone ⟨_, isKernel (exact_incl u) Subtype.val_injective⟩
def cokernelIso (u : M ⟶ N) : cokernel u ≅ coker u := colimit.isoColimitCocone ⟨_, isCokernel (exact_toQuot u) (Submodule.mkQ_surjective _)⟩

@[reassoc (attr := simp)] theorem kernelIso_incl (u : M ⟶ N) : (kernelIso u).hom ≫ M.incl _ = kernel.ι u :=
  limit.isoLimitCone_hom_π ⟨_, isKernel (exact_incl u) Subtype.val_injective⟩ .zero

@[reassoc (attr := simp)] theorem π_cokernelIso (u : M ⟶ N) : cokernel.π u ≫ (cokernelIso u).hom = N.toQuot _ :=
  colimit.isoColimitCocone_ι_hom ⟨_, isCokernel (exact_toQuot u) (Submodule.mkQ_surjective _)⟩ .one

@[simps] def biprodIso (M N : X.Mod) : M ⊞ N ≅ M.prod N where
  hom := pair biprod.fst biprod.snd
  inv := copair biprod.inl biprod.inr
  hom_inv_id := hom_ext fun x => congr($(biprod.total (X := M) (Y := N)) x)
  inv_hom_id := by
    have : copair biprod.inl biprod.inr = M.fst N ≫ biprod.inl + M.snd N ≫ (biprod.inr : N ⟶ M ⊞ N) := rfl
    have a : copair biprod.inl biprod.inr ≫ (biprod.fst : M ⊞ N ⟶ M) = M.fst N := by simp [this]
    have b : copair biprod.inl biprod.inr ≫ (biprod.snd : M ⊞ N ⟶ N) = M.snd N := by simp [this]
    exact hom_ext fun x => Prod.ext congr($a x) congr($b x)

def biproductIso [Finite ι] (F : ι → X.Mod) : ⨁ F ≅ pi F := (biproduct.isLimit F).conePointUniqueUpToIso (isProduct F)

@[simp] theorem biproductIso_hom [Finite ι] (F : ι → X.Mod) : (biproductIso F).hom = piLift (biproduct.π F) := rfl

theorem shortComplex_exact_iff (S : ShortComplex X.Mod) : S.Exact ↔ Exact S.f.hom S.g.hom := by
  rw [S.exact_iff_of_forks (isKernel (exact_incl S.g) Subtype.val_injective) (isCokernel (exact_toQuot S.f) (Submodule.mkQ_surjective _))]
  refine ⟨fun e => (exact_iff _ _).2 ⟨S.zero, fun _ n _ h => (exact_toQuot S.f n).1 congr($e ⟨n, h⟩)⟩, fun e => ?_⟩
  exact hom_ext fun n => (exact_toQuot S.f n.1).2 ((e _).1 n.2)

theorem shortExact_iff (S : ShortComplex X.Mod) : S.ShortExact ↔ Function.Injective S.f.hom ∧ Exact S.f.hom S.g.hom ∧ Surjective S.g.hom := by
  rw [← mono_iff, ← epi_iff, ← shortComplex_exact_iff]
  exact ⟨fun h => ⟨h.mono_f, h.exact, h.epi_g⟩, fun ⟨_, e, _⟩ => ⟨e⟩⟩

abbrev shortComplex {u : M ⟶ N} {v : N ⟶ P} (e : Exact u.hom v.hom) : ShortComplex X.Mod := ⟨u, v, comp_eq_zero e⟩

theorem shortExact {u : M ⟶ N} {v : N ⟶ P} (i : Function.Injective u.hom) (e : Exact u.hom v.hom) (s : Surjective v.hom) :
    (shortComplex e).ShortExact := (shortExact_iff _).2 ⟨i, e, s⟩

abbrev subComplex (M : X.Mod) (S : Submodule X.A M) [M.Homog S] : ShortComplex X.Mod :=
  shortComplex (u := M.incl S) (v := M.toQuot S) (LinearMap.exact_subtype_mkQ S)

theorem shortExact_sub (M : X.Mod) (S : Submodule X.A M) [M.Homog S] : (M.subComplex S).ShortExact :=
  shortExact (u := M.incl S) (v := M.toQuot S) S.injective_subtype _ S.mkQ_surjective

theorem injective_iff_part (u : M ⟶ N) : Function.Injective u.hom ↔ ∀ g, Function.Injective (u.part g) :=
  ⟨fun i _ _ _ e => Subtype.ext (i congr($e.1)), fun i => (injective_iff u).2 fun g m hm e =>
    congr($((map_eq_zero_iff _ (i g) (x := ⟨m, hm⟩)).1 (Subtype.ext e)).1)⟩

theorem surjective_iff_part (u : M ⟶ N) : Surjective u.hom ↔ ∀ g, Surjective (u.part g) :=
  ⟨fun s _ n => let ⟨m, h, e⟩ := exists_preimage u n.2 (s n); ⟨⟨m, h⟩, Subtype.ext e⟩,
    fun s => (surjective_iff u).2 fun g n hn => let ⟨m, e⟩ := s g ⟨n, hn⟩; ⟨m, congr($e.1)⟩⟩

theorem bijective_iff_part (u : M ⟶ N) : Bijective u.hom ↔ ∀ g, Bijective (u.part g) := by
  simp only [Bijective, forall_and, injective_iff_part, surjective_iff_part]

theorem exact_iff_part (u : M ⟶ N) (v : N ⟶ P) : Exact u.hom v.hom ↔ ∀ g, Exact (u.part g) (v.part g) := by
  refine ⟨fun e g n => ⟨fun h => ?_, fun ⟨m, h⟩ => h ▸ Subtype.ext (e.apply_apply_eq_zero _)⟩, fun e => (exact_iff u v).2 ⟨?_, fun g n hn h => ?_⟩⟩
  · obtain ⟨m, hm, h⟩ := exists_preimage u n.2 ((e _).1 congr($h.1))
    exact ⟨⟨m, hm⟩, Subtype.ext h⟩
  · exact hom_ext' fun g m hm => congr($((e g).apply_apply_eq_zero ⟨m, hm⟩).1)
  · obtain ⟨m, h⟩ := (e g ⟨n, hn⟩).1 (Subtype.ext h)
    exact ⟨m, congr($h.1)⟩

theorem preservesHomology_of {C : Type*} [Category C] [Abelian C] (F : X.Mod ⥤ C) [F.Additive]
    (h : ∀ S : ShortComplex X.Mod, Exact S.f.hom S.g.hom → (S.map F).Exact) : F.PreservesHomology :=
  F.preservesHomology_of_map_exact fun S e => h S ((shortComplex_exact_iff S).1 e)

instance : (toModuleCat X).PreservesHomology :=
  preservesHomology_of _ fun S => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map (toModuleCat X))).2

instance : (partFunctor g).PreservesHomology :=
  preservesHomology_of _ fun _ e => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 ((exact_iff_part _ _).1 e g)

instance : PreservesFiniteLimits (toModuleCat X) := Functor.preservesFiniteLimits_of_preservesHomology _
instance : PreservesFiniteColimits (toModuleCat X) := Functor.preservesFiniteColimits_of_preservesHomology _
instance : PreservesFiniteLimits (partFunctor g) := Functor.preservesFiniteLimits_of_preservesHomology _
instance : PreservesFiniteColimits (partFunctor g) := Functor.preservesFiniteColimits_of_preservesHomology _

end RamanujanBound.Variety.Mod
