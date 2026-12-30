import Mathlib
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorQuotient

noncomputable section

open CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {C : Type 1} [Category.{0} C] (R : C ⥤ CommRingCat.{0})

structure IsPiece {c c' : C} (u : c ⟶ c') (ε : R.obj c) : Prop where
  surj : Function.Surjective (R.map u).hom
  ker : RingHom.ker (R.map u).hom = Ideal.span {1 - ε}
  fac : ∀ (d : C) (b : c ⟶ d), (R.map b).hom ε = 1 → ∃ b' : c' ⟶ d, u ≫ b' = b

def Onto (E : C ⥤ AddCommGrpCat.{1}) : Prop :=
  ∀ (c : C) (ε : R.obj c), IsIdempotentElem ε → ∃ (c' : C) (u : c ⟶ c'), IsPiece R u ε ∧ Function.Surjective (E.map u).hom

def Van (E : C ⥤ AddCommGrpCat.{1}) {c : C} (ε : R.obj c) (m : E.obj c) : Prop :=
  IsIdempotentElem ε ∧ ∀ (c' : C) (u : c ⟶ c'), (R.map u).hom ε = 1 → (E.map u).hom m = 0

structure Tens where
  T : (C ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})
  [add : T.Additive]
  tm : ∀ (E : C ⥤ AddCommGrpCat.{1}) (c : C), R.obj c →+ E.obj c →+ (T.obj E).obj c
  sm : ∀ (E : C ⥤ AddCommGrpCat.{1}) (c : C), R.obj c → (T.obj E).obj c →+ (T.obj E).obj c
  auxiliary_group_relation : ∀ E c a b m, sm E c a (tm E c b m) = tm E c (a * b) m
  gen : ∀ E c, AddSubgroup.closure {t | ∃ a m, tm E c a m = t} = ⊤
  map_c : ∀ E {c c'} (u : c ⟶ c') a m, ((T.obj E).map u).hom (tm E c a m) = tm E c' ((R.map u).hom a) ((E.map u).hom m)
  map_E : ∀ {E E'} (φ : E ⟶ E') c a m, ((T.map φ).app c).hom (tm E c a m) = tm E' c a ((φ.app c).hom m)
  van : ∀ E c ε m, Van R E ε m → tm E c ε m = 0
  lift : ∀ E c (N : Type) [CommRing N] (π : R.obj c →+* N) (w : E.obj c →+ N), (∀ ε m, Van R E ε m → π ε * w m = 0) →
    ∃ l : (T.obj E).obj c →+ N, ∀ a m, l (tm E c a m) = π a * w m
  exact : ∀ S : ShortComplex (C ⥤ AddCommGrpCat.{1}), S.ShortExact → Onto R S.X₁ → (S.map T).ShortExact

attribute [instance] Tens.add

namespace TensorA

open TensorProduct

variable {R}

theorem qE_exact_of_exact_app (fl : ∀ c, Module.Flat ℤ (R.obj c)) {E E' E'' : C ⥤ AddCommGrpCat.{1}} (φ : E ⟶ E') (ψ : E' ⟶ E'')
    (h : ∀ c, Function.Exact (φ.app c).hom (ψ.app c).hom) (ho : Onto R E) (c : C) (x : Q R E' c) (hx : tensorQuotientMap R c ψ x = 0) :
    ∃ y, tensorQuotientMap R c φ y = x := by
  obtain ⟨t, rfl⟩ := (Loc R E' c).mkQ_surjective x
  have h1 : mE R ψ c t ∈ Loc R E'' c := (Submodule.Quotient.mk_eq_zero _).1 hx
  have h2 : t ∈ Loc R E' c ⊔ LinearMap.range (mE R φ c) := by
    refine mem_of_loc _ t h1 fun ε hε => ?_
    obtain ⟨d, u, hu, hs⟩ := ho c ε hε.1
    have hu1 : (R.map u).hom ε = 1 := by
      have : 1 - ε ∈ RingHom.ker (R.map u).hom := hu.ker ▸ Ideal.mem_span_singleton_self _
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
      exact this.symm
    have hex : Function.Exact (mE R φ d) (mE R ψ d) :=
      Module.Flat.lTensor_exact (R.obj d) (f := (φ.app d).hom.toIntLinearMap) (g := (ψ.app d).hom.toIntLinearMap) (h d)
    obtain ⟨s', hs'⟩ := (hex (mc R E' u t)).1 (by rw [← sectionTensorProduct_map_comm, hε.2 d u hu1])
    have hsurj : Function.Surjective (mc R E u) :=
      TensorProduct.map_surjective (g := (R.map u).hom.toAddMonoidHom.toIntLinearMap) (g' := (E.map u).hom.toIntLinearMap)
        hu.surj hs
    obtain ⟨s, rfl⟩ := hsurj s'
    have hg : Good (t - mE R φ c s) ε := ⟨hε.1, fun e b hb => by
      obtain ⟨b', rfl⟩ := hu.fac e b hb
      rw [mc_comp, map_sub, sectionTensorProduct_map_comm, hs', sub_self, map_zero]⟩
    have := Submodule.add_mem_sup hg.smul_mem (Submodule.smul_mem _ ε (LinearMap.mem_range_self (mE R φ c) s))
    rwa [← smul_add, sub_add_cancel] at this
  obtain ⟨a, ha, _, ⟨s, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h2
  refine ⟨(Loc R E c).mkQ s, ?_⟩
  rw [map_add, show (Loc R E' c).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).2 ha, zero_add]
  rfl

theorem exists_lift (fl : ∀ c, Module.Flat ℤ (R.obj c))
    (pieces : ∀ (c : C) (ε : R.obj c), IsIdempotentElem ε → ∃ (c' : C) (u : c ⟶ c'), IsPiece R u ε)
    (E : C ⥤ AddCommGrpCat.{1}) (c : C) (N : Type) [CommRing N] (π : R.obj c →+* N) (w : E.obj c →+ N)
    (h : ∀ ε m, Van R E ε m → π ε * w m = 0) :
    ∃ l : Q R E c →+ N, ∀ a m, l ((Loc R E c).mkQ (a ⊗ₜ m)) = π a * w m := by
  letI : Algebra (R.obj c) N := π.toAlgebra
  let l : SectionTensorProduct R E c →ₗ[R.obj c] N := w.toIntLinearMap.liftBaseChange (R.obj c)
  have hl : ∀ a m, l (a ⊗ₜ m) = π a * w m := fun _ _ => rfl
  refine ⟨((Loc R E c).liftQ l fun t ht => mem_of_loc _ t ht fun ε hε => ?_).toAddMonoidHom, hl⟩
  obtain ⟨d, u, hu⟩ := pieces c ε hε.1
  have hu1 : (R.map u).hom ε = 1 := by
    have : 1 - ε ∈ RingHom.ker (R.map u).hom := hu.ker ▸ Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  obtain ⟨s, hs⟩ := exists_ker hε.1 hu.surj hu.ker (hε.2 d u hu1)
  rw [← hε.1.eq, mul_smul, ← hs]
  clear hs
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | tmul a m =>
    have hv : Van R E ε m.1 := ⟨hε.1, fun e b hb => by
      obtain ⟨b', rfl⟩ := hu.fac e b hb
      rw [E.map_comp]
      exact (congrArg (E.map b').hom m.2).trans (map_zero _)⟩
    change π (ε * a) * w m.1 = 0
    rw [map_mul, mul_right_comm, h ε _ hv, zero_mul]

theorem shortExact_iff (S : ShortComplex (C ⥤ AddCommGrpCat.{1})) :
    S.ShortExact ↔ ∀ c, (S.map ((evaluation C AddCommGrpCat.{1}).obj c)).ShortExact :=
  JointlyReflectIsomorphisms.shortExact_iff (F := fun c => (evaluation C AddCommGrpCat.{1}).obj c)
    ⟨fun f h => (NatTrans.isIso_iff_isIso_app f).2 h⟩ S

end TensorA

theorem nonempty_tens (tf : ∀ (c : C) (n : ℕ) (a : R.obj c), n ≠ 0 → n • a = 0 → a = 0)
    (pieces : ∀ (c : C) (ε : R.obj c), IsIdempotentElem ε → ∃ (c' : C) (u : c ⟶ c'), IsPiece R u ε) : Nonempty (Tens R) := by
  have fl : ∀ c, Module.Flat ℤ (R.obj c) := fun c => TensorA.flat_int_of_torsionFree (tf c)
  refine ⟨
    { T := TensorA.T R
      tm E c := (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk ℤ (R.obj c) (E.obj c)).toAddMonoidHom).compr₂
        (TensorA.Loc R E c).mkQ.toAddMonoidHom
      sm E c a := DistribSMul.toAddMonoidHom (TensorA.Q R E c) a
      auxiliary_group_relation _ _ _ _ _ := rfl
      gen E c := ?_
      map_c _ := fun _ _ _ => rfl
      map_E := fun _ _ _ _ => rfl
      van E c ε m h := ?_
      lift E c N _ π w h := TensorA.exists_lift fl pieces E c N π w h
      exact S hS ho := ?_ }⟩
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨t, rfl⟩ := (TensorA.Loc R E c).mkQ_surjective x
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a m => exact AddSubgroup.subset_closure ⟨a, m, rfl⟩
  · have hg : TensorA.Good (TensorProduct.tmul ℤ 1 m) ε := ⟨h.1, fun d u hu => by
      rw [TensorA.mc_tmul, h.2 d u hu, TensorProduct.tmul_zero]⟩
    have := hg.smul_mem
    rw [TensorA.smul_tmul_eq_mul_tmul, mul_one] at this
    exact (Submodule.Quotient.mk_eq_zero _).2 this
  · have h := (TensorA.shortExact_iff S).1 hS
    refine (TensorA.shortExact_iff _).2 fun c => ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).2 ?_)
      ((AddCommGrpCat.mono_iff_injective _).2 ?_) ((AddCommGrpCat.epi_iff_surjective _).2 ?_)
    · exact TensorA.qE_exact_of_exact_app fl S.f S.g (fun d => (ShortComplex.ab_exact_iff_function_exact _).1 (h d).exact) ho c
    · exact TensorA.qE_injective_of_flat fl S.f fun d => (AddCommGrpCat.mono_iff_injective _).1 (h d).mono_f
    · exact TensorA.qE_surjective_of_surjective_app S.g ((AddCommGrpCat.epi_iff_surjective _).1 (h c).epi_g)

variable {R}

theorem Tens.preserves (𝒯 : Tens R) {D : Type*} [Category* D] [Abelian D] (Φ : D ⥤ C ⥤ AddCommGrpCat.{1}) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (h : ∀ F, Onto R (Φ.obj F)) :
    PreservesFiniteLimits (Φ ⋙ 𝒯.T) ∧ PreservesFiniteColimits (Φ ⋙ 𝒯.T) := by
  have key : ∀ S : ShortComplex D, S.ShortExact → (S.map (Φ ⋙ 𝒯.T)).ShortExact := fun S hS =>
    𝒯.exact (S.map Φ) (hS.map_of_exact Φ) (h _)
  exact ((Functor.exact_tfae (Φ ⋙ 𝒯.T)).out 1 4).1 key

theorem Tens.hom_ext (𝒯 : Tens R) {E : C ⥤ AddCommGrpCat.{1}} {c : C} {N : Type*} [AddCommGroup N] {l l' : (𝒯.T.obj E).obj c →+ N}
    (h : ∀ a m, l (𝒯.tm E c a m) = l' (𝒯.tm E c a m)) : l = l' :=
  AddMonoidHom.eq_of_eqOn_dense (𝒯.gen E c) (by rintro _ ⟨a, m, rfl⟩; exact h a m)

theorem Tens.exists_unit (𝒯 : Tens R) : ∃ η : 𝟭 _ ⟶ 𝒯.T, ∀ E c m, ((η.app E).app c).hom m = 𝒯.tm E c 1 m :=
  ⟨{ app E :=
      { app c := AddCommGrpCat.ofHom (𝒯.tm E c 1)
        naturality _ _ u := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
          ((𝒯.map_c E u 1 m).trans (by rw [map_one]; rfl)).symm) }
     naturality _ _ φ := NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
       (𝒯.map_E φ c 1 m).symm)) }, fun _ _ _ => rfl⟩

theorem Tens.exists_mul (𝒯 : Tens R) (b : ∀ c, R.obj c) (nat : ∀ {c c'} (u : c ⟶ c'), (R.map u).hom (b c) = b c') :
    ∃ s : 𝒯.T ⟶ 𝒯.T, ∀ E c a m, ((s.app E).app c).hom (𝒯.tm E c a m) = 𝒯.tm E c (b c * a) m :=
  ⟨{ app E :=
      { app c := AddCommGrpCat.ofHom (𝒯.sm E c (b c))
        naturality c c' u := AddCommGrpCat.hom_ext (𝒯.hom_ext fun a m => by
          change 𝒯.sm E c' (b c') (((𝒯.T.obj E).map u).hom _) = ((𝒯.T.obj E).map u).hom (𝒯.sm E c (b c) _)
          rw [𝒯.auxiliary_group_relation, 𝒯.map_c, 𝒯.map_c, 𝒯.auxiliary_group_relation, (R.map u).hom.map_mul, nat]) }
     naturality E E' φ := NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (𝒯.hom_ext fun a m => by
       change 𝒯.sm E' c (b c) (((𝒯.T.map φ).app c).hom _) = ((𝒯.T.map φ).app c).hom (𝒯.sm E c (b c) _)
       rw [𝒯.auxiliary_group_relation, 𝒯.map_E, 𝒯.map_E, 𝒯.auxiliary_group_relation])) }, fun E c a m => 𝒯.auxiliary_group_relation E c (b c) a m⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
