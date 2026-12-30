import Gln.Results.AllFields.AbelianVarieties.CechDescent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry
namespace CechKernel
variable {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) {X Y : Scheme.{0}} (π : Y ⟶ X)

lemma mono_lcψ [Surjective π] : Mono (lcψ Λ π M) := by
  have : ∀ V, Mono ((lcψ Λ π M).hom.app V) := fun V => by
    have : Surjective (etaleBaseChangeFst π V.unop) := MorphismProperty.pullback_fst (P := @Surjective) _ _ ‹_›
    exact (ModuleCat.mono_iff_injective _).2 (LocallyConstant.comap_injective (etaleBaseChangeFst π V.unop).base.hom (etaleBaseChangeFst π V.unop).surjective)
  exact (sheafToPresheaf _ _).mono_of_mono_map (NatTrans.mono_of_mono_app (lcψ Λ π M).hom)

variable [Etale π]

abbrev pair : X.Etale := Scheme.Etale.mk (pullback.fst π π ≫ π)
def fibreSquareFst : pair π ⟶ Scheme.Etale.mk π := etaleHomMk (pullback.fst π π) rfl
def fibreSquareSnd : pair π ⟶ Scheme.Etale.mk π := etaleHomMk (pullback.snd π π) pullback.condition.symm

instance instSurjectiveEhMk [h : Surjective π] : Surjective (eh (Scheme.Etale.mk π)) := h

lemma push_map (z : LocallyConstant (pullback π π : Scheme.{0}) M) {T : X.Etale} (a : T ⟶ Scheme.Etale.mk π) (h) :
    (((push Λ π).obj (lcSheaf Y M)).obj.map a.op).hom z = val π z (etaleBaseChangeFst π T ≫ a.left) (eh ((bcE π).obj T)) h := by
  have e : ((bcE π).map a).left = pullback.lift (f := π) (g := π) (etaleBaseChangeFst π T ≫ a.left) (eh ((bcE π).obj T)) h :=
    pullback.hom_ext (f := π) (g := π) ((etaleBaseChange_map_fst π a).trans (pullback.lift_fst _ _ _).symm) ((e_w ((bcE π).map a)).trans (pullback.lift_snd _ _ _).symm)
  exact congrArg (fun k : ((bcE π).obj T).left ⟶ pullback π π => z.comap k.base.hom) e

lemma exists_class [Surjective π] (z : LocallyConstant (pullback π π : Scheme.{0}) M) (hz : IsCocycle π z) : ∃ c, IsClass π M z c := by
  have := mono_lcψ M π
  let j : (cst Λ X).obj M ⟶ (push Λ π).obj (lcSheaf Y M) := lcκ X M ≫ lcψ Λ π M
  have : Mono (lcκ X M) := IsIso.mono_of_iso _
  have : Mono j := mono_comp _ _
  have hS : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j))
  have key : ∀ (T : X.Etale) (a b : T ⟶ Scheme.Etale.mk π),
      (((push Λ π).obj (lcSheaf Y M)).obj.map a.op).hom z - (((push Λ π).obj (lcSheaf Y M)).obj.map b.op).hom z =
        (j.hom.app _).hom (constantSheafSection M T (val π z a.left b.left ((e_w a).trans (e_w b).symm))) := by
    intro T a b
    have w : ∀ k : T ⟶ Scheme.Etale.mk π, (etaleBaseChangeFst π T ≫ k.left) ≫ π = eh ((bcE π).obj T) ≫ π := fun k =>
      (Category.assoc _ _ _).trans ((congrArg _ (e_w k)).trans (etaleBaseChange_isPullback π T).w)
    have e1 := hz _ _ _ _ ((w a).trans (w b).symm) (w b)
    have e2 := val_comp π z (etaleBaseChangeFst π T) a.left b.left ((e_w a).trans (e_w b).symm) _ _ ((w a).trans (w b).symm) rfl rfl
    have e3 := congrArg ((lcψ Λ π M).hom.app (op T)).hom (κ_sec M T (val π z a.left b.left ((e_w a).trans (e_w b).symm)))
    refine (congrArg₂ (· - ·) (push_map M π z a (w a)) (push_map M π z b (w b))).trans ?_
    exact (eq_sub_of_add_eq e1).symm.trans (e2.trans e3.symm)
  obtain ⟨q, hq, -⟩ := descent (cokernel j) (Scheme.Etale.mk π) (((cokernel.π j).hom.app _).hom z) fun T a b => by
    refine (nat_apply4c (cokernel.π j).hom a.op _).symm.trans (Eq.trans ?_ (nat_apply4c (cokernel.π j).hom b.op _))
    rw [← sub_eq_zero, ← map_sub]
    exact (congrArg _ (key T a b)).trans (shortComplex_sections_comp_eq_zero (S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)) _ _)
  exact ⟨_, _, _, j, cokernel.π j, _, hS, q, z, rfl, hq.symm, key⟩

lemma class_zero [Surjective π] (c : ConstantSheafCohomology X M 1) (hc : IsClass π M 0 c) : c = 0 := by
  obtain ⟨E, Q, j, p, w, h, q, s, rfl, hp, hs⟩ := hc
  obtain ⟨r, hr, -⟩ := descent E (Scheme.Etale.mk π) s fun T a b =>
    sub_eq_zero.1 ((hs T a b).trans ((congrArg _ (sec_zero M T)).trans (map_zero _)))
  obtain rfl : r ≫ p = q := hom_ext (Scheme.Etale.mk π) _ _ ((congrArg (p.hom.app _).hom hr).trans hp)
  exact boundary_zero h r

lemma coboundary (z : LocallyConstant (pullback π π : Scheme.{0}) M) (hz : IsClass π M z 0) :
    ∃ s : LocallyConstant Y M, ∀ (T : Scheme.{0}) (a b : T ⟶ Y) h, val π z a b h = s.comap a.base.hom - s.comap b.base.hom := by
  obtain ⟨E, Q, j, p, w, h, q, s, hc, hp, hs⟩ := hz
  obtain ⟨r, hr⟩ := exists_lift h q hc.symm
  obtain rfl : r ≫ p = q := hr
  obtain ⟨y, hy⟩ := shortExact_sections_exact h (op (Scheme.Etale.mk π)) (s - (r.hom.app _).hom (unit Λ _)) (((p.hom.app _).hom.map_sub _ _).trans (sub_eq_zero.2 hp))
  obtain ⟨m, rfl⟩ : ∃ m, constantSheafSection M (Scheme.Etale.mk π) m = y := ⟨_, sec_κ M _ y⟩
  have e : ∀ (T : X.Etale) (a : T ⟶ Scheme.Etale.mk π),
      (j.hom.app _).hom (constantSheafSection M T (m.comap a.left.base.hom)) = (E.obj.map a.op).hom s - (r.hom.app _).hom (unit Λ T) := fun T a =>
    (congrArg _ (sec_map M a m)).symm.trans ((nat_apply4c j.hom a.op _).trans ((congrArg _ hy).trans
      (((E.obj.map a.op).hom.map_sub _ _).trans (congrArg _ (map_unit r a)))))
  have key : val π z (pullback.fst π π) (pullback.snd π π) pullback.condition =
      LocallyConstant.comap (pullback.fst π π).base.hom m - LocallyConstant.comap (pullback.snd π π).base.hom m := by
    refine sec_injective M (pair π) (shortExact_sections_injective h _ ((hs _ (fibreSquareFst π) (fibreSquareSnd π)).symm.trans ?_))
    refine Eq.trans ?_ ((congrArg (j.hom.app _).hom (sec_sub M (pair π) _ _)).trans ((j.hom.app _).hom.map_sub _ _)).symm
    exact (sub_sub_sub_cancel_right _ _ _).symm.trans (congrArg₂ (· - ·) (e _ (fibreSquareFst π)) (e _ (fibreSquareSnd π))).symm
  refine ⟨m, fun T a b hab => ?_⟩
  rw [val_comp π z (pullback.lift a b hab) _ _ pullback.condition a b hab (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), key]
  exact congrArg₂ (fun k l : T ⟶ Y => LocallyConstant.comap k.base.hom m - LocallyConstant.comap l.base.hom m)
    (pullback.lift_fst a b hab) (pullback.lift_snd a b hab)

lemma isCocycle (z : LocallyConstant (pullback π π : Scheme.{0}) M) (c : ConstantSheafCohomology X M 1) (hz : IsClass π M z c) : IsCocycle π z := by
  obtain ⟨E, Q, j, p, w, h, q, s, -, -, hs⟩ := hz
  have et : ∀ (T : X.Etale) (a b c : T ⟶ Scheme.Etale.mk π), val π z a.left b.left ((e_w a).trans (e_w b).symm) +
      val π z b.left c.left ((e_w b).trans (e_w c).symm) = val π z a.left c.left ((e_w a).trans (e_w c).symm) := by
    intro T a b c
    refine sec_injective M T (shortExact_sections_injective h _ (Eq.trans ?_ (hs T a c)))
    refine ((congrArg (j.hom.app _).hom (sec_add M T _ _)).trans ((j.hom.app _).hom.map_add _ _)).trans ?_
    exact (congrArg₂ (· + ·) (hs T a b) (hs T b c)).symm.trans (sub_add_sub_cancel _ _ _)
  intro T a b c hab hbc
  let f₁ := pullback.fst (pullback.fst π π ≫ π) π
  let f₂ := pullback.snd (pullback.fst π π ≫ π) π
  have w₁ : (f₁ ≫ pullback.fst π π) ≫ π = f₂ ≫ π := (Category.assoc _ _ _).trans pullback.condition
  have w₂ : (f₁ ≫ pullback.snd π π) ≫ π = f₂ ≫ π := by rw [← w₁, Category.assoc, Category.assoc, ← pullback.condition (f := π) (g := π)]
  have key : val π z _ _ (w₁.trans w₂.symm) + val π z _ _ w₂ = val π z _ _ w₁ :=
    et (Scheme.Etale.mk (f₂ ≫ π)) (etaleHomMk (f₁ ≫ pullback.fst π π) w₁) (etaleHomMk (f₁ ≫ pullback.snd π π) w₂) (etaleHomMk f₂ rfl)
  let g : T ⟶ pullback (pullback.fst π π ≫ π) π := pullback.lift (pullback.lift a b hab) c (by rw [← Category.assoc, pullback.lift_fst, hab, hbc])
  have g₁ : g ≫ f₁ = pullback.lift a b hab := pullback.lift_fst _ _ _
  have ga : g ≫ f₁ ≫ pullback.fst π π = a := by rw [← Category.assoc, g₁, pullback.lift_fst]
  have gb : g ≫ f₁ ≫ pullback.snd π π = b := by rw [← Category.assoc, g₁, pullback.lift_snd]
  have gc : g ≫ f₂ = c := pullback.lift_snd _ _ _
  rw [val_comp π z g _ _ (w₁.trans w₂.symm) a b hab ga gb, val_comp π z g _ _ w₂ b c hbc gb gc, val_comp π z g _ _ w₁ a c _ ga gc, ← key]
  rfl

lemma exists_cochain (c : ConstantSheafCohomology X M 1) (hc : ConstantSheafCohomology.pull π M 1 c = 0) : ∃ z, IsClass π M z c := by
  obtain ⟨E, j, hj, hE, -⟩ := embed4c ((cst Λ X).obj M)
  have hS : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j))
  obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS c (Ext.eq_zero_of_injective (I := E) (n := 0) _) (zero_add 1)
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  obtain ⟨s, hs⟩ := lift_over M (Scheme.Etale.mk π) hS q hc
  have e : ∀ a : pair π ⟶ Scheme.Etale.mk π, ((cokernel.π j).hom.app _).hom ((E.obj.map a.op).hom s) = (q.hom.app _).hom (unit Λ (pair π)) := fun a =>
    (nat_apply4c (cokernel.π j).hom a.op s).trans ((congrArg _ hs).trans (map_unit q a))
  obtain ⟨y, hy⟩ := shortExact_sections_exact hS (op (pair π)) ((E.obj.map (fibreSquareFst π).op).hom s - (E.obj.map (fibreSquareSnd π).op).hom s)
    ((((cokernel.π j).hom.app _).hom.map_sub _ _).trans (sub_eq_zero.2 ((e _).trans (e _).symm)))
  obtain ⟨z, rfl⟩ : ∃ m, constantSheafSection M (pair π) m = y := ⟨_, sec_κ M _ y⟩
  refine ⟨z, E, _, j, cokernel.π j, _, hS, q, s, rfl, hs, fun T a b => ?_⟩
  have hab : a.left ≫ π = b.left ≫ π := (e_w a).trans (e_w b).symm
  let l : T ⟶ pair π := etaleHomMk (pullback.lift (f := π) (g := π) a.left b.left hab)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) (pullback.lift_fst _ _ _)).trans (e_w a)))
  have r : ∀ (k : pair π ⟶ Scheme.Etale.mk π) (k' : T ⟶ Scheme.Etale.mk π), l ≫ k = k' →
      (E.obj.map l.op).hom ((E.obj.map k.op).hom s) = (E.obj.map k'.op).hom s := by
    rintro k _ rfl
    exact (map_comp_apply4c E.obj k.op l.op s).symm
  refine (congrArg₂ (· - ·) (r (fibreSquareFst π) a (e_ext (pullback.lift_fst _ _ _))) (r (fibreSquareSnd π) b (e_ext (pullback.lift_snd _ _ _)))).symm.trans ?_
  exact ((E.obj.map l.op).hom.map_sub _ _).symm.trans ((congrArg _ hy).symm.trans
    ((nat_apply4c j.hom l.op _).symm.trans (congrArg _ (sec_map M l z))))

end CechKernel

theorem cechCohomologyIsKernel_holds : CechCohomologyIsKernel := fun _ _ M _ _ π _ _ =>
  ⟨CechKernel.exists_class M π, CechKernel.class_zero M π, CechKernel.coboundary M π, fun c hc =>
    (CechKernel.exists_cochain M π c hc).imp fun z hz => ⟨CechKernel.isCocycle M π z c hz, hz⟩⟩

end MainClauses.ArithmeticGeometry.AbelGeometry
