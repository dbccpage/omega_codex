import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.InjectiveHull
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.IdempotentIdealLengths

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits
open scoped ModuleCat.Algebra

section
variable {A : Type 1} [Category.{0} A] [Abelian A] (N : A) (E : ModuleCat.{0} (End N))

def bidual : A ⥤ ModuleCat.{0} (Module.End (End N) E) where
  obj X := .of _ ((X ⟶ N) →ₗ[End N] E)
  map {X Y} f := ModuleCat.ofHom ⟨⟨fun φ => φ ∘ₗ (((preadditiveYonedaObj N).map f.op).hom : (Y ⟶ N) →ₗ[End N] X ⟶ N), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_id _ := by ext φ f; exact congrArg φ (Category.id_comp f)
  map_comp _ _ := by ext φ f; exact congrArg φ (Category.assoc ..)

instance : (bidual N E).Additive :=
  ⟨fun {X _ _ _} => ModuleCat.hom_ext <| LinearMap.ext fun φ : (X ⟶ N) →ₗ[End N] E => LinearMap.ext fun _ => (congrArg φ (Preadditive.add_comp ..)).trans (φ.map_add ..)⟩

theorem bidual_exact [Injective N] (h : Module.Injective (End N) E) : (bidual N E).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun T t => (ShortComplex.moduleCat_exact_iff _).2 fun (φ : (T.X₂ ⟶ N) →ₗ[End N] E) z =>
    (extend (X := T.X₂ ⟶ N) (Y := T.X₁ ⟶ N) h ((preadditiveYonedaObj N).map T.f.op).hom φ fun f e =>
      (congrArg φ (t.comp_descToInjective f e).symm).trans (LinearMap.congr_fun z _)).imp fun _ => LinearMap.ext

end

variable {κ R : Type} [Ring R] [Algebra ℚ R] {A : κ → Type 1} [∀ k, Category.{0} (A k)] [∀ k, Abelian (A k)] [∀ k, Linear ℚ (A k)]
  {C : κ → Type} [∀ k, SmallCategory (C k)] [∀ k, Abelian (C k)] (ι : ∀ k, C k ⥤ A k) [∀ k, (ι k).Additive] [∀ k, (ι k).Full] [∀ k, (ι k).Faithful]
  [∀ k, (ι k).essImage.IsSerreClass] (N : ∀ k, A k) [∀ k, Injective (N k)]
  (F : ∀ k, C k ⥤ ModuleCat.{0} R) [∀ k, (F k).Additive] [∀ k, PreservesFiniteLimits (F k)] [∀ k, PreservesFiniteColimits (F k)]

theorem exists_extension (pres : ∀ k, Copresents (ι k) (N k)) (compact : ∀ k, IsCompactFunctor (F k)) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (ρ : S →+* R), IsThickening ρ ∧ ∀ k, ∃ (Φ : A k ⥤ ModuleCat.{0} S) (_ : Φ.Additive),
      Φ.PreservesHomology ∧ Nonempty (F k ⋙ ModuleCat.restrictScalars ρ ≅ ι k ⋙ Φ) := by
  choose H bij add idem using fun k => (nonempty_hull (ι k) (N k) (F k)).some.exists_symbols (pres k) (compact k)
  let s k c := AddMonoidHom.mk' (H k).sym (add k c)
  have zero k c : (H k).sym (0 : (F k).obj c) = 0 := (s k c).map_zero
  let S : Subalgebra ℚ (R × ∀ k, Module.End (End (N k)) (H k).E) :=
    { carrier := {p | ∀ k c (x : (F k).obj c) f, p.2 k ((H k).sym x f) = (H k).sym (p.1 • x) f}
      mul_mem' a b k c x f := by simp [a k, b k, mul_smul]
      add_mem' a b k c x f := by simp [a k, b k, add_smul, add]
      algebraMap_mem' q k c x f := (LinearMap.congr_fun (map_rat_smul (s k c) q x) f).symm }
  refine ⟨S, inferInstance, inferInstance, (RingHom.fst ..).comp S.val.toRingHom, ⟨fun a => ?_, fun j (z : j.1.1 = 0) => ?_⟩, fun k => ?_⟩
  · choose j e using fun k => (H k).lift a
    exact ⟨⟨(a, j), e⟩, rfl⟩
  · choose a o e using fun k => idem k (j.1.2 k) fun c x f => by simp [j.2 k, z, zero]
    exact ⟨fun n => ⟨(0, (a · n)), fun k c x f => by simp [o, zero]⟩, fun _ => rfl, Subtype.ext (Prod.ext (by simp [z]) (funext e))⟩
  have := bidual_exact _ _ (H k).injective
  have := (bidual _ (H k).E).preservesFiniteLimits_of_preservesHomology
  have := (bidual _ (H k).E).preservesFiniteColimits_of_preservesHomology
  refine ⟨bidual _ (H k).E ⋙ ModuleCat.restrictScalars (((Pi.evalRingHom _ k).comp (RingHom.snd ..)).comp S.val.toRingHom), inferInstance,
    Functor.preservesHomology_of_map_exact _ fun T t => (ShortComplex.moduleCat_exact_iff _).2 ((T.map (bidual _ (H k).E)).moduleCat_exact_iff.1 (t.map (bidual _ (H k).E))),
    ⟨NatIso.ofComponents (fun c => LinearEquiv.toModuleIso (m₁ := _) (m₂ := _) (@AddEquiv.toLinearEquiv S _ _ _ _ _ (_) (_) (.ofBijective (s k c) (bij k c))
      fun a x => LinearMap.ext fun f => (a.2 k c x f).symm)) fun h => ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.ext ((H k).natural h x))⟩⟩

end FormsAsCovers.Tests.Limit
