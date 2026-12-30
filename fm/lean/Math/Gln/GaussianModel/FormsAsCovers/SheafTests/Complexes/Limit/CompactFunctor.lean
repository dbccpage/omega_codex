import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.InjectiveHull
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound Opposite
open RamanujanBound.Enlarge hiding total order ρ
open scoped ENNReal ModuleCat.Algebra RamanujanBound.Freyd

section
variable {B : Type 1} [Category.{0} B] [Abelian B] [ELength B] {ι R : Type} {P : ι → B} [Ring R] (ρ : ∀ {a b}, (P a ⟶ P b) →+ R)

def total (M : ModuleCat.{0} R) : ℝ≥0∞ := ⨆ p : ι × M, ⨅ f : {f : Σ a, P a ⟶ P p.1 // ρ f.2 • p.2 = 0}, cor f.1.2

theorem exists_total [Nonempty ι] (h : Closed P) (mul : ∀ {a b c} (f : P a ⟶ P b) (g : P b ⟶ P c), ρ f * ρ g = ρ (f ≫ g)) :
    ∃ _ : ELength (ModuleCat.{0} R), ∀ (M : ModuleCat.{0} R) Z (v : ∀ b, M → (P b ⟶ Z)), Covers P Z → (∀ b, Function.Surjective (v b)) →
      (∀ a b (f : P a ⟶ P b) x, ρ f • x = 0 ↔ f ≫ v b x = 0) → ℓ M = ℓ Z := by
  refine ⟨⟨total (P := P) ρ, fun {M} z => ?zero, fun {T} s => le_antisymm ?le ?ge⟩, fun M Z v ⟨b, g, z⟩ s k => le_antisymm (a := total (P := P) ρ M) ?_ ?_⟩
  · have := ModuleCat.subsingleton_of_isZero z
    exact nonpos_iff_eq_zero.1 (iSup_le fun _ => iInf_le_of_le ⟨⟨_, 𝟙 _⟩, Subsingleton.elim ..⟩ (cor_id _).le)
  · refine iSup_le fun ⟨b, x⟩ => le_trans ?_ (add_le_add le_rfl (le_iSup _ (b, T.g x)))
    refine le_of_le_of_eq (le_iInf fun ⟨⟨a, u⟩, hu⟩ => ?_) ENNReal.add_iInf.symm
    obtain ⟨y, hy⟩ := T.moduleCat_exact_iff.1 s.exact (ρ u • x) (by simpa using hu)
    refine le_trans ?_ (add_le_add (le_iSup _ (a, y)) le_rfl)
    refine le_of_le_of_eq (le_iInf fun ⟨⟨c, v⟩, (hv : ρ v • y = 0)⟩ => ?_) ENNReal.iInf_add.symm
    exact iInf_le_of_le ⟨⟨_, v ≫ u⟩, by dsimp only; rw [← mul, mul_smul, ← hy, ← map_smul, hv, map_zero]⟩ (cor_comp_le ..)
  · refine ENNReal.iSup_add_iSup_le fun ⟨a, y⟩ ⟨b, z⟩ => ?_
    obtain ⟨x, rfl⟩ := s.moduleCat_surjective_g z
    obtain ⟨c, q, hq⟩ := h a b _ (𝟙 _) inferInstance
    refine le_iSup_of_le (c, ρ (q ≫ biprod.fst) • T.f y + ρ (q ≫ biprod.snd) • x) (le_iInf fun ⟨⟨d, k⟩, hk⟩ => ?_)
    change _ ≤ cor k
    simp only [smul_add, smul_smul, mul] at hk
    obtain ⟨t, u, v, w, l⟩ := h.pullback (k ≫ q) biprod.inl (biprod.snd ≫ cokernel.π (k ≫ q ≫ biprod.snd))
      (by simpa only [Category.assoc] using cokernel.condition (k ≫ q ≫ biprod.snd)) (by simp)
    refine le_trans (add_le_add (iInf_le _ ⟨⟨_, v⟩, s.moduleCat_injective_f ?_⟩) (iInf_le _ ⟨⟨_, k ≫ q ≫ biprod.snd⟩, by simpa using congr(T.g $hk)⟩))
      (l.trans ((cor_comp_le ..).trans (by rw [hq, add_zero])))
    simpa [smul_smul, mul, reassoc_of% w] using congr(ρ u • $hk)
  · refine iSup_le fun ⟨b, x⟩ => ?_
    obtain ⟨c, u, f, w, l⟩ := h.pullback' (0 : P b ⟶ Z) (v b x)
    exact iInf_le_of_le ⟨⟨_, f⟩, by simp [k, ← w]⟩ (l.trans (cor_le _))
  · obtain ⟨x, rfl⟩ := s b g
    exact le_iSup_of_le (b, x) (le_iInf fun ⟨⟨a, f⟩, e⟩ => (le_cor (f ≫ v b x) (𝟙 Z) (by simpa [k] using e)).trans ((cor_comp_le ..).trans (by rw [z, add_zero])))

end

@[reducible] def dual (S E : Type) [Ring S] [AddCommGroup E] [Module S E] : (ModuleCat.{0} S)ᵒᵖ ⥤ ModuleCat.{0} (Module.End S E) where
  obj X := .of _ (X.unop →ₗ[S] E)
  map f := ModuleCat.ofHom ⟨⟨(· ∘ₗ f.unop.hom), fun _ _ => rfl⟩, fun _ _ => rfl⟩

instance (S E : Type) [Ring S] [AddCommGroup E] [Module S E] : (dual S E).Additive := ⟨ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.comp_add _ _ φ)⟩

theorem dual_compact {C S E : Type} [SmallCategory C] [Ring S] [AddCommGroup E] [Module S E] (inj : Module.Injective S E) (H : C ⥤ (ModuleCat.{0} S)ᵒᵖ) :
    IsCompactFunctor (H ⋙ dual S E) := fun κ X Y h (y : ∀ a, (H.obj (Y a)).unop →ₗ[S] E) fin => by
  classical
  obtain ⟨x, e⟩ := extend inj (DFinsupp.lsum ℕ fun a => (H.map (h a)).unop.hom) (DFinsupp.lsum ℕ y) fun v z => by
    obtain ⟨x : (H.obj X).unop →ₗ[S] E, e⟩ := fin v.support
    rw [← x.map_zero, ← z]
    simp only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun a m => (LinearMap.congr_fun (e a m) _).symm
  exact ⟨x, fun a => LinearMap.ext fun v => show x _ = _ by simpa using e (.single a v)⟩

theorem exists_compact (C : Type) [SmallCategory C] [Abelian C] [Linear ℚ C] [Length C] :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : ELength (ModuleCat.{0} R)) (F : C ⥤ ModuleCat.{0} R) (_ : F.Additive),
    F.PreservesHomology ∧ IsCompactFunctor F ∧ ∀ X, ℓ (F.obj X) = .ofReal (len X) := by
  classical
  let : ELength C := ⟨fun X => .ofReal (len X), fun h => by simp [len_of_isZero h], fun h => by simp [len_add _ h, ENNReal.ofReal_add]⟩
  obtain ⟨X₀, -⟩ := HasZeroObject.zero (C := C)
  have : Nonempty Cᵒᵖ := ⟨op X₀⟩
  have all (Z : Cᵒᵖ) : Covers (fun X => X) Z := ⟨Z, 𝟙 Z, cor_id Z⟩
  obtain ⟨S, _, _, _, H, _, _, l, e⟩ := exists_homs ℚ (P := fun X : Cᵒᵖ => X) fun _ _ Z _ _ => all Z
  let : ELength (ModuleCat.{0} S) := ⟨elen, elength_zero, elength_add _⟩
  obtain ⟨ι, j, closed, cov⟩ := exists_closed (P := fun I : {I : ModuleCat.{0} S // Injective I ∧ NullFree I} => op I.1) (fun M => by
    obtain ⟨I, a, b, f, h⟩ := exists_injective M.unop
    exact ⟨⟨I, a, b⟩, f.op, (objectLength_congr (cokernelOpUnop f)).trans h⟩) H.rightOp.obj
  have : Nonempty ι := (cov X₀).nonempty
  let E a : Type := (j a).1
  have inj a : Module.Injective S (E a) := Module.injective_module_of_injective_object (inj := (j a).2.1) _ _
  obtain ⟨L, len⟩ := exists_total (P := fun a => op (j a).1) (R := Module.End S (∀ a, E a))
    (fun {a b} => .mk' (fun f => .single S E a ∘ₗ f.unop.hom ∘ₗ .proj (φ := E) b) fun _ _ => LinearMap.ext fun _ => Pi.single_add ..) closed
    fun {a b _} f g => LinearMap.ext fun _ => congrArg (fun x => Pi.single (M := E) a (f.unop x)) (Pi.single_eq_same (M := E) b _)
  refine ⟨_, _, inferInstance, L, H.rightOp ⋙ dual S (∀ a, E a), inferInstance, Functor.preservesHomology_of_map_exact _ fun T t =>
    (ShortComplex.moduleCat_exact_iff _).2 fun (x : H.obj (op T.X₂) →ₗ[S] ∀ a, E a) z => ?_, dual_compact inferInstance _, fun X => .trans ?_ (l _ (all (op X)))⟩
  · choose y h using fun a => have := (j a).2.1
      (j a).2.2.extend H (fun _ => ENNReal.ofReal_ne_top) (fun Z => l Z (all Z)) (fun f => e _ fun _ x z => ⟨_, kernel.lift_ι f x z⟩) t.op
        (ModuleCat.ofHom (.proj a ∘ₗ x)) (ModuleCat.hom_ext (LinearMap.ext fun v => congrFun (LinearMap.congr_fun z v) a))
    exact ⟨LinearMap.pi fun a => (y a).hom, LinearMap.ext fun v => funext fun a => ConcreteCategory.congr_hom (h a) v⟩
  refine len _ _ (fun b (x : H.obj (op X) →ₗ[S] ∀ a, E a) => (ModuleCat.ofHom (LinearMap.proj (R := S) (φ := E) b ∘ₗ x)).op) (cov X) (fun b g => ⟨.single S E b ∘ₗ g.unop.hom,
    Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun _ => Pi.single_eq_same (M := E) b _))⟩) fun a b f x => ?_
  refine .trans ?_ (Quiver.Hom.unop_inj.eq_iff.symm.trans (ModuleCat.hom_ext_iff.trans LinearMap.ext_iff)).symm
  exact LinearMap.ext_iff.trans (forall_congr' fun _ => Pi.single_eq_zero_iff (M := E))

end FormsAsCovers.Tests.Limit
