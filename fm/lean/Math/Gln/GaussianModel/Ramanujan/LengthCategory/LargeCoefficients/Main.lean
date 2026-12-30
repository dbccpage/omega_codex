import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.TowerDiagonal
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.CategoryTheory.Abelian.Subobject

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Opposite
open scoped ModuleCat.Algebra RamanujanBound.Freyd

namespace Enlarge
open Submodule
variable {S : Type} [Ring S]

theorem exists_maximal_disjoint {M : Type} [AddCommGroup M] [Module S M] {A B : Submodule S M} (d : Disjoint A B) :
    ∃ A', A ≤ A' ∧ Maximal (Disjoint · B) A' :=
  zorn_le_nonempty₀ {A | Disjoint A B} (fun c h k _ _ => ⟨sSup c, k.directedOn.disjoint_sSup_left.2 h, fun _ => le_sSup⟩) A d

variable [BigLength S]

def NullFree (M : ModuleCat.{0} S) : Prop := ∀ A : Submodule S M, moduleLength S A = 0 → A = ⊥

theorem exists_torsion (M : ModuleCat.{0} S) : ∃ T : Submodule S M, moduleLength S T = 0 ∧ ∀ A : Submodule S M, moduleLength S A = 0 → A ≤ T :=
  ⟨⨆ A : {A : Submodule S M // moduleLength S A = 0}, A.1, nonpos_iff_eq_zero.1 ((moduleLength_iSup_le _).trans (by simp)), fun A h => le_iSup_of_le ⟨A, h⟩ le_rfl⟩

theorem NullFree.exists_injective {M : ModuleCat.{0} S} (h : NullFree M) : ∃ I, Injective I ∧ NullFree I ∧ ∃ f : M ⟶ I, Mono f := by
  obtain ⟨J, _, i, mi⟩ := (EnoughInjectives.presentation M).some
  have inj := (ModuleCat.mono_iff_injective i).1 mi
  obtain ⟨T, t, leT⟩ := exists_torsion J
  have z : T.comap i.hom = ⊥ := h _ (nonpos_iff_eq_zero.1
    ((moduleLength_le_of_injective (i.hom.submoduleComap T) fun _ _ e => Subtype.ext (inj congr($e.1))).trans t.le))
  obtain ⟨A, iA, hA⟩ := exists_maximal_disjoint (A := i.hom.range) (B := T) (by rw [disjoint_iff, ← map_comap_eq, z, Submodule.map_bot])
  obtain ⟨N, -, hN⟩ := exists_maximal_disjoint (disjoint_bot_left (a := A))
  obtain ⟨φ, φA, φN⟩ : ∃ φ : J →ₗ[S] J, (∀ x ∈ A, φ x = x) ∧ ∀ x ∈ N, φ x = 0 := by
    have : Mono (ModuleCat.ofHom (N.mkQ ∘ₗ A.subtype)) := (ModuleCat.mono_iff_ker_eq_bot _).2 (by
      rw [ModuleCat.hom_ofHom, LinearMap.ker_comp, ker_mkQ]; exact disjoint_iff_comap_eq_bot.1 hN.1.symm)
    obtain ⟨g, w⟩ := Injective.factors (J := J) (ModuleCat.ofHom A.subtype) (ModuleCat.ofHom (N.mkQ ∘ₗ A.subtype))
    exact ⟨g.hom ∘ₗ N.mkQ, fun x a => congr($(w).hom ⟨x, a⟩), fun x n => by simp [(Quotient.mk_eq_zero N).2 n]⟩
  have a : T.comap φ ≤ N := hN.2 (disjoint_def.2 fun x m a => disjoint_def.1 hA.1 x a (φA x a ▸ m)) fun x n => by simp [φN x n]
  have b : φ.range ≤ A := hA.2 (disjoint_def.2 (by rintro _ ⟨x, rfl⟩ m; exact φN x (a m))) fun x a => ⟨x, φA x a⟩
  have r : Retract (ModuleCat.of S A) J :=
    ⟨ModuleCat.ofHom A.subtype, ModuleCat.ofHom (φ.codRestrict A fun x => b ⟨x, rfl⟩), by ext x; exact φA _ x.2⟩
  refine ⟨.of S A, r.injective, fun (B : Submodule S A) n => eq_bot_iff.2 fun x m => ?_, ModuleCat.ofHom (i.hom.codRestrict A fun x => iA ⟨x, rfl⟩),
    (ModuleCat.mono_iff_injective _).2 fun _ _ e => inj congr($e.1)⟩
  exact Subtype.ext (disjoint_def.1 hA.1 x x.2 (leT (B.map A.subtype) (nonpos_iff_eq_zero.1 ((moduleLength_map_le ..).trans n.le)) ⟨x, m, rfl⟩))

theorem exists_injective (M : ModuleCat.{0} S) : ∃ I, Injective I ∧ NullFree I ∧ ∃ f : M ⟶ I, elen (kernel f) = 0 := by
  obtain ⟨T, t, leT⟩ := exists_torsion M
  have : NullFree (.of S (M ⧸ T)) := fun (A : Submodule S (M ⧸ T)) (a : moduleLength S A = 0) => by
    have l := moduleLength_le_of_ker_le_range (f := inclusion (T.le_comap_mkQ A)) (g := T.mkQ.submoduleComap A)
      fun x h => ⟨⟨x, (Quotient.mk_eq_zero T).1 congr($(LinearMap.mem_ker.1 h).1)⟩, rfl⟩
    rw [t, a, add_zero, nonpos_iff_eq_zero] at l
    exact eq_bot_iff.2 (T.mkQ_surjective.forall.2 fun x h => (Quotient.mk_eq_zero T).2 (leT _ l h))
  obtain ⟨I, a, b, f, _⟩ := this.exists_injective
  exact ⟨I, a, b, ModuleCat.ofHom T.mkQ ≫ f, (objectLength_congr (kernelCompMono .. ≪≫ ModuleCat.kernelIsoKer _)).trans
    ((moduleLength_congr (.ofEq _ _ T.ker_mkQ)).trans t)⟩

theorem exists_homs (K : Type) [Field K] {B : Type*} [Category.{0} B] [Abelian B] [Linear K B] [ELength B] {ι : Type} [Nonempty ι] {P : ι → B}
    (h : Closed P) : ∃ (R : Type) (_ : Ring R) (_ : Algebra K R) (_ : BigLength R) (H : B ⥤ ModuleCat.{0} R) (_ : H.Additive), H.Linear K ∧
      (∀ Z, Covers P Z → elen (H.obj Z) = ℓ Z) ∧
      ∀ T : ShortComplex B, (∀ a (x : P a ⟶ T.X₂), x ≫ T.g = 0 → ∃ y, y ≫ T.f = x) → (T.map H).Exact :=
  ⟨Alg K P, inferInstance, inferInstance, h.bigLength K, homs K P, inferInstance, inferInstance, fun _ => total_homs h, homs_exact K⟩

theorem NullFree.extend {I : ModuleCat.{0} S} [Injective I] (n : NullFree I) {B : Type*} [Category.{0} B] [Abelian B] [ELength B]
    (H : B ⥤ ModuleCat.{0} S) [H.Additive] (fin : ∀ Z : B, ℓ Z ≠ ⊤) (l : ∀ Z, elen (H.obj Z) = ℓ Z)
    (e : ∀ {X Y : B} (f : X ⟶ Y), ((ShortComplex.mk _ _ (kernel.condition f)).map H).Exact) {T : ShortComplex B} (t : T.Exact)
    (x : H.obj T.X₂ ⟶ I) (z : H.map T.f ≫ x = 0) : ∃ y, H.map T.g ≫ y = x := by
  have := T.exact_iff_epi_kernel_lift.1 t
  have a : elen (H.obj T.X₁) ≤ elen (H.obj (kernel (kernel.lift T.g T.f T.zero))) + erank (H.map (kernel.lift T.g T.f T.zero)) :=
    (objectLength_of_exact (e (kernel.lift T.g T.f T.zero))).trans_le (add_le_add (imageLength_le_src _) le_rfl)
  rw [l, l, show ℓ T.X₁ = _ from ℓ_add (shortExact_kernel (kernel.lift T.g T.f T.zero)), ENNReal.add_le_add_iff_left (fin _)] at a
  have b := (add_le_add a le_rfl).trans (imageLength_add_imageLength_le (g := H.map (kernel.ι T.g) ≫ x) (by rw [← H.map_comp_assoc, kernel.lift_ι, z]))
  have c : H.map (kernel.ι T.g) ≫ x = 0 := ModuleCat.hom_ext (LinearMap.range_eq_bot.1 (n _ (nonpos_iff_eq_zero.1
    (ENNReal.le_of_add_le_add_left (fin _) (b.trans (by rw [l, add_zero]))))))
  exact ⟨_, (e T.g).comp_descToInjective x c⟩

end Enlarge

open Enlarge in
theorem nonempty_enlargement {K : Type} [Field K] (C : LenCat K) : Nonempty (Enlargement C) := by
  let : ELength C := ⟨fun X => .ofReal (len X), fun h => by simp [len_of_isZero h], fun h => by simp [len_add _ h, ENNReal.ofReal_add]⟩
  obtain ⟨X₀, -⟩ := HasZeroObject.zero (C := C)
  have : Nonempty Cᵒᵖ := ⟨op X₀⟩
  have all (Z : Cᵒᵖ) : Covers (fun X => X) Z := ⟨Z, 𝟙 Z, cor_id Z⟩
  obtain ⟨S, _, _, _, H, _, _, l, e⟩ := exists_homs K (P := fun X : Cᵒᵖ => X) fun _ _ Z _ _ => all Z
  let : ELength (ModuleCat.{0} S) := ⟨elen, elength_zero, elength_add _⟩
  obtain ⟨ι, j, closed, cov⟩ := exists_closed (P := fun I : {I : ModuleCat.{0} S // Injective I ∧ NullFree I} => op I.1) (fun M => by
    obtain ⟨I, a, b, f, h⟩ := exists_injective M.unop
    exact ⟨⟨I, a, b⟩, f.op, (objectLength_congr (cokernelOpUnop f)).trans h⟩) H.rightOp.obj
  have : Nonempty ι := (cov X₀).nonempty
  obtain ⟨R, _, _, _, G, _, _, l', e'⟩ := exists_homs K closed
  have : H.rightOp.Linear K := ⟨fun f r => congrArg Quiver.Hom.op (H.map_smul r f.op)⟩
  have := (H.rightOp ⋙ G).preservesHomology_of_map_exact fun T t => e' (T.map H.rightOp) fun a x z => by
    have := (j a).2.1
    obtain ⟨y, h⟩ := (j a).2.2.extend H (fun _ => ENNReal.ofReal_ne_top) (fun Z => l Z (all Z))
      (fun f => e _ fun _ x z => ⟨_, kernel.lift_ι f x z⟩) t.op x.unop congr($(z).unop)
    exact ⟨y.op, congr($(h).op)⟩
  have := (H.rightOp ⋙ G).preservesFiniteLimits_of_preservesHomology
  have := (H.rightOp ⋙ G).preservesFiniteColimits_of_preservesHomology
  exact ⟨{ R := R, F := H.rightOp ⋙ G, elen_obj X := (l' _ (cov X)).trans (l _ (all _)) }⟩

def LenCat.enlarge {K : Type} [Field K] (C : LenCat K) : Enlargement C := (nonempty_enlargement C).some

end RamanujanBound
