import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.Length
import Gln.GaussianModel.QuaternionForms.Length.Defs

noncomputable section
namespace QuaternionForms.Square
open MulOpposite

variable {R A : Type} [CommMonoid R] [Ring A]

structure Model [Stage R] (ψ : R →* A) (G : Gauge Aᵐᵒᵖ) where
  of : Sub R → RIdeal A
  le_iff {L L' : Sub R} : L ≤ L' ↔ of L ≤ of L'
  of_sup (L L' : Sub R) : of (L ⊔ L') = of L ⊔ of L'
  of_im (r : R) : of ⟪r⟫ = img (ψ r)
  of_col (L : Sub R) (r : R) : of (col L r) = RIdeal.colon (of L) (ψ r)
  cl_eq (L : Sub R) : cl L = G ⊤ (of L)

attribute [simp] Model.of_sup Model.of_im Model.of_col

theorem exists_model (ψ : R →* A) (G : Gauge Aᵐᵒᵖ) : ∃ _ : Stage R, Nonempty (Model ψ G) := by
  let Λ := Subring.centralizer (Set.range fun r => AddMonoid.End.mulLeft (ψ r))
  let φ : Aᵐᵒᵖ →+* Λ := (Module.toAddMonoidEnd Aᵐᵒᵖ A).codRestrict Λ fun c =>
    Set.forall_mem_range.2 fun r => AddMonoidHom.ext fun x => (mul_assoc (ψ r) x c.unop).symm
  have mem (r) : AddMonoid.End.mulLeft (ψ r) ∈ Λ :=
    Set.forall_mem_range.2 fun s => AddMonoidHom.ext fun x => ((Commute.all s r).map ψ).left_comm x
  let f : A →ₛₗ[φ] A := ⟨.id A, fun _ _ => rfl⟩
  have ef (x) : f x = x := rfl
  have cl (L : Submodule Λ A) : G.comap φ ⊤ L = G ⊤ (L.comap f) := G.comap_apply f (by simp) fun y _ => ⟨y, trivial, by simp [ef]⟩
  have sup (L L' : Submodule Λ A) : (L ⊔ L').comap f = L.comap f ⊔ L'.comap f := by ext; simp [Submodule.mem_sup, ef]
  let _ : DistribMulAction R A := .compHom A ψ
  have : SMulCommClass R Λ A := ⟨fun r c x => DFunLike.congr_fun (c.2 _ ⟨r, rfl⟩) x⟩
  exact ⟨⟨Λ, A, fun {L} r _ m => L.smul_mem (⟨_, mem r⟩ : Λ) m, G.comap φ⟩, ⟨@Model.mk _ _ _ _ (_) _ _ (Submodule.comap f) .rfl sup
    (fun r => SetLike.ext fun x => Iff.trans ⟨fun ⟨y, _, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, trivial, e.symm⟩⟩ mem_img.symm) (fun _ _ => rfl) cl⟩⟩

theorem exists_monoid {ι : Type} {f : ι → A} (c : Pairwise fun i j => Commute (f i) (f j)) :
    ∃ (R : Type) (_ : CommMonoid R) (ψ : R →* A) (r : ι → R), ∀ i, ψ (r i) = f i := by
  have := Submonoid.isMulCommutative_closure A (s := Set.range f) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; grind [Pairwise, Commute, SemiconjBy])
  open scoped IsMulCommutative in
  exact ⟨Submonoid.closure (Set.range f), inferInstance, Submonoid.subtype _, fun i => ⟨f i, Submonoid.subset_closure ⟨i, rfl⟩⟩, fun _ => rfl⟩

end QuaternionForms.Square
