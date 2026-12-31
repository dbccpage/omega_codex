import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Variety
open Test
variable {k : Type} [Field k] {X V W : Variety k} [V.Projective] [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {D : V.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M}

namespace Params
variable (B B' : V.Params)

def theta : Module.End ℂ (D.Test ρ) := (B.forms.map fun s => chern s.deg).prod

theorem theta_eq {l : List V.Form} (h : B.forms.Perm l) : (B.theta : Module.End ℂ (D.Test ρ)) = (l.map fun s => chern s.deg).prod :=
  (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => LinearMap.ext (chern_comm _ _)))

omit [V.Projective] in
@[simp] theorem theta_empty : ((empty V).theta : Module.End ℂ (D.Test ρ)) = 1 := by simp [theta]

omit [V.Projective] in
theorem theta_single {σ : Type} [Fintype σ] (S : V.System (Option σ)) :
    ((single S).theta : Module.End ℂ (D.Test ρ)) = chern S.deg ^ Fintype.card σ := by simp [theta, forms, Function.comp_def]

theorem theta_sum (t : D.Test ρ) : (B.sum B').theta t = B.theta (B'.theta t) := by
  rw [theta_eq _ (B.forms_sum B'), List.map_append, List.prod_append]; rfl

theorem theta_comm (t : D.Test ρ) : B.theta (B'.theta t) = B'.theta (B.theta t) := by
  rw [← theta_sum, theta_eq _ ((B.forms_sum B').trans List.perm_append_comm), List.map_append, List.prod_append]; rfl

omit [V.Projective] [W.Projective] in
theorem theta_rel {Γ' M' : Type} [Group Γ'] [AddCommGroup M'] [Module ℂ M'] {E : W.Covering Γ'} {ρ' : Representation ℂ Γ' M'} (f : Map W V)
    (R : D.Test ρ → E.Test ρ' → Prop) (h : ∀ g s t, R s t → R (chern g s) (chern (f.deg g) t)) {s t} (r : R s t) :
    R (B.theta s) ((B.comap f).theta t) := by
  rw [theta, theta, forms_comap]
  induction B.forms with
  | nil => exact r
  | cons a l ih => exact h _ _ _ ih

theorem theta_chern (g : V.G) (t : D.Test ρ) : B.theta (chern g t) = chern g (B.theta t) :=
  B.theta_rel (.id V) (fun s t : D.Test ρ => s = chern g t) (fun _ _ _ e => e ▸ chern_comm ..) rfl

theorem pull_theta [D.Smooth] (f : E.Hom D) (t : D.Test ρ) : f.pull (B.theta t) = (B.comap f.toMap).theta (f.pull t) :=
  B.theta_rel f.toMap (fun s t => f.pull s = t) (fun _ _ _ e => e ▸ f.pull_chern ..) rfl

end Params

namespace Covering

variable (D ρ) in
def against (z : V.Point) : D.Test ρ →ₗ[ℂ] M :=
  (D.comap (V.cutMap z.ideal)).degreeOn ρ (V.cut z.ideal).generic ∘ₗ (D.hom (V.cutMap z.ideal)).pull

def Averages (C : X.Covering Γ) (ρ : Representation ℂ Γ M) (N : Set M) : Prop :=
  ∀ (P : Variety k) [P.Projective] [P.Integral] (D : P.Covering Γ) [D.Smooth] (f : D.Hom C) [f.Linear] (B : P.Params),
    B.Dominant f.toMap → B.Regular → ∀ z ∈ D.Z, (∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) →
    ∀ ζ : D.Test ρ, B.theta ζ = 0 → D.against ρ z ζ ∈ N

end Covering
end RamanujanBound.Variety
