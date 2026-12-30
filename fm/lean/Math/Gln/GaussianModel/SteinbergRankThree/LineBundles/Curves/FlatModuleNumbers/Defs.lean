import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
universe u
variable {M M' : Weights} {R : Type u} [Ring R] {C : Coefficients}

structure Weights.Map (M' M : Weights) where
  φ : M'.Λ →+ M.Λ
  nef {μ} : μ ∈ M'.nef → φ μ ∈ M.nef
  ψ : M'.Vert →+ M.Vert
  inf (δ ε : M'.Vert) : ψ (δ ⊓ ε) = ψ δ ⊓ ψ ε
  wt (δ : M'.Vert) : M.wt (ψ δ) = φ (M'.wt δ)

def Weights.Map.id (M : Weights) : M.Map M := ⟨.id _, fun h => h, .id _, fun _ _ => rfl, fun _ => rfl⟩

def Weights.Map.up (f : M'.Map M) : M'.nef →+ M.nef := (f.φ.comp M'.nef.subtype).codRestrict _ fun a => f.nef a.2

@[simp] theorem Weights.Map.coe_up (f : M'.Map M) (a) : (f.up a).1 = f.φ a := rfl

theorem Weights.Map.mono (f : M'.Map M) : Monotone f.ψ := fun _ _ h => inf_eq_left.1 (by rw [← f.inf, inf_eq_left.2 h])

theorem Weights.Map.nonneg (f : M'.Map M) {δ} (p : 0 ≤ δ) : 0 ≤ f.ψ δ := by simpa using f.mono p

theorem Weights.Map.up_sub (f : M'.Map M) {a b : M'.nef} {δ} (e : b - a = M'.wt δ) (o) : (o + f.up b).1 - (o + f.up a).1 = M.wt (f.ψ δ) := by
  simp [f.wt, ← e]

structure Weights.Hom (M' M : Weights) extends M'.Map M where
  ring : M'.S →+* M.S
  sec {μ s} : s ∈ M'.sec μ → ring s ∈ M.sec (φ μ)
  net {n μ} {s : Fin n → M'.S} : M'.IsNet μ s → M.IsNet (φ μ) (ring ∘ s)
  cones {c} : c ∈ M'.cones → ∃ d ∈ M.cones, ∀ μ ∈ c, φ μ ∈ d
  unit : ψ M'.unit = M.unit

theorem Weights.Hom.sec_sub (f : M'.Hom M) {a b : M'.nef} {s} (h : s ∈ M'.sec (b - a)) : f.ring s ∈ M.sec (f.up b - f.up a) := by
  simpa using f.sec h

@[reducible] def NefGradedModule.comap (P : NefGradedModule M R) (f : M'.Hom M) : NefGradedModule M' R where
  obj a := P.obj (f.up a)
  act a b s := P.act (f.up a) (f.up b) (f.ring s)
  act_one := by simp
  act_add h k x := by simpa using P.act_add (f.sec_sub h) (f.sec_sub k) x
  act_act h k x := by simpa using P.act_act (f.sec_sub h) (f.sec_sub k) x

@[simps] def NefGradedModule.Hom.comap {P Q : NefGradedModule M R} (u : P ⟶ Q) (f : M'.Hom M) : P.comap f ⟶ Q.comap f :=
  ⟨fun a => u.app (f.up a), fun h => u.comm (f.sec_sub h)⟩

def Factor.Near (F : Factor M C) (θ : ℝ) (δ : M.Vert) (v : C.T → ℝ) : Prop :=
  ∃ (U : Set C.X) (j : Fin C.m) (n : ℕ), MeasurableSet U ∧ U ⊆ C.colour ⁻¹' {j} ∧ δ ≤ n • F.bump U ∧ ∀ x ∈ U, ∀ t, |C.coef x t - v t| ≤ θ

end SteinbergRankThree.Bundles.Curves
