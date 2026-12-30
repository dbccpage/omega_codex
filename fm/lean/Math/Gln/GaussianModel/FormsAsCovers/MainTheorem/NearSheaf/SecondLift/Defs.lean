import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FineComplexes

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory Grand Grand.Limit RamanujanBound Finset Model.Over
open Products (Shifted)
open Transport (mapRank Dom IsAmple)

section

variable {G B S R α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  (M : GrMod 𝒜 (ModuleCat.{0} R))

abbrev twists (t : α → G) : GrMod 𝒜 (ModuleCat.{0} R) where
  obj a := .of R (∀ i, M.obj (a + t i))
  act a b := .mk' (fun x => ModuleCat.ofHom (.piMap fun i => (M.act (a + t i) (b + t i) x).hom)) fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)
  act_of_ne m h := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => congr($((M.twist (t i)).act_of_ne m h) (v i)))
  act_one _ := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)
  act_mul c y m h := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => congr($((M.twist (t i)).act_mul c y m h) (v i)))

variable {M} in
def matrix [Fintype α] {a : α → G} {b : β → G} (u : ∀ j i, Shifted M (b j - a i)) : twists M a ⟶ twists M b :=
  ⟨fun g => ModuleCat.ofHom (.pi fun j => ∑ i, (u j i).app (g + a i) (g + b j) ∘ₗ .proj (φ := fun i => M.obj (g + a i)) i), fun g h x =>
    ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun j => by simpa using sum_congr rfl fun i _ => (u j i).comm (by simp) (by simp) x (v i)⟩

end

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

def defect (C : ℕ) (h : Deg H) (E : Y.Cx H) : ℝ := ∑ n ∈ range C, (∑' j : {j : ℤ // j ≠ 0}, E.obj.hl ((n + 1) • h) j).toReal

structure IsHeart (C : ℕ) (h : Deg H) (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (ρ : Hall.Angles.RankFn (Y.Cx H)) : Prop where
  euler {E : Y.Cx H} : Transport.IsThick E → HasSum (fun j : ℤ => j.negOnePow * ρ.dim (E⟦j⟧)) (ν (GradedComplexes.hilbert E))
  outside {E : Y.Cx H} {g : Deg H} : Transport.IsThick E → Dom (Y.all.rich H) h g → ∀ s : Finset ℤ, 0 ∉ s →
    ∑ j ∈ s, ρ.dim (((Tests.Mods.tw g).obj E)⟦j⟧) ≤ C * defect C h E
  size {E : Y.Cx H} {g : Deg H} : Transport.IsThick E → Dom (Y.all.rich H) h g → ρ.dim ((Tests.Mods.tw g).obj E) ≤ C * ∑ n ∈ range (d + 1), (∑' j, E.obj.hl ((n + 1) • h) j).toReal

structure Double (n₀ : ℕ) (E : Y.Sheaf H) where
  Y' : X.Over
  F : Y'.Sheaf H
  copy : Products.Copy n₀ E.M F.M
  hilbert : F.hilbert = E.hilbert
  kills {D} : 0 ≤ D → Kills E.M D → Kills F.M D
  kernels {a u : Deg H} {θ B : ℝ} : IsConvex a.1 → IsConvex u.1 → (∃ δ > (0 : ℝ), δ • H.1 ≤ u) → 0 < θ → θ ≤ 1 → 0 < B → E.size a ≤ B → E.size (a + (θ + θ ^ 3) • u) ≤ B →
    Kernels F.M a (θ ^ 3 • u) ((d + 1) * (thin E.M a (θ • u) + thin E.M a ((θ + θ ^ 3) • u) + 3 ^ d * θ * B))

structure Double.Lift {n₀ : ℕ} {E : Y.Sheaf H} (D : Double n₀ E) (m C : ℕ) (h : Deg H) (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) where
  Φ : D.Y'.Sheaf H
  π : twists D.F.M (fun k : Fin m => (k.1 + 1) • h) ⟶ Φ.M
  onto (a) : Function.Surjective (π.app a)
  size {g : Deg H} : IsConvex g.1 → Φ.size g = ν (.shift g E.hilbert)
  hom {t} : Shifted E.M t → Shifted Φ.M t
  natural {t a b : Deg H} (u : Shifted E.M t) : IsConvex a.1 → a + t = b → ∀ v, (hom u).app a b (π.app a v) = π.app b fun k => D.copy.map _ _ (ModuleCat.ofHom (u.app _ _)) (v k)
  ρ : Hall.Angles.RankFn (Y.Cx H)
  isHeart : IsHeart C h ν ρ
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, Shifted E.M (b j - a i)) (p q) : (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) →
    (mapRank fun j i => ModuleCat.ofHom ((hom (u j i)).app (a i) (b j))) = ρ.r (A := ⟨_, p⟩) (B := ⟨_, q⟩) (ObjectProperty.homMk (((Y.all.axes H).of _).map (matrix u)))

def polar {h : (convex P).Convex} (e : Deg h = Deg H) : Deg H := Submodule.inclusion e.le ((convex P).polar h)

def euler {h : (convex P).Convex} (Y : X.Over) (e : Deg h = Deg H) (ℓ : PolyFun (Deg h) →ₗ[ℝ] ℝ) : PolyFun (Deg H) →ₗ[ℝ] ℝ :=
  (charge h Y + ℓ) ∘ₗ PolyFun.comap (Submodule.inclusion e.le).toAddMonoidHom (polar e)

variable (d) in
def HasLifts (c : ℝ) (m C : ℕ) : Prop := ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Model P d⦄ ⦃Y : X.Over⦄ ⦃H h : (convex P).Convex⦄ (e : Deg h = Deg H) ⦃γ : Deg h⦄
  ⦃ℓ : Bool → PolyFun (Deg h) →ₗ[ℝ] ℝ⦄, X.IsBig H → 0 ≤ γ.1 → (∀ i, HasNorm Y γ (ℓ i) (slack d)) → ∀ n₀ (E : Y.Sheaf H),
    ∃ D : Double n₀ E, ∀ i, Nonempty (D.Lift m C (polar e) (c • euler Y e (ℓ i)))

end FormsAsCovers.Summit.Near.Second
