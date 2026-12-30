import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Finset
open Model.Over (mul)
open Transport (mapRank fixed Dom IsAmple)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (n₀ : ℕ) {Y Y' : X.Over} {H : (convex P).Convex}

structure Copy (M : Y.Mod H) (M' : Y'.Mod H) where
  map (a b : Deg H) : (M.obj a ⟶ M.obj b) →+ (M'.obj a ⟶ M'.obj b)
  comp {a b c : Deg H} : IsConvex a.1 → IsConvex b.1 → ∀ u v, map a c (u ≫ v) = map a b u ≫ map b c v
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} : (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) →
    ∀ u : ∀ j i, M.obj (a i) ⟶ M.obj (b j), (mapRank fun j i => map _ _ (u j i)) = mapRank u
  scalar {a b : Deg H} {φ : X.E n₀} : IsConvex a.1 → (∀ p, X.val n₀ p φ ≤ (b - a).1 p) →
    map a b (mul M a b (fixed Y ((X.chart n₀).x φ))) = mul M' a b (fixed Y' ((X.chart n₀).x φ))
  hom {t : Deg H} : (M ⟶ M.twist t) → (M' ⟶ M'.twist t)
  app {t a : Deg H} (g : M ⟶ M.twist t) : IsConvex a.1 → (hom g).app a = map a (a + t) (g.app a)

variable (X) in
def IsPoly (e : ℕ) (Q : P → ℝ) : Prop := ∃ (s : Finset (X.E n₀)) (h : s.Nonempty), #s ≤ e ∧ ∀ p, Q p = s.sup' h (X.val n₀ p)

structure SeparatedConstantPair (M : Y.Mod H) (R : ℕ) where
  Λ : Bool → (M ⟶ M)
  separate (c : Bool) : ∃ (z : ℕ → ℤ) (n : ℤ), n ≠ 0 ∧ ∀ c' b, ∑ i ∈ range (R + 1), z i • ((Λ c').app b).hom ^ i = ↑(if c' = c then n else 0)

def SeparatedConstantPair.move {M : Y.Mod H} {R} (p : SeparatedConstantPair M R) (b b' : Deg H) (s : Y.Ring) (i : ℕ) : (Bool → M.obj b) →ₗ[Y.Cᵐᵒᵖ] Bool → M.obj b' :=
  .pi fun c => (((p.Λ c).app b').hom ^ i) ∘ₗ (mul M b b' s).hom ∘ₗ .proj c

structure Roof {ι : Type} (M : Y.Mod H) (a : ι → Deg H) (R : ℕ) extends SeparatedConstantPair M R where
  r : ℝ
  F : Y.Sheaf H
  free : F.IsFree r
  u (i : ι) : Bool → (F.M ⟶ M.twist (a i))

def window (θ : ℝ) (Q : Deg H) : Set (Deg H) := {b | IsConvex (b - θ • Q).1 ∧ IsConvex (Q - b).1}

abbrev via {M : Y.Mod H} {t : Deg H} (g : M ⟶ M.twist t) (a b : Deg H) : M.obj a ⟶ M.obj b := g.app a ≫ mul M (a + t) b 1

namespace Roof

variable {n₀} {ι : Type} {M : Y.Mod H} {a : ι → Deg H} {R : ℕ} (G : Roof M a R) (i : ι)

def row (b : Deg H) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (b + a i)) := (LinearMap.pi fun c => (((G.u i c).app b).hom : _ →ₗ[_] M.obj (b + a i))).range

def sum (φ : X.E n₀) (f b : Deg H) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (b + a i + R • f)) :=
  ⨆ l : Fin (R + 1), (G.row i b).map (G.move _ _ (fixed Y ((X.chart n₀).x (l.1 • φ))) l)

structure IsGraph (φ : X.E n₀) (f b : Deg H) (η : ℝ) : Prop where
  fills (c) : Model.dim M (b + a i) ≤ (Rk ((G.row i b).map (.proj c)) ⊥).toReal + η
  row : (Rk (G.row i b) ⊥).toReal ≤ Model.dim M (b + a i) + η
  sum : (Rk (G.sum i φ f b) ⊥).toReal ≤ Model.dim M (b + a i) + η

def roofQuotientLengthLeak {t : Deg H} (g : M ⟶ M.twist t) (i' : ι) (b b' : Deg H) : ℝ := (Rk ((G.row i b).map ((via g _ _).hom.compLeft Bool)) (G.row i' b')).toReal

end Roof

structure IsSlim (M : Y.Mod H) (h : Deg H) (θ m ω : ℝ) : Prop where
  size {b : Deg H} : IsConvex b.1 → IsConvex (2 • h - b).1 → Model.dim M b ≤ m
  thin {b v : Deg H} : IsConvex b.1 → IsConvex (2 • h - b).1 → IsConvex v.1 → IsConvex (θ • h - v).1 → Model.Over.thin M b v ≤ ω

variable (X) in
structure Degrees (e : ℕ) (h Q f : Deg H) (φ : X.E n₀) : Prop where
  big : X.IsBig H
  chart : (X.chart n₀).H ∘ X.val n₀ ∈ Deg H
  ample : IsAmple (X.self.all.rich H) h
  poly : IsPoly X n₀ e Q
  nonneg : 0 ≤ Q.1
  le : IsConvex (h - Q).1
  fibre (p) : f.1 p = max 0 (X.val n₀ p φ)
  pos : 0 < X.vol Q
  wide : 2 * X.vol Q ≤ X.vol (Q.1 + e • f.1)

structure Link {ι : Type} (M : Y.Mod H) (a : ι → Deg H) (e : ℕ) (Q : Deg H) where
  (src tgt : ι)
  (t shift : Deg H)
  g : M ⟶ M.twist t
  eq : a src + t = a tgt + shift
  poly : IsPoly X n₀ e (Q - shift).1
  le : IsConvex (e • Q + shift).1

variable (X) in
def HasRoofs : Prop := ∀ e : ℕ, ∀ η > 0, ∃ ε > 0, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ R : ℕ, ∃ B ≥ (R : ℝ), ∀ ⦃H : (convex P).Convex⦄ ⦃h Q f : Deg H⦄ ⦃φ⦄,
  Degrees X n₀ e h Q f φ → IsConvex (θ • h - B • f).1 → ∀ ⦃Y : X.Over⦄ (E : Y.Sheaf H), ∀ m > 0, IsSlim E.M h θ m (ε * m) →
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (a : ι → Deg H) (k : κ → Link n₀ E.M a e Q), Fintype.card ι ≤ e → Fintype.card κ ≤ e →
  (∀ i, IsConvex (e • a i - Q).1 ∧ IsConvex (a i - θ • h).1 ∧ IsConvex (h - Q - a i).1) →
    ∃ (Y' : X.Over) (E' : Y'.Sheaf H) (C : Copy n₀ E.M E'.M) (G : Roof E'.M a R), E'.IsLike E ∧ G.r * X.vol Q ≤ B * m ∧
      (∀ {t} (g : E.M ⟶ E.M.twist t) c b, (G.Λ c).app b ≫ (C.hom g).app b = (C.hom g).app b ≫ (G.Λ c).app (b + t)) ∧
      ∀ b ∈ window θ Q, (∀ i, G.IsGraph i φ f b (η * m)) ∧
        ∀ j, b + (k j).shift ∈ window θ Q → G.roofQuotientLengthLeak (k j).src (C.hom (k j).g) (k j).tgt b (b + (k j).shift) ≤ η * m

end FormsAsCovers.Summit.Products
