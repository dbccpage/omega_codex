import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.ThickModuleMatrices

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Model Model.Over Matrix Finset RamanujanBound

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex}

local notation "𝐡" => Tests.Space.polar H

section
variable {K A : Type} [OpField K] [Ring A] {F : Tests.Filtration (convex P) d A} {n : Deg H → ℕ} (R : Matrices F K n)
  (x : Fin (d + 1) → ∀ a b, Matrix (Fin (n b)) (Fin (n a)) K) (Z : ∀ a, Submodule Kᵐᵒᵖ (Fin (n a) → K))

def koszulOf (g : Deg H) : Module.End Kᵐᵒᵖ (∀ T : Finset (Fin (d + 1)), Fin (n (g + #T • 𝐡)) → K) :=
  .pi fun T => ∑ i ∈ T, Koszul.sign i T • Mx.lin (x i _ _) ∘ₗ .proj (T.erase i)

theorem koszulOf_apply (g c T) : koszulOf x g c T = ∑ i ∈ T, Koszul.sign i T • x i _ _ *ᵥ c (T.erase i) := LinearMap.sum_apply ..

def ExactOn : Prop := ∀ g : Deg H, IsConvex g.1 → ∀ c, (∀ T, c T ∈ Z (g + #T • 𝐡)) → koszulOf x g c = 0 → ∃ b : ∀ _, _, (∀ T, b T ∈ Z (g + #T • 𝐡)) ∧ koszulOf x g b = c

def coordinates [F.IsWhole] (i : Fin (d + 1)) (a b) := R.act a b (F.value ((F.axes H).x i))

structure Keeps : Prop where
  one {a : Deg H} {v} : IsConvex a.1 → v ∈ Z a → R.act a a 1 *ᵥ v = v
  mem {a b : Deg H} {s v} : IsConvex a.1 → IsConvex b.1 → s ∈ F.sec ↑(b - a) → v ∈ Z a → R.act a b s *ᵥ v ∈ Z b

structure IsPiece [F.IsWhole] : Prop extends Keeps R Z where
  exact : ExactOn (coordinates R) Z

end

variable (H) in
structure Conversion {Y : X.Over} {L : Type} [OpField L] (T : Y.C →+* L) where
  Y' : X.Over
  change : Change Y.K Y.F Y'.K Y'.F
  change_eq (s : X.F) : change.hom (Y.change.hom s) = Y'.change.hom s
  κ : L →+* Y'.C
  odd {x} : Lies (.range TestsBoundedBy.odd) x → Lies (.range TestsBoundedBy.odd) (κ x)
  R {M : Y.Mod H} (A : Shown M) : Matrices Y'.all Y'.C A.n
  unit {M : Y.Mod H} (A : Shown M) {a b : Deg H} {n} {φ : X.E n} : (∀ p, a.1 p + X.val n p φ ≤ b.1 p) →
    (R A).act a b (fun _ => (Y'.variety n).unit φ) = (A.R.act a b fun _ => (Y.variety n).unit φ).map (κ.comp T)
  one {M : Y.Mod H} (A : Shown M) {a b : Deg H} : a.1 ≤ b.1 → (R A).act a b 1 = (A.R.act a b 1).map (κ.comp T)
  const {M : Y.Mod H} (A : Shown M) (a c) : (R A).act a a (Y'.const c) = ev (UltraPower.mk late c) • (R A).act a a 1
  regular [NeZero d] {M : Y.Mod H} (A : Shown M) : Over.IsRegular M → Over.IsRegular (R A).module
  map {M N : Y.Mod H} (A : Shown M) (B : Shown N) {t : Deg H} {u : ∀ a, Matrix (Fin (B.n (a + t))) (Fin (A.n a)) L} : (∀ a i j, Lies (.range TestsBoundedBy.odd) (u a i j)) →
    (∀ {a b : Deg H} {s}, s ∈ Y.all.sec ↑(b - a) → u b * (A.R.act a b s).map T = (B.R.act (a + t) (b + t) s).map T * u a) →
      ∀ {a b : Deg H} {s}, s ∈ Y'.all.sec ↑(b - a) → (u b).map κ * (R A).act a b s = (R B).act (a + t) (b + t) s * (u a).map κ
  piece [NeZero d] {M : Y.Mod H} (A : Shown M) {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) L} : (∀ a i j, Lies (.range TestsBoundedBy.odd) (W a i j)) →
    IsPiece (A.R.map T.toNonUnitalRingHom) (Mx.img <| W ·) → IsPiece (R A) fun a => Mx.img ((W a).map κ)
  kernels [NeZero d] {M : Y.Mod H} (A : Shown M) {a u : Deg H} {θ B : ℝ} : Over.IsRegular M → IsSteady M a → IsConvex a.1 → IsConvex u.1 → (∃ δ > (0 : ℝ), δ • H.1 ≤ u) →
    0 < θ → θ ≤ 1 → 0 < B → dim M a ≤ B → dim M (a + (θ + θ ^ 3) • u) ≤ B →
      Kernels (R A).module a (θ ^ 3 • u) ((d + 1) * (thin M a (θ • u) + thin M a ((θ + θ ^ 3) • u) + 3 ^ d * θ * B))

theorem Conversion.plain {Y : X.Over} {L : Type} [OpField L] {T : Y.C →+* L} (C : Conversion H T) {M : Y.Mod H} (A : Shown M) : IsPlain (C.R A).module :=
  ⟨fun _ => inferInstance, fun a => isOver_module (C.const A a)⟩

end FormsAsCovers.Summit.Near
