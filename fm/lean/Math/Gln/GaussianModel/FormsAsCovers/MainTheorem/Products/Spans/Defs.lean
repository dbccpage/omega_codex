import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.StepHypotheses

namespace FormsAsCovers.Summit.Products.Lat
open Grand.Limit Stage Filter Topology
open Summit.Model (dim)
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {x : F.Axis}

def Stage.Sub.IsSmooth (A : E.Sub) (g : Point) : Prop := ∀ n ⦃a : Deg H⦄, IsConvex (a - F.deg g n).1 → ((E.Y n).all.axes H).Good (GradedSubmodules.quot (A n)) a

structure Rounding.Exact (K : Rounding x) (f : ι → Fin (d + 1) → ℝ) (g : Point) (A : E.Sub) (Z : (K.on E).Sub) : Prop where
  le : K.rel E ⊔ A.pow _ ≤ Z
  smooth : Z.IsSmooth g
  null {a : ι → Deg H} {e : Point} : F.Near e a → (∀ᶠ n in F.𝒰, IsConvex (a n - F.deg g n).1) → F.Null (term a Z (K.rel E ⊔ A.pow _))
  dim (n : ι) {a : Deg H} : IsConvex (a - F.deg g n).1 → dim (GradedSubmodules.quot (Z n)) a = K.ν n * ∑ j, f n j * dim (GradedSubmodules.quot (A n)) (a + F.deg (x.i.by j.1) n)

structure Resolution {Y : X.Over} (N : Y.Mod H) (size : ℕ) (e ℓ : Deg H) where
  κ : ℕ → Type
  [finite (m : ℕ) : Fintype (κ m)]
  card (m : ℕ) : Fintype.card (κ m) = (d + 1) ^ m * size
  map (m : ℕ) : power N (κ (m + 1)) ⟶ (power N (κ m)).twist e
  zero (m : ℕ) (a : Deg H) (v : κ (m + 2) → N.obj a) : (map m).app (a + e) ((map (m + 1)).app a v) = 0
  kills {m : ℕ} {a b : Deg H} {v : κ (m + 1) → N.obj a} (z : Y.all.Alg H) : a + ℓ = b + e → (map m).app a v = 0 → ∃ w, (map (m + 1)).app b w = (power N _).act a (b + e) z v

attribute [instance] Resolution.finite

noncomputable def Resolution.tor {Y : X.Over} {N : Y.Mod H} {q e ℓ} (R : Resolution N q e ℓ) (a : Deg H) : ℝ := xs ((R.map 0).app (a + e)).hom.ker ((R.map 1).app a).hom.range

structure Rounding.Resolved (K : Rounding x) (B : E.Sub) where
  R (n : ι) : Resolution (GradedSubmodules.quot (B n)) (K.q n) (F.deg (x.i.by K.e) n) (F.deg (x.i.by K.ℓ) n)
  φ (n : ι) : (K.on E).M n ⟶ power (GradedSubmodules.quot (B n)) ((R n).κ 0)
  onto (n : ι) (a : Deg H) : Function.Surjective ((φ n).app a)
  Z : (K.on E).Sub
  eq (n : ι) (a : Deg H) : (Z n).1 (a + F.deg (x.i.by K.e) n) = .comap ((φ n).app _).hom (((R n).map 0).app a).hom.range
  le : K.rel E ⊔ B.pow _ ≤ Z
  null {a : ι → Deg H} {e : Point} : F.Near e a → (∀ᶠ n in F.𝒰, IsConvex (a n - F.deg (x.i.by K.ℓ) n).1) → F.Null (term a Z (K.rel E ⊔ B.pow _))
  kernel (g : Point) : ∀ η > 0, ∀ᶠ n in F.𝒰,
    term (F.deg (g + x.i.by K.e + x.i.by K.e)) (B.pow _ ⊓ K.rel E) (Finset.univ.sup fun l => (K.endo E l).push (B.pow _)) n ≤ (R n).tor (F.deg g n) / (K.on E).unit n + η

def Family.HasSmallChainKernels (𝒟 : Family E) (i : Dir) (μ : ℝ) (u : ℚ≥0) (C : ℝ) : Prop := ∀ ⦃g⦄ ⦃Y : ℕ → E.Part⦄ ⦃e : ℕ → ℝ⦄ (R : ℕ), Monotone Y → (∀ j, 𝒟.Def g (Y j)) → Y R = ⊤ →
  (∀ j < R, 𝒟.Lasts i μ g (Y j) (Y (j + 1)) (e j)) → ∑ j ∈ .range R, 𝒟.kernel g (i.by u) (Y j) (Y (j + 1)) ≤ C * ∑ j ∈ .range R, e j

structure Bounds (d : ℕ) where
  (e ℓ : ℚ≥0)
  size : ℝ
  C : ℚ≥0 → ℝ
  f : Fin (d + 1) → ℝ
  pos : 0 < ∑ j, f j
  last : ℝ → Set.Ioc (1 : ℚ≥0) 2

structure Family.IsGood (𝒟 : Family E) (x : F.Axis) (c : Bounds d) : Prop where
  slopes : 𝒟.Slopes x
  reg {u : ℚ≥0} : 0 < u → u ≤ 2 → Nonempty (𝒟.Reg x u (c.C u) fun _ => 3 * 2 ^ (x.r + 1))
  small_chain_kernels {μ : ℝ} : 0 < μ → 𝒟.HasSmallChainKernels x.i μ (c.last μ) (2 / μ)

theorem Family.IsGood.isReg {𝒟 : Family E} {c} (h : 𝒟.IsGood x c) : 𝒟.IsReg x c.C fun _ _ => 3 * 2 ^ (x.r + 1) := ⟨h.slopes, fun p l => h.reg p (l.trans one_le_two)⟩

structure Rounding.IsGood (K : Rounding x) (c : Bounds d) : Prop where
  e_eq : K.e = c.e
  ℓ_eq : K.ℓ = c.ℓ
  size (n : ι) : K.q n ≤ c.size * K.ν n
  ν_eq (n : ι) : K.ν n = K.q n
  exact : ∃ f, Tendsto f F.𝒰 (𝓝 c.f) ∧ ∀ {E : Stage F} {A : E.Sub} {g}, A.IsSmooth g → ∃ Z, K.Exact f (g + x.i.by K.ℓ) A Z
  resolves {E : Stage F} (B : E.Sub) : Nonempty (K.Resolved B)
  family (E : Stage F) : (K.family E).IsGood x c

end FormsAsCovers.Summit.Products.Lat
