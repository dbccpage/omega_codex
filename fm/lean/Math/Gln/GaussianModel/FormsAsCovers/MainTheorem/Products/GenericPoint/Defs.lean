import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.QuotientComplex

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset
open Transport.Frame (rowsOf irreg)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F}

variable (d) [NeZero d] in
def width (σ q : ℕ) : ℕ := Nat.findGreatest (side d σ · + σ < q) q

variable (d) [NeZero d] in
def centralRows (σ q : ℕ) : Finset ℕ := Icc (start d σ (width d σ q)) (start d σ (width d σ q) + width d σ q)

theorem eventually_width [NeZero d] (σ N) : ∀ᶠ q in atTop, N ≤ width d σ q :=
  ((eventually_ge_atTop N).and (eventually_gt_atTop (side d σ N + σ))).mono fun _ h => Nat.le_findGreatest h.1 h.2

variable (W) in
structure Site where
  p : Presented W
  L : Leg ι
  N : W.Sub
  g : Lat.Point

namespace Site

variable (S : Site W)

abbrev add (o : Lat.Point) : Site W := ⟨S.p, S.L, S.N, S.g + o⟩

def far (i : ℕ) (a b : ℕ := 1) : Lat.Point := S.g + S.L.up (a * 2 ^ i) + Dir.slow.by (b * 2 ^ i)

def unit (_ : Site W) (n : ι) (i : ℕ) : ℝ := 4 ^ i * W.unit n

def GenericLengthLe (u : ι → ℕ → ℝ) (r : ℝ) : Prop := ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, u n i ≤ r * S.unit n i

abbrev Row (n : ι) (i : ℕ) := (W.M n).obj (F.deg (S.far i) n)

def space (T : ℕ → W.Sub) (n : ι) (i : ℕ) : Submodule (W.Y n).Cᵐᵒᵖ (S.Row n i) := (T (2 ^ i) n).1 _

abbrev rel (_ : ℕ) : W.Sub := S.N

def fault (x : F.Axis) (θ : ℚ≥0) (T : ℕ → ℕ → W.Sub) (n : ι) (i : ℕ) : ℝ := letI a (U : Finset (Fin (x.r + 1))) := F.deg (S.far i + #U • x.i.by θ) n
  letI V := Submodule.pi .univ fun U => (T #U (2 ^ i) n).1 (a U); 2 * xs ⊤ ((W.koszul x θ n a).range ⊔ V) - xs ⊤ V

def Rounds {κ : Type} (o : κ → Lat.Point) (T : κ → ℕ → W.Sub) (x : ℝ) (n : ι) (Q : (W.Y n).Cx H) : Prop := Transport.IsThick Q ∧ ∃ π : W.M n ⟶ rowsOf Q, ∀ k,
  (∀ a > 0, ∀ b > 0, ∀ᶠ i in atTop, letI g := F.deg ((S.add (o k)).far i a b) n; irreg Q g + (Rk ⊤ (π.app g).hom.range).toReal ≤ a * b * x * S.unit n i) ∧
    ∀ᶠ i in atTop, letI V := (S.add (o k)).space (T k) n i; xs V (π.app _).hom.ker + xs (π.app _).hom.ker V ≤ x * S.unit n i

variable {S} in
theorem Rounds.comp {κ κ' : Type} {o : κ → _} {T x n Q} (h : S.Rounds o T x n Q) (f : κ' → κ) : S.Rounds (o <| f ·) (T <| f ·) x n Q := h.imp_right (.imp fun _ h _ => h _)

def label (τ : ι → Transport.Test H) (n : ι) (Q : (W.Y n).Cx H) : ℝ :=
  τ n (Rough.shift (F.deg (S.g + S.L.up 1) n) Q.obj.chi - Rough.shift (F.deg S.g n) Q.obj.chi) / W.unit n

variable (M : Margins)

abbrev row (a : ℕ) : Site W := S.add (Steps.tick .one M.q a)

structure Tuple (n : ι) (i : ℕ) where
  Z (a : ℕ) : Submodule (W.Y n).Cᵐᵒᵖ ((S.row M a).Row n i)
  rel {a : ℕ} : a ≤ M.q → (S.row M a).space S.rel n i ≤ Z a
  keeps {a b : ℕ} (φ : X.E F.n₀) : letI h := F.deg (Steps.tick .one M.q b) n; a + b ≤ M.q → (∀ p, X.val _ p φ ≤ h.1 p) →
    Z a ≤ (Z (a + b)).comap ((W.M n).act _ _ ((W.Y n).all.of h (Lat.unit (W.Y n) φ).1)).hom

def growth (n : ι) (i : ℕ) (Z : ∀ a, Submodule (W.Y n).Cᵐᵒᵖ ((S.row M a).Row n i)) : ℝ :=
  xs (Z M.q) ((S.row M M.q).space S.rel n i) - M.l * xs (Z 0) ((S.row M 0).space S.rel n i)

structure IsModel [NeZero d] (𝒯 : Finset (ι → Transport.Test H)) (T : ℕ → ℕ → W.Sub) (v : (ι → Transport.Test H) → ℝ) (x : ℝ) : Prop where
  fault : ∀ a, ∀ t > 0, a + (F.r₁ + 1) * t ≤ M.q → S.GenericLengthLe ((S.row M a).fault F.first (t / M.q) (T <| a + · * t)) x
  rounds : Tamely W fun n Q => S.Rounds (fun a : Iic M.q => Steps.tick .one M.q a) (T ·) x n Q ∧ ∀ τ ∈ 𝒯, |S.label τ n Q - v τ| ≤ x
  pos : 0 < x
  family : ∀ a ≤ M.q, IsFamily S.L (S.row M a).g (T a)

def Tuple.gap {S : Site W} {M n i} (Z : S.Tuple M n i) (a : ℕ) (T : ℕ → W.Sub) : ℝ := xs (Z.Z a) ((S.row M a).space T n i) + xs ((S.row M a).space T n i) (Z.Z a)

structure IsStable [NeZero d] (𝒯 : Finset (ι → Transport.Test H)) (𝒟 : Lat.Family W) (m : ℝ) (v : (ι → Transport.Test H) → ℝ) : Prop where
  size : ∀ a ≤ M.q, S.GenericLengthLe (fun n i => xs ⊤ ((S.row M a).space S.rel n i)) (M.C * m)
  whole : S.IsModel M 𝒯 (fun _ => S.rel) v (M.η * m)
  mean : ∀ τ ∈ 𝒯, S.GenericLengthLe (fun n i => |S.growth M n i ⊤ + M.ε * v τ * S.unit n i|) (M.δ * m)
  model (s : Query 𝒟 S.p S.L M.q M.c) : ∃ γ T w, -(M.C * M.ε * m) ≤ γ ∧ (∀ τ ∈ 𝒯, -(M.δ * m) ≤ γ + M.ε * (v τ - w τ)) ∧ S.IsModel M 𝒯 T w (M.C * (γ + M.C * M.ε * m)) ∧
    ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ Z : S.Tuple M n i, Z.gap 0 (fun _ => s.solve S.N ⊔ S.N) ≤ M.ζ * m * S.unit n i →
      (γ - M.δ * m) * S.unit n i ≤ S.growth M n i Z.Z ∧ ∀ a ≤ M.q, Z.gap a (T a) ≤ M.C * (S.growth M n i Z.Z + M.C * M.ε * m * S.unit n i)

def IsNeutral [NeZero d] (𝒯 : Finset (ι → Transport.Test H)) (Z : W.Sub) (m : ℝ) : Prop := letI size (a n i) := xs ⊤ ((S.row M a).space (fun _ => Z) n i)
  ∃ γ, |γ| ≤ M.C * M.ε * m ∧ S.IsModel M 𝒯 (fun _ _ => Z) (fun _ => -γ / M.ε) (M.C * M.ε * m) ∧ ∀ r > 0, S.GenericLengthLe (fun n i => |size M.q n i - M.l * size 0 n i - γ * S.unit n i|) r

def HasImages [NeZero d] (𝒯 : Finset (ι → Transport.Test H)) (𝒟 : Lat.Family W) (m : ℝ) : Prop := ∀ b e, b + e < M.q' → ∀ σ : W.Endo (grid M.q' 0 e 0), 𝒟.Op σ →
  (∀ t n, (σ.u n).Commutes ((S.p.u t).u n)) → S.N ≤ σ.pull S.N → (S.add (grid M.q' 0 b 0)).IsNeutral M 𝒯 (σ.pull S.N) m

structure IsSmooth (m : ℝ) : Prop where
  size : ∀ a ≤ M.q', ∀ b < M.q', S.GenericLengthLe (fun n i => xs ⊤ ((S.add (grid M.q' a b 0)).space S.rel n i)) m
  large : ∃ a ≤ M.q', ∃ b < M.q', ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, m / 2 * S.unit n i ≤ xs ⊤ ((S.add (grid M.q' a b 0)).space S.rel n i)
  first : ∀ b < M.q', ∀ a, ∀ t > 0, a + (F.r₁ + 1) * t ≤ M.q' → S.GenericLengthLe ((S.add (grid M.q' a b 0)).fault F.first (t / M.q') fun _ => S.rel) (M.η * m)
  second : ∀ a ≤ M.q', ∀ b, ∀ t > 0, b + (F.r₂ + 1) * t < M.q' → S.GenericLengthLe ((S.add (grid M.q' a b 0)).fault F.second (t / (2 * M.q')) fun _ => S.rel) (M.η * m)

end Site

def divide (x : F.Axis) (t : ℚ≥0) (N : W.Sub) : W.Sub := univ.inf fun j => (W.vertex x t j).endo.pull N

def relations (r : Presented W) (s t : ℚ≥0) : W.Sub := divide F.second t (divide F.first s r.ker)

variable [NeZero d]

open Classical in
def Site.Obeys (S : Site W) (M : Margins) (q₂ : ℕ) (𝒟 : Lat.Family W) {k} (w : Fin k → ℝ) (τ₁ : Fin k → ι → Transport.Test H) (t₂ τ₂ : ι → Transport.Test H) (β : ℝ) : Prop :=
  ∀ m > 0, ∀ bad, ∑ i ∈ bad, w i ≤ M.η → S.IsSmooth M m → (∀ b < M.q', ∃ v, (S.add (grid M.q' 0 b 0)).IsStable M (badᶜ.image τ₁) 𝒟 m v) → S.HasImages M (badᶜ.image τ₁) 𝒟 m →
    ∀ κ > 0, ∀ μ, ∀ᶠ n in F.𝒰, ∀ Q, Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) Q →
    S.Rounds (fun a : Iic q₂ × Iio q₂ => grid q₂ a.1 a.2 0) (fun _ => S.rel) (M.η * m) n Q →
    |S.label (fun n => t₂ n ∘ₗ Rough.shift (F.one.deg n)) n Q - M.l * S.label t₂ n Q + M.ε * S.label τ₂ n Q| ≤ β * M.ε * m

def Suffice (M : Margins) (q₂ : ℕ) (F : Lat.Frame ι X H) (𝓢 : Profiles) (τ₁ t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H) (β : ℝ) (ψ : 𝓢.Ψ) : Prop :=
  ∀ (E : Lat.Stage F) (ν ν' : Mult ι) (p : Presented ((E.pow ν').pow ν)) (L : Leg ι) (R : ℕ) (r : ℕ → Presented ((E.pow ν').pow ν)) (g : ℕ → Lat.Point) (s t : ℚ≥0),
    (∀ j < R, (g j).Pos ∧ g j .slow = 1 ∧ (r j).e none = 0 ∧ (r j).Has (g j + Dir.two.by t + Dir.one.by s)) →
    ∃ (E' : Lat.Stage F) (c : Lat.Copy E E') (k : ℕ) (w : Fin k → ℝ) (χ : Fin k → 𝓢.Ψ), 𝓢.IsMean ψ w χ ∧ ∀ j < R, letI c := (c.pow ν').pow ν
      Site.Obeys ⟨p.copy c, L, relations ((r j).copy c) s t, g j⟩ M q₂ (E'.natural ν ν') w (τ₁ ∘ χ) (t₂ ψ) (τ₂ ψ) β

variable (F) in
def HasDepth (𝓢 : Profiles) (τ₁ t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H) (β : ℝ) (q : ℕ) (C ε : ℝ) (q₂ : ℕ) : Prop := side d (F.r₁ + F.r₂ + 5) 0 + (F.r₁ + F.r₂ + 5) < q₂ ∧
  ∃ δ > 0, ∀ ζ > 0, ∃ c, ∃ q' > 0, ∃ η > 0, ∀ l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)), ∀ ψ, Suffice ⟨q, C, ε, δ, ζ, c, q' * q₂ * q, η, l⟩ q₂ F 𝓢 τ₁ t₂ τ₂ β ψ

variable (F) in
def HasPieces (𝓢 : Profiles) (τ₁ t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H) (β : ℝ) (q : ℕ) (C ε : ℝ) : Prop := ∃ᶠ q₂ in atTop, HasDepth F 𝓢 τ₁ t₂ τ₂ β q C ε q₂

end FormsAsCovers.Summit.Products.Generic

namespace FormsAsCovers.Summit.Products.Lat

export Generic (HasDepth HasPieces)

end FormsAsCovers.Summit.Products.Lat
