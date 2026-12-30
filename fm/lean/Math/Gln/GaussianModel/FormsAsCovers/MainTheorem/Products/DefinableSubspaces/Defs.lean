import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SharedUnits

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Stage

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F}

structure Bridge (𝒟 : Family W) (R : ℕ) (e : Point) where
  G : W.Sub
  π : Bool → W.Endo 0
  γ : Fin (R + 1) → W.Endo e
  op_π (c : Bool) : 𝒟.Op (π c)
  op_γ (i : Fin (R + 1)) : 𝒟.Op (γ i)
  split (c : Bool) (I : W.Part) : I ≤ (π c).map I ⊔ (π !c).map I
  other (c : Bool) (I : W.Part) : (π c).map I ≤ I ⊔ (π !c).map I
  orth (c : Bool) (g : Point) (I : W.Part) : Sits g ((π c).map ((π !c).map I)) ⊥
  x : W.Scalar e
  fixed : x.IsFixed
  first (I : W.Part) : (γ 0).map I = x.endo.map I
  separate (c : Bool) {g : Point} {I : W.Part} : 𝒟.Def g I → ∀ t, exc (g + t + e + e) (x.endo.map (x.endo.map ((π c).map (span t I))))
    (span e (⨆ i, (γ i).map (span t I))) = 0

namespace Bridge

variable {𝒟 : Family W} {R : ℕ} {e : Point} (b : Bridge 𝒟 R e)

def roof : W.Part := .principal b.G ⊔ 𝒟.bot

def moved (I : W.Part) : W.Part := (⨆ i, (b.γ i).map I) ⊔ 𝒟.bot

structure Respects (g : Point) (I : W.Part) (η : ℝ) : Prop where
  isDef : 𝒟.Def g b.roof
  port (c : Bool) : exc g ((b.π c).map I) I ≤ η
  move : exc (g + e) (b.moved I) (b.x.endo.map I ⊔ 𝒟.bot) ≤ η
  fills (c : Bool) : exc g ((b.π c).map I) ((b.π c).map (b.roof ⊓ I) ⊔ 𝒟.bot) ≤ η
  graph (c : Bool) : exc (g + e) (b.moved b.roof ⊓ (b.π c).comap 𝒟.bot) 𝒟.bot ≤ η
  later (c : Bool) {u : ℚ≥0} : R * u ≤ e .fast → exc (g + e + Dir.fast.by u) (𝒟.span (Dir.fast.by u) (b.moved b.roof) ⊓ (b.π c).comap 𝒟.bot) 𝒟.bot ≤ η

end Bridge

structure Family.Steady (𝒟 : Family W) (g : Point) (I B : W.Part) (v : ℚ≥0) (η : ℝ) : Prop where
  onto {t : ℚ≥0} (z : W.Scalar (Dir.fast.by t)) : t ≤ v → z.IsFixed → exc (g + Dir.fast.by t) (𝒟.span (Dir.fast.by t) I) (z.endo.map I ⊔ 𝒟.bot) ≤ η
  into {t : ℚ≥0} (z : W.Scalar (Dir.fast.by t)) : t ≤ v → z.IsFixed → exc g (B ⊓ z.endo.comap (𝒟.span (Dir.fast.by t) I)) I ≤ η

def Family.HasSmallDefect (𝒟 : Family W) (g : Point) (I : W.Part) : Prop :=
  ∀ τ > 0, ∃ v > 0, ∀ t ≤ v, exc (g + Dir.fast.by t) (𝒟.span (Dir.fast.by t) I) 𝒟.bot ≤ exc g I 𝒟.bot + τ

def IsFlat (e : Point) : Prop := ∀ i, i ≠ .one → i ≠ .two → e i = 0

def Family.Trims (𝒟 : Family W) : Prop := ∀ {g : Point} {Y : ℕ → W.Part}, Monotone Y → (∀ j, 𝒟.Def g (Y j)) → ∀ (k : ℕ) (s : Finset Point), ∀ ζ > 0,
  ∃ Z ≤ Y, Monotone Z ∧ (∀ j, 𝒟.Def g (Z j) ∧ 𝒟.HasSmallDefect g (Z j) ∧ ∀ e, e .slow = 0 → 𝒟.HasSmallDefect (g + e) (𝒟.span e (Z j))) ∧
    ∀ j ≤ k, exc g (Y j) (Z j) ≤ ζ ∧ ∀ e ∈ s, exc (g + e) (𝒟.span e (Y j)) (𝒟.span e (Z j)) ≤ ζ

def Copy.IsThin {E D : Stage F} (_ : Copy E D) : Prop := ∀ᶠ n in F.𝒰, ∀ ⦃a v : Deg H⦄ ⦃r δ : ℝ⦄, IsConvex a.1 → IsConvex v.1 → 0 < δ →
  Model.Over.Kernels (E.M n) a (v + δ • (convex P).polar H) (r * E.unit n) → Model.Over.Kernels (D.M n) a v (r * D.unit n)

variable (F) in
def HasBridges (K : Rounding F.first) (K' : Rounding F.second) (like : ∀ {E D : Stage F}, Copy E D → Prop)
    (formal : ∀ {D : Stage F}, Point → ∀ {R e}, Bridge (K.both K' D) R e → Prop) : Prop :=
  ∀ (E : Stage F) (κ : Type) [Fintype κ] (g : κ → Point) (I : κ → Part (K.on (K'.on E))), (∀ k, (K.both K' E).Def (g k) (I k)) → (∀ k, (K.both K' E).HasSmallDefect (g k) (I k)) →
    (∀ k l i, i ≠ .one → i ≠ .two → g k i = g l i) → ∀ η > 0, ∃ R ≥ 3, ∀ τ > 0, ∃ u₀ > 0, ∀ u : ℚ≥0, 0 < u → u ≤ u₀ →
      ∃ (D : Stage F) (c : Copy E D) (b : Bridge (K.both K' D) R (Dir.fast.by (R * u))), like c ∧ ∀ k, letI J := (c.both K K').map (g k) (I k)
        formal (g k) b ∧ Sits (g k + Dir.fast.by (R * u)) (b.moved J) ((K.both K' D).span (Dir.fast.by (R * u)) J) ∧
        b.Respects (g k) J η ∧ (K.both K' D).Steady (g k) J ((c.both K K').map (g k) ⊤) (4 * R * u) τ ∧ ∀ t ≤ 3 * R * u,
          exc (g k + Dir.fast.by (R * u + t)) (span (Dir.fast.by t) (b.moved J)) ((K.both K' D).span (Dir.fast.by (R * u + t)) J) ≤ τ

end FormsAsCovers.Summit.Products.Lat
