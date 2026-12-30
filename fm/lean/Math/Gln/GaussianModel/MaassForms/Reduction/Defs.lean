import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

namespace Maass.Reduction
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Pointwise
noncomputable section

variable {F k : Lin} [Tensor F] [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type}

def Onto (ρ : Point F k) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (Y : k.Sub ι), ∃ X, ρ X = Y

def HasLattices (C : Curve F G P) : Prop := ∀ T ∈ C.frames, ∀ (T' : Frame F G P) (Q : F.Sub Unit) (Θ : F.Sub (Unit ⊕ Unit)),
  0 < T.width → T'.width = T.width → On T.sitesᶜ Q → GraphIso Θ ⊥ (T.K 0 ⊓ Q) ⊥ (T'.K 0) →
    (∀ E, T'.K E = Θ.relImage (T.K E ⊓ Q)) → T' ∈ C.frames

structure Conjugate (σ : SitedFieldEmbedding F F) (τ : P → P) (q : ℝ) (T T' : Frame F G P) : Prop where
  width : T'.width = q * T.width
  unit : T'.unit = T.unit / q
  sites : T'.sites = T.sites
  K_about (ψ : Profile G) (x) : T'.K ((q • ψ).about (τ x)) = σ (T.K (ψ.about x))

structure Scaling (C : Curve F G P) (q : ℝ) where
  σ : SitedFieldEmbedding F F
  surjective : σ.Surjective
  τ : P ≃ P
  τ_smul (g : G) (x) : τ (g • x) = g • τ x
  up {T} : T ∈ C.frames → ∃ T' ∈ C.frames, Conjugate σ τ q T T'
  down {T'} : T' ∈ C.frames → ∃ T ∈ C.frames, Conjugate σ τ q T T'

def Induces (ρ : Point F k) (σ : SitedFieldEmbedding F F) (σ' : SitedFieldEmbedding k k) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι), ρ (σ X) = σ' (ρ X)

def Separated (ρ : Point F k) (𝓕 : Set (Frame F G P)) (R : Set (P × P)) : Prop :=
  ∃ s : Finset (Frame F G P × Profile G), (∀ t ∈ s, t.1 ∈ 𝓕) ∧
    ∃ δ > 0, ∀ p ∈ R, ∃ t ∈ s, δ ≤ dist (ρ (t.1.K (t.2.about p.1))) (ρ (t.1.K (t.2.about p.2)))

def StayApart (ρ : Point F k) (𝓕 : Set (Frame F G P)) : Prop := ∀ V ∈ 𝓝 (1 : G), Separated ρ 𝓕 {p | ∃ u ∉ V, u • p.1 = p.2}

structure Good (ρ : Point F k) (C : Curve F G P) : Prop where
  onto : Onto ρ
  full : C.IsFull
  scaling : ∃ q > 1, ∃ (s : Scaling C q) (σ' : SitedFieldEmbedding k k), Induces ρ s.σ σ'
  apart : StayApart ρ C.frames

theorem Good.lattices [Complete F] [IsRich F] {ρ : Point F k} {C : Curve F G P} (h : Good ρ C) : HasLattices C :=
  fun T m T' _ _ _ w o i e => h.full T m T' (.of_iso w o i e)

def IsCluster (R : Set (P × P)) (ψ : ι → Profile G) (x : ι → P) : Prop :=
  Pairwise fun a b => ∀ u u', 0 < ψ a u → 0 < ψ b u' → (u • x a, u' • x b) ∈ R

def cut [Finite ι] (ρ : Point F k) (T : Frame F G P) (X : F.Sub Unit) (ψ : ι → Profile G) (x : ι → P) : k.Sub Unit :=
  ρ X ⊓ inter fun a => ρ (X ⊓ T.K ((ψ a).about (x a)))

def Interpolates [Fintype ι] (ρ : Point F k) (T : Frame F G P) (δ : ℝ) (ψ : ι → Profile G) (x : ι → P) : Prop :=
  rk (cut ρ T (T.K 0) ψ x) ≤ T.unit * (max (T.width - ∑ a, (ψ a).mass) 0 + δ)

structure Shape (γ : Profile G) where
  Cell : Type
  Piece : Type
  [cells : Fintype Cell]
  [pieces : Fintype Piece]
  share : Piece → ℝ
  zeros : Piece → Cell → Profile G
  profile : Cell → Profile G
  share_nonneg (j) : 0 ≤ share j
  profile_le (a) : ∃ φ : Piece → Profile G, (∀ j, Margin γ (φ j) (zeros j a)) ∧ profile a ≤ ∑ j, share j • φ j

attribute [instance] Shape.cells Shape.pieces

namespace Shape
variable {γ : Profile G} (S : Shape γ) (ρ : Point F k) (T : Frame F G P) (X : F.Sub Unit)

def mass : ℝ := ∑ a, (S.profile a).mass

def HasUnit (x : S.Cell → P) (y : P) : Prop := ∃ Z : S.Piece → k.Sub Unit,
  (∀ j, Z j ≤ cut ρ T X (S.zeros j) x ∧ rk (Z j) = S.share j * (T.unit * γ.mass)) ∧
    exc (Finset.univ.sup Z) (ρ (X ⊓ T.K (γ.about y))) = ∑ j, rk (Z j)

end Shape

structure Successive {γ : Profile G} {n : ℕ} (ρ : Point F k) (T : Frame F G P) (X : F.Sub Unit) (R : Set (P × P))
    (S : Fin n → Shape γ) (x : ∀ i, (S i).Cell → P) : Prop where
  cluster (i) : IsCluster R (S i).profile (x i)
  unit {i j} : i < j → ∀ a u, 0 < (S j).profile a u → (S i).HasUnit ρ T X (x i) (u • x j a)

class Remainders : Prop where
  frame (G : HaarGroup) (c : ℝ) {w ε : ℝ} : 0 < w → 0 < ε → ∀ᶠ γ in thin G,
    ∀ {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P] [IsCancelSMul G P]
      {ρ : Point F k} {C : Curve F G P} {T R} {𝓢 : Set (Shape γ)}, Onto ρ → HasLattices C → C.bound ≤ c → T ∈ C.frames → T.width = w →
      Separated ρ C.frames R → 𝓢.Finite → ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in atTop,
        ∃ T' ∈ C.frames, ∃ X ≤ T'.K 0, T'.width = n * t * w ∧
          ∀ (S : Fin n → Shape γ) (x), (∀ i, S i ∈ 𝓢) → Successive ρ T (T.K 0) R S x →
            rk (cut ρ T' X (fun a : Σ i, (S i).Cell => t • (S a.1).profile a.2) fun a => x a.1 a.2) +
              T'.unit * (t * ∑ i, (S i).mass - ε * T'.width) ≤ rk X
  mass_le {G : HaarGroup} {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P]
    [IsCancelSMul G P] {ρ : Point F k} {C : Curve F G P} {T X R} {γ : Profile G} {S : Shape γ} : Onto ρ → T ∈ C.frames → 0 < T.width → X ≤ T.K 0 →
      Separated ρ C.frames R → (∀ n, ∃ x, Successive ρ T X R (fun _ : Fin n => S) x) → γ.mass * S.mass ≤ γ.mass * T.width + C.bound * ∫ g, γ g ^ 2

variable (G) in
def Rigid : Prop := ∃ V ∈ 𝓝 (1 : G), ∀ H : Subgroup G, IsClosed (H : Set G) → V * (H : Set G) = .univ → H = ⊤

def OneGeneric (ρ : Point F k) (C : Curve F G P) : Prop := ∀ (ι : Type) [Finite ι] (ψ : ι → Profile G), ∀ ε > 0, ∃ (N : ℕ) (K : Set G), IsCompact K ∧
  ∀ T : ι → Frame F G P, (∀ i, T i ∈ C.frames) → ∀ (X : ι → F.Sub Unit) (Y), ∃ a : ℝ, ∀ (x : P) (g : Fin N → G),
    Pairwise (fun m n => g m * (g n)⁻¹ ∉ K) → ∃ n, |exc (pi fun i => ρ (X i ⊓ (T i).K ((ψ i).about (g n • x)))) Y - a| ≤ ε

def Resolves (ρ : Point F k) (C : Curve F G P) (T : Frame F G P) (ψ : Profile G) : Prop := ∃ δ > 0, ∀ (R) (x x' : P), Separated ρ C.frames R →
  ∀ᶠ g : G × G in cocompact G ×ˢ cocompact G, IsCluster R ![ψ, ψ] ![g.1 • x, g.2 • x'] →
    δ ≤ dist (ρ (T.K (ψ.about (g.1 • x)))) (ρ (T.K (ψ.about (g.2 • x'))))

class GenericPoint : Prop where
  out {G : HaarGroup} (c : ℝ) : Rigid G → ∃ ψ γ : Profile G, ∃ δ > 0, ∃ w > 0,
    ∀ {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P] [IsCancelSMul G P]
      {ρ : Point F k} {C : Curve F G P} {T}, Good ρ C → C.bound ≤ c → T ∈ C.frames → T.width = w →
      (∀ᶠ u in cocompact G, ∀ x, Interpolates ρ T δ ![ψ, γ] ![x, u • x]) → OneGeneric ρ C ∧ Resolves ρ C T ψ

structure Faithful (ρ : Point F k) (C : Curve F G P) (T : Frame F G P) : Prop where
  mem : T ∈ C.frames
  interpolates {ι : Type} [Fintype ι] (ψ : ι → Profile G) (x : ι → P) {R} {δ : ℝ} : Separated ρ C.frames R → 0 < δ →
    ∀ᶠ g : ι → G in .pi fun _ => cocompact G, IsCluster R ψ (g • x) → Interpolates ρ T δ ψ (g • x)

def HasLimits {𝒰 : Ultrafilter ℕ} (C : Curve F G P) (C' : Curve (FieldUltrapower 𝒰 F) G P) : Prop :=
  ∀ (T : ℕ → Frame F G P) (w : ℝ), 0 < w → (∀ n, T n ∈ C.frames ∧ (T n).width = w ∧ (T n).K 0 = ⊤) →
    ∃ T' ∈ C'.frames, T'.width = w ∧ ∀ E, T'.K E = ulim 𝒰 fun n => (T n).K E

def Langton (ρ : Point F k) (S : Set (F.Sub Unit)) : Prop :=
  ∀ (A J : Type) [Fintype A] [Fintype J] (T : F.Sub Unit) (K : A → J → F.Sub Unit), (∀ a j, K a j ∈ S) →
    (∀ a, Finset.univ.sup (K a) = T ∧ ∑ j, rk (K a j) = rk T) → ∀ η > 0, ∃ Θ : F.Sub (Unit ⊕ Unit), IsPacking Θ ∧
      ∀ X ≤ ρ (turn Θ T), Fintype.card A * (rk T - rk X - η) ≤ ∑ a, ∑ j, exc (ρ (turn Θ (K a j))) X

class FaithfulLattices : Prop where
  out {G : HaarGroup} {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P]
    [IsCancelSMul G P] {ρ : Point F k} {C : Curve F G P} {T} (x : P) {𝒰 : Ultrafilter ℕ} {C' : Curve (FieldUltrapower 𝒰 F) G P} :
      ↑𝒰 ≤ (atTop : Filter ℕ) → Good ρ C → C.IsFull → OneGeneric ρ C → T ∈ C.frames → 1 ≤ T.width → Langton ρ (.range fun ψ : Profile G => T.K (ψ.about x)) →
        HasLimits C C' → Good (ρ.upow 𝒰) C' → OneGeneric (ρ.upow 𝒰) C' → ∀ w > 0, ∃ T', Faithful (ρ.upow 𝒰) C' T' ∧ T'.width = w

variable (G) in
def IsFar (𝒰 : Ultrafilter ℕ) (x : ℕ → P) : Prop := ∃ (y : P) (g : ℕ → G), Tendsto g 𝒰 (cocompact G) ∧ ∀ᶠ n in 𝒰, x n = g n • y

structure Reduced (ρ : Point F k) (C : Curve F G P) (𝒰 : Ultrafilter ℕ) where
  Q : Type
  [action : MulAction G Q]
  [points : Points G Q]
  [free : IsCancelSMul G Q]
  curve : Curve (FieldUltrapower 𝒰 k) G Q
  pt : (ℕ → P) → Q
  frame : Frame F G P → Frame (FieldUltrapower 𝒰 k) G Q
  le_atTop : ↑𝒰 ≤ (atTop : Filter ℕ)
  bound_eq : curve.bound = C.bound
  nhd_eq : curve.nhd = C.nhd
  exists_far (y) : ∃ x, IsFar G 𝒰 x ∧ pt x = y
  pt_smul (g : G) {x} : IsFar G 𝒰 x → pt (fun n => g • x n) = g • pt x
  pt_eq_iff {x y} : IsFar G 𝒰 x → IsFar G 𝒰 y → (pt x = pt y ↔ ∀ T ∈ C.frames, ∀ ψ : Profile G,
    (ulim 𝒰 fun n => ρ (T.K (ψ.about (x n)))) = ulim 𝒰 fun n => ρ (T.K (ψ.about (y n))))
  exists_faithful : ∀ w > 0, ∃ T, Faithful ρ C T ∧ T.width = w
  mem {T} : Faithful ρ C T → frame T ∈ curve.frames
  width_eq {T} : Faithful ρ C T → (frame T).width = T.width
  unit_eq {T} : Faithful ρ C T → (frame T).unit = T.unit
  sites_eq {T} : Faithful ρ C T → (frame T).sites = T.sites
  K_sum {T} {ι : Type} [Fintype ι] (ψ : ι → Profile G) {x : ι → ℕ → P} : Faithful ρ C T → (∀ a, IsFar G 𝒰 (x a)) →
    (frame T).K (∑ a, (ψ a).about (pt (x a))) = ulim 𝒰 fun n => ρ (T.K (∑ a, (ψ a).about (x a n)))

attribute [instance] Reduced.action Reduced.points Reduced.free

class ReducedCurves : Prop where
  out {G : HaarGroup} {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P]
    [IsCancelSMul G P] {ρ : Point F k} {C : Curve F G P} {𝒰 : Ultrafilter ℕ} : ↑𝒰 ≤ (atTop : Filter ℕ) → Good ρ C →
      (∀ w > 0, ∃ T, Faithful ρ C T ∧ T.width = w) → Nonempty (Reduced ρ C 𝒰)
  near {G : HaarGroup} (c : ℝ) {V : Set G} {ι : Type} [Fintype ι] (ψ : ι → Profile G) {w ε : ℝ} : V ∈ 𝓝 1 → 0 < w → 0 < ε →
    ∃ (m : ℕ) (n : Fin m → ℕ) (φ : ∀ i, Fin (n i) → Profile G), (∀ i, Pairwise fun a b => Disjoint (tsupport (φ i a)) (tsupport (φ i b))) ∧ ∃ δ > 0,
    ∀ {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P] [IsCancelSMul G P]
      {ρ : Point F k} {C : Curve F G P} {T}, Good ρ C → C.bound = c → C.nhd = V → (∀ w > 0, ∃ T, Faithful ρ C T ∧ T.width = w) → T ∈ C.frames →
      T.width = w → (∀ i x, Interpolates ρ T δ (φ i) fun _ => x) → ∃ T', Faithful ρ C T' ∧ T'.width = w ∧ T'.K 0 = T.K 0 ∧
        ∀ (s : Finset ι) (x : ι → P), dist (T.K (∑ a ∈ s, (ψ a).about (x a))) (T'.K (∑ a ∈ s, (ψ a).about (x a))) ≤ ε

structure Hecke (C : Curve F G P) (p : ℕ) where
  nb : P → Fin (p + 1) → P
  neighbourSmul (g : G) (x i) : nb (g • x) i = g • nb x i
  symm (x y) : Nat.card {i // nb x i = y} = Nat.card {i // nb y i = x}
  exists_diagonal {T T'} (ψ : Profile G) : T ∈ C.frames → T' ∈ C.frames → Disjoint T.sites T'.sites → 0 < T.width → 0 < T'.width →
    ∃ D, exc (T.K 0 ⊓ T'.K 0) D ≤ T.unit * T'.unit * (p + 1) * (ψ.mass * (T.width + T'.width) + C.bound * ∫ g, ψ g ^ 2) ∧
      ∀ A B : Divisor G P, (∀ y x, 0 < A y → 0 < B x → A y + B x ≤ ∑ i, ψ.about (nb x i) y) → D ≤ T.box T' A B

def rational (ρ : Point F k) {C : Curve F G P} {q : ℝ} (s : Scaling C q) : Set (Frame F G P) := {T ∈ C.frames | ∀ E, ρ (s.σ (T.K E)) = ρ (T.K E)}

structure Reduced.Frobenius {ρ : Point F k} {C : Curve F G P} {𝒰 : Ultrafilter ℕ} {p : ℕ} (r : Reduced ρ C 𝒰) (s : Scaling C p) (h : Hecke C p)
    extends Scaling r.curve p where
  σ_eq : σ = .id _
  τ_pt {x} : IsFar G 𝒰 x → τ (r.pt x) = r.pt fun n => s.τ (x n)
  neighbours {x} : IsFar G 𝒰 x → ∃ j, ∀ i, r.pt (fun n => h.nb (x n) i) = if i = j then τ.symm (r.pt x) else τ (r.pt x)
  eq_zero {n : ℤ} {g : G} {y} : (τ ^ n) y = g • y → n = 0

class EichlerShimura : Prop where
  out {G : HaarGroup} {F k : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor k] [Complete k] [IsRich k] {P : Type} [MulAction G P] [Points G P]
    [IsCancelSMul G P] [(𝓝[≠] (1 : G)).NeBot] {ρ : Point F k} {C : Curve F G P} {𝒰 : Ultrafilter ℕ} {p : ℕ} (s : Scaling C p) (h : Hecke C p) {σ' T ψ} :
      1 < p → Reduced ρ C 𝒰 → Good ρ C → Induces ρ s.σ σ' → StayApart ρ (rational ρ s) → T ∈ rational ρ s → Resolves ρ C T ψ →
        (∀ x, ∃ e : Equiv.Perm (Fin (p + 1)), ∀ i, h.nb (s.τ x) i = s.τ (h.nb x (e i))) → (∃ x i, h.nb x i = s.τ x) →
          ∃ r : Reduced ρ C 𝒰, Nonempty (r.Frobenius s h)

end
end Maass.Reduction
