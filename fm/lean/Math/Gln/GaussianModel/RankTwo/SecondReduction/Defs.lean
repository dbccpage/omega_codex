import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FlatLattices
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.RandomMarkedPoint
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Retraction
import Gln.GaussianModel.RankTwo.Leaf.Columns.Defs
import Gln.GaussianModel.RankTwo.Points.Rows.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology MeasureTheory Finset
open Lattices (G)
open Frames (Flat Mostly)
open Leaf (Marked)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

def DegreeLe (O : Sys Ω) (i : Fin 2) (d : ℝ) : Prop := ∀ Λ ≥ 0, (S.height i).tilt O Λ ≤ d

structure Piece where
  α : Type
  [fintype : Fintype α]
  copy : α → Equiv.Perm Site
  member : α → Member
  apart : Pairwise fun a b => Disjoint (copy a '' S.sites) (copy b '' S.sites)
  (C C' : S.const.lin.Sub Unit)
  le : C' ≤ C
  on_C : On (⋃ a, copy a '' S.sites) C
  on_C' : On (⋃ a, copy a '' S.sites) C'

attribute [instance] Piece.fintype

variable {S} (Y : Coordinate W) (F : Far W) (f : SitedFieldEmbedding S.const.lin F.K)

def Piece.sys (N : Piece S) : Sys Ω := Maass.sys (S.const.incl N.C) ((univ.sup fun a => perm (N.copy a) (S.member (N.member a))) ⊔ S.const.incl N.C')

def Piece.kernel (N : Piece S) (z : F.Pt) : F.K.Sub Unit := Dense.plain F Y.toRules N.copy N.member z ⊔ f N.C'

def _root_.RankTwoForms.Leaf.Marked.leafShare {E : Lin} [Tensor E] {𝒜 : Leaf.Line τ E} {𝓛 : Leaf 𝒜} (X : Marked 𝓛) (Z : E.Sub Unit) (g : G) : ℝ :=
  limUnder Leaf.generic fun z => exc Z (X.fn g z)

variable (S) in
structure Leaves where
  (E 𝔽 : Lin)
  [tensor : Tensor E]
  [tensor' : Tensor 𝔽]
  [complete : Complete E]
  [complete' : Complete 𝔽]
  [rich : IsRich E]
  [isRich_field₂ : IsRich 𝔽]
  up : SitedFieldEmbedding E F.K.Res
  down : SitedFieldEmbedding E 𝔽
  line : Leaf.Line τ 𝔽
  leaf : Leaf line
  frame : Frame W (.N τ)
  sites_frame : frame.sites = line.sites
  known : SubField L
  honest : PartialFieldEmb known E
  up_eq_red_lim_const {ι : Type} [Finite ι] {X : L.Sub ι} : known X → up (honest X) = red (F.limit.lim fun _ => X)
  known_val (g s w) : known (Y.val ⟨g, s, w, 0⟩)
  known_polys (v) : known (frame.polys Unit v)
  known_kernel (α ε) : known (frame.kernel Unit 1 α ε)
  Has : Sys Ω → (F.Pt → F.K.Sub Unit) → Marked leaf → Prop
  copy {O A X} (σ h) : Has O A X → Has O (fun z => perm σ (A z)) (X.copy σ h)
  mul {O O' A A' X X'} (d) : Has O A X → Has O' A' X' → Has (O * O') (fun z => A z ⊔ A' z) (X.mul X' d)
  on_kernel {O A X} : Has O A X → ∀ z, On X.sites (A z)
  member : Member → Marked leaf
  has_member (m) : Has (S.sys m) (F.value Y.toRules · m) (member m)
  sites_member (m) : (member m).sites = Y.sites
  r_member (m g) : (member m).r g = 1 / 2
  degree_member (m) : (member m).HasDegree (m.scale 0)
  dist_member {m m' ω} : (∀ᶠ p in cofinite, ∀ z, dist (Y.member (far p z) m) (Y.member (far p z) m') ≤ ω) →
    ∀ g z, dist ((member m).fn g z) ((member m').fn g z) ≤ ω
  steady (m : Member) (n : ℕ) : ∀ ε > 0, ∀ᶠ s in atTop, Mostly ε fun g =>
    dist ((member (m * .of 1 s)).jet g n) ((down (honest (Y.member ⟨g, 1, 1, 0⟩ (m * .of 1 s).mirror))).pow _)
  share {O A X} : Has O A X → ∀ Z, ∀ ε > 0, Mostly ε fun g => |X.leafShare (down Z) g - F.gauss.share (red <| A ·) (up Z)|
  hull {O A X} : Has O A X → ∀ (𝒰 : Ultrafilter ℝ) (𝒱 : Ultrafilter Leaf.Pt), (𝒰 : Filter ℝ) ≤ atTop → ↑𝒱 ≤ Leaf.generic → ∀ Z, ∀ Λ ≥ 0,
    ((Congruence.Rows.mean 𝒰).prod (ultrafilterLimitMean 𝒱)).hull Λ (down Z) (fun z => X.fn z.1 z.2) = F.gauss.hull Λ (up Z) (red <| A ·)
  minimiser {O A X} : Has O A X → ∀ Z, ∀ Λ ≥ 0, ∀ ε > 0, ∃ J ≤ Z, exc Z J + Λ * F.gauss.share (red <| A ·) (up J) ≤ F.gauss.hull Λ (up Z) (red <| A ·) + ε
  swaps {O A X} {ι : Type} [Finite ι] : Has O A X → ∀ (Z : E.Sub ι) g, ∀ ε > 0, ∃ Θ, IsPacking Θ ∧ dist (turn Θ Z) (perm g Z) < ε ∧
    ∀ z, dist (turn (up Θ) (red (A z))) (perm g (red (A z))) < ε

attribute [instance] Leaves.tensor Leaves.tensor' Leaves.complete Leaves.complete' Leaves.rich Leaves.isRich_field₂

variable {Y F}

def Leaves.field (𝓜 : Leaves S Y F) : SubField F.K.Res :=
  sInf {D | ∀ (ι : Type) [Finite ι], (∀ Z : 𝓜.E.Sub ι, D (𝓜.up Z)) ∧ ∀ X : L.Sub ι, D (red (F.limit.lim fun _ => X))}

theorem Leaves.up_mem (𝓜 : Leaves S Y F) {ι : Type} [Finite ι] (Z : 𝓜.E.Sub ι) : 𝓜.field (𝓜.up Z) := SubField.sInf_apply.2 fun _ m => (m ι).1 Z

theorem Leaves.red_lim_const_mem_field (𝓜 : Leaves S Y F) {ι : Type} [Finite ι] (X : L.Sub ι) : 𝓜.field (red (F.limit.lim fun _ => X)) := SubField.sInf_apply.2 fun _ m => (m ι).2 X

structure Leaves.At (𝓜 : Leaves S Y F) (slack : ℝ → ℝ) (x : PrimePlace L) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  place : Leaf.Place 𝓜.leaf.toFunctions K
  p_eq : place.p = x.1
  point : Maass.PPoint 𝓜.field K
  world : Galois.Point L K
  point_up {ι : Type} [Finite ι] (Z : 𝓜.E.Sub ι) : point (𝓜.up Z) = place.emb (𝓜.down Z)
  point_old {ι : Type} [Finite ι] (X : L.Sub ι) : point (red (F.limit.lim fun _ => X)) = world X
  test_compatible {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : L.Sub ι) {θ} : 0 < θ → test θ m (world X) = testAt (power W x.1 1) x.2 θ m X
  point_act {a} : Entries Adm a → world (𝓜.frame.act a).graph = (place.polys.act a).graph
  share_le {O A X} : 𝓜.Has O A X → ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ R (s : Retraction 𝓜.field.incl R) J, Disjoint (𝓜.line.sites ∪ X.sites) R →
    On (𝓜.line.sites ∪ R)ᶜ J → Mostly ε fun g => exc ((point.through s J).pow _) (place.emb (X.jet g m)) / m - F.gauss.share (red <| A ·) J
  algebraic {O A X a b} : 𝓜.Has O A X → 0 < O.rank → DegreeLe S O 1 a → DegreeLe S O 0 b → ∀ η > 0,
    place.Algebraic X O.rank fun m => (1 + η) * a + slack η * (b + m)

attribute [instance] Leaves.At.tensor Leaves.At.valued

variable (S Y F) in
structure Model extends Leaves S Y F where
  rank {O A X} : Has O A X → F.gauss.share (red <| A ·) ⊤ = O.rank
  rich_field : toLeaves.field.Rich
  slack : ℝ → ℝ
  good : Set (PrimePlace L)
  typical_good : ∀ᶠ F' in typicalFar W, ∀ᶠ i in F'.𝒰, (F'.p i, F'.v i) ∈ good
  reduction (x : good) : toLeaves.At slack x
  liouville : ∀ᶠ F' in typicalFar W, ∀ x : F'.I → good, (∀ᶠ i in F'.𝒰, (x i).1 = (F'.p i, F'.v i)) → Leaf.Liouville (fun i => (reduction (x i)).place) F'.𝒰

variable (Y) in
structure Piece.HasFrames (N : Piece S) (𝓒 : Class (Data.lin F.K)) : Prop where
  plain : 𝓒 (lat (f N.C))
  twist {X : F.K.Mod Unit} (t) : 𝓒 X → 𝓒 (ValuedField.twist t X)
  complete {w : Weight F.Pt} {o : Lattices.Lat → ℝ} {X₀ X : F.K.Mod Unit} {b Λ ε : ℝ} : 𝓒 X₀ ∧ X₀ ≤ lat (f N.C) ∧ lat (f N.C) ≲ X₀ →
    w = F.w ∨ w = F.gauss ∧ o = (fun _ => b) → Measurable o → (∀ l, o l ∈ Set.Icc 0 b) → X ≤ X₀ → X₀ ≲ X → 0 ≤ Λ → 0 < ε →
    let Z := vanish X₀ (N.kernel Y F f) (o ∘ F.plane)
    ∃ M, 𝓒 M ∧ M ≤ X₀ ∧ X₀ ≲ M ∧ len M X + Λ * len X M ≤ len X₀ X + ε ∧ w.lenShare Z M ≤ (1 + Λ) * w.lenShare Z X + ε
  flat_points {ρ δ k γ θ : ℝ} : Flat F.w (N.kernel Y F f) (fun _ : Unit => ρ) δ k (fun _ => lat (f N.C)) → 0 < ρ → 0 < δ → 0 < k → γ ∈ Set.Ioc 0 1 → 0 < θ →
    ∃ M, 𝓒 M ∧ M ≤ lat (f N.C) ∧ lat (f N.C) ≲ M ∧ Flat F.w (N.kernel Y F f) (fun _ : Unit => (1 + γ) * ρ) (10 * δ / γ) θ fun _ => M
  flat {α : Type} [Fintype α] [Nonempty α] {X₀ : F.K.Mod Unit} {X : α → F.K.Mod Unit} {ρ : α → ℝ} {δ k γ η : ℝ} :
    𝓒 X₀ ∧ X₀ ≤ lat (f N.C) ∧ lat (f N.C) ≲ X₀ → (∀ a, 𝓒 (X a) ∧ X a ≤ X₀ ∧ X₀ ≲ X a) →
    Flat F.gauss (N.kernel Y F f) ρ δ k X → (∀ a, 0 < ρ a) → 0 < δ → 0 < k → γ ∈ Set.Ioc 0 1 → 0 < η →
    ∃ M : α → F.K.Mod Unit, (∀ a, 𝓒 (M a) ∧ M a ≤ X₀ ∧ X₀ ≲ M a ∧ len (M a) (X a) + len (ValuedField.twist k (X a)) (M a) ≤ η) ∧
      ∀ θ > 0, Flat F.gauss (N.kernel Y F f) (fun a => (1 + γ) * ρ a) (10 * δ / γ) θ M

structure Leaves.Basis (𝓜 : Leaves S Y F) (f : SitedFieldEmbedding S.const.lin F.K) (N : Piece S) {α : Type} [Fintype α] (M : α → F.K.Mod Unit) where
  φ : F.K.Map Unit Unit
  act : φ.act (ball 0) = univ.sup M
  X : Marked 𝓜.leaf
  has : 𝓜.Has N.sys (fun z => φ.preimage (N.kernel Y F f z)) X
  on_φ : On X.sites φ.graph
  degree {b} : 0 < N.sys.rank → DegreeLe S N.sys 0 b → X.HasDegree b
  leads : α → 𝓜.E.Sub Unit
  on_leads (a) : On X.sites (leads a)
  up_leads (a) : 𝓜.up (leads a) = fib (φ.submodulePreimage (M a))
  orders {b} {m : ℕ} {o : α → Lattices.Lat → ℝ} {δ : α → ℝ} {β : Type} [Finite β] (Z : β → α → 𝓜.E.Sub Unit) : 0 < N.sys.rank → DegreeLe S N.sys 0 b →
    (∀ a, Measurable (o a) ∧ (∀ Λ, o a Λ ∈ Set.Icc (0 : ℝ) m) ∧ F.w.lenShare (vanish (univ.sup M) (N.kernel Y F f) (o a ∘ F.plane)) (M a) ≤ δ a) →
    (∀ k a, On 𝓜.line.sitesᶜ (Z k a) ∧ Z k a ≤ leads a) → ∀ η > 0, ∃ n c, Leaf.Column.Tame n ∧ Leaf.Column.Tame c ∧ X.HasDegrees n ∧
      (∀ᶠ R in atTop, ∫ g, N.sys.rank * n g + c g ∂Congruence.Rows.marked R ≤ N.sys.rank * b + η) ∧
      ∀ k, Mostly (3 * ∑ a, δ a + η) fun g => X.shortOf (𝓜.down (univ.sup (Z k))) m g - c g -
        ∑ a, F.gauss.share (fun z => red (φ.preimage (N.kernel Y F f z))) (𝓜.up (Z k a)) * (m - o a g)

variable (Y F) in
def HasModels (𝓒 : Class (Data.lin F.K)) : Prop := ∀ {J α : Type} [Countable J] [Fintype α] [Nonempty α] (N : J → Piece S) (M : J → α → F.K.Mod Unit),
  (∀ j a, 𝓒 (M j a) ∧ M j a ≤ lat (f (N j).C) ∧ lat (f (N j).C) ≲ M j a) → ∃ 𝓜 : Model S Y F, ∀ j, Nonempty (𝓜.Basis f (N j) (M j))

class Reduces {Θ : Theta L} (Q : Square Θ) [Q.Crossings] (R : S.Realises Y) : Prop where
  out : ∃ᶠ F in typicalFar W, F.Principal ∧ Tendsto (fun i => (F.p i, F.v i)) F.𝒰 (most W.primes) ∧
    ∀ f, F.Embeds R f → ∃ 𝓒, (∀ N : Piece S, N.HasFrames Y f 𝓒) ∧ HasModels Y F f 𝓒

end RankTwoForms.Integers
