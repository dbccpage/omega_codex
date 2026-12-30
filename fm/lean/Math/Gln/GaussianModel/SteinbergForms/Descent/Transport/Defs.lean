import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Basic

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op Products)

variable {k K F : Lin} [Tensor k] [Tensor K] [Tensor F] {W : Type}

def plain (i : SitedFieldEmbedding k F) (Q : Class k) (P : Set Site) : Class F :=
  sInf {R | R.Closed ∧ (On P : Class F) ≤ R ∧ ∀ (ι : Type) [Finite ι] (X : k.Sub ι), Q X → R (i X)}

namespace Transport

variable (F K) in
structure Tracking (l : Filter W) where
  rel {ι : Type} [Finite ι] : F.Sub ι → (W → K.Sub ι) → Prop
  top {ι : Type} [Finite ι] : rel (ι := ι) ⊤ fun _ => ⊤
  inf {ι : Type} [Finite ι] {X Y : F.Sub ι} {x y} : rel X x → rel Y y → rel (X ⊓ Y) fun w => x w ⊓ y w
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X x} : rel X x → rel (X.map f) fun w => (x w).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X x} : rel X x → rel (X.comap f) fun w => (x w).comap f
  rk {ι : Type} [Finite ι] {X : F.Sub ι} {x} : rel X x → Tendsto (fun w => rk (x w)) l (𝓝 (rk X))
  near {ι : Type} [Finite ι] {X : F.Sub ι} {x : W → K.Sub ι} : (∀ ε > 0, ∃ Y y, rel Y y ∧ dist X Y ≤ ε ∧ ∀ᶠ w in l, dist (x w) (y w) ≤ ε) → rel X x
  unbounded : ∃ N : W → ℕ, Tendsto N l atTop

structure Stage (B : K.Sub Unit) (S Z : Set Site) where
  sites : Set Site
  err : ℝ
  q : ℕ
  (T Γ : ℕ → K.Sub Unit)
  (cell source value : K.Sub Unit)
  rem : Bool → Op K
  countable : sites.Countable
  disjoint : Disjoint sites Z
  on_T (j) : On sites (T j)
  on_Γ (j) : On (sites ∪ S) (Γ j)
  on_cell : On sites cell
  on_source : On sites source
  on_value : On (S ∪ (sites ∪ Z)ᶜ) value
  on_rem (b) : On Zᶜ (rem b).graph
  pos : 0 < rk cell
  T_mono : Monotone T
  Γ_mono : Monotone Γ
  T_le (j) : T j ≤ T q
  T_zero : T 0 = ⊥
  Γ_inf (j) : Γ j ⊓ T (j - 1) = Γ (j - 1)
  Γ_sup (j) : T (j - 1) ⊔ Γ j = T (j - 1) ⊔ T j ⊓ B
  range_le (b) : (rem b).range ≤ cell
  source_le : source ≤ T q
  rk_source : rk source ≤ rk cell
  onto : (1 - err) * rk cell ≤ rk ((rem true - rem false).graph.relImage source)
  exc_le : exc ((rem true - rem false).graph.relImage (Γ q)) value ≤ err * rk cell

def shared (P : Set Site) : Filter (Set Site) where
  sets := {E | ∃ A ⊆ Pᶜ, A.Countable ∧ ∀ Z ⊇ A, Z ∈ E}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨A, s, c, h⟩ l => ⟨A, s, c, fun Z m => l (h Z m)⟩
  inter_sets := fun ⟨_, s, c, h⟩ ⟨_, t, d, k⟩ => ⟨_, Set.union_subset s t, c.union d, fun Z m => (Set.union_subset_iff.1 m).imp (h Z) (k Z)⟩

theorem shared_on {ι : Type} [Finite ι] {P : Set Site} {X : K.Sub ι} : On Pᶜ X → ∀ᶠ Z in shared P, On Z X := fun ⟨A, s, c, h⟩ => ⟨A, s, c, fun _ m => ⟨A, m, c, h⟩⟩

structure Mixing (i : SitedFieldEmbedding k K) (e : SitedFieldEmbedding K F) (B : K.Sub Unit) (S P : Set Site) where
  W : Type
  l : Filter W
  [neBot : l.NeBot]
  track : Tracking K F l
  Z : W → Set Site
  stage (w) : Stage B S (Z w)
  large : Tendsto Z l (shared P)
  err : Tendsto (fun w => (stage w).err) l (𝓝 0)
  dom {ι : Type} [Finite ι] (X : F.Sub ι) : ∃ x, track.rel X x
  value : track.rel (e B) fun w => (stage w).value
  const {ι : Type} [Finite ι] {X : k.Sub ι} : On Pᶜ X → track.rel (e (i X)) fun _ => i X
  priv {ι : Type} [Finite ι] {X : F.Sub ι} (b) : On P X → ∃ x, track.rel X x ∧
    ∀ w, On ((stage w).sites ∪ Z w)ᶜ (x w) ∧ ∀ v ∈ x w, (fun a => (stage w).rem b (v a)) ∈ x w

def Mixes (i : SitedFieldEmbedding k K) (e : SitedFieldEmbedding K F) (B : K.Sub Unit) : Prop :=
  ∀ ⦃S P : Set Site⦄, On S B → S.Countable → P.Countable → P.Infinite → Disjoint P S → Nonempty (Mixing i e B S P)

end Transport

structure Transports (e : SitedFieldEmbedding K F) where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  [products : Products k]
  const : SitedFieldEmbedding k K
  plain {ι : Type} [Finite ι] {P : Set Site} {X : K.Sub ι} : P.Countable → P.Infinite → On Pᶜ X → plain (e.comp const) (On Pᶜ) P (e X)
  pad {ι : Type} [Finite ι] (X : K.Sub ι) {ε : ℝ} : 0 < ε → ∃ B Γ, rk B < 1 ∧ Indep X B ∧
    dist (const Γ ⊔ B.pow ι) (X ⊔ B.pow ι) ≤ ε * (1 - rk B) ∧ ∀ g, Transport.Mixes const e (perm g B)

attribute [instance] Transports.tensor Transports.complete Transports.rich Transports.products Transport.Mixing.neBot

end SteinbergForms.Descent
