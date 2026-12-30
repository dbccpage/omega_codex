import Gln.GaussianModel.RankTwo.Lift.SmallCubes
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.RuzsaLengths

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Heights MeasureTheory Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

@[simps] def Form.space (F : Form 𝓛) (u : MainLog) : Space 𝓛.K 𝓛.Q.P := ⟨F.sites, 𝓛.emb u F.N, F.B u, F.rank⟩

structure Form.Is (F : Form 𝓛) (D : Sys (Fun E)) (s : Multiset Member) : Prop where
  valid : F.Valid
  eq : Maass.sys (Fun.const E F.N) F.A = D * Heights.prod S j s
  plain (u) : ∃ M, 𝓛.IsLattice u D M ∧ (F.space u).toSample₂ = M * 𝓛.plain u s

namespace Fixed

def mult (a : Fin 2 → ℝ) (i : Bool) : ℝ := bif i then (a 0 + 1) * (a 1 + 2) else (a 0 + 2) * (a 1 + 1)

variable (𝓛) in
def page (V : Set Lattices.Lat) (i : Bool) : Weight 𝓛.Q.P := 𝓛.Q.w.restrict {z | 𝓛.Q.plane z ∈ V ↔ i}

structure IsBaseProductFrame (V : Set Lattices.Lat) (ε θ : ℝ) (u : MainLog) (T O : Space 𝓛.K 𝓛.Q.P) (L : 𝓛.K.Mod Unit) (a : Fin 2 → ℝ) (s : Multiset Member)
    (X : Sys (Fun E)) (κ : ℝ) (C : Space 𝓛.K 𝓛.Q.P) (R : 𝓛.K.Sub Unit) : Prop where
  valid : C.Valid
  disjoint : Disjoint (T * O).sites C.sites
  reduces : 𝓛.Reduces u (X * prod S j s) C.toSample₂
  balanced : C.toSample₂.BalancedAt 𝓛.Q.w (ε * θ) ε (a 0 * a 1 * κ)
  balanced' : (T * C).toSample₂.BalancedAt 𝓛.Q.w (ε * θ) ε ((a 0 + 2) * (a 1 + 2) * κ)
  rel : (T * O * C).IsRel 𝓛.Q.w R ε ((a 0 + 2) * (a 1 + 2) * κ)
  len_le {I} : I ≤ L → Lies (T * O).sites I → len (I * C.lat) ((T * O * C).zero θ R) ≤
    κ * (T * O * C).rank * (∑ i, mult a i * (T * O).share (page 𝓛 V i) (fun _ => θ) I + ε * θ)
  pages (i) : ∃ Z ≤ (T * O * C).lat, (T * O * C).lat ≲ Z ∧ Lies (T * O * C).sites Z ∧ (T * O * C).share (page 𝓛 V i) (fun _ => θ) Z ≤ ε * θ ∧
    ∀ I ≤ L, Lies (T * O).sites I → len (I * C.lat) Z ≤ κ * (T * O * C).rank * (mult a i * (T * O).share (page 𝓛 V i) (fun _ => θ) I + ε * θ)

structure IsLift (ε H κ : ℝ) (T : Form 𝓛) (Q : Set Site) (W Y : E.Sub Unit) : Prop where
  countable : Q.Countable
  disjoint : Disjoint T.sites Q
  neutral : 𝓛.neutral W
  spectator_on : On Q W
  pos : 0 < rk W
  le : Y ≤ T.N ⊓ W
  on_sites : On (T.sites ∪ Q) Y
  costs : 𝓛.BothSizesLeCost (H * rk W) Y
  rank : |rk Y - 2 * (κ * T.rank * rk W)| ≤ ε * (κ * T.rank * rk W)

variable (S j) in
def IsEventualBaseForProducts (t : Finset (Sys (Fun E))) (s : Multiset Member) (ε : ℝ) (X : Sys (Fun E)) (κ : ℝ) : Prop :=
  ∃ t', (∀ Z ∈ t, Heights.prod S j s * Z ∈ t') ∧ IsUpperBaseAt S j t' ε X κ

open Classical in
variable (𝓛) in
def HasFixed : Prop := ∀ V, MeasurableSet V → volume.real V ∈ Ioo 0 1 → ∀ n : ℕ, ∀ B > 0, ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ u₀ > 0,
  ∀ᶠ δ in 𝓝[>] 0, ∀ (a b : Fin n → Fin 2 → ℝ) (s : Fin n → Multiset Member) (Z : Fin n → Form 𝓛) (t : Finset (Sys (Fun E))) (U : Set Site), U.Countable →
    (∀ k, (∀ i, a k i ∈ Icc B⁻¹ B) ∧ Plain δ δ (a k) (s k)) →
    (∀ k, (∀ i, b k i ∈ Icc 0 B) ∧ (Z k).sites ⊆ U ∧ ∃ D s, Degrees S j (fun _ => δ) D ∧ Plain δ δ (b k) s ∧ (Z k).Is D s) →
    ∃ (T : Form 𝓛) (κ : ℝ) (R : Fin n → E.Sub Unit) (C : ℕ), Disjoint U T.sites ∧ 1 ≤ ε * κ ∧
      (∃ D s, IsEventualBaseForProducts S j t s ε D κ ∧ Plain ε ε (fun _ => 2) s ∧ T.Is D s) ∧
      (∀ k, On (T * Z k).sites (R k) ∧ exc (Fun.const E (R k)) (T * Z k).A ≤ ε * (T * Z k).rank) ∧
      ∀ᶠ Θ : ℝ in atTop, ∃ (Q : Set Site) (W Y : E.Sub Unit) (x : MainLog) (y : ℝ), Disjoint U Q ∧ IsLift ε (Θ ^ C) κ T Q W Y ∧
        0 < y ∧ legCube x y ⊆ legBox 0 u₀ ∧ 1 ≤ y * Θ ^ C ∧ ∃ G, volume.real (legCube x y \ G) ≤ ε * third y ∧ ∀ u ∈ G,
          ∃ O : Space 𝓛.K 𝓛.Q.P, O.Valid ∧ O.sites = Q ∧ 𝓛.emb u W ≤ O.source ∧ (T.space u).toSample₂.BalancedAt 𝓛.Q.w θ ε (4 * κ) ∧
            (2 - ε) * θ * (κ * T.rank * rk W) ≤ 𝓛.Q.w.lenHull (2 * (κ * rk W / O.rank)) (lat (𝓛.emb u Y)) ((T.space u * O).vanish fun _ => θ) ∧
            (∀ k, ∃ X κ' M R, Disjoint U M.sites ∧ IsEventualBaseForProducts S j t (s k) ε X κ' ∧ IsEventualBaseForProducts S j (t.image (sys (Fun.const E T.N) T.A * ·)) (s k) ε X κ' ∧
              IsBaseProductFrame V ε θ u (T.space u) O (lat (𝓛.emb u Y)) (a k) (s k) X κ' M R) ∧
            ∀ k, excMod Θ (𝓛.emb u (Y ⊓ (Z k).N)) (𝓛.emb u (R k)) ≤ κ * T.rank * rk W * (Z k).rank * (∑ i, mult (b k) i * (page 𝓛 V i).mass + ε)

end Fixed
end RankTwoForms.Lift
