import Gln.GaussianModel.MaassForms.Line.PoleFrames
import Gln.GaussianModel.MaassForms.Line.Values.Defs
import Gln.GaussianModel.MaassForms.Descent.AlgebraicFamilies
import Gln.GaussianModel.MaassForms.RichFields.Basic

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Adelic Descent Filter Topology
open scoped MatrixGroups

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {k L : Lin} [Tensor k] [Tensor L] {E : Type} [NormedField E]

def onLine (g : GL (Fin 2) (𝔸 ℓ)) (M : Problem k (Shift ℓ) (Plane ℓ)) : Problem k (Shift ℓ) (Plane ℓ) := Prod.map (pull g) id '' M

instance (g) (M : Problem k (Shift ℓ) (Plane ℓ)) [Finite M] : Finite (onLine g M) := Finite.Set.finite_image ..

def LevelOne (A : Div ℓ) : Prop := (∀ u ∉ integral ℓ, A u = 0) ∧ ∀ u ∈ integral ℓ, A u = A (realAddr ℓ fun i => (u i).1)

def IsReal (g : GL (Fin 2) (𝔸 ℓ)) (r : SL(2, ℝ)) : Prop := g.1.map Prod.fst = r.1 ∧ g.1.map Prod.snd = 1

structure Coordinates (F : Quadratic ℓ E) (C : Curve k (Shift ℓ) (Plane ℓ)) (j : SitedFieldEmbedding L k) (Γ : Type) [Group Γ] where
  act : Γ → SitedFieldEmbedding L L
  act_one : act 1 = .id L
  act_mul (t t') : act (t * t') = (act t).comp (act t')
  idele : Γ →* GL (Fin 2) (𝔸 ℓ)
  idele_mem (t) : idele t ∈ F.ideles
  exists_scalar (p : Away ℓ) : ∃ t, (idele t).1 = p.1
  frob : Γ
  act_comm (t) : act (t * frob) = act (frob * t)
  A : Plane ℓ → L.Sub Unit
  rank : ℝ
  bound : ℝ
  sections (t) : ∃ m : Modulus (Shift ℓ), ∀ n : ℤ, ∃ m', (0 ≤ n → m' = m) ∧
    HasSections C .univ (fun u => j (act (frob ^ n * t) (A (idele t • u)))) rank (bound * ℓ ^ (2 * n)) m'
  no_limit (Y) : ¬Tendsto (fun u => j (A u)) (cocompact _) (𝓝 Y)
end

class Lines : Prop where
  exists_line {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Quadratic ℓ E)
    {k : Lin} [Tensor k] [Complete k] [IsRich k] (𝒜 : Adic σ E k) {m} : IsLevel ℓ σ m → ∃ C, IsLine F 𝒜 m C ∧ Multiplies C

class TwoLines : Prop where
  constant {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
    {k k' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {𝒜 : Adic σ E k} {m C} (j : SitedFieldEmbedding k k')
    {C' : Curve k' (Shift ℓ) (Plane ℓ)} {t} {A : Plane ℓ → k'.Sub Unit} {a : ℝ} {R : Set Site} :
    IsLine F 𝒜 m C → (∀ T ∈ C.frames, T.map j ∈ C'.frames) → t ∈ F.ideles → (∀ γ : Matrix _ _ ℚ, t.1 ≠ γ.map (algebraMap ℚ _)) → R.Countable →
    (∀ᶠ u in cocompact _, On R (A u) ∧ rk (A u) = a) → Interpolable C' (cocompact _) A a → Interpolable C' (cocompact _) (fun u => A (t • u)) a →
      ∃ Y, Tendsto A (cocompact _) (𝓝 Y)
  nonconstant {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
    {k : Lin} [Tensor k] [Complete k] [IsRich k] {𝒜 : Adic σ E k} {m C} {I J : Type} [Fintype J] {l : Filter I} [l.NeBot]
    (g : I → GL (Fin 2) (𝔸 ℓ)) (A : J → Div ℓ) (Y : J → k.Sub Unit) {b b' : ℝ} :
    IsLine F 𝒜 m C → Multiplies C → (∀ i, modulus (g i) = 1) → (∀ a, LevelOne (A a)) → Pairwise (fun a a' => Disjoint (A a) (A a')) →
    (∀ Z, rk Z / 2 - ∑ a, (A a).mass * exc Z (Y a) ≤ b) → b < b' →
    let M i := onLine (g i) (.range fun a => (A a, Y a))
    (∀ᶠ i in l, b' ≤ count C (M i) (1 / 2)) →
    (∀ (N : Problem k (Shift ℓ) (Plane ℓ)) (D h r), N.Finite → (∀ n ∈ N, LevelOne n.1) → IsReal h r →
      ∀ ε > 0, ∀ᶠ i in l, count C (onLine (g i) N) D ≤ count C (onLine h N) D + ε) →
    ∃ᶠ u in cocompact _, ∃ D D', 0 < D ∧ D < D' ∧ D' < 1 ∧
      ¬Tendsto (fun p : I × I => exc (step C (M p.1) D ((g p.1)⁻¹ • realAddr ℓ u)) (step C (M p.2) D' ((g p.2)⁻¹ • realAddr ℓ u))) (l ×ˢ l) (𝓝 0)

class Reciprocity : Prop where
  out {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
    {k L : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor L] [Complete L] [IsRich L] {𝒜 : Adic σ E k} {m C} {j : SitedFieldEmbedding L k} {Γ : Type} [Group Γ]
    (c : Coordinates F C j Γ) (M : Problem L (Shift ℓ) (Plane ℓ)) [Finite M] (D u) : IsLine F 𝒜 m C →
    ∃ X, step C (Prod.map id (j ·) '' M) D u = j X ∧ ∀ t,
      step C (Prod.map (fun A => modulus (c.idele t) • pull (c.idele t) A) (fun Y => j (c.act t Y)) '' M) D ((c.idele t)⁻¹ • u) = j (c.act t X)

end Maass.Line
