import Gln.GaussianModel.RankTwo.Multipliers.Nagata.ConditionCount
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata
variable {K L : Ground} {α : Type}

@[simps] def rung (B : Ball) (R t : ℕ) : Ball := ⟨B.members, B.radius * ((t + 1) / (R + 1)), mul_pos B.pos (by positivity)⟩

def weights (O : Origin K) (B : Ball) (R : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => O.weight (rung B R t)

structure Factor (O : Origin K) (z : α → Centre K L) (B : Ball) (l : α → ℕ) (R : ℕ) (u : ℕ → ℕ) (lam : L.S.SystemClass₂) (M : ℝ) (C k m : ℕ) (S : Set Site) where
  (N A J Q A' : ℕ → (Fun L.k).Sub Unit)
  Z : α → ℕ → ℕ → (Fun L.k).Sub Unit
  probe : ℕ → Set Site
  testSites_subset (i) : probe i ⊆ S
  on_N (i) : On (S \ probe i) (N i)
  on_A (i) : On (S \ probe i) (A i)
  on_J (i) : On (S \ probe i) (J i)
  on_Z (a t i) : On (S \ probe i) (Z a t i)
  on_Q (i) : On (probe i) (Q i)
  on_A' (i) : On S (A' i)
  const_N : ∀ᶠ i in 𝒩, L.S.V.const (N i)
  const_J : ∀ᶠ i in 𝒩, L.S.V.const (J i)
  const_Z : ∀ᶠ i in 𝒩, ∀ a t, L.S.V.const (Z a t i)
  const_Q (i) : L.S.V.const (Q i)
  J_le (i) : J i ≤ N i
  Z_le (a t i) : Z a t i ≤ N i
  anti (a i) : Antitone (Z a · i)
  (G T X U U' : ℕ → Sys (Fun L.k))
  κ : ℕ → ℝ
  width : Fin 2 → ℝ
  terms : HasTerms ((fam L u).cls G) fun _ => (M / m) • lam
  norm : (fam L u).NormLe G (C * M / m)
  before (i) : sys (N i) (A i) = G i ^ m * U i
  after (i) : sys (Q i ⊓ N i) (A' i) = G i ^ m * U' i
  rational : (fam L u).Rational U
  rational' : (fam L u).Rational U'
  thin (i) : (fam L u).deg U i ≤ M / k
  thin' (i) : (fam L u).deg U' i ≤ M / k
  pad : (fam L u).IsPad T κ width
  swallows : (fam L u).Swallows T κ
  padded (i) : sys (N i) (A i) = T i * X i
  isOver : (fam L u).Over X
  full : letI v := M ^ 2 * Surf.dot lam lam / 2; v - M ^ 2 / k ≤ (fam L u).hull X v
  null : Tendsto (fun i => (subsystemClassMk (J i) (N i) (A i)).share) 𝒩 (𝓝 0)
  null' : ∀ᶠ i in 𝒩, (subsystemClassMk (Q i ⊓ J i) (Q i ⊓ N i) (A' i)).share ≤ 1 / k
  few : ∀ᶠ i in 𝒩, colength (subsystemClassMk (J i) (N i) (A i)) ≤ (M ^ 2 * Surf.dot lam lam / 2 + M ^ 2 / k) * κ i
  count (a) : ∀ t ≤ R, ∀ᶠ i in 𝒩, colength (subsystemClassMk (Z a t i) (N i) (A i)) ≤ ((weights O B R t + C / (R + 1)) * l a ^ 2 + M ^ 2 / k) * κ i
  based (a t) : (z a).Based u fun i => subsystemClassMk (Z a t i) (N i) (A i)
  based' (a t) : (z a).Based u fun i => subsystemClassMk (Q i ⊓ Z a t i) (Q i ⊓ N i) (A' i)
  vanishes (a) : ∀ t ≤ R, O.error (z a) (rung B R t) (l a • u) (fun i => subsystemClassMk (Z a t i) (N i) (A i)) ≤ 0
  vanishes' (a) : ∀ t ≤ R, O.error (z a) (rung B R t) (l a • u) (fun i => subsystemClassMk (Q i ⊓ Z a t i) (Q i ⊓ N i) (A' i)) ≤ 1 / k
  survives {L' : Ground} (g : L.Hom L') (Y D E : ℕ → (Fun L'.k).Sub Unit) : letI σ := Fun.map g.emb
    (∀ᶠ i in 𝒩, L'.S.V.const (Y i) ∧ L'.S.V.const (D i) ∧ L'.S.V.const (E i) ∧ On (probe i)ᶜ (Y i) ∧ On Sᶜ (D i) ∧ On Sᶜ (E i) ∧
      Y i ≤ σ (N i) ⊓ D i ∧ 0 < exc (D i) (E i)) →
    ∀ᶠ i in 𝒩, (subsystemClassMk (Y i) (σ (N i) ⊓ D i) (σ (A i) ⊔ E i)).share ≤ (subsystemClassMk (σ (Q i) ⊓ Y i) (σ (Q i ⊓ N i) ⊓ D i) (σ (A' i) ⊔ E i)).share + 1 / k
  entropy : ∀ᶠ i in 𝒩, (sys (Q i ⊓ N i) (A' i) ^ k).hull L.S.V.const (k ^ C) ≤ k ^ C / k

class Factors : Prop where
  out {F : Ground} (O : Origin F) {D : F.S.Prim} {ε : ℝ} : Surf.Nef (1 / 2, D) → Surf.Nef (1 / 2, -D) → 0 < ε →
    ∀ᶠ B : Ball in atTop, ∃ c > 0, ∃ C > 0, ∀ᶠ k : ℕ in atTop, ∃ (u : ℕ → ℕ) (lam m : _), k ≤ m ∧ (∀ i, 0 < u i) ∧ Tendsto u 𝒩 atTop ∧ Surf.Nef lam ∧ ‖lam - (1, D)‖ ≤ ε ∧
      ∀ {K L : Ground} (f : F.Hom K) (g : K.Hom L) {α : Type} [Finite α] (z : α → Centre K L) (l : α → ℕ) (R) (S : Set Site), (∀ a, (z a).toHom = g) →
        (∀ a, 0 < l a ∧ C * l a ≤ k ^ c) → R < k → S.Infinite → Nonempty (Factor (O.map f) z B l R u (g.cl (f.cl lam)) (k ^ c) C k m S)

end RankTwoForms.Hybrid
