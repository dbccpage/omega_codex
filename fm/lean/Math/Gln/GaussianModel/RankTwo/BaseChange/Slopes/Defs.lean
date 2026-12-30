import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι]

variable (Ω) in
structure Pad where
  A : Ω.Sub Unit
  κ : ℝ
  rk_lt : rk A < 1
  κ_pos : 0 < κ

namespace Pad
variable (P : Pad Ω) (k : SubField Ω)

def r : ℝ := 1 - rk P.A

theorem r_pos : 0 < P.r := sub_pos.2 P.rk_lt

def cost (Λ : ℝ) (Y : Ω.Sub ι) : ℝ := rawHull k (Λ * P.κ) ⊤ (Y ⊔ P.A.pow ι) / (P.κ * P.r)

def Generates (θ : ℝ) (Y : Ω.Sub ι) : Prop := ∃ C, k C ∧ dist (C ⊔ P.A.pow ι) (Y ⊔ P.A.pow ι) ≤ θ * P.r

end Pad

structure Frames (k F : SubField Ω) where
  pad : ℝ → Filter (Pad Ω)
  neBot {x} : 0 < x → (pad x).NeBot
  mem (x) : ∀ᶠ P in pad x, F P.A
  off (x) {R : Set Site} : R.Countable → ∀ᶠ P in pad x, On Rᶜ P.A
  tendstoCostBot₂ {x Λ} : 0 < x → x ≤ Λ → Tendsto (fun P : Pad Ω => P.cost k Λ (⊥ : Ω.Sub Unit)) (pad x) (𝓝 x)
  mul {x y} {p : Pad Ω → Prop} : 0 < x → 0 < y → (∀ᶠ Q in pad (x + y), p Q) →
    ∀ᶠ V in pad x, ∀ᶠ P in pad y, ∃ Q, p Q ∧ Q.A = V.A ⊔ P.A ∧ Q.κ = P.κ
  generates {x y θ} : 0 < x → 0 < y → 0 < θ → ∀ᶠ V in pad x, ∀ᶠ P in pad y, P.Generates k (θ * V.r) V.A
  knife {w τ} : 0 < w → 0 < τ → ∃ D ≥ 0, ∃ l : Filter (Ω.Sub Unit), l.NeBot ∧ ∀ y > w, ∀ Λ ≥ y + D, ∀ θ > 0, ∀ᶠ K in l, F K ∧ 1 - τ ≤ rk K ∧
    ∀ᶠ P in pad y, |P.cost k Λ K - y * (1 - rk K) - w| ≤ τ ∧ P.Generates k θ K

theorem Frames.indep {k F : SubField Ω} (𝓐 : Frames k F) (x) (Y : Ω.Sub ι) : ∀ᶠ P in 𝓐.pad x, Indep Y P.A :=
  (exists_on Y).elim fun _ h => (𝓐.off x h.1).mono fun _ => On.indep_compl h.2

omit [Tensor Ω] in
@[simp] theorem pow_unit (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp

theorem Pad.r_join {V P Q : Pad Ω} (i : Indep V.A P.A) (e : Q.A = V.A ⊔ P.A) : Q.r = V.r * P.r := by simp [Pad.r, e, i.rk_sup]

theorem Pad.cost_functional_join {V P Q : Pad Ω} (i : Indep V.A P.A) (e : Q.A = V.A ⊔ P.A) (u : Q.κ = P.κ) (k Λ) (Y : Ω.Sub ι) :
    Q.cost k Λ Y = P.cost k Λ (Y ⊔ V.A.pow ι) / V.r := by
  rw [cost, cost, r_join i e, e, u, pow_sup, sup_assoc]; ring

theorem exists_away {κ μ : Type} [Finite κ] [Finite μ] {X : Ω.Sub ι} {Y : Ω.Sub κ} (i : Indep X Y) (Z : Ω.Sub μ) :
    ∃ g, perm g X = X ∧ Indep (perm g Z) Y := by
  obtain ⟨S, T, -, t, d, x, y⟩ := i.exists_countable
  exact (exists_perm_off t (On.compl x d.symm) Z).imp fun _ h => ⟨h.1, (On.indep_compl y h.2).symm⟩

theorem exists_away₂ {ι' κ μ : Type} [Finite ι'] [Finite κ] [Finite μ] {X : Ω.Sub ι} {X' : Ω.Sub ι'} {Y : Ω.Sub κ} (i : Indep X Y) (j : Indep X' Y)
    (Z : Ω.Sub μ) : ∃ g, perm g X = X ∧ perm g X' = X' ∧ Indep (perm g Z) Y := by
  obtain ⟨g, e, h⟩ := exists_away (X := X.prod X') (Y := Y) (by indep) Z
  rw [Lax.map_prod] at e
  exact ⟨g, by simpa using congr(map .fst $e), by simpa using congr(map .snd $e), h⟩

theorem small {ε : ℝ} (f : ℝ → ℝ) (e : f 0 < ε := by simp <;> positivity) (c : Continuous f := by fun_prop) : ∀ᶠ δ in 𝓝[>] 0, f δ ≤ ε :=
  nhdsWithin_le_nhds ((c.tendsto 0).eventually_le_const e)

theorem exists_small {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, p δ) : ∃ δ, 0 < δ ∧ p δ := (eventually_mem_nhdsWithin.and h).exists

end RankTwoForms.Slopes
