import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Germs

noncomputable section
namespace ShtukaTheory.Abelian
open Polynomial Theta Matrix

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem mem_integers {v : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean v) {a : Qbar} : a ∈ integers v ↔ v a ≤ 1 := by
  refine ⟨fun h => ?_, fun h => Subring.subset_closure h⟩
  induction h using Subring.closure_induction with
  | mem x h => exact h
  | zero => simp
  | one => simp
  | add x y _ _ a b => exact (u x y).trans (max_le a b)
  | neg x _ a => simpa using a
  | mul x y _ _ a b => rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) a).trans b

namespace Tower
variable {C : Tower ℓ g r} {j d : ℕ} {f : C.A} {δ : Qbar[X]}

theorem mem_level : f ∈ C.level j ↔ ∀ a, C.deck (ℓ ^ j • a) f = f := by
  simp only [level, Algebra.mem_iInf, AlgHom.mem_equalizer]; rfl

theorem level_mono : Monotone C.level := fun i j h f hf => mem_level.2 fun a => by
  have := mem_level.1 hf (ℓ ^ (j - i) • a)
  rwa [smul_smul, ← pow_add, Nat.add_sub_cancel' h] at this

theorem mem_model {v : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean v) :
    f ∈ C.model v j ↔ f ∈ C.level j ∧ ∀ n, v ((C.taylor f).coeff n) ≤ 1 := by
  refine ⟨fun h => ?_, fun h => Algebra.subset_adjoin h⟩
  simp only [← mem_integers u]
  induction h using Algebra.adjoin_induction with
  | mem x h => simpa only [← mem_integers u] using! h
  | algebraMap a =>
    refine ⟨(C.level j).algebraMap_mem a.1, fun n => ?_⟩
    change (C.taylor (algebraMap Qbar _ a.1)).coeff n ∈ _
    rw [AlgHom.commutes, ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C]
    split_ifs
    exacts [a.2, zero_mem _]
  | add x y _ _ a b => exact ⟨add_mem a.1 b.1, fun n => by simpa using add_mem (a.2 n) (b.2 n)⟩
  | mul x y _ _ a b =>
    refine ⟨mul_mem a.1 b.1, fun n => ?_⟩
    rw [map_mul, PowerSeries.coeff_mul]
    exact sum_mem fun i _ => mul_mem (a.2 _) (b.2 _)

namespace Generic
variable (G : C.Generic d δ)
include G

theorem deck_zero : C.deck 0 = 1 := by simpa using G.deck_add 0 0

theorem deck_deck (a b) (f : C.A) : C.deck a (C.deck b f) = C.deck (a + b) f := by rw [G.deck_add]; rfl

theorem deck_mem (a) (h : f ∈ C.level j) : C.deck a f ∈ C.level j := mem_level.2 fun b => by
  rw [G.deck_deck, add_comm, ← G.deck_deck, mem_level.1 h]

theorem deck_congr {a b : HomologyBasisIndex g → ℤ_[ℓ]} (h : f ∈ C.level j) (e : ∀ k, PadicInt.toZModPow j (a k) = PadicInt.toZModPow j (b k)) :
    C.deck a f = C.deck b f := by
  have (k : HomologyBasisIndex g) : (ℓ : ℤ_[ℓ]) ^ j ∣ a k - b k := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, e, sub_self]
  choose c hc using this
  rw [show a = b + ℓ ^ j • c from funext fun k => by simp [← hc], ← G.deck_deck, mem_level.1 h]

theorem y_mem (i) : C.y i ∈ C.level j := level_mono (Nat.zero_le j) (G.level_zero ▸ Algebra.subset_adjoin ⟨i, rfl⟩)

theorem t_mem : C.t ∈ C.level j := G.y_mem 0

theorem deck_t (a) : C.deck a C.t = C.t := by simpa using mem_level.1 (G.t_mem (j := 0)) a

theorem isDomain : IsDomain C.A := G.injective.isDomain C.taylor

theorem taylor_aeval (P : Qbar[X]) : C.taylor (aeval C.t P) = P := by
  rw [← aeval_algHom_apply, G.taylor_t, aeval_def]; exact P.eval₂_C_X_eq_coe

theorem deck_aeval (a) (P : Qbar[X]) : C.deck a (aeval C.t P) = aeval C.t P := by rw [← aeval_algHom_apply, G.deck_t]

end Generic

structure Frame (C : Tower ℓ g r) (d : ℕ) {n : ℕ} (G : Germs (Tors ℓ (HomologyBasisIndex g) n)) where
  f : Fin G.D → C.A
  e : Fin G.D → ℕ
  card : G.D = d * (ℓ ^ n) ^ (2 * g)
  mem (i) : f i ∈ C.level n
  basis : ∀ u ∈ C.level n, ∃! P : _ → Qbar[X], ∑ i, aeval C.t (P i) * f i = u
  pole (P : _ → Qbar[X]) (k) : C.PoleLE (∑ i, aeval C.t (P i) * f i) k ↔ ∀ i m, (P i).coeff m ≠ 0 → e i + m ≤ k
  eq (i) (a : HomologyBasisIndex g → ℤ_[ℓ]) : G.f i (fun k => PadicInt.toZModPow n (a k)) = C.taylor (C.deck a (f i))

end Tower

def localHeight {ι : Type} [Fintype ι] (x : ι → Qbar) (v : AlgebraicPrime) : ℝ := ∑ i, Real.log (max 1 (v.abs (x i)))

namespace Patch
variable {X : Family ℓ g} (P : Patch X)

def FiniteRadius : Prop := ∃ C : ℕ, ∀ x, P.In x → ∀ (n : ℕ) (v : AlgebraicPrime), v.p.Prime → ∀ f ∈ (P.tower x).level n, ∃ M : ℝ, ∀ m : ℕ,
  v.abs (((P.tower x).taylor f).coeff m) ≤
    M * Real.exp (m * (C * (n + 1) * (localHeight (P.coord x) v + if v.p ≤ C then 1 else 0)))

def InfiniteRadius : Prop := ∃ C : ℕ, ∀ x, P.In x → ∀ v : AlgebraicPrime, v.p = 0 → ∀ f, ∃ M : ℝ, ∀ m : ℕ,
  v.abs (((P.tower x).taylor f).coeff m) ≤ M * Real.exp (m * (C * (localHeight (P.coord x) v + 1)))

def Zeros : Prop := ∀ x (v : AlgebraicPrime) n (G : Germs (Tors ℓ (HomologyBasisIndex g) n)), P.Good v.p v.abs x → (P.tower x).Frame P.d G →
  G.b v = 0 → G.Regular v

def HasPeaks : Prop := ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ C ≥ (k₀ : ℝ), ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ) n (G : Germs (Tors ℓ (HomologyBasisIndex g) n))
    (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (B : GL (HomologyBasisIndex g) ℤ_[ℓ]) (c : ℝ), P.In x → (∀ a, v.abs a = ‖e a‖) →
  (P.tower x).Frame P.d G → IsUnit A → B.val = X.betti x e * intMat ℤ_[ℓ] A → 2 ≤ c → localHeight (P.coord x) v ≤ c →
  (∀ a, ‖a‖ ≤ c * ‖X.period (e ∘ x) (intMat ℝ A *ᵥ a)‖ ∧ ‖X.period (e ∘ x) (intMat ℝ A *ᵥ a)‖ ≤ c * ‖a‖) →
  c ^ k ≤ ℓ ^ n → G.Peaks v (torsDist B) C (c ^ k)

end Patch
end ShtukaTheory.Abelian
