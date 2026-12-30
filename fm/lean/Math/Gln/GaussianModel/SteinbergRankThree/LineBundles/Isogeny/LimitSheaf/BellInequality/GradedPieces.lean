import Mathlib.Algebra.BigOperators.Fin
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Function Finset
open LinearMap (ker funLeft piMap)
variable {R M V κ Pt : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] {n : ℕ}

theorem sum_steps (a : Fin (n + 1) → ℝ) : ∑ i : Fin n, (a i.succ - a i.castSucc) = a (.last n) - a 0 := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ a, Fin.sum_univ_castSucc a]

section
variable [DecidableEq κ] {q : κ} {E : (κ → Pt) → Submodule R (Pt → V)}

variable (q E) in
def onLines : Submodule R ((κ → Pt) → V) := ⨅ p, (E p).comap (funLeft R V (update p q))

theorem mem_onLines {w} : w ∈ onLines q E ↔ ∀ p, (fun j => w (update p q j)) ∈ E p := Submodule.mem_iInf _

theorem map_onLines [n : Nonempty Pt] (h : ∀ p j, E (update p q j) = E p) (π : (κ → Pt) → Module.End R V) :
    (onLines q E).map (piMap π) = onLines q fun p => (E p).map (piMap fun j => π (update p q j)) := by
  refine le_antisymm ?_ fun v m => ?_
  · rintro _ ⟨w, m, rfl⟩
    exact mem_onLines.2 fun p => ⟨_, mem_onLines.1 m p, rfl⟩
  choose u m k using mem_onLines.1 m
  refine ⟨fun p => u (update p q n.some) (p q), mem_onLines.2 fun p => ?_, funext fun p => ?_⟩
  · simpa [h] using m (update p q n.some)
  · simpa using congrFun (k (update p q n.some)) (p q)

theorem card_mul_realDim_onLines [HasDim R] [Fintype κ] [Fintype Pt] [FinMod R V] (h : ∀ p j, E (update p q j) = E p) :
    Fintype.card Pt * realDim (onLines q E) = ∑ p, realDim (E p) := by
  let Φ : (Pt → (κ → Pt) → V) ≃ₗ[R] (κ → Pt) → Pt → V :=
    { toFun w p j := w (p q) (update p q j)
      invFun v j p := v (update p q j) (p q)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := by simp
      right_inv _ := by simp }
  have : (Submodule.pi .univ fun _ => onLines q E).map Φ.toLinearMap = .pi .univ E := by
    refine le_antisymm ?_ fun v m => ⟨Φ.symm v, fun j _ => mem_onLines.2 fun p => ?_, by simp⟩
    · rintro _ ⟨w, m, rfl⟩ p -
      exact mem_onLines.1 (m (p q) trivial) p
    · simpa [Φ, h] using m (update p q j) trivial
  rw [← realDim_pi, ← this, realDim_map_of_injective Φ.injective, realDim_pi]
  simp

end

variable [HasDim R]

def score (A : Bool → Bool → Submodule R M) : ℝ := excess (A true false ⊔ A false true) (A true true ⊓ A false false)

theorem score_map_of_injective {μ : M →ₗ[R] V} (h : Injective μ) (A : Bool → Bool → Submodule R M) : score (fun f k => (A f k).map μ) = score A := by
  rw [score, ← Submodule.map_sup, ← Submodule.map_inf _ h, excess_map_of_injective h, score]

variable [FinMod R M]

theorem bellFunctional_le_add_sum_excess (A B : Bool → Bool → Submodule R M) : score A ≤ score B + ∑ f, (excess (A f !f) (B f !f) + excess (B f f) (A f f)) := by
  simp only [score, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  linarith [excess_triangle (A true false ⊔ A false true) (B true false ⊔ B false true) (A true true ⊓ A false false),
    excess_triangle (B true false ⊔ B false true) (B true true ⊓ B false false) (A true true ⊓ A false false),
    excess_sup_sup_le (A true false) (A false true) (B true false) (B false true),
    excess_inf_inf_le (B true true) (B false false) (A true true) (A false false)]

variable {F : Fin (n + 1) → Submodule R M} {π : Fin n → Module.End R M} (mono : Monotone F) (zero : F 0 = ⊥) (hπ : ∀ i, ker (π i) = F i.castSucc)
include mono zero hπ

theorem sum_realDim_gradedPiece {X : Submodule R M} (h : X ≤ F (.last n)) : ∑ i, realDim ((X ⊓ F i.succ).map (π i)) = realDim X := by
  have := sum_steps fun i => realDim (X ⊓ F i)
  rw [zero, inf_bot_eq, realDim_bot, sub_zero, inf_of_le_left h] at this
  refine (sum_congr rfl fun i _ => ?_).trans this
  rw [← realDim_map_add_realDim_inf_ker (π i) (X ⊓ F i.succ), hπ, inf_assoc, inf_of_le_right (mono i.castSucc_le_succ), add_sub_cancel_right]

theorem sum_score_gradedPiece_le {A : Bool → Bool → Submodule R M} (h : ∀ f k, A f k ≤ F (.last n)) :
    ∑ i, score (fun f k => (A f k ⊓ F i.succ).map (π i)) ≤ score A := by
  have l := sup_le (h true false) (h false true)
  rw [score, excess_eq, ← sum_realDim_gradedPiece mono zero hπ l, ← sum_realDim_gradedPiece mono zero hπ (inf_le_left.trans l), ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← excess_of_ge (Submodule.map_mono (inf_le_inf_right _ inf_le_left))]
  refine excess_mono (sup_le ?_ ?_) (le_inf ?_ ?_) <;> refine Submodule.map_mono (inf_le_inf_right _ ?_)
  exacts [le_sup_left, le_sup_right, inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right]

theorem sum_score_le_add_realDim_sub {A : Bool → Bool → Submodule R M} {B : Fin n → Bool → Bool → Submodule R M} (h : ∀ f k, A f k ≤ F (.last n))
    (l : ∀ i f k, B i f k ≤ (A f k ⊓ F i.succ).map (π i)) : ∑ i, score (B i) ≤ score A + ∑ f, (realDim (A f f) - ∑ i, realDim (B i f f)) := by
  refine (sum_le_sum fun i _ => bellFunctional_le_add_sum_excess (B i) fun f k => (A f k ⊓ F i.succ).map (π i)).trans ?_
  rw [sum_add_distrib, sum_comm]
  refine add_le_add (sum_score_gradedPiece_le mono zero hπ h) (sum_le_sum fun f _ => ?_)
  simp only [excess_of_le (l _ _ _), excess_of_ge (l _ _ _), zero_add, sum_sub_distrib, sum_realDim_gradedPiece mono zero hπ (h f f), le_rfl]
