import Gln.GaussianModel.SteinbergRankThree.Surface.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Systems
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
noncomputable section
namespace SteinbergRankThree.Rigidity
open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {R : Set Site} {N W Δ C K Q X Y Z : Ω.Sub Unit} {c : ℝ}

def quotientTensorCorank (N W Z Y : Ω.Sub Unit) : ℝ := exc (N ⊓ W) (Y ⊓ W ⊔ Z)

theorem cokernel_inf_eq_excess_mul (n : On R N) (y : On R Y) (w : On Rᶜ W) (o : On Rᶜ K) (a : Y ≤ N) (b : K ≤ W) : quotientTensorCorank N W (N ⊓ K) Y = exc N Y * exc W K := by
  rw [quotientTensorCorank, excess_of_ge₂ (sup_le (inf_le_inf_right _ a) (inf_le_inf_left _ b)), excess_of_ge₂ a, excess_of_ge₂ b, sup_comm, (On.indep_compl n w).rk_inf,
    isProduct_inf.rk_sup (by sites) (by sites) (by sites) a b]
  ring

theorem cokernel_add_le₂ (n : On R N) (x : On R X) (y : On R Y) (w : On Rᶜ W) (o : On Rᶜ K) (c : On Rᶜ C) (a : X ≤ N) (b : Y ≤ N) (l : K ≤ W)
    (h : X ⊓ W ≤ Δ ⊔ N ⊓ K) : quotientTensorCorank N W (Δ ⊔ N ⊓ C) Y + exc X Y * exc W K ≤ exc N Y * (exc W K + exc K C) := by
  have u := cokernel_inf_eq_excess_mul n (Class.sup _ x y) w o (sup_le a b) l
  have v := cokernel_inf_eq_excess_mul n y o (Class.inf _ o c) b inf_le_left
  have t := excess_triangle₄ (N ⊓ W) ((X ⊔ Y) ⊓ W ⊔ N ⊓ K) (Y ⊓ W ⊔ (Δ ⊔ N ⊓ C))
  have s : exc ((X ⊔ Y) ⊓ W ⊔ N ⊓ K) (Y ⊓ W ⊔ (Δ ⊔ N ⊓ C)) ≤ quotientTensorCorank N K (N ⊓ (K ⊓ C)) Y := by
    rw [(On.indep_compl x w).sup_inf (On.indep_compl y w)]
    clear * - h l
    exact (excess_mono₃ (by order) (by order)).trans (excess_sup_right_le _ _ (Y ⊓ W ⊔ Δ))
  rw [excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at v
  rw [show exc N (X ⊔ Y) = exc N Y - exc X Y by rw [excess_of_ge₂ (sup_le a b), excess_of_ge₂ b, exc]; ring] at u
  unfold quotientTensorCorank at *; linarith

variable [Complete Ω]

open Nullstellensatz in
theorem exists_shadow (z : k Z) (R : Set Site) (t : ℝ) : ∃ E, k E ∧ On R E ∧ ∀ Y, On R Y → rk (Z ⊓ Y) - t * rk Y ≤ rk (Z ⊓ E) - t * rk E := by
  have s := isShadow_shadow (Shadow.lawSupportedIn_ind Z) R
  refine ⟨shadow R (Flag.ind Z) t, ?_, s.mem _, fun Y o => by simpa only [Flag.meanOn_ind] using s.max t o⟩
  obtain ⟨X, rfl⟩ := k.exists_incl z
  have : shadow R (Flag.ind (k.incl X)) t = k.incl (shadow R (Flag.ind X) t) := by
    simpa using DFunLike.congr_fun (shadow_img (Shadow.lawSupportedIn_ind X) k.incl R) t
  rw [this]; exact k.incl_mem _

theorem exists_rational (kn : k N) (kw : k W) (kz : k Z) (kq : k Q) (n : On R N) (q : On R Q) (y : On R Y) (w : On Rᶜ W) (a : Q ≤ Y) (b : Y ≤ N)
    (p : 0 ≤ c) (u : c ≤ rk W) (h : c * exc N Y < quotientTensorCorank N W Z Y) : ∃ E, k E ∧ On R E ∧ Q ≤ E ∧ E < N ∧ c * exc N E < quotientTensorCorank N W Z E := by
  let B := (Q ⊓ W ⊔ Z) ⊓ (N ⊓ W)
  have e {Y} (y : On R Y) (b : Y ≤ N) : quotientTensorCorank N W Z (Y ⊔ Q) = (rk N - rk Y) * rk W - rk B + rk (B ⊓ Y) := by
    have := rk_sup_add_inf (Y ⊓ W) B
    rw [show Y ⊓ W ⊓ B = B ⊓ Y by simp only [B]; clear * -; order, (On.indep_compl y w).rk_inf] at this
    rw [quotientTensorCorank, (On.indep_compl y w).sup_inf (On.indep_compl q w), sup_assoc, excess_eq_rank_sub_rank_inf₂, inf_comm (N ⊓ W), sup_inf_assoc_of_le _ (inf_le_inf_right _ b),
      (On.indep_compl n w).rk_inf]
    linarith
  obtain ⟨E, m, o, best⟩ := exists_shadow (k := k) (Z := B) (by unfold B; in_class) R (rk W - c)
  have s := e y b
  have t := e (Class.inf _ o n) inf_le_right
  rw [sup_eq_left.2 a] at s
  rw [show B ⊓ (E ⊓ N) = B ⊓ E by simp only [B]; clear * -; order] at t
  rw [excess_of_ge₂ b] at h
  have l : c * exc N (E ⊓ N ⊔ Q) < quotientTensorCorank N W Z (E ⊓ N ⊔ Q) := by
    refine (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl le_sup_left) p).trans_lt ?_
    rw [excess_of_ge₂ inf_le_right]
    linarith [best Y y, mul_le_mul_of_nonneg_left (rk_mono (inf_le_left (a := E) (b := N))) (sub_nonneg.2 u)]
  refine ⟨_, by in_class, by in_class, le_sup_right, (sup_le inf_le_right (a.trans b)).lt_of_ne fun z => ?_, l⟩
  rw [z, quotientTensorCorank, excess_eq_zero₂.2 le_sup_left] at l
  simp at l

end SteinbergRankThree.Rigidity
