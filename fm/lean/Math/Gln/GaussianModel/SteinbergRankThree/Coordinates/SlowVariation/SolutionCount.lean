import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.JetMaps
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.CoefficientField
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps

noncomputable section

namespace SteinbergRankThree.Coordinates.System
open GaussianFoundations GaussianFoundations.Galois Half Maass Maass.Adic Filter Topology Matrix

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [AdicAction σ K] {P J α : Type} [Leaf P] [Fintype J] [DecidableEq J] [Fintype α]
  (S : System P J) (R : Chart (S.Basis (σ := σ))) (f : α → J) (Y : α → K.Sub Unit)

def solutions (x : P) : K.Sub Unit := Finset.univ.inf fun a => (ordMap K R (S.mat (f a) x)).preimage (Y a)

theorem rk_sup_image (s : Finset J) (x) (X : K.Sub Unit) :
    rk (s.sup fun j => (ordMap K R (S.mat j x)).image X) = ∑ j ∈ s, rk ((ordMap K R (S.mat j x)).image X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n h =>
    let d (i : σ) : Matrix (S.Basis i) (S.Basis i) Cl := diagonal (Sum.elim 0 fun p => if p.1 = j then 1 else 0)
    have o : Ordinary d := .of_int ⊥ fun i u v => by
      simp only [d, diagonal_apply]; rcases u with u | u <;> simp [apply_ite (· ∈ Coef.int ⊥)]
    have e (k v) : ordMap K R d (ordMap K R (S.mat k x) v) = ordMap K R (if k = j then S.mat k x else fun _ => 0) v := by
      refine DFunLike.congr_fun ((ordMap_mul R o ((S.isAnalytic k).ordinary x)).symm.trans (congrArg _ ?_)) v
      split_ifs with q <;> ext i (u | u) (v | v) <;> simp +contextual [d, mat, q]
    have l : (s.sup fun j => (ordMap K R (S.mat j x)).image X) ≤ (ordMap K R d).ker :=
      Finset.sup_le fun k m => Lin.Map.image_le_iff.2 fun v _ => by simp [e, ne_of_mem_of_not_mem m n]
    rw [Finset.sup_cons, Finset.sum_cons, ← h, ← rk_sup_add_inf, left_eq_add, rk_eq_zero, eq_bot_iff]
    intro v m
    obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 m.1
    simpa [e] using l m.2

variable [Complete K] {R Y} {𝕜 : Coef} {x : P} {z : Fin 3 → 𝕜.field} {ζ : J → Fin 3 → 𝕜.field} (one : ordMap K R (fun _ => 1) = 1)
  (ez : ∀ j, (z j : Cl) = (S.point x).vec j) (eζ : ∀ a j, (ζ a j : Cl) = S.shift a x j) (o : ∀ a, On (↑R.sites)ᶜ (Y a))
include one ez eζ o

theorem count_eq : count (adic K 𝕜) z S.degree (.range fun a => ⟨ζ (f a), S.thick (f a), Y a⟩) =
    S.degree ^ 3 - S.total * (1 - rk (S.solutions R f Y x)) := by
  let M (j) (i : σ) : Matrix (S.Basis i) (S.Basis i) 𝕜.field := fromBlocks 0 0 (.of fun p k =>
    if p.1 = j then jetRows z (ζ p.1) (stdLevel σ) S.degree (fun i => jetsOf (stdLevel σ i) (σ.N i) (S.thick p.1)) i p.2 k else 0) 0
  have e (j) : S.mat j x = fun i => (M j i).map (algebraMap _ Cl) := by
    ext i (u | u) (v | v) <;> try rfl
    have := congrFun₃ (jetRows_map (m := stdLevel σ) (w := S.degree) 𝕜.field.val z (ζ u.1) fun i => jetsOf (stdLevel σ i) (σ.N i) (S.thick u.1)) i u.2 v
    simp only [IntermediateField.coe_val, ez, eζ] at this
    exact (if_congr .rfl this rfl).trans (apply_ite (algebraMap 𝕜.field Cl) _ _ 0).symm
  have b (j) : Bounded (M j) := (e j ▸ (S.isAnalytic j).ordinary x :).bounded
  let μ (a) : Mark 𝕜.field K := ⟨ζ (f a), S.thick (f a), Y a⟩
  have k (a v) : Kills (M (f a)) v ↔ (μ a).cond z (stdLevel σ) S.degree fun i u => v i (.inl u) := by
    rw [Mark.cond, congrFun (vanishes_eq_kills (F := 𝕜.field)) fun i u => v i (.inl u)]
    refine forall_congr' fun C => eventually_congr (.of_forall fun i => ⟨fun h p => ?_, fun h => ?_⟩)
    · simpa [M, mulVec, dotProduct] using h (.inr ⟨f a, p⟩)
    · rintro (u | ⟨j, p⟩); · simp [M, mulVec, dotProduct, Real.exp_nonneg]
      obtain rfl | n := eq_or_ne j (f a)
      exacts [by simpa [M, mulVec, dotProduct] using h p, by simp [M, mulVec, dotProduct, Real.exp_nonneg, n]]
  have t : (adic K 𝕜).top R = ⊤ := by simp [adic_top, one]
  have r : S.solutions R f Y x = solve (adic K 𝕜) R (fun a => Kills (M (f a))) Y .univ := by
    simp only [solutions, solve, t, top_inf_eq, iInf_univ, Finset.inf_univ_eq_iInf, ker_kills _ _ (b _), adic_op, ← e]
    refine iInf_congr fun a => ?_
    rw [sup_comm, ← Lin.Map.preimage_image, image_of_indep (On.indep_compl (on_ordMap R _) (o a)), Lin.Map.preimage_inf, Lin.Map.preimage_image]
    simp
  have l := (isLevel_stdLevel σ).poly
  have c (a) (_ : a ∈ Set.univ) := (μ a).isCond (w := S.degree) (z := z) (.of_comp 𝕜.field.val.toLinearMap (by convert (S.point x).indep; exact funext ez)) l
  have c' (a) (_ : a ∈ Set.univ) := isCond_kills (b (f a))
  have h₁ := portion_le_of_reflects (adic K 𝕜) (Y := Y) (hasSize_idx l S.degree_pos.le) (S.hasSize σ) Set.finite_univ c c'
    (fun _ => .pi (Sum.elim .proj 0)) (fun _ m => moderate_sum.2 ⟨m, Moderate.zero⟩) fun a _ _ _ => (k a _).1
  have h₂ := portion_le_of_reflects (adic K 𝕜) (Y := Y) (S.hasSize σ) (hasSize_idx l S.degree_pos.le) Set.finite_univ c' c
    (fun _ => .funLeft _ _ .inl) (fun _ m => (moderate_sum.1 m).1) fun a _ _ _ => (k a _).2
  rw [r, rk_solve _ Set.finite_univ c' fun a _ => o a, t, count, countAt_eq_portion, ← Set.image_univ, portion_image]
  have : rk (⊤ : K.Sub Unit) = 1 := by simp
  rw [this]; linarith

theorem total_mul_excess_image_eq (j) {X : K.Sub Unit} (h : On (↑R.sites)ᶜ X) : S.total * exc ((ordMap K R (S.mat j x)).image (S.solutions R f Y x)) X =
    count (adic K 𝕜) z S.degree (.range fun a => ⟨ζ (f a), S.thick (f a), Y a⟩) -
      count (adic K 𝕜) z S.degree (insert ⟨ζ j, S.thick j, X⟩ (.range fun a => ⟨ζ (f a), S.thick (f a), Y a⟩)) := by
  have c := S.count_eq (Option.elim · j f) (Y := (Option.elim · X Y)) one ez eζ (Option.forall.2 ⟨h, o⟩)
  have e : S.solutions R (Option.elim · j f) (Option.elim · X Y) x = S.solutions R f Y x ⊓ (ordMap K R (S.mat j x)).preimage X := by
    simp only [solutions, Finset.inf_univ_eq_iInf, iInf_option]; exact inf_comm ..
  have r (g : K.Map Unit Unit) (A) : exc (g.image A) X = rk A - rk (A ⊓ g.preimage X) := by
    rw [excess_eq_rank_sub_rank_inf₂, ← g.rk_exact A, ← g.rk_exact (A ⊓ g.preimage X), g.image_inf_preimage, inf_assoc, inf_of_le_right (g.preimage_mono bot_le)]; ring
  simp only [Option.range_eq, Function.comp_def, Option.elim_none, Option.elim_some] at c
  rw [c, S.count_eq f one ez eζ o, e, r]; ring

end SteinbergRankThree.Coordinates.System
