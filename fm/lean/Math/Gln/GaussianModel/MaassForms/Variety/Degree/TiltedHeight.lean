import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.MaassForms.Variety.Defs

namespace Maass
open GaussianFoundations GaussianFoundations.Rules Lin.Sub
noncomputable section

variable {L : Lin} [World L] {κ : Type} [Finite κ] {A A' B C N N' : L.Sub κ} {Λ Λ' c : ℝ} {S : Set Site}

theorem Degree.dist_pieces (A B C : L.Sub κ) : dist (A ⊓ C) (B ⊓ C) + dist (A ⊔ C) (B ⊔ C) ≤ dist A B := by
  have a : rk (A ⊓ C ⊔ B ⊓ C) ≤ rk ((A ⊔ B) ⊓ C) := rk_mono (sup_le (by gcongr; simp) (by gcongr; simp))
  have b : rk (A ⊓ B ⊔ C) ≤ rk ((A ⊔ C) ⊓ (B ⊔ C)) := rk_mono (le_inf (by gcongr; simp) (by gcongr; simp))
  rw [dist_eq_rk, dist_eq_rk, dist_eq_rk, ← inf_inf_distrib_right, ← sup_sup_distrib_right]
  linarith [rk_sup_add_inf (A ⊔ B) C, rk_sup_add_inf (A ⊓ B) C]

theorem Degree.dist_inf_le (A B C : L.Sub κ) : dist (A ⊓ C) (B ⊓ C) ≤ dist A B := by simpa using dist_inf_inf A C B C
theorem Degree.dist_sup_le (A B C : L.Sub κ) : dist (A ⊔ C) (B ⊔ C) ≤ dist A B := by simpa using dist_sup_sup A C B C

theorem tiltHt_le (l : 0 ≤ Λ) (b : Bdl B) (A : L.Sub κ) : tiltHt Λ A ≤ ht B + Λ * dist B A :=
  ciInf_le (f := fun B : {B : L.Sub κ // Bdl B} => ht B.1 + Λ * dist B.1 A)
    ⟨0, Set.forall_mem_range.2 fun B => add_nonneg (ht_nonneg B.2) (by positivity)⟩ ⟨B, b⟩

theorem le_tiltHt (h : ∀ B, Bdl B → c ≤ ht B + Λ * dist B A) : c ≤ tiltHt Λ A :=
  have : Nonempty {B : L.Sub κ // Bdl B} := ⟨⊤, Bdl.top⟩
  le_ciInf fun B => h _ B.2

theorem tiltHt_nonneg (l : 0 ≤ Λ) (A : L.Sub κ) : 0 ≤ tiltHt Λ A := le_tiltHt fun _ b => add_nonneg (ht_nonneg b) (by positivity)
theorem tiltHt_le_ht (l : 0 ≤ Λ) (b : Bdl A) : tiltHt Λ A ≤ ht A := by simpa using tiltHt_le l b A
theorem tiltHt_le_dist (l : 0 ≤ Λ) (n : Neutral N) (A : L.Sub κ) : tiltHt Λ A ≤ Λ * dist N A := by simpa [n.2] using tiltHt_le l n.1 A
theorem tiltHt_neutral (l : 0 ≤ Λ) (n : Neutral A) : tiltHt Λ A = 0 := ((tiltHt_le_ht l n.1).trans n.2.le).antisymm (tiltHt_nonneg l A)

@[simp] theorem tiltHt_zero (A : L.Sub κ) : tiltHt 0 A = 0 :=
  le_antisymm (by simpa using tiltHt_le_dist le_rfl Neutral.top A) (tiltHt_nonneg le_rfl A)

theorem tiltHt_mono (l : 0 ≤ Λ) (l' : Λ ≤ Λ') (A : L.Sub κ) : tiltHt Λ A ≤ tiltHt Λ' A := le_tiltHt fun _ b => (tiltHt_le l b A).trans (by gcongr)

theorem exists_tiltHt (l : 0 ≤ Λ) (n : Neutral N) (le : A ≤ N) :
    ∃ B, Bdl B ∧ B ≤ N ∧ (∀ S, On S N → On S A → On S B) ∧ ht B + Λ * dist B A = tiltHt Λ A := by
  have b := subbundle_smoothing (2 * Λ) A Λ
  refine ⟨smoothing (2 * Λ) A Λ ⊓ N, Bdl.inf b n.1, inf_le_right, fun S o a => (On S).inf (on_smoothing a ..) o,
    le_antisymm (le_tiltHt fun X x => ?_) (tiltHt_le l (Bdl.inf b n.1) A)⟩
  have h := le_hp x (2 * Λ) A Λ
  have d := mul_le_mul_of_nonneg_left (Degree.dist_inf_le (smoothing (2 * Λ) A Λ) A N) l
  rw [hp_eq, abs_of_nonneg (by positivity)] at h
  rw [inf_eq_left.2 le, dist_eq_two_mul_excess (smoothing ..)] at d
  rw [dist_eq_two_mul_excess X]
  linarith [ht_inf_neutral b n]

theorem exists_tiltHt' (l : 0 ≤ Λ) (A : L.Sub κ) : ∃ B, Bdl B ∧ (∀ S, On S A → On S B) ∧ ht B + Λ * dist B A = tiltHt Λ A :=
  (exists_tiltHt l Neutral.top le_top).imp fun _ h => ⟨h.1, fun S => h.2.2.1 S (On S).top, h.2.2.2⟩

theorem slopesGe_of_tiltHt (l : 0 ≤ Λ) (e : ht B + Λ * dist B A = tiltHt Λ A) : SlopesGe 0 ⊥ B (-Λ) := slopesGe_zero.2 fun X x _ le => by
  have := mul_le_mul_of_nonneg_left (dist_triangle X B A) l
  rw [dist_of_le le] at this
  linarith [tiltHt_le l x A]

theorem slopesLe_of_tiltHt (l : 0 ≤ Λ) (e : ht B + Λ * dist B A = tiltHt Λ A) (N) : SlopesLe 0 B N Λ := slopesLe_zero.2 fun X x le _ => by
  have := mul_le_mul_of_nonneg_left (dist_triangle_left X A B) l
  rw [dist_of_le le] at this
  linarith [tiltHt_le l x A]

theorem dist_of_tiltHt (l : 0 ≤ Λ) (b : Bdl B) (e : ht B + Λ * dist B A = tiltHt Λ A) : Λ * dist B A ≤ 2 * (tiltHt Λ A - tiltHt (Λ / 2) A) := by
  linarith [tiltHt_le (Λ := Λ / 2) (by positivity) b A]

theorem tiltHt_le_add (l : 0 ≤ Λ) (A A' : L.Sub κ) : tiltHt Λ A ≤ tiltHt Λ A' + Λ * dist A A' := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' l A'
  linarith [tiltHt_le l b A, mul_le_mul_of_nonneg_left (dist_triangle_right B A A') l]

@[simp] theorem tiltHt_perm (g) (Λ : ℝ) (A : L.Sub κ) : tiltHt Λ (perm g A) = tiltHt Λ A :=
  (Function.Surjective.iInf_congr (fun B : {B : L.Sub κ // Bdl B} => (⟨perm g B.1, (subbundle_perm_iff g).2 B.2⟩ : {B : L.Sub κ // Bdl B}))
    (fun B => ⟨⟨perm g⁻¹ B.1, (subbundle_perm_iff _).2 B.2⟩, by simp⟩) fun B => by simp [ht_perm g B.2]).symm

theorem tiltHt_pieces (l : 0 ≤ Λ) (n : Neutral C) (A : L.Sub κ) : tiltHt Λ (A ⊓ C) + tiltHt Λ (A ⊔ C) ≤ tiltHt Λ A := le_tiltHt fun B b => by
  linarith [tiltHt_le l (Bdl.inf b n.1) (A ⊓ C), tiltHt_le l (Bdl.sup b n.1) (A ⊔ C), ht_sup_add_inf b n.1, n.2,
    mul_le_mul_of_nonneg_left (Degree.dist_pieces B A C) l]

theorem tiltHt_inf_neutral (l : 0 ≤ Λ) (n : Neutral C) (A : L.Sub κ) : tiltHt Λ (A ⊓ C) ≤ tiltHt Λ A := by
  linarith [tiltHt_pieces l n A, tiltHt_nonneg l (A ⊔ C)]

theorem tiltHt_sup_neutral (l : 0 ≤ Λ) (n : Neutral C) (A : L.Sub κ) : tiltHt Λ (A ⊔ C) ≤ tiltHt Λ A := by
  linarith [tiltHt_pieces l n A, tiltHt_nonneg l (A ⊓ C)]

theorem tiltHt_sup_le (l : 0 ≤ Λ) (A A' : L.Sub κ) : tiltHt Λ (A ⊔ A') ≤ tiltHt Λ A + tiltHt Λ A' := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' l A
  obtain ⟨B', b', -, e'⟩ := exists_tiltHt' l A'
  linarith [tiltHt_le l (Bdl.sup b b') (A ⊔ A'), ht_sup_le b b', mul_le_mul_of_nonneg_left (dist_sup_sup B B' A A') l]

theorem tiltHt_inf_le (l : 0 ≤ Λ) (A A' : L.Sub κ) : tiltHt Λ (A ⊓ A') ≤ tiltHt Λ A + tiltHt Λ A' := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' l A
  obtain ⟨B', b', -, e'⟩ := exists_tiltHt' l A'
  linarith [tiltHt_le l (Bdl.inf b b') (A ⊓ A'), ht_inf_le b b', mul_le_mul_of_nonneg_left (dist_inf_inf B B' A A') l]

theorem tiltHt_sup (l : 0 ≤ Λ) (n : Neutral N) (n' : Neutral N') (a : A ≤ N) (a' : A' ≤ N') (d : Disjoint N N') :
    tiltHt Λ (A ⊔ A') = tiltHt Λ A + tiltHt Λ A' := by
  have p := tiltHt_pieces l n (A ⊔ A')
  have q := tiltHt_inf_neutral l n' (A' ⊔ N)
  rw [sup_inf_assoc_of_le _ a, (d.mono_right a').symm.eq_bot, sup_bot_eq, sup_comm A A', sup_assoc, sup_eq_right.2 a, sup_comm A' A] at p
  rw [sup_inf_assoc_of_le _ a', d.eq_bot, sup_bot_eq] at q
  linarith [tiltHt_sup_le l A A']

variable {Q E : L.Sub Unit}

theorem tiltHt_inf_pow_le (l : 0 ≤ Λ) (q : Neutral Q) (i : Indep A Q) : tiltHt Λ (A ⊓ Q.pow κ) ≤ rk Q * tiltHt Λ A := by
  obtain ⟨B, b, o, e⟩ := exists_tiltHt' l A
  have j : Indep B Q := Exists.imp (fun S h => ⟨o S h.1, h.2⟩) i
  have := tiltHt_le l (Bdl.inf b (Bdl.pow q.1)) (A ⊓ Q.pow κ)
  rw [ht_inf_pow b q.1 j, dist_inf_pow j i, q.2] at this
  rw [← e]; linarith

theorem tiltHt_inf_pow (l : 0 ≤ Λ) (q : Neutral Q) (e : Neutral E) (c : IsCompl Q E) (i : Indep A Q) (j : Indep A E) :
    tiltHt Λ (A ⊓ Q.pow κ) = rk Q * tiltHt Λ A := by
  have p := tiltHt_sup_le l (A ⊓ Q.pow κ) (A ⊓ E.pow κ)
  have r : rk E = 1 - rk Q := by have := rk_sup_add_inf Q E; simp [c.sup_eq_top, c.inf_eq_bot] at this; linarith
  have s := tiltHt_inf_pow_le l e j
  rw [← inf_pow_sup i j, c.sup_eq_top, pow_top, inf_top_eq] at p
  rw [r] at s
  linarith [tiltHt_inf_pow_le l q i]

theorem tiltHt_mix {α : Type*} [Fintype α] {Q : Partition L α} {A : α → L.Sub κ} (l : 0 ≤ Λ) (q : Q.In Neutral) (o : ∀ a, Q.Off (A a)) :
    tiltHt Λ (Q.mix A) = ∑ a, rk (Q a) * tiltHt Λ (A a) := by
  classical
  have n (s : Finset α) : Neutral (s.sup Q) := Neutral.finsetSup fun a _ => q a
  unfold Partition.mix
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simpa using tiltHt_neutral l Neutral.bot
  | cons a s m h =>
    have d (s : Finset α) (m : a ∉ s) : Disjoint (Q a) (s.sup Q) := by simpa using Q.disjoint_sup (s := {a}) (t := s) (by simpa)
    rw [Finset.sup_cons, Finset.sum_cons, ← h, tiltHt_sup l (Neutral.pow (q a)) (Neutral.pow (n s)) inf_le_right,
      tiltHt_inf_pow l (q a) (n (Finset.univ.erase a)) ⟨d _ (by simp), _⟩ (o a a) (Indep.finsetSup fun b _ => (o a b).symm).symm]
    · rw [codisjoint_iff, ← Finset.sup_insert]; simp
    · exact Finset.sup_le fun b m => inf_le_right.trans (by gcongr; exact Finset.le_sup m)
    · rw [disjoint_iff, ← pow_inf, (d s m).eq_bot, pow_bot]

end
end Maass
