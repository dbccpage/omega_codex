import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset

variable {κ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D a d : κ → ℕ} {n : ℕ} {s : Fin n → S} {ε η : ℝ} {E : Graded sec D}

variable (E) in
abbrev whole : E.Sub := ⟨E.top, E.bot_le, fun _ => le_rfl, E.act_top⟩

variable (E) in
abbrev null : E.Sub := ⟨E.bot, fun _ => le_rfl, E.bot_le, E.act_bot⟩

theorem rk_inf_preimage {L : Lin} [Ranked L] {ι μ : Type} [Finite ι] [Finite μ] (f : L.Map ι μ) (X Y) :
    rk (X ⊓ f.preimage Y) = rk X - exc (f.image X) Y := by
  have := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, inf_of_le_right (f.preimage_mono _root_.bot_le)] at this
  linarith [f.rk_exact X, excess_eq_rank_sub_rank_inf₂ (f.image X) Y]

section
variable (h : ∀ i, s i ∈ sec d) (l : a + n • d ≤ D) (A B : E.Sub) (k : B.obj ≤ A.obj)
include h l

theorem diff_mem {f I} (m : ∀ i ∈ I, f (I.erase i) ∈ A.obj (a + #(I.erase i) • d)) : E.diff a d s f I ∈ A.obj (a + #I • d) :=
  sum_mem fun i k => zsmul_mem (A.act_mem (degree_erase k) (degree_le l I) (h i) (m i k)) _

theorem diff_diff {f} (m : ∀ I, f I ∈ E.top (a + #I • d)) (I) : E.diff a d s (E.diff a d s f) I = 0 := by
  let t (i j : Fin n) := ((-1 : ℤ) ^ #(I.filter (· < i)) * (-1) ^ #((I.erase i).filter (· < j))) •
    E.act (a + #((I.erase i).erase j) • d) (a + #I • d) (s i * s j) (f ((I.erase i).erase j))
  have k {i j} (m : i ∈ I) (l : i < j) : t i j + t j i = 0 := by
    simp only [t, filter_erase]
    rw [mul_comm (s j), erase_right_comm (a := j), ← add_smul, erase_eq_of_notMem (a := j) (s := I.filter _) (by simp [l.le]),
      ← card_erase_add_one (s := I.filter (· < j)) (mem_filter.2 ⟨m, l⟩)]
    simp [pow_succ, mul_comm]
  have e : E.diff a d s (E.diff a d s f) I = ∑ p ∈ I.offDiag, t p.1 p.2 := by
    rw [sum_finset_product I.offDiag I I.erase (by grind)]
    simp only [diff, t, map_sum, map_zsmul, smul_sum, mul_smul]
    exact sum_congr rfl fun i p => sum_congr rfl fun j q => by rw [E.act_mul (degree_erase q) (degree_erase p) (degree_le l I) (h i) (h j) (m _)]
  refine e.trans (sum_involution (fun p _ => p.swap) (fun p m => ?_) (by grind) (by grind) (by simp))
  obtain ⟨i, j, o⟩ := mem_offDiag.1 m
  exact o.lt_or_gt.elim (k i) fun l => (add_comm _ _).trans (k j l)

theorem image_chains_le : (E.koszul a d s).image (chains a d n A.obj) ≤ chains a d n A.obj := Lin.Map.image_le_iff.2 fun f m => by
  rw [Lin.Map.mem_preimage, koszul_apply]
  exact mem_chains.2 fun I => diff_mem h l A fun _ _ => mem_chains.1 m _

theorem image_le_preimage {X} (k : X ≤ chains a d n E.top) (Y) : (E.koszul a d s).image X ≤ (E.koszul a d s).preimage Y :=
  Lin.Map.image_le_iff.2 fun f m => by simp [koszul_apply, diff_diff h l (mem_chains.1 (k m))]

variable (E) in
theorem defect_eq : E.defect a d s =
    rk (chains a d n E.top) - rk (chains a d n E.bot) - 2 * exc ((E.koszul a d s).image (chains a d n E.top)) (chains a d n E.bot) := by
  rw [defect, excess_of_ge₂ (sup_le (le_inf (image_chains_le h l E.whole) (image_le_preimage h l le_rfl _))
    (le_inf (chains_mono E.bot_le) (Lin.Map.image_le_iff.1 (image_chains_le h l E.null)))), rk_inf_preimage, exc]
  ring

theorem abs_euler_le : |∑ i ∈ range (n + 1), (-1) ^ i * n.choose i * E.rank (a + i • d)| ≤ E.defect a d s := by
  let X (p : ℕ) := Lin.Sub.pi fun I : Finset (Fin n) => (if Even (p + #I) then E.whole else E.null).obj (a + #I • d)
  have k (p : ℕ) : -(-1) ^ p * ∑ I : Finset (Fin n), (-1) ^ #I * E.rank (a + #I • d) ≤ E.defect a d s := by
    have u : chains a d n E.top ≤ X p ⊔ X (p + 1) := fun f m => Lin.Sub.mem_sup.2 <|
      have t (p : ℕ) : (fun q => if Even (p + #q.1) then f q else 0) ∈ X p := Lin.Sub.mem_pi.2 fun I => by
        dsimp only; split_ifs; exacts [mem_chains.1 m I, zero_mem _]
      ⟨_, t p, _, t (p + 1), funext fun q => by
        simp only [Pi.add_apply, add_right_comm p 1, Nat.even_add_one, ite_not]; split_ifs <;> simp⟩
    have v : (E.koszul a d s).image (X (p + 1)) ≤ X p := Lin.Map.image_le_iff.2 fun f m => by
      rw [Lin.Map.mem_preimage, koszul_apply]
      refine Lin.Sub.mem_pi.2 fun I => diff_mem h l _ fun i k => ?_
      simpa only [add_assoc p, add_comm 1, card_erase_add_one k] using Lin.Sub.mem_pi.1 m (I.erase i)
    have w := rk_mono (sup_le (le_inf v (image_le_preimage h l (fun f m => mem_chains.2 fun I => Sub.le_top _ _ (Lin.Sub.mem_pi.1 m I)) _))
      (le_inf (fun f m => Lin.Sub.mem_pi.2 fun I => Sub.bot_le _ _ (mem_chains.1 m I)) (Lin.Map.image_le_iff.1 (image_chains_le h l E.null))))
    have x := (excess_mono₃ (((E.koszul a d s).image_mono u).trans_eq (Lin.Map.image_sup ..)) le_rfl).trans (excess_sup_le₂ _ _ (chains a d n E.bot))
    have y : -(-1) ^ p * ∑ I : Finset (Fin n), (-1) ^ #I * E.rank (a + #I • d) =
        rk (chains a d n E.top) + rk (chains a d n E.bot) - 2 * rk (X p) := by
      simp only [X, chains, rk_pi, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, neg_mul, ← mul_assoc, ← pow_add]
      refine sum_congr rfl fun I _ => ?_
      rw [neg_one_pow_eq_ite, rank]
      split_ifs <;> ring
    rw [rk_inf_preimage] at w
    rw [y, E.defect_eq h l]
    simp only [exc] at w x ⊢
    linarith
  have e := sum_powerset_apply_card (fun i => (-1) ^ i * E.rank (a + i • d)) (x := (univ : Finset (Fin n)))
  simp only [powerset_univ, card_fin, nsmul_eq_mul (α := ℝ), ← mul_assoc, mul_comm (n.choose _ : ℝ)] at e
  simp only [mul_right_comm _ (E.rank _)] at e
  exact e ▸ abs_le.2 ⟨by linarith [k 0], by linarith [k 1]⟩

theorem exists_connecting : ∃ δ, 0 ≤ δ ∧ δ ≤ B.graded.defect a d s ∧ δ ≤ (A.quot B k).defect a d s ∧
    A.graded.defect a d s + 2 * δ = B.graded.defect a d s + (A.quot B k).defect a d s := by
  have e (A : E.Sub) : A.graded.koszul a d s = E.koszul a d s := rfl
  have e' : (A.quot B k).koszul a d s = E.koszul a d s := rfl
  simp only [defect_eq _ h l, e, e']
  have x := image_chains_le h l A
  have z : _ ≤ chains a d n E.bot := image_chains_le h l E.null
  have p : chains a d n _ ≤ _ := chains_mono k
  have q : chains a d n _ ≤ _ := chains_mono B.bot_le
  have o := image_le_preimage h l (chains_mono A.le_top)
  set f := E.koszul a d s
  set X := chains a d n A.obj
  set Y := chains a d n B.obj
  set Z := chains a d n E.bot
  have t : exc (f.image X) (f.image Y ⊔ Z) = exc (f.image X) Z - exc (f.image Y) Z := by
    simp only [exc, ← sup_assoc, sup_of_le_left (f.image_mono p)]; ring
  refine ⟨exc (f.image X) Z - exc (f.image Y) Z - exc (f.image X) Y, ?_, ?_, ?_, by ring⟩
  · exact sub_nonneg.2 (t ▸ excess_mono₃ le_rfl (sup_le (image_chains_le h l B) q))
  · have := excess_mono₃ (le_inf inf_le_right (inf_le_left.trans (o Z)) : f.image X ⊓ Y ≤ _) (le_refl Z)
    rw [excess_of_ge₂ (le_inf q (Lin.Map.image_le_iff.1 z)), rk_inf_preimage, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right q] at this
    linarith [excess_eq_rank_sub_rank_inf₂ (f.image X) Y, excess_eq_rank_sub_rank_inf₂ (f.image X) Z]
  · have := (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 (sup_le (o (f.image Y ⊔ Z)) (Lin.Map.image_le_iff.1 le_sup_left)))).trans (f.excess_image_le₄ X _)
    rw [t, excess_of_ge₂ (sup_le x p)] at this
    linarith [show exc (f.image X) Y = _ - _ from rfl]

theorem defect_mid_le : A.graded.defect a d s ≤ B.graded.defect a d s + (A.quot B k).defect a d s := by
  obtain ⟨_, _, _, _, _⟩ := exists_connecting h l A B k; linarith

theorem defect_sub_le : B.graded.defect a d s ≤ A.graded.defect a d s + (A.quot B k).defect a d s := by
  obtain ⟨_, _, _, _, _⟩ := exists_connecting h l A B k; linarith

theorem defect_quot_le : (A.quot B k).defect a d s ≤ A.graded.defect a d s + B.graded.defect a d s := by
  obtain ⟨_, _, _, _, _⟩ := exists_connecting h l A B k; linarith

end

variable [DecidableEq κ] {n : κ → ℕ} {x : ∀ j, Fin (n j) → S} {A B : E.Sub} {k : B.obj ≤ A.obj} {θ : ℝ}

theorem Regular.mid (b : B.graded.Regular x ε) (q : (A.quot B k).Regular x η) (h : ∀ j i, x j i ∈ sec (Pi.single j 1))
    (e : ε + η ≤ θ := by linarith) : A.graded.Regular x θ := fun j a l => by linarith [defect_mid_le (h j) l A B k, b j a l, q j a l]

theorem Regular.sub (m : A.graded.Regular x ε) (q : (A.quot B k).Regular x η) (h : ∀ j i, x j i ∈ sec (Pi.single j 1))
    (e : ε + η ≤ θ := by linarith) : B.graded.Regular x θ := fun j a l => by linarith [defect_sub_le (h j) l A B k, m j a l, q j a l]

theorem Regular.quot (m : A.graded.Regular x ε) (b : B.graded.Regular x η) (h : ∀ j i, x j i ∈ sec (Pi.single j 1))
    (e : ε + η ≤ θ := by linarith) : (A.quot B k).Regular x θ := fun j a l => by linarith [defect_quot_le (h j) l A B k, m j a l, b j a l]

end SteinbergRankThree.Picard.Graded
