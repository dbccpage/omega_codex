import Gln.GaussianModel.RankTwo.Planes.Words.ShadowExistence
import Gln.GaussianModel.RankTwo.Planes.Words.Operations

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations GaussianFoundations.Nullstellensatz Maass Lin.Sub Finset
open scoped BigOperators
variable {L : Lin} [World L] {T T' H : Type} [Fintype T] [Fintype T'] [Fintype H] {S J S' J' : Set Site} {Y : T → L.Sub Unit} {r : ℝ}

namespace Word

theorem sols_sub (I : L.Sub T) (Y Z) : sols I Y - sols I (fun t => Y t ⊓ Z t) = exc (I ⊓ diag Y) (diag Z) / Fintype.card T := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, Diagonal.inf_eq, sub_div]; rfl

theorem excess_diag (Y Z : T → L.Sub Unit) : exc (diag Y) (diag Z) = ∑ t, exc (Y t) (Z t) := by
  simp only [exc, Diagonal.sup_eq, Diagonal.rk_eq, sum_sub_distrib]

variable [Nonempty T] [Nonempty T'] [Nonempty H] (x : Word L T S J)

theorem flag_max (r) (y : ∀ t, On S (Y t)) : rk (x.sub ⊓ diag Y) - r * rk (diag Y) ≤ rk (x.sub ⊓ diag (x.flag · r)) - r * rk (diag (x.flag · r)) := by
  have := x.isShade.max r y
  simp only [sols, Fintype.expect_eq_sum_div_card, ← Diagonal.rk_eq, ← mul_div_assoc, ← sub_div] at this
  exact (div_le_div_iff_of_pos_right (by positivity)).1 this

theorem excess_flag_le (r) (y : ∀ t, On S (Y t)) : exc (x.sub ⊓ diag Y) (diag (x.flag · r)) ≤ r * exc (diag Y) (diag (x.flag · r)) := by
  have a := x.flag_max r fun t => Class.sup _ (y t) (x.isShade.mem t r)
  rw [← Diagonal.sup_eq] at a
  generalize diag (x.flag · r) = B at a ⊢
  have b : exc (x.sub ⊓ diag Y) B ≤ exc (x.sub ⊓ (diag Y ⊔ B)) (x.sub ⊓ B) := excess_mono₃ (by gcongr; simp) inf_le_right
  rw [excess_of_ge₂ (inf_le_inf_left _ le_sup_right)] at b; rw [exc.eq_1 (diag Y)]; linarith

theorem le_excess_flag (r) (y : ∀ t, On S (Y t)) : r * exc (diag (x.flag · r)) (diag Y) ≤ exc (x.sub ⊓ diag (x.flag · r)) (diag Y) := by
  have a := x.flag_max r fun t => Class.inf _ (x.isShade.mem t r) (y t)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, Diagonal.inf_eq]; linarith

theorem le_flag (y : ∀ t, On S (Y t)) (l : ∀ Z : T → _, (∀ t, On S (Z t)) → r * exc (diag Y) (diag Z) ≤ exc (x.sub ⊓ diag Y) (diag Z)) (t) :
    Y t ≤ x.flag t r := by
  refine ge_of_tendsto ((x.flag t).tendsto_lt r) (eventually_nhdsWithin_of_forall fun s (k : s < r) => ?_)
  have a := (l _ (x.isShade.mem · s)).trans (x.excess_flag_le s y)
  have b := (single_le_sum (fun t _ => exc_nonneg (Y t) (x.flag t s)) (mem_univ t)).trans_eq (excess_diag ..).symm
  exact excess_eq_zero₂.1 (le_antisymm (b.trans (by nlinarith)) (exc_nonneg ..))

theorem flag_move (g t r) : (x.move g).flag t r = perm g (x.flag t r) := by
  have e (Z : T → L.Sub Unit) : sols (perm g x.sub) (fun t => perm g (Z t)) = sols x.sub Z := by
    rw [sols, sols, ← Diagonal.emb_eq, ← (perm g).rk_eq (x.sub ⊓ _)]; congr 2; simp
  have m (t Z) : ((x.flag t).map (.ofEmb (perm g))).meanOn (perm g Z) = _ := (Flag.Map.isEmb_ofEmb (perm g)).meanOn (x.flag t) Z
  have h := x.isShade
  rw [(x.move g).isShade.unique (γ := fun t => (x.flag t).map (.ofEmb (perm g)))]; · rfl
  refine ⟨fun t r => on_image_perm.2 (h.mem t r), fun t => (h.lawSupportedIn₃ t).map _, fun {Z} z => ?_,
    fun r => (e _).trans ((h.eq r).trans (expect_congr rfl fun t _ => (m t _).symm))⟩
  obtain ⟨Z, rfl⟩ : ∃ Y : T → _, (fun t => perm g (Y t)) = Z := ⟨_, funext fun t => perm_perm_inv g (Z t)⟩
  simp only [move, e, m]; exact h.le fun t => on_image_perm.1 (z t)

theorem flag_join (x : H → Word L T S J) (a t) : (join x).flag (a, t) = (x a).flag t := by
  rw [(join x).isShade.unique (γ := fun p => (x p.1).flag p.2)]
  refine ⟨fun p => (x p.1).isShade.mem p.2, fun p => (x p.1).isShade.lawSupportedIn₃ p.2, fun z => ?_, fun r => ?_⟩ <;>
    rw [join, sols_pi, ← univ_product_univ, expect_product]
  exacts [expect_le_expect fun a _ => (x a).isShade.le fun _ => z _, expect_congr rfl fun a _ => (x a).isShade.eq r]

theorem le_excess_tensor (c : S.Countable ∧ J.Countable) (d : Disjoint S J) (r) {C : L.Sub T'} (o : On (S ∪ J)ᶜ C) {Z} (z : ∀ t, On Jᶜ (Z t)) :
    r * exc ((diag (x.flag · r)).tens C) (diag Z) ≤ exc ((x.sub ⊓ diag (x.flag · r)).tens C) (diag Z) := by
  obtain ⟨R, -, a, z'⟩ := On.exists_countable_family z
  obtain ⟨R', -, a', o'⟩ := On.exists_countable_family fun _ : Unit => o
  obtain ⟨Φ, p, -, -, f⟩ := exists_fresh_packing L T' ((c.1.union c.2).union (a.union a'))
  let X (t) := pack Φ (C ⊓ diag fun t' => Z (t, t'))
  have key {A : L.Sub T} (u : On (S ∪ J) A) : exc (A.tens C) (diag Z) = Nat.card T' * (rk (pack Φ C) * rk A - rk (A ⊓ diag X)) := by
    have i : On (S ∪ J ∪ (R ∪ R')) C := On.inr (On.inr (o' ()))
    have := p.rk_packAlong (On.indep_compl (Class.inf _ (Class.left _ (On.inl u))
      (Class.pi _ fun t => Class.inf _ i (Diagonal.mem_class fun t' => On.inr (On.inl (z' (t, t')))))) f)
    rw [(p.along T).pack_inf, pack_pi p, p.pack_left (On.indep_compl (On.inl u) f)] at this
    rw [excess_eq_rank_sub_rank_inf₂, tens_inf_diag, rk_tens (On.indep_compl u o), p.rk_pack (On.indep_compl i f), this, Nat.card_eq_fintype_card]; field_simp
  have h := x.isShade_off c d
  have m (t r) : On (S ∪ J) (x.flag t r) := On.inl (x.isShade.mem t r)
  have q {A : L.Sub Unit} (u : On (S ∪ J) A) := (On.indep_compl u (Class.pack _ (On.mono f (by grind)) o)).rk_inf
  have e (t) : (x.flag t).meanOn (x.flag t r ⊓ pack Φ C) = rk (pack Φ C) * (x.flag t).meanOn (x.flag t r) :=
    (Flag.integrates_meanOn ..).unique ((Flag.integrates_meanOn ..).mul _) fun s => by
      rw [← inf_assoc, q (m t r), q (Class.inf _ (m t s) (m t r))]; split <;> ring
  have l := sum_le_sum (s := univ) fun t _ => Nullstellensatz.Shadow.le_meanOn_sub (y := x.flag t) (s := r)
    (inf_le_inf_left (x.flag t r) (show X t ≤ pack Φ C from pack_mono inf_le_left)) inf_le_left
  have u := h.le (Z := fun t => x.flag t r ⊓ X t) fun t => Class.inf _ (h.mem t r)
    (Class.pack _ (On.mono f (by grind)) (Class.inf _ (On.mono o (by grind)) (Diagonal.mem_class fun _ => z _)))
  have v := h.eq r
  simp only [sols, Fintype.expect_eq_sum_div_card] at u v
  rw [div_le_div_iff_of_pos_right (by positivity)] at u; rw [div_left_inj' (by positivity)] at v
  simp only [e, q (m _ _), ← mul_sum, sum_sub_distrib, ← sum_mul, ← v, ← Diagonal.rk_eq] at l
  rw [key (Diagonal.mem_class (m · r)), key (Class.inf _ x.on (Diagonal.mem_class (m · r))), mul_left_comm, inf_assoc, Diagonal.inf_eq]
  gcongr _ * ?_; linarith

theorem flag_mul (y : Word L T' S' J') (c : S.Countable ∧ J.Countable) (c' : S'.Countable ∧ J'.Countable) (d : Disjoint S J) (d' : Disjoint S' J')
    (k : Disjoint (S ∪ J) (S' ∪ J')) (p : 0 ≤ r) (r' t t') : x.flag t r ⊓ y.flag t' r' ≤ (mul k x y).flag (t, t') (r * r') := by
  refine le_flag _ (Y := fun p => x.flag p.1 r ⊓ y.flag p.2 r')
    (fun _ => Class.inf _ (On.inl (x.isShade.mem ..)) (On.inr (y.isShade.mem ..))) (fun Z z => ?_) (t, t')
  have e (A : L.Sub T) (C : L.Sub T') : exc (A.tens C) (diag Z) = exc (C.tens A) (diag fun t => Z t.swap) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_tens_comm]; simpa [Diagonal.top_eq] using rk_tens_comm A C fun _ => ⊤
  rw [show (diag fun p : T × T' => x.flag p.1 r ⊓ y.flag p.2 r') = (diag (x.flag · r)).tens (diag (y.flag · r')) by
    ext; simpa [Diagonal.mem_iff, forall_and] using fun _ => forall_comm, mul, tens_inf_tens]
  refine le_trans ?_ (x.le_excess_tensor c d r (On.compl (Class.inf _ y.on (On.inl (Diagonal.mem_class (y.isShade.mem · r')))) k)
    fun t => On.mono (z t) (d.union_left (k.symm.mono (by simp) (by simp))).subset_compl_right)
  rw [e, e, mul_assoc]; gcongr
  exact y.le_excess_tensor c' d' r' (On.mono (Diagonal.mem_class (x.isShade.mem · r)) (by grind))
    fun t => On.mono (z _) (Disjoint.union_left (k.mono (by simp) (by simp)) d').subset_compl_right

variable {x} {y : H → Word L T S J'} (e : ∀ Z, (∀ t, On S (Z t)) → sols x.sub Z = 𝔼 a, sols (y a).sub Z)
include e

omit [Nonempty H] in
theorem exc_inf_diag_eq_expect {Z : T → L.Sub Unit} (o : ∀ t, On S (Y t)) (z : ∀ t, On S (Z t)) : exc (x.sub ⊓ diag Y) (diag Z) = 𝔼 a, exc ((y a).sub ⊓ diag Y) (diag Z) := by
  rw [← div_left_inj' (c := (Fintype.card T : ℝ)) (by positivity), expect_div]
  simp only [← sols_sub, expect_sub_distrib, e _ o, e _ fun t => Class.inf _ (o t) (z t)]

theorem le_flag_mean (a t r) : (y a).flag t (Fintype.card H * r) ≤ x.flag t r := by
  have m := ((y a).isShade.mem · (Fintype.card H * r))
  refine x.le_flag m (fun Z z => ?_) t
  rw [exc_inf_diag_eq_expect e m z, Fintype.expect_eq_sum_div_card, le_div_iff₀' (by positivity), ← mul_assoc]
  exact ((y a).le_excess_flag _ z).trans (single_le_sum (f := fun b => exc ((y b).sub ⊓ _) _) (fun _ _ => exc_nonneg ..) (mem_univ a))

theorem excess_flag_mean_le (p : 0 < r) {ε : ℝ} (q : 0 < ε) : 𝔼 t, exc (x.flag t r) (univ.sup fun a => (y a).flag t (ε * r)) ≤ ε * 𝔼 t, rk (x.flag t r) := by
  simp only [Fintype.expect_eq_sum_div_card, ← excess_diag, ← Diagonal.rk_eq, ← mul_div_assoc]; gcongr ?_ / _
  have m := (x.isShade.mem · r)
  have z (t) : On S (univ.sup fun a => (y a).flag t (ε * r)) := Class.finsetSup _ fun a _ => (y a).isShade.mem ..
  refine le_of_mul_le_mul_left ((x.le_excess_flag r z).trans ((exc_inf_diag_eq_expect e m z).trans_le (expect_le univ_nonempty fun a i => ?_))) p
  refine ((excess_mono₃ le_rfl ?_).trans ((y a).excess_flag_le (ε * r) m)).trans (by grw [excess_le_rk₂]; linarith)
  unfold diag; gcongr with t; exact le_sup (f := fun a => (y a).flag t (ε * r)) i

end Word
end RankTwoForms.Planes.Letters
