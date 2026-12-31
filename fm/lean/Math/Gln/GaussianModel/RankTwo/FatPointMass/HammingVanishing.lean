import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {α P : Type} {S U : Set Site} {X X' B B' : K.Sub Unit} {θ d e e' : ℝ}

theorem lat_sup_indep (i : Indep X B) : lat (X ⊔ B) = lat X ⊔ lat B := lat_sup (red.map_sup_of_indep i)

theorem redMod_sup (i : Indep X B) : redMod θ (X ⊔ B) = redMod θ X ⊔ redMod θ B := by
  rw [← fibMod_lat, lat_sup_indep i, fibMod_sup (by simp)]; simp

theorem excess_sup_redMod {V W : (K.Red θ).Sub Unit} (p : 0 < θ) (b : On S B) (v : On Sᶜ V) (w : On Sᶜ W) :
    exc V (W ⊔ redMod θ B) = exc V W * (1 - rk B) := by
  have {V : (K.Red θ).Sub Unit} (v : On Sᶜ V) : rk (V ⊔ redMod θ B) = rk B + rk V * (1 - rk B) := by
    have l := (lies_raiseMod V).2 v
    have e := len_mul_left (raiseMod V) (ball θ) (lat B) (within_ball (raiseMod_le_ball V) _)
    rw [mul_lat, mul_lat, len_inf_of_le inf_le_right] at e
    have : rk (V ⊓ redMod θ B) = rk V * rk B := by
      conv_lhs => rw [← fibMod_raiseMod V, ← fibMod_sub, ← fibMod_inf (ball_le_raiseMod V), rk_fibMod _]
      rw [rkMod_of_le (inf_le_of_left_le (by simp)), e, rk_eq_len V, freeRk_lat, mul_div_right_comm]
    have a := excess_eq_rank_sub_rank_inf₂ V (redMod θ B)
    simp [exc] at a; linarith
  rw [exc, exc, ← sup_assoc, this (Class.sup _ v w), this w]; ring

def Small (θ e : ℝ) (X B : K.Sub Unit) : Prop := exc (redMod θ X) (redMod θ B) ≤ e * (1 - rk B)

theorem Small.extend (h : Small θ e X B) (p : 0 < θ) (x : On S X) (b : On S B) (b' : On Sᶜ B') : Small θ e X (B ⊔ B') := by
  have i := On.indep_compl b b'
  rw [Small, redMod_sup i, excess_sup_redMod p b' ((redMod θ).on (by simpa)) ((redMod θ).on (by simpa)), i.rk_sup, sub_sub_cancel, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sub_nonneg.2 (rk_le_one _))

theorem Small.sup (h : Small θ e X B) (h' : Small θ e' X' B') (p : 0 < θ) (x : On S X) (b : On S B) (x' : On Sᶜ X') (b' : On Sᶜ B') :
    Small θ (e + e') (X ⊔ X') (B ⊔ B') := by
  rw [Small, redMod_sup (On.indep_compl x x'), add_mul]
  exact (excess_sup_le₂ ..).trans (add_le_add (h.extend p x b b') (sup_comm B' B ▸ h'.extend p x' b' (by simpa)))

variable {T : α → Set Site} {Z A : α → K.Sub Unit} {e : α → ℝ}

theorem small_finsetSup (dT : Pairwise fun a b => Disjoint (T a) (T b)) (oZ : ∀ a, On (T a) (Z a)) (oA : ∀ a, On (T a) (A a)) (p : 0 < θ)
    (h : ∀ a, Small θ (e a) (Z a) (A a)) (s : Finset α) : Small θ (∑ a ∈ s, e a) (s.sup Z) (s.sup A) := by
  induction s using Finset.cons_induction with
  | empty => simp [Small]
  | cons a s n ih =>
    have off {X : α → K.Sub Unit} (x : ∀ i, On (T i) (X i)) : On (T a)ᶜ (s.sup X) := Class.finsetSup _ fun j m => On.compl (x j) (dT fun e => n (e ▸ m))
    rw [sum_cons, sup_cons, sup_cons]; exact (h a).sup ih p (oZ a) (oA a) (off oZ) (off oA)

theorem small_atLeast (dT : Pairwise fun a b => Disjoint (T a) (T b)) (oZ : ∀ a, On (T a) (Z a)) (oA : ∀ a, On (T a) (A a)) (p : 0 < d)
    (h : ∀ a, Small d (e a) (Z a) (A a)) (s : Finset α) {r : ℕ} (r0 : 0 < r) : Small (r * d) ((∑ a ∈ s, e a) / r) (atLeast s Z r) (s.sup A) := by
  classical
  suffices ∃ U : K.Mod Unit, (∀ a ∉ s, Lies (T a)ᶜ U) ∧ U ≲ ball 0 ⊔ sub (s.sup A) ∧
      len U (ball 0 ⊔ sub (s.sup A)) ≤ d * (∑ a ∈ s, e a) * (1 - rk (s.sup A)) ∧ ∀ r, lat (atLeast s Z r) ≤ twist (r * d) U by
    obtain ⟨U, -, w, l, h⟩ := this
    rw [Small, ← excMod_eq_excess, excMod, div_le_iff₀ (by positivity)]
    rw [← len_twist (r * d) _ _ w, Hom.map_sup, twist_sub, twist_ball, add_zero, sup_comm] at l
    exact (len_mono_left (h r) _).trans (l.trans_eq (by field_simp))
  induction s using Finset.induction with
  | empty => exact ⟨ball 0, by sites, by simp, by simp, by rintro (_ | r) <;> simp⟩
  | insert a s n ih =>
    obtain ⟨U, o, w, l, le⟩ := ih
    have off {X : α → K.Sub Unit} (x : ∀ i, On (T i) (X i)) (j) (m : j ∈ s) : On (T a)ᶜ (X j) := On.compl (x j) (dT fun e => n (e ▸ m))
    have oH (r) : On (T a)ᶜ (atLeast s Z r) := Class.atLeast _ (off oZ)
    have ins (r) := atLeast_insert_indep (k := r) n fun j m => (On.indep_compl (oZ a) (off oZ j m)).symm
    have oB : On (T a)ᶜ (s.sup A) := Class.finsetSup _ (off oA)
    have oU := o a n; have oz := oZ a; have oa := oA a
    rw [sup_insert, sum_insert n, sup_comm (A a)]
    generalize s.sup A = B at *
    have oM : Lies (T a)ᶜ (ball 0 ⊔ sub B) := by sites
    have oN : Lies (T a) (ball 0 ⊔ sub (A a)) := by sites
    have f (B : K.Sub Unit) : frk (ball 0 ⊔ sub B) = 1 - rk B := by rw [← lat_top, lat_sup_sub, excess_of_ge₂ le_top]; simp
    obtain ⟨V, oV, wV, lV, b, z⟩ : ∃ V : K.Mod Unit, Lies (T a) V ∧ V ≲ ball 0 ⊔ sub (A a) ∧ len V (ball 0 ⊔ sub (A a)) ≤ d * (e a * (1 - rk (A a))) ∧
        ball 0 ⊔ sub (A a) ≤ V ∧ lat (Z a) ≤ twist d V := by
      refine ⟨twist (-d) (lat (Z a)) ⊔ (ball 0 ⊔ sub (A a)), by sites, by within, ?_, le_sup_right, le_twist_iff.2 le_sup_left⟩
      rw [len_sup, len_twist_left .., Hom.map_sup, twist_sub, twist_ball, neg_neg, add_zero, sup_comm, ← mul_excMod _ _ p, excMod_eq_excess ..]
      gcongr; exact h a
    have prod {X Y s t} (x : On (T a)ᶜ X) (y : On (T a) Y) (hx : lat X ≤ twist s U) (hy : lat Y ≤ twist t V) : lat (X ⊓ Y) ≤ twist (t + s) (U * V) := by
      simpa [lat_mul_lat (On.indep_compl y x).symm, twist_twist] using mul_le_mul_of_apart hx hy
    have one (r) : lat (atLeast s Z r) ≤ twist (r * d) (U * V) := by
      simpa using prod (t := 0) (oH r) (Class.top _) (le r) (by simpa using le_sup_left.trans b)
    have m : (ball 0 ⊔ sub B) * (ball 0 ⊔ sub (A a)) = ball 0 ⊔ sub (B ⊔ A a) := by rw [sup_sub_mul_sup_sub (Apart.symm ⟨T a, by sites, by sites⟩)]; simp
    refine ⟨U * V, fun j k => ?_, m ▸ w.mul wV, ?_, ?_⟩
    · rw [mem_insert, not_or] at k; exact Lies.mul (o j k.2) (by sites [dT k.1])
    · have p1 := sub_nonneg.2 (rk_le_one B); have p2 := sub_nonneg.2 (rk_le_one (A a))
      refine (m ▸ len_mul_mul_le _ _ _ _ w wV).trans ?_
      rw [(show V ≋ ball 0 ⊔ sub (A a) by within).freeRk_eq, f, f, (On.indep_compl oa oB).symm.rk_sup]
      grw [l, lV]; exact le_of_eq (by ring)
    · rintro (_ | r)
      · simpa using one 0
      have i := atLeast_antitone s Z r.le_succ
      rw [ins, inf_comm, ← sup_inf_assoc_of_le _ i, lat_inf, lat_sup_indep (On.indep_compl oz (oH _)).symm, sup_inf_assoc_of_le _ (lat_mono i), ← lat_inf, inf_comm]
      exact sup_le (one _) ((prod (oH r) oz (le r) z).trans_eq (by congr 3; push_cast; ring))

theorem hull_sup_le_small (w : Weight P) {A N : P → K.Sub Unit} {e : P → ℝ} {M r : ℝ} (cS : S.Countable) (cU : U.Countable) (dj : Disjoint S U)
    (a : ∀ z, On S (A z)) (n : ∀ z, On U (N z)) (b : On U B) (p : 0 < θ) (m : 0 ≤ M) (pos : rk B < 1) (h : ∀ z, Small θ (e z) B (N z)) (bd : Bdd e)
    (rank : ∀ z, 1 - rk (A z ⊔ N z) = r) :
    (w.hull M ⊤ fun z => redMod θ (A z ⊔ N z)) ≤ (w.hull M ⊤ fun z => redMod θ (A z)) * (1 - rk B) + M * (w e * r) := by
  refine (w.hull_le_add_kernel _ _ (fun z => redMod θ (A z) ⊔ redMod θ B) m).trans (add_le_add ?_ ?_)
  · refine (div_le_iff₀ (sub_pos.2 pos)).1 (w.le_hull fun J => (div_le_iff₀ (sub_pos.2 pos)).2 ?_)
    obtain ⟨V, cV, dV, o⟩ := exists_on_union S J
    obtain ⟨g, fix, new⟩ := exists_copy cS cV cU dV
    have j : On Uᶜ (perm g J) := by sites [On.copy o fix]
    have k {X : (K.Red θ).Sub Unit} (x : On S X) : exc (perm g J) X = exc J X ∧ exc X (perm g J) = exc X J := by
      conv => congr <;> lhs <;> rw [← On.fixed x fix]
      simp
    refine (w.hull_le _ _ _ (perm g J ⊔ redMod θ B)).trans_eq ?_
    have this (z) : exc (perm g J ⊔ redMod θ B) (redMod θ (A z) ⊔ redMod θ B) = exc J (redMod θ (A z)) * (1 - rk B) := by
      rw [← (k ((redMod θ).on (a z))).1, ← excess_sup_redMod p b j ((redMod θ).on (On.compl (a z) dj.symm)), exc, exc, sup_sup_sup_comm, sup_idem, sup_assoc]
    simp only [Weight.share, this, excess_sup_redMod p b (Class.top _) j, (k (Class.top _)).2, Weight.mul_const]; ring
  · rw [← w.mul_const]
    refine mul_le_mul_of_nonneg_left (w.mono fun z => ?_) m
    have := (h z).extend p b (n z) (On.compl (a z) dj.symm)
    rw [Small, sup_comm, rank] at this
    have l : redMod θ (A z) ≤ redMod θ (A z ⊔ N z) := Lax.mono _ le_sup_left
    exact (excess_sup_le₂ ..).trans (by rwa [excess_eq_zero₂.2 l, zero_add])

end RankTwoForms.Mass
