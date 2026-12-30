import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Fractions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {N A E K K' Y : Ω.Sub Unit} {δ ε : ℝ}

theorem indep_prod {W : Ω.Sub ι} {X : Ω.Sub κ} {Y : Ω.Sub μ} : Indep W (X.prod Y) ↔ Indep W X ∧ Indep W Y :=
  ⟨fun h => ⟨.symm (.of_apart (by simpa using (Apart W).map (f := .fst) h.symm)), .symm (.of_apart (by simpa using (Apart W).map (f := .snd) h.symm))⟩,
    fun ⟨_, _⟩ => by indep⟩

theorem prod_indep {W : Ω.Sub ι} {X : Ω.Sub κ} {Y : Ω.Sub μ} : Indep (X.prod Y) W ↔ Indep X W ∧ Indep Y W := by
  simp only [← indep_comm (X := W), indep_prod]

theorem exists_perm_indep {B : Ω.Sub ι} {W : Ω.Sub κ} (i : Indep W B) (X : Ω.Sub μ) : ∃ g, perm g B = B ∧ Indep W (perm g X) := by
  obtain ⟨S, T, s, -, d, w, b⟩ := i.exists_countable
  exact (exists_perm_off s (On.compl b d) X).imp fun g h => ⟨h.1, On.indep_compl w h.2⟩

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_isCompl_indep {X : Ω.Sub ι} {W : Ω.Sub κ} (x : old k X) (i : Indep W X) : ∃ C, k C ∧ Indep W C ∧ IsCompl X C := by
  obtain ⟨S, T, s, -, d, w, o⟩ := i.exists_countable
  exact (r.exists_isCompl_off x s (On.compl o d)).imp fun C h => ⟨h.1, On.indep_compl w h.2.1, h.2.2⟩

theorem into_of_const (c : k K) (p : rk K < 1) (X : Sys Ω) : Into k 0 (X * sys ⊤ K) X := by
  obtain ⟨U, u, co⟩ := r.exists_isCompl (r.swaps_iff_le_exchangeable.1 r.swaps c)
  have e : rk U = 1 - rk K := by simpa [co.sup_eq_top, co.inf_eq_bot, rk_bot, eq_sub_iff_add_eq'] using (rk_sup_add_inf K U).symm
  have rel (V : Ω.Sub Unit) : (K.comap (.fst - .snd)).relPreimage V = K ⊔ V := by
    ext x
    simp only [mem_relPreimage, Lin.Sub.Rel, mem_comap, Mat.sub_app, Mat.pull_app, Sum.elim_inl, Sum.elim_inr, mem_sup]
    exact ⟨fun ⟨y, v, h⟩ => ⟨_, h, y, v, sub_add_cancel ..⟩, fun ⟨a, h, y, v, e⟩ => ⟨y, v, by rwa [eq_sub_of_add_eq e] at h⟩⟩
  refine (into_mul_const_right u fun z => by rw [z, rk_bot] at e; linarith).1 (Into.mul_left ?_ X)
  exact (into_of_rel (Δ := K.comap (.fst - .snd)) (η := 0) (ε := 0) r u (by simpa [e]) (Class.comap _ c) (by simp [rel, co.sup_eq_top]) (by simp [rel])
    (by simp [e, excess_of_ge₂]) le_rfl).mono (by simp)

theorem into_of_sections (a : old k A) (e : old k E) (n : k N) (c : k K') (y : k Y) (i : Indep (N.prod K) (A.prod (E.prod Y))) (j : Indep E (A.prod K'))
    (a0 : 0 < rk A) (e1 : rk E < 1) (pos : 0 < exc N K) (near : dist (A ⊓ K) (A ⊓ K') ≤ δ * rk A) (lies : exc Y (A ⊔ E) ≤ δ * rk A * (1 - rk E))
    (gen : (rk A - δ * rk A) * (1 - rk E) ≤ exc Y E) (d : δ ≤ ε * exc N K) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2) : Into k (16 * ε) (sys N K) (sys ⊤ E) := by
  simp only [indep_prod, prod_indep] at i j
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := i
  obtain ⟨_, _⟩ := j
  have e0 := sub_pos.2 e1
  have o := r.swaps_iff_le_exchangeable.1 r.swaps
  have distrib {X Y Z : Ω.Sub Unit} (x : Indep X Z) (y : Indep Y Z) : X ⊓ Y ⊔ Z = (X ⊔ Z) ⊓ (Y ⊔ Z) := by simpa only [pow_unit] using inf_sup_pow x y
  obtain ⟨Z, z, zn, zk, zy, ze, rz⟩ : ∃ Z, k Z ∧ Indep N Z ∧ Indep K Z ∧ Z ≤ Y ∧ Z ⊓ E = ⊥ ∧ rk Z = exc Y E := by
    obtain ⟨U, u, i, co⟩ := exists_isCompl_indep (W := N.prod K) r (Class.inf _ (o y) e) (by sites)
    obtain ⟨_, _⟩ := prod_indep.1 i
    refine ⟨Y ⊓ U, k.inf y u, by sites, by sites, inf_le_left, by rw [inf_right_comm, co.inf_eq_bot], ?_⟩
    have s := rk_sup_add_inf (Y ⊓ E) (U ⊓ Y)
    rw [← sup_inf_assoc_of_le _ inf_le_left, ← inf_assoc, co.sup_eq_top, co.inf_eq_bot, top_inf_eq, bot_inf_eq, rk_bot, inf_comm U] at s
    rw [excess_eq_rank_sub_rank_inf₂]; linarith
  obtain ⟨L, l, el, lk, rl⟩ : ∃ L, k L ∧ Indep E L ∧ A ⊓ N ⊓ L ≤ K' ∧ 1 - rk L = exc (A ⊓ N) K' := by
    obtain ⟨V, v, _, co⟩ := exists_isCompl_indep (W := E) r (Class.sup _ (Class.inf _ a (o n)) (o c)) (by sites)
    have m : (K' ⊔ V) ⊓ (A ⊓ N ⊔ K') = K' := by rw [sup_inf_assoc_of_le _ le_sup_right, co.symm.inf_eq_bot, sup_bot_eq]
    refine ⟨K' ⊔ V, Class.sup _ c v, by sites, (le_inf inf_le_right (inf_le_of_left_le le_sup_left)).trans m.le, ?_⟩
    have s := rk_sup_add_inf (K' ⊔ V) (A ⊓ N ⊔ K')
    simp only [m, sup_assoc, co.symm.sup_eq_top, sup_top_eq, rk_top, Nat.card_unique, Nat.cast_one] at s
    rw [exc]; linarith
  have times {Q} (n : Indep N Q) (k : Indep K Q) : exc (N ⊓ Q) K = exc N K * rk Q := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, n.rk_inf, (n.inf_left k).rk_inf, excess_eq_rank_sub_rank_inf₂, sub_mul]
  have move (K K') : exc (A ⊓ N) K' ≤ exc (A ⊓ N) K + dist (A ⊓ K) (A ⊓ K') := by
    grw [excess_triangle₄ _ (A ⊓ K), excess_inf_right_of_le₂ inf_le_left, ← excess_le_dist₂, excess_inf_right_of_le₂ inf_le_left]
  have an : exc (A ⊓ N) K = exc N K * rk A := by rw [inf_comm, times ‹_› ‹_›]
  have da := mul_le_mul_of_nonneg_right d a0.le
  have l1 : rk L < 1 := by
    linarith [move K' K, dist_comm (A ⊓ K) (A ⊓ K'), mul_pos pos a0, mul_le_mul_of_nonneg_right ε1 (mul_pos pos a0).le]
  have big : (1 - ε) * (rk A * (1 - rk E)) ≤ rk Z := by
    linarith [mul_le_mul_of_nonneg_right (d.trans (mul_le_of_le_one_right ε0 ((excess_le_rk₂ ..).trans (rk_le_one _)))) (mul_pos a0 e0).le]
  have half : rk A * (1 - rk E) ≤ 2 * rk Z := by linarith [mul_le_mul_of_nonneg_right ε1 (mul_pos a0 e0).le]
  have target : exc ⊤ (E ⊔ L) = (1 - rk E) * (1 - rk L) := by simp [excess_of_ge₂, el.rk_sup]
  have main : Into k (2 * (0 + 4 * ε + 4 * ε)) (sys (N ⊓ Z) K) (sys ⊤ (E ⊔ L)) := by
    refine into_of_rel (Δ := relOfMat 1) r (Class.top _) (target ▸ mul_pos e0 (sub_pos.2 l1)) (Class.relOfMat _) (by simp [excess_eq_zero₂.2]) ?_ ?_ (by positivity)
    · rw [relPreimage_relOfMat, comap_one, top_inf_eq, times zn zk]
      have h₁ : Z ⊓ (K ⊔ E) ≤ K := by
        grw [le_sup_left (a := Z) (b := K), sup_comm K, ← distrib zk.symm (by sites), ze, bot_sup_eq]
      have h₂ : exc (N ⊓ Z ⊓ (E ⊔ L)) (N ⊓ L ⊓ A ⊔ E) ≤ exc Y (A ⊔ E) := by
        rw [distrib (by sites) (by sites), distrib ‹_› el.symm, excess_inf_right_of_le₂ (inf_le_inf (inf_le_of_left_le le_sup_left) (sup_comm E L).le)]
        exact excess_mono₃ (inf_le_of_left_le (inf_le_of_right_le zy)) le_rfl
      have h₃ : exc (N ⊓ L ⊓ A ⊔ E) (K ⊔ E) ≤ δ * rk A * (1 - rk E) := by
        have s := excess_sup_pow₂ (X := N ⊓ L ⊓ A) (X' := K) (Q := E) (by sites) ‹_›
        rw [pow_unit] at s
        exact s.trans_le (mul_le_mul_of_nonneg_right ((excess_mono₃ (le_inf inf_le_right (le_of_eq_of_le (by ac_rfl) lk)) inf_le_right).trans
          ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le near))) e0.le)
      refine (excess_mono₃ le_rfl h₁).trans ((excess_inf_right_of_le₂ (inf_le_of_left_le inf_le_right) _).trans_le ((excess_triangle₄ _ (N ⊓ L ⊓ A ⊔ E) _).trans ?_))
      linarith [mul_le_mul_of_nonneg_right da e0.le, mul_le_mul_of_nonneg_left half (mul_nonneg ε0 pos.le)]
    · rw [target, times zn zk]
      calc _ ≤ (1 - rk E) * ((1 + ε) * (exc N K * rk A)) := by gcongr; linarith [move K K']
        _ ≤ (1 - rk E) * ((1 + 4 * ε) * (1 - ε) * (exc N K * rk A)) := by gcongr; nlinarith
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left big (show 0 ≤ (1 + 4 * ε) * exc N K by positivity)]
  obtain ⟨S, on, oz⟩ := prod_indep.2 ⟨zn, zk⟩
  obtain ⟨T, oe, ol⟩ := el
  have last := into_of_const r l l1 (sys ⊤ E)
  rw [sys_mul (Class.top _) oe (Class.top _) ol, inf_idem] at last
  rw [← into_mul_const_left z fun z => by rw [z, rk_bot] at half; linarith [mul_pos a0 e0],
    sys_mul (by simpa using Class.map _ (f := .fst) on) (by simpa using Class.map _ (f := .snd) on) oz (Class.bot _), sup_bot_eq]
  exact (main.trans last).mono (by linarith)

end SteinbergRankThree.Fractions
