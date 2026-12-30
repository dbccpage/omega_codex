import Gln.GaussianModel.RankTwo.TameSystems.Defs
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces

namespace Maass.Norms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
noncomputable section

section World
variable {L : Lin} [World L] {A A' B C N Q E Z : L.Sub Unit} {u v u' v' Λ c : ℝ}

theorem skewHt_le (p : 0 ≤ u) (q : 0 ≤ v) (b : Bdl B) (A) : skewHt u v A ≤ ht B + u * exc B A + v * exc A B :=
  ciInf_le (f := fun B : {B : L.Sub Unit // Bdl B} => ht B.1 + u * exc B.1 A + v * exc A B.1)
    ⟨0, Set.forall_mem_range.2 fun B => add_nonneg (add_nonneg (ht_nonneg B.2) (mul_nonneg p (by simp))) (mul_nonneg q (by simp))⟩ ⟨B, b⟩

theorem le_skewHt (h : ∀ B, Bdl B → c ≤ ht B + u * exc B A + v * exc A B) : c ≤ skewHt u v A :=
  have : Nonempty {B : L.Sub Unit // Bdl B} := ⟨⊤, Bdl.top⟩
  le_ciInf fun B => h _ B.2

theorem skewHt_self (u : ℝ) (A : L.Sub Unit) : skewHt u u A = tiltHt u A := by simp only [skewHt, tiltHt, dist_eq_excess_add_excess, mul_add, add_assoc]

theorem skewHt_mono (p : 0 ≤ u) (q : 0 ≤ v) (l : u ≤ u') (l' : v ≤ v') (A : L.Sub Unit) : skewHt u v A ≤ skewHt u' v' A :=
  le_skewHt fun _ b => (skewHt_le p q b A).trans (by gcongr <;> simp)

theorem skewHt_nonneg (p : 0 ≤ u) (q : 0 ≤ v) (A : L.Sub Unit) : 0 ≤ skewHt u v A := by simpa [skewHt_self] using skewHt_mono le_rfl le_rfl p q A

theorem skewHt_le_add (p : 0 ≤ u) (q : 0 ≤ v) (A A' : L.Sub Unit) : skewHt u v A ≤ skewHt u v A' + (u + v) * dist A A' :=
  sub_le_iff_le_add.1 <| le_skewHt fun B b => by
    rw [dist_eq_excess_add_excess]
    linarith [skewHt_le p q b A, mul_le_mul_of_nonneg_left (excess_triangle₄ B A' A) p, mul_le_mul_of_nonneg_left (excess_triangle₄ A A' B) q,
      mul_nonneg p (exc_nonneg A A'), mul_nonneg q (exc_nonneg A' A)]

theorem skewHt_inf_neutral (p : 0 ≤ u) (q : 0 ≤ v) (n : Neutral C) (A) : skewHt u v (A ⊓ C) ≤ skewHt u v A :=
  le_skewHt fun B b => (skewHt_le p q (Bdl.inf b n.1) _).trans (by
    linarith [ht_inf_neutral b n, mul_le_mul_of_nonneg_left (excess_inf_right_le B A C) p, mul_le_mul_of_nonneg_left (excess_inf_right_le A B C) q])

theorem skewHt_sup_le (p : 0 ≤ u) (q : 0 ≤ v) (A A' : L.Sub Unit) : skewHt u v (A ⊔ A') ≤ skewHt u v A + skewHt u v A' :=
  sub_le_iff_le_add.1 <| le_skewHt fun B b => sub_le_comm.1 <| le_skewHt fun B' b' => by
    linarith [skewHt_le p q (Bdl.sup b b') (A ⊔ A'), ht_sup_le b b', mul_le_mul_of_nonneg_left (excess_sup_sup B B' A A') p,
      mul_le_mul_of_nonneg_left (excess_sup_sup A A' B B') q]

theorem skewHt_sup_neutral (p : 0 ≤ u) (q : 0 ≤ v) (n : Neutral N) (z : Neutral Z) (l : A ≤ N) (d : Z ⊓ N = ⊥) : skewHt u v (A ⊔ Z) = skewHt u v A := by
  have a := skewHt_inf_neutral p q n (A ⊔ Z)
  have b := skewHt_le p q z.1 Z
  rw [sup_inf_assoc_of_le _ l, d, sup_bot_eq] at a
  simp only [z.2, excess_self₃] at b
  linarith [skewHt_sup_le p q A Z]

theorem skewHt_inf_le (p : 0 ≤ u) (q : 0 ≤ v) (n : Neutral Q) (i : Indep A Q) : skewHt u v (A ⊓ Q) ≤ rk Q * skewHt u v A := by
  obtain z | z := (rk_nonneg Q).eq_or_lt'
  · simpa [z, rk_eq_zero.1 z] using skewHt_le p q Bdl.bot (⊥ : L.Sub Unit)
  refine (div_le_iff₀' z).1 (le_skewHt fun B b => (div_le_iff₀' z).2 ?_)
  obtain ⟨g, f, j⟩ := Cut.exists_off (fun _ : Unit => A) (fun _ : Unit => B) (fun _ : Unit => Q) fun _ _ => i
  have e {X Y} (x : Indep X Q) (y : Indep Y Q) : exc (X ⊓ Q) (Y ⊓ Q) = exc X Y * rk Q := by
    rw [← Cut.excess_inf_of_indep x y, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_right_comm]
  have b' := (subbundle_perm_iff g).2 b
  have := skewHt_le p q (Bdl.inf b' n.1) (A ⊓ Q)
  have x : exc (perm g B) A = exc B A ∧ exc A (perm g B) = exc A B := by constructor <;> (nth_rw 1 [← f ()]; simp)
  rw [(j () ()).ht_inf b' n.1, e (j () ()) i, e i (j () ()), x.1, x.2, ht_perm g b, n.2] at this
  linarith

theorem skewHt_inf (p : 0 ≤ u) (q : 0 ≤ v) (n : Neutral Q) (e : Neutral E) (c : IsCompl Q E) (i : Indep A Q) (j : Indep A E) :
    skewHt u v (A ⊓ Q) = rk Q * skewHt u v A := by
  have a := skewHt_sup_le p q (A ⊓ Q) (A ⊓ E)
  have r : rk E = 1 - rk Q := by have := rk_sup_add_inf Q E; simp [c.sup_eq_top, c.inf_eq_bot] at this; linarith
  have s := skewHt_inf_le p q e j
  rw [← i.inf_sup j, c.sup_eq_top, inf_top_eq] at a
  rw [r] at s
  linarith [skewHt_inf_le p q n i]

def tailHt (s : Bool) (B N : L.Sub Unit) (u : ℝ) : ℝ := cond s (h0 B N (-u)) (h1 ⊥ B u)

theorem tailHt_nonneg (b : IsSubbundlePair B N) (s u) : 0 ≤ tailHt s B N u := by cases s; exacts [h1_nonneg (isSubbundlePair_bot b.1) _, h0_nonneg b _]

theorem tailHt_anti (b : IsSubbundlePair B N) (s) (l : u ≤ v) : tailHt s B N v ≤ tailHt s B N u := by
  cases s; exacts [h1_anti (isSubbundlePair_bot b.1) l, h0_mono b (neg_le_neg l)]

theorem tiltHt_le_tailHt (n : Neutral N) (a : A ≤ N) (b : IsSubbundlePair B N) (p : 0 ≤ u) (l : u ≤ Λ) (s) :
    tiltHt Λ A - skewHt (cond s u Λ) (cond s Λ u) A ≤ tailHt s B N u + 2 * Λ * dist B A := by
  have q := p.trans l
  refine sub_le_comm.1 (le_skewHt fun Y y => ?_)
  wlog le : Y ≤ N generalizing Y
  · refine (this (Y ⊓ N) (Bdl.inf y n.1) inf_le_right).trans ?_
    have := ht_inf_neutral y n
    have : exc A (Y ⊓ N) ≤ exc A Y := by simpa [inf_eq_left.2 a] using excess_inf_right_le A Y N
    have : exc (Y ⊓ N) A ≤ exc Y A := excess_mono₃ inf_le_left le_rfl
    cases s <;> simp only [cond] <;> gcongr ?_ + _ * ?_ + _ * ?_
  have m := ht_sup_add_inf y b.1
  have x := mul_nonneg q (exc_nonneg A B)
  have z := mul_nonneg q (exc_nonneg B A)
  cases s <;> simp only [tailHt, cond, dist_eq_excess_add_excess]
  · have t := tiltHt_le q (Bdl.sup y b.1) A
    have h := le_h1 (isSubbundlePair_bot b.1) (Bdl.inf y b.1) bot_le inf_le_right u
    rw [inf_comm Y B, ← excess_eq_rank_sub_rank_inf₂, inf_comm] at h
    rw [dist_eq_excess_add_excess] at t
    linarith [mul_le_mul_of_nonneg_left (excess_sup_le₂ Y B A) q, mul_le_mul_of_nonneg_left (excess_mono₃ (le_refl A) (le_sup_right : B ≤ Y ⊔ B)) q,
      mul_le_mul_of_nonneg_left (excess_triangle₄ B A Y) p, mul_le_mul_of_nonneg_right l (exc_nonneg B A)]
  · have t := tiltHt_le q (Bdl.inf y b.1) A
    have h := le_h0 b (Bdl.sup y b.1) le_sup_right (sup_le le b.3) (-u)
    rw [← exc] at h
    rw [dist_eq_excess_add_excess] at t
    linarith [mul_le_mul_of_nonneg_left (excess_inf_le₂ A Y B) q, mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_right : Y ⊓ B ≤ B) (le_refl A)) q,
      mul_le_mul_of_nonneg_left (excess_triangle₄ Y A B) p, mul_le_mul_of_nonneg_right l (exc_nonneg A B)]

theorem tailHt_le_tiltHt (b : IsSubbundlePair B N) (e : ht B + Λ * dist B A = tiltHt Λ A) (p : 0 ≤ u) (l : u ≤ Λ) (s) :
    tailHt s B N u ≤ tiltHt Λ A - skewHt (cond s u Λ) (cond s Λ u) A := by
  have q := p.trans l
  rw [← e, dist_eq_excess_add_excess]
  cases s <;> simp only [tailHt, cond]
  · refine h1_le (isSubbundlePair_bot b.1) fun Y y _ le => ?_
    rw [← excess_of_ge₂ le]
    linarith [skewHt_le q p y A, mul_le_mul_of_nonneg_left (excess_mono₃ le (le_refl A)) q, mul_le_mul_of_nonneg_left (excess_triangle₄ A B Y) p,
      mul_le_mul_of_nonneg_right l (exc_nonneg A B)]
  · refine h0_le b fun Y y le _ => ?_
    rw [← excess_of_ge₂ le]
    linarith [skewHt_le p q y A, mul_le_mul_of_nonneg_left (excess_mono₃ (le_refl A) le) q, mul_le_mul_of_nonneg_left (excess_triangle₄ Y B A) p,
      mul_le_mul_of_nonneg_right l (exc_nonneg B A)]

end World

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {X Y : Sys Ω} {N A Q : Ω.Sub Unit} {u v u' v' ε : ℝ}

def skew (X : Sys Ω) (u v : ℝ) : ℝ := skewHt u v (h.emb (X.source ⊓ X.kernel)) / X.rank

theorem skew_self (X u) : skew h X u u = h.tilt X u := by rw [skew, skewHt_self, Height.tilt]

theorem skew_nonneg (X) (p : 0 ≤ u) (q : 0 ≤ v) : 0 ≤ skew h X u v := div_nonneg (skewHt_nonneg p q _) X.rank_nonneg

theorem skew_mono (X) (p : 0 ≤ u) (q : 0 ≤ v) (l : u ≤ u') (l' : v ≤ v') : skew h X u v ≤ skew h X u' v' :=
  div_le_div_of_nonneg_right (skewHt_mono p q l l' _) X.rank_nonneg

theorem skew_le (x : X.Over k F) (p : 0 ≤ u) (q : 0 ≤ v) : skew h X u v ≤ u + v :=
  (skew_mono h X p q (by linarith) (by linarith)).trans ((skew_self h X _).trans_le (h.tilt_le_self x (add_nonneg p q)))

theorem skew_sys (n : F N) (a : F A) (u v : ℝ) : skew h (sys N A) u v = skewHt u v (h.emb N ⊓ h.emb A) / exc N A := by
  obtain ⟨g, p, q⟩ := Sys.exists_perm N A
  rw [skew, p, q, ← Hom.map_inf, h.emb.map_perm g (F.inf n a), Sys.rank_sys, h.emb.map_inf n a]
  generalize h.emb N ⊓ h.emb A = K
  congr 1
  exact (Function.Surjective.iInf_congr (fun B : {B : h.L.Sub Unit // Bdl B} => (⟨perm g B.1, (subbundle_perm_iff g).2 B.2⟩ : {B : h.L.Sub Unit // Bdl B}))
    (fun B => ⟨⟨perm g⁻¹ B.1, (subbundle_perm_iff _).2 B.2⟩, by simp⟩) fun B => by simp [ht_perm g B.2]).symm

theorem isCompl_emb (n : F N) (a : F A) (c : IsCompl N A) : IsCompl (h.emb N) (h.emb A) :=
  .of_eq (by simp [← h.emb.map_inf n a, c.inf_eq_bot]) (by simp [← h.emb.map_sup n a, c.sup_eq_top])

variable [Complete Ω]

theorem skew_mul_const (r : k.Rich) (x : X.Over k F) (c : k Q) (z : Q ≠ ⊥) (p : 0 ≤ u) (q : 0 ≤ v) : skew h (X * sys Q ⊥) u v = skew h X u v := by
  obtain ⟨E, e, co⟩ := r.exists_isCompl (le_baseConstantPart c)
  obtain ⟨N, A, rfl, i, j⟩ := Cut.exists_rep X ![Q, E]
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  obtain ⟨i, i'⟩ : Indep N Q ∧ Indep N E := ⟨i 0, i 1⟩
  obtain ⟨j, j'⟩ : Indep A Q ∧ Indep A E := ⟨j 0, j 1⟩
  have f := F.inf (h.le n) a
  have := skewHt_inf p q (h.neutral c) (h.neutral e) (isCompl_emb h (h.le c) (h.le e) co) (h.indep f (h.le c) (by indep)) (h.indep f (h.le e) (by indep))
  rw [h.emb.map_inf (h.le n) a, h.emb.rk_eq (h.le c)] at this
  rw [Cut.sys_mul (by indep), sup_bot_eq, skew_sys h (h.le (k.inf n c)) a, Cut.excess_inf_of_indep i j, h.emb.map_inf (h.le n) (h.le c), inf_right_comm, this,
    skew_sys h (h.le n) a, mul_comm, mul_div_mul_right _ _ (by simpa)]

theorem over_fill (le : k ≤ F) (r : k.Rich) (x : X.Over k F) : (X.fill k).Over k F := by
  obtain ⟨N, A, Z, n, z, c, rfl, e⟩ := Cut.exists_fill r x.source
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 x
  exact e ▸ Sys.over_sys.2 ⟨k.top, Class.sup _ (F.inf (le n) a) (le z), by rwa [Cut.excess_top_inf_sup_of_isCompl c]⟩

theorem skew_fill (r : k.Rich) (x : X.Over k F) (p : 0 ≤ u) (q : 0 ≤ v) : skew h (X.fill k) u v = skew h X u v := by
  obtain ⟨N, A, Z, n, z, c, rfl, e⟩ := Cut.exists_fill r x.source
  obtain ⟨-, a, -⟩ := Sys.over_sys.1 x
  have f := F.inf (h.le n) a
  rw [← e, skew_sys h F.top (Class.sup _ f (h.le z)), Cut.excess_top_inf_sup_of_isCompl c, skew_sys h (h.le n) a, h.emb.map_sup f (h.le z), h.emb.map_inf (h.le n) a,
    ← skewHt_sup_neutral p q (h.neutral n) (h.neutral z) (inf_le_left (b := h.emb A)) (isCompl_emb h (h.le n) (h.le z) c).symm.inf_eq_bot]
  simp

theorem skew_incl (r : k.Rich) (i : Sys.Incl k ε X Y) (x : X.Over k F) (y : Y.Over k F) (p : 0 ≤ u) (q : 0 ≤ v) :
    skew h X u v ≤ skew h Y u v + 3 * ε * (u + v) := by
  obtain ⟨Q, N, A, N', A', c, z, e, rfl, le, d, g⟩ := i
  have x' := x.mul (Y := sys Q ⊥) (Sys.over_sys.2 ⟨c, Class.bot _, (exc_nonneg ..).lt_of_ne' (by simpa)⟩)
  rw [← skew_mul_const h r x c z p q]
  rw [← e] at x' ⊢
  obtain ⟨n, a, o⟩ := Sys.over_sys.1 x'
  obtain ⟨n', a', o'⟩ := Sys.over_sys.1 y
  rw [Sys.rank_sys] at d g
  have s : exc N' A' ≤ exc N A + 2 * (ε * exc N' A') := by
    linarith [excess_triangle₄ N' (N ⊔ A') A', excess_sup_le₂ N A' A', excess_eq_rank_sub_rank_inf₂ N A, excess_eq_rank_sub_rank_inf₂ N A', le_of_abs_le (abs_rk_sub_le (N ⊓ A) (N ⊓ A')), excess_self₃ A']
  have m : exc N A * skew h (sys N A) u v ≤ exc N' A' * skew h (sys N' A') u v + (u + v) * dist (N ⊓ A) (N ⊓ A') := by
    rw [skew_sys h (h.le n) a, skew_sys h (h.le n') a', mul_div_cancel₀ _ o.ne', mul_div_cancel₀ _ o'.ne',
      ← h.emb.dist_eq (F.inf (h.le n) a) (F.inf (h.le n) a'), ← h.emb.map_inf (h.le n) a, ← h.emb.map_inf (h.le n') a']
    have := skewHt_inf_neutral p q (h.neutral n) (h.emb (N' ⊓ A'))
    rw [← h.emb.map_inf (F.inf (h.le n') a') (h.le n), inf_right_comm, inf_eq_right.2 le] at this
    linarith [skewHt_le_add p q (h.emb (N ⊓ A)) (h.emb (N ⊓ A'))]
  refine le_of_mul_le_mul_left ?_ o'
  linarith [mul_le_mul_of_nonneg_left d (add_nonneg p q), mul_le_mul_of_nonneg_left s (skew_nonneg h (sys N A) p q),
    mul_le_mul_of_nonneg_left (skew_le h x' p q) (dist_nonneg.trans d)]

end
end Maass.Norms
