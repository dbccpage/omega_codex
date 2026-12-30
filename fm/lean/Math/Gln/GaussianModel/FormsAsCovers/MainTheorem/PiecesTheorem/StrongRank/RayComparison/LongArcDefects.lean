import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostRegularity

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Tests.Filtration Robustness Robustness.Link Finset
open Summit.Model (dim)
open Summit.Model.Over hiding mul
open Grand.Limit (Divisors IsConvex)
open Covers (Cvx)

variable {P : Type} [Divisors P] {d k N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {h : Deg H} {a p : Deg H'} {ε η m : ℝ}


set_option maxHeartbeats 1600000 in
theorem exists_flaws_long (k r : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K : ℕ} {ε η m} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} {y : Fin k → Subring.center Y.Ring} {z : Fin (r + 1) → _}, K ≤ N → (∀ a, IsOver M a ∧ tame M a = ⊤) → (∀ i, (y i).1 ∈ Y.all.sec h) →
    Products.Lat.Divides Y.line z p (r • p.1) → (∀ i ∈ Icc 1 K, rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ dim M (i • h) ≤ m) →
    ∀ i ≥ 1, ∀ j ≥ i, j + n ≤ K → ∀ a, Cvx a → (s.toCircleProduct T).mid a = i • h → breadth a ≤ j * breadth p → rowKoszulLength ((s.toCircleProduct T).times M) z p a ≤ n * (.ofReal η + .ofReal (ε * m)) := by
  obtain ⟨n, eq⟩ : ∃ n, (r + 1 + (r + 1) + 1) * (k + 2 + (r + 1) + 1) = n := ⟨_, rfl⟩
  obtain ⟨C, large, costly⟩ := exists_ge_ge (n + k + 3) (2 ^ n * (2 ^ k * k + 1))
  refine ⟨C, fun {P} _ d X Y H H' h p N K ε η m s T M y z le rows mem div good i one j more l a cv mid short => ?_⟩
  obtain ⟨⟨mp, mu, mg⟩, t, t0, ends⟩ := And.intro (s.mid_eq T) s.ends
  obtain ⟨q, e⟩ : ∃ q, p - s.g = q := ⟨_, rfl⟩
  have cq : Cvx q := e ▸ s.rest
  have mq : (s.toCircleProduct T).mid q = h := by rw [← e, map_sub, mp, mg, sub_zero]
  have sum : q + s.g = p := e ▸ sub_add_cancel ..
  have bq := breadth_nonneg cq
  have bg : breadth s.g = t + t := congrArg (fun w : ℝ × ℝ => w.1 + w.2) (HasSlopes.of_eq (w := (t, t)) 0 fun _ _ z => by simp [ends, abs_of_pos z, mul_comm] : HasSlopes s.g.1 _).eq
  have bp := (map_add breadth ..).symm.trans (congrArg breadth sum)
  have bu : breadth s.u = 0 + 0 := congrArg (fun w : ℝ × ℝ => w.1 + w.2) (HasSlopes.of_eq (w := 0) h.1 fun _ _ _ => by simp [s.flat] : HasSlopes s.u.1 _).eq
  refine kos_turn.trans ((kos_product Rk (y := (Y.line.all.cen q <| raised <| y ·)) (w := (Y.line.all.cen s.g <| PolarisedCircleProduct.ends Y t ·)) (g := q) (g' := s.g)
    (η := (2 ^ k * k + 1) * (.ofReal η + .ofReal (ε * m))) (Ω := fun n => {a | Cvx a ∧ ∃ i j : ℕ, (1 ≤ i ∧ i ≤ j ∧ j + n + k + 2 ≤ K) ∧
      (s.toCircleProduct T).mid a = i • h ∧ breadth a ≤ j * breadth p}) (fun _ => of_mem ..) (fun _ => of_mem ..)
    (fun _ => of_mem ..) (fun _ _ => pow_mem_span div (by convert SetLike.mul_mem_graded (of_mem (F := Y.line.all) q _) (of_mem s.g _) using 2; all_goals first | exact sum.symm | rfl))
    ⟨fun _ _ _ _ ⟨c, i, j, _, e⟩ => ⟨c, i, j, by omega, e⟩, ?_⟩ ?_ (by exact eq) _ ⟨cv, i, j, by omega, mid, short⟩).trans (by grw [← mul_assoc, ← costly]; simp))
  · rintro _ (x | x | x) n _ ⟨c, i, j, _, e, l⟩ <;> rw [show _ = _ from x]
    exacts [⟨c.add cq, i + 1, j + 1, by omega, by rw [map_add, e, mq, succ_nsmul], by rw [map_add]; push_cast; linarith⟩,
      ⟨c.add s.convex_ends, i, j + 1, by omega, by rw [map_add, e, mg, add_zero], by rw [map_add]; push_cast; linarith⟩,
      ⟨c.add s.nef, i + 1, j + 1, by omega, by rw [map_add, e, mp, succ_nsmul], by rw [map_add]; push_cast; linarith⟩]
  rintro a ⟨cv, i, j, l, ma, short⟩
  refine ⟨?_, ((s.toCircleProduct T).koszulDefect_ends_eq_zero t0 ends (rows _).2 cv ?_).trans_le bot_le⟩
  swap
  · change breadth a + _ ≤ s.L
    have := breadth_nonneg s.nef
    grw [← s.short, ← show j + 2 ≤ N by omega]; push_cast; linarith
  have up : s.u.1 ≤ q.1 := e ▸ s.le
  have flat x : s.u.1 (x.1, 0) = s.u.1 x := by simp only [s.flat]
  have each (U : Finset (Fin k)) : Exact.off Rk (Summit.Model.Over.mul ((s.toCircleProduct T).long M) (a + #U • s.u) (a + #U • q) 1).hom ≤ k * .ofReal (ε * m) := by
    have pos : 0 ≤ (a + #U • q - (a + #U • s.u)).1 := sub_nonneg.2 (add_le_add le_rfl (nsmul_le_nsmul_right up _))
    have few := card_finset_fin_le U
    have fin a := Summit.Model.Rk_row_ne_top ((s.toCircleProduct T).finite_long (a := a) (rows _).1.finite)
    rw [Exact.off, ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨fin _ _ _, fin _ _ _⟩), ENNReal.toReal_add (fin _ _ _) (fin _ _ _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul k.cast_nonneg]
    refine ENNReal.ofReal_le_ofReal (((s.toCircleProduct T).loss_long ⟨(rows _).1, (rows _).1⟩ ⟨(rows _).2, (rows _).2⟩ (Y.line.all.one pos) (Y.all.one fun _ => pos _) (by simp only [map_one])).trans ?_)
    change _ + |breadth _| / s.L * _ ≤ _
    have slight : breadth q / s.L ≤ ε := (div_le_iff₀ (by positivity)).2 (e ▸ s.slight)
    have : 0 ≤ ε := le_trans (by positivity) slight
    simp only [map_sub, map_add, map_nsmul, mq, mu, ma, bu, ← add_smul, add_zero, smul_zero, add_sub_cancel_left]
    rw [loss_eq (rows _).1.finite (rows _).1.finite, Summit.Model.reach_one, ← two_mul, sub_self, mul_zero, zero_add, nsmul_eq_mul, abs_of_nonneg (by positivity), mul_div_assoc, mul_assoc]
    have := Summit.Model.dim_nonneg (M := M) (a := (i + #U) • h)
    gcongr; exact (good _ (mem_Icc.2 (by omega))).2
  rw [← mu] at mem
  refine (defect_le_add_defect_of_section (x := (raised <| y ·)) (fun i => (s.toCircleProduct T).raised_mem (flat · |>.le) (mem i)) up).trans ?_
  grw [sum_le_card_nsmul _ _ _ fun U _ => each U,
    (s.toCircleProduct T).koszulDefect_raised_le mem flat fun _ => (rows _).2, mu, ma, (good i (mem_Icc.2 (by omega))).1, add_one_mul]
  gcongr ?_ + ?_; exacts [by simp [← mul_assoc, mul_add], le_self_add]

end FormsAsCovers.Summit.Prime.StrongRankDescent
