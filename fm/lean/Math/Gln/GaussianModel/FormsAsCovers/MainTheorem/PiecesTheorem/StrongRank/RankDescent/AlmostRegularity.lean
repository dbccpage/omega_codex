import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.MapsAndRelations

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Tests.Filtration Robustness Robustness.Link Finset
open Summit.Model (dim)
open Summit.Model.Over hiding mul
open Grand.Limit (Divisors IsConvex)
open Covers (Cvx)

variable {P : Type} [Divisors P] {d k N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {h : Deg H} {a p : Deg H'} {ε η m : ℝ}

noncomputable def breadth : Deg H' →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ + .snd ..) ∘ₗ slopes

theorem breadth_nonneg (c : Cvx a) : 0 ≤ breadth a := by change 0 ≤ (slopes a).1 + (slopes a).2; rw [(hasSlopes_of_convex c).eq]; linarith [(Summit.Line.hasEnds c).le]

structure SmallSlopeLinePolarisation (h : Deg H) (p : Deg H') (N : ℕ) (ε : ℝ) where
  L : ℕ+
  polar : (H'.1 ⟨·, 0⟩) = H.1
  mid : (p.1 ⟨·, 0⟩) = h.1
  (u g : Deg H')
  flat (x : P × ℝ) : u.1 x = h.1 x.1
  ends : ∃ t : ℚ, 0 ≤ (t : ℝ) ∧ ∀ x, g.1 x = t * |x.2|
  le : u.1 ≤ (p - g).1
  rest : IsConvex (p - g).1
  slight : breadth (p - g) ≤ ε * L
  short : N * breadth p ≤ L

namespace SmallSlopeLinePolarisation

variable (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)

abbrev toCircleProduct : PolarisedCircleProduct Y H H' := ⟨T, s.L, s.polar⟩

theorem mid_eq : (s.toCircleProduct T).mid p = h ∧ (s.toCircleProduct T).mid s.u = h ∧ (s.toCircleProduct T).mid s.g = 0 :=
  let ⟨_, _, e⟩ := s.ends; ⟨Subtype.ext s.mid, Subtype.ext (funext fun _ => s.flat _), Subtype.ext (funext fun _ => by simp [e])⟩

theorem convex_ends : Cvx s.g := let ⟨_, z, e⟩ := s.ends; 
  (IsConvex.const_mul (Divisors.sup_mem (Summit.Line.isConvex_snd (P := P) 1) (Summit.Line.isConvex_snd (-1))) z).congr fun _ => by simp [e, abs_eq_max_neg]

include s in
theorem nef : Cvx p := ((Cvx.of s.rest).add s.convex_ends).congr

end SmallSlopeLinePolarisation

variable {M : Y.Mod H}

theorem defect_le_add_defect_of_section {x : Fin k → Subring.center Y.Ring} {a u v : Deg H} (mem : ∀ i, (x i).1 ∈ Y.all.sec u) (l : u.1 ≤ v.1) :
    rowKoszulLength M x v a ≤ ∑ U : Finset (Fin k), Exact.off Rk (Summit.Model.Over.mul M (a + #U • u) (a + #U • v) 1).hom + rowKoszulLength M x u a := by
  have one (n : ℕ) : 1 ∈ Y.all.sec ↑(a + n • v - (a + n • u)) := Y.all.one (sub_nonneg.2 (add_le_add le_rfl (nsmul_le_nsmul_right l n)))
  refine (homology_near Rk (.piMap fun U : Finset (Fin k) => (Summit.Model.Over.mul M (a + #U • u) (a + #U • v) 1).hom) (D := differential M (Y.all.cen u <| x ·) u a)
    fun w => funext fun U => ?_).trans (by grw [← off_pi, Exact.off, ← add_assoc, add_comm (Rk ⊤ _)]; rfl)
  refine (congrArg (Summit.Model.Over.mul M (a + #U • u) (a + #U • v) 1) (differential_apply w U)).trans ((map_sum ..).trans (.trans (sum_congr rfl fun i m => (map_zsmul ..).trans (congrArg _ ?_)) (differential_apply _ U).symm))
  exact (mul_mul (mem_erase (mem i) m) (one _) _).trans (.trans (by rw [one_mul, mul_one]) (mul_mul (one _) (mem_erase (Y.sec_le l (mem i)) m) (w _)).symm)

theorem pow_mem_span {z : Fin (k + 1) → Subring.center Y.Ring} (div : Products.Lat.Divides Y z h (k • h.1)) {x} (deg : x ∈ Y.all.deg H h) :
    x ^ (k + 1) ∈ Ideal.span (.range fun j => (Y.all.cen h (z j)).1) := by
  obtain ⟨s, l, e⟩ := exists_of (SetLike.pow_mem_graded (k + 1) deg)
  obtain ⟨b, m, rfl⟩ := div.2 (convex P).Convex.zero_mem s (by simpa [succ_nsmul, -nsmul_eq_mul] using l)
  simp only [zero_add] at m
  refine e ▸ Ideal.mem_span_range_iff_exists_fun.2 ⟨fun j => Y.all.of (k • h) (b j), .trans ?_ (of_sum fun j _ => ?_).symm⟩
  exacts [sum_congr rfl fun j _ => Subring.mem_center_iff.1 (z j).2 (b j) ▸ (of_mul (g := k • h) (m j) (div.1 j) (succ_nsmul ..).symm).symm, succ_nsmul' h k ▸ Y.all.mul (div.1 j) (m j)]

set_option maxHeartbeats 800000 in
theorem exists_flaws (k r : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K : ℕ} {ε η m} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} {y : Fin k → Subring.center Y.Ring} {z : Fin (r + 1) → _}, K ≤ N → (∀ a, IsOver M a ∧ tame M a = ⊤) → (∀ i, (y i).1 ∈ Y.all.sec h) →
    Products.Lat.Divides Y.line z p (r • p.1) → (∀ i ∈ Icc 1 K, rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ dim M (i • h) ≤ m) →
    ∀ i ≥ 1, i + n ≤ K → ∀ a, Cvx a → (s.toCircleProduct T).mid a = i • h → breadth a ≤ (i + 1 : ℕ) * breadth p → rowKoszulLength ((s.toCircleProduct T).times M) z p a ≤ n * (.ofReal η + .ofReal (ε * m)) := by
  obtain ⟨n, eq⟩ : ∃ n, (r + 1 + (r + 1) + 1) * (k + 2 + (r + 1) + 1) = n := ⟨_, rfl⟩
  obtain ⟨C, large, costly⟩ := exists_ge_ge (n + k + 3) (2 ^ n * (2 ^ k * k + 1))
  refine ⟨C, fun {P} _ d X Y H H' h p N K ε η m s T M y z le rows mem div good i one l a cv mid short => ?_⟩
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
    ⟨fun _ _ _ _ ⟨c, i, j, _, e⟩ => ⟨c, i, j, by omega, e⟩, ?_⟩ ?_ (by exact eq) _ ⟨cv, i, i + 1, by omega, mid, short⟩).trans (by grw [← mul_assoc, ← costly]; simp))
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

theorem exists_koszulLength_times_le (k r : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K : ℕ} {ε η m} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} {y : Fin k → Subring.center Y.Ring} {z : Fin (r + 1) → _}, K ≤ N → (∀ a, IsOver M a ∧ tame M a = ⊤) → (∀ i, (y i).1 ∈ Y.all.sec h) →
    Products.Lat.Divides Y.line z p (r • p.1) → (∀ i ∈ Icc 1 K, rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ dim M (i • h) ≤ m) →
    ∀ i ≥ 1, 2 * i + n ≤ K → rowKoszulLength ((s.toCircleProduct T).times M) z p (i • p) ≤ n * (.ofReal η + .ofReal (ε * m)) :=
  (exists_flaws k r).imp fun _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ s T _ _ _ a b c e f i one _ =>
    h s T a b c e f i one (by omega) _ (s.nef.smul i.cast_nonneg).congr (by rw [map_nsmul, (s.mid_eq T).1]) (by simp [add_mul, breadth_nonneg s.nef])

end FormsAsCovers.Summit.Prime.StrongRankDescent
