import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.RankFromLine

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Tests.Filtration Robustness Robustness.Link Finset
open Summit.Model (dim)
open Summit.Model.Over hiding mul
open Grand.Limit (Divisors IsConvex)
open Covers (Cvx)

set_option maxHeartbeats 800000 in
theorem exists_offset (k r : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K c : ℕ} {ε η m} {o : Deg H'}
    (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} {y : Fin k → Subring.center Y.Ring} {z : Fin (r + 1) → _}, K + c ≤ N → Cvx o → Cvx (c • p - o) →
    (∀ a, IsOver M a ∧ tame M a = ⊤) → (∀ i, (y i).1 ∈ Y.all.sec h) →
    Products.Lat.Divides Y.line z p (r • p.1) → (∀ i ∈ Icc 1 K, rowKoszulLength M y h (i • h + (s.toCircleProduct T).mid o) ≤ .ofReal η ∧ dim M (i • h + (s.toCircleProduct T).mid o) ≤ m) →
    ∀ i ≥ 1, 2 * i + n ≤ K → rowKoszulLength ((s.toCircleProduct T).times M) z p (i • p + o) ≤ n * (.ofReal η + .ofReal (ε * m)) := by
  obtain ⟨n, eq⟩ : ∃ n, (r + 1 + (r + 1) + 1) * (k + 2 + (r + 1) + 1) = n := ⟨_, rfl⟩
  obtain ⟨C, large, costly⟩ := exists_ge_ge (2 * n + k + 2) (2 ^ n * (2 ^ k * k + 1))
  refine ⟨C, fun {P} _ d X Y H H' h p N K c ε η m o s T M y z le low high rows mem div good i one l => ?_⟩
  obtain ⟨⟨mp, mu, mg⟩, t, t0, ends⟩ := And.intro (s.mid_eq T) s.ends
  obtain ⟨q, e⟩ : ∃ q, p - s.g = q := ⟨_, rfl⟩
  have cq : Cvx q := e ▸ s.rest
  have mq : (s.toCircleProduct T).mid q = h := by rw [← e, map_sub, mp, mg, sub_zero]
  have sum : q + s.g = p := e ▸ sub_add_cancel ..
  have bq := breadth_nonneg cq
  have bg : breadth s.g = t + t := congrArg (fun w : ℝ × ℝ => w.1 + w.2) (HasSlopes.of_eq (w := (t, t)) 0 fun _ _ z => by simp [ends, abs_of_pos z, mul_comm] : HasSlopes s.g.1 _).eq
  have bu : breadth s.u = 0 + 0 := congrArg (fun w : ℝ × ℝ => w.1 + w.2) (HasSlopes.of_eq (w := 0) h.1 fun _ _ _ => by simp [s.flat] : HasSlopes s.u.1 _).eq
  refine kos_turn.trans ((kos_product Rk (y := (Y.line.all.cen q <| raised <| y ·)) (w := (Y.line.all.cen s.g <| PolarisedCircleProduct.ends Y t ·)) (g := q) (g' := s.g)
    (η := (2 ^ k * k + 1) * (.ofReal η + .ofReal (ε * m))) (Ω := fun n => {a | ∃ i j : ℕ, 1 ≤ i ∧ i + j + 2 * n + k + 2 ≤ K ∧ i • q + j • s.g + o = a}) (fun _ => of_mem ..) (fun _ => of_mem ..)
    (fun _ => of_mem ..) (fun _ _ => pow_mem_span div (by convert SetLike.mul_mem_graded (of_mem (F := Y.line.all) q _) (of_mem s.g _) using 2; all_goals first | exact sum.symm | rfl))
    ⟨fun _ _ _ _ ⟨i, j, a, _, e⟩ => ⟨i, j, a, by omega, e⟩, ?_⟩ ?_ (by exact eq) _ ⟨i, i, one, by omega, by rw [← smul_add, sum]⟩).trans (by grw [← mul_assoc, ← costly]; simp))
  · rintro _ (x | x | x) n _ ⟨i, j, _, _, rfl⟩ <;> rw [show _ = _ from x]
    exacts [⟨i + 1, j, by omega, by omega, by module⟩, ⟨i, j + 1, by omega, by omega, by module⟩, ⟨i + 1, j + 1, by omega, by omega, by linear_combination (norm := module) sum⟩]
  rintro a ⟨i, j, one, l, def'⟩
  have ma : (s.toCircleProduct T).mid a = i • h + (s.toCircleProduct T).mid o := by rw [← def', map_add, map_add, map_nsmul, map_nsmul, mq, mg, smul_zero, add_zero]
  refine ⟨?_, ((s.toCircleProduct T).koszulDefect_ends_eq_zero t0 ends (rows _).2 (def' ▸ 
    (((cq.smul i.cast_nonneg).add (s.convex_ends.smul j.cast_nonneg)).add low).congr (b := i • q + j • s.g + o)) ?_).trans_le bot_le⟩
  swap
  · change breadth a + _ ≤ s.L
    have := breadth_nonneg s.nef
    replace high := breadth_nonneg high; rw [← sum, map_sub, map_nsmul, map_add, bg, nsmul_eq_mul] at high
    grw [← s.short, ← show i + j + 2 + c ≤ N by omega, ← congrArg breadth sum, ← def']
    simp only [map_add, map_nsmul, nsmul_eq_mul, bg]; push_cast; nlinarith [i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]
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
    simp only [map_sub, map_add, map_nsmul, mq, mu, ma, bu, add_right_comm (i • h) ((s.toCircleProduct T).mid o), ← add_smul, add_zero, smul_zero, add_sub_cancel_left]
    rw [loss_eq (rows _).1.finite (rows _).1.finite, Summit.Model.reach_one, ← two_mul, sub_self, mul_zero, zero_add, nsmul_eq_mul, abs_of_nonneg (by positivity), mul_div_assoc, mul_assoc]
    have := Summit.Model.dim_nonneg (M := M) (a := (i + #U) • h + (s.toCircleProduct T).mid o)
    gcongr; exact (good _ (mem_Icc.2 (by omega))).2
  rw [← mu] at mem
  refine (defect_le_add_defect_of_section (x := (raised <| y ·)) (fun i => (s.toCircleProduct T).raised_mem (flat · |>.le) (mem i)) up).trans ?_
  grw [sum_le_card_nsmul _ _ _ fun U _ => each U,
    (s.toCircleProduct T).koszulDefect_raised_le mem flat fun _ => (rows _).2, mu, ma, (good i (mem_Icc.2 (by omega))).1, add_one_mul]
  gcongr ?_ + ?_; exacts [by simp [← mul_assoc, mul_add], le_self_add]

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {a b : Deg H'}

theorem exists_arcs (L : ℕ+) {w : ℝ × ℝ} {t : ℝ} (p : 0 < w.1 + w.2) (z : 0 < t) {s : ℝ} (lt : s < t) :
    ∃ R : Finset {r : ℚ // |(r : ℝ)| ≤ t}, arc L (w + (s, s)) ⊆ ⋃ r ∈ R, arc L (w + (-(r.1 : ℝ), (r.1 : ℝ))) := by
  obtain ⟨R, h⟩ := (isCompact_Icc (a := -(w.1 + s)) (b := w.2 + s)).elim_finite_subcover (fun r : {r : ℚ // |(r : ℝ)| ≤ t} => .Ioo (r - w.1) (r + w.2)) (fun _ => isOpen_Ioo) fun x ⟨u, v⟩ => by
    obtain ⟨r, i, j⟩ := exists_rat_btwn (show max (x - w.2) (-t) < min (x + w.1) t by grind)
    exact Set.mem_iUnion.2 ⟨⟨r, by grind⟩, by dsimp; grind⟩
  refine ⟨R, fun q ⟨n, u, v⟩ => ?_⟩
  obtain ⟨r, m, i, j⟩ := Set.mem_iUnion₂.1 (h ⟨u, v.le⟩)
  exact Set.mem_iUnion₂.2 ⟨r, m, n, by dsimp; linarith, by dsimp; linarith⟩

open Summit.Model.Over Products.Rough in
theorem ex_gen_times [HasLengths M] (rows : ∀ a, tame M a = ⊤) {t s : ℝ} (wide : 0 < breadth a) (z : 0 < t) (lt : s < t) (le : ∀ x, (b - a).1 (x.1, 0) + t * |x.2| ≤ (b - a).1 x)
    (gen : ⨆ (x : Subring.center Y.Ring) (_ : x.1 ∈ Y.all.sec ↑(T.mid b - T.mid a)), (mul M (T.mid a) (T.mid b) x).hom.range = ⊤) {G : Submodule Y.Cᵐᵒᵖ ((T.long M).obj b)}
    (has : ∀ s ∈ Y.line.all.sec ↑(b - a), ∀ v, mul (T.long M) a b s v ∈ G) {U S} (keeps : ∀ c, U ≤ Submodule.comap (onRow M (T.mid b) c) U ∧ S ≤ Submodule.comap (onRow M (T.mid b) c) S) :
    Rk ⊤ (U.comap (T.incl M b) ⊓ G ⊔ S.comap (T.incl M b)) ≤ .ofReal (|breadth (b - a) - 2 * s| / T.L * ex ⊤ S) + Rk ⊤ (U ⊔ S) := by
  let ρ (A : Set ℚ) := onRow M (T.mid b) (T.cut A)
  let Good A := ∀ v, ρ A v ∈ G.map (T.incl M b)
  have mul' (A B v) : ρ A (ρ B v) = ρ (A ∩ B) v := by simp [ρ, ← T.cut_mul]
  have mono {A B} (h : Good B) (l : A ⊆ B) : Good A := fun v => by simpa only [mul', Set.inter_eq_right.2 l] using h (ρ A v)
  have union {A B} (h : Good A) (k : Good B) : Good (A ∪ B) := fun v => by
    refine Set.mem_of_eq_of_mem ?_ (add_mem (h v) (mono k (Set.sdiff_subset (t := A)) v))
    rw [← LinearMap.add_apply, ← map_add]
    exact congrArg (onRow M _ · v) (.trans (congrArg T.diag (funext fun q => by by_cases a : q ∈ A <;> by_cases b : q ∈ B <;> simp [a, b])) (map_add ..))
  have one (r : ℚ) (l : |(r : ℝ)| ≤ t) : Good (arc T.L (slopes a + (-(r : ℝ), (r : ℝ)))) := fun v => by
    refine (gen.ge.trans (iSup₂_le fun x m => ?_) : _ ≤ (G.map (T.incl M b)).comap (ρ _)) (Submodule.mem_top (x := v))
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, e⟩ := (T.range_incl (rows _)).ge ⟨onRow M (T.mid a) (T.op (-r)) w, rfl⟩
    have n : Y.line.coord r * (raised x).1 ∈ Y.line.all.sec ↑(b - a) := Y.line.sec_le (fun y => le_trans (by
      change r * y.2 + (b - a).1 (y.1, 0) ≤ _; grw [add_comm, le_abs_self (r * y.2), abs_mul, l]) (le y)) (Y.line.all.mul (Y.line.coord_mem r) ((raise Y).mem_sec m))
    refine ⟨_, has _ n u, (T.incl_mul n (Y.all.mul_mem_sub m (const_mem_sub (oddConst Y (T.op r)) _)) (by rw [map_mul, map_mul, map_mul, ← T.fn_raised, T.fn_coord]) u).trans ?_⟩
    have comm (c w) : mul M (T.mid a) (T.mid b) x (onRow M _ c w) = onRow M _ c (mul M _ _ x w) := mul_central (b := T.mid a) (e := T.mid b) m (const_mem_sub ..) rfl w
    rw [← mul_mul m (const_mem_sub ..), e]
    change onRow M _ (T.op r) (mul M _ _ x (onRow M _ (T.cut _) _)) = _
    rw [comm, comm, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, T.op_cut, arc_shift, mul_assoc, ← T.op.map_add_eq_mul]; simp [ρ]
  obtain ⟨R, sub⟩ := exists_arcs T.L (w := slopes a) wide z lt
  replace one := mono (R.sup_set_eq_biUnion _ ▸ Finset.sup_induction (p := Good) (mono (one 0 (by simp [z.le])) bot_le) (fun _ h _ => union h) fun r _ => one r.1 r.2) sub
  have inside : arc T.L (slopes a + (s, s)) ⊆ arc T.L (slopes b) := arc_mono <| by
    rw [← le_sub_iff_add_le', ← map_sub]
    exact le_trans ⟨lt.le, lt.le⟩ ((HasSlopes.of_eq (w := (t, t)) ((b - a).1 ⟨·, 0⟩) fun _ _ z => by simp [abs_of_pos z, mul_comm] :
      HasSlopes (fun x : P × ℝ => (b - a).1 (x.1, 0) + t * |x.2|) _).le (hasSlopes (b - a)) le)
  have size {V} (k : ∀ c, V ≤ Submodule.comap (onRow M (T.mid b) c) V) w : dm (V.map (ρ (arc T.L w))) = _ := dim_map_cut_arc T.toShiftRepresentation _ (Submodule.map_le_iff_le_comap.2 <| k ·) T.L w
  have gap := width_le (L := T.L) (w := slopes a + (s, s)) |>.trans' (le_refl (width T.L (slopes b)))
  have top := size (V := ⊤) fun _ => le_top; have low := size (keeps · |>.2)
  have count : dm (.map (ρ (arc T.L (slopes b))) ⊤) - dm (.map (ρ (arc T.L (slopes a + (s, s)))) ⊤) - (dm (S.map (ρ (arc T.L (slopes b)))) - dm (S.map (ρ (arc T.L (slopes a + (s, s)))))) =
      (width T.L (slopes b) - width T.L (slopes a + (s, s))) * ex ⊤ S := by rw [top, top, low, low, ex_of_le (le_top (a := S))]; ring
  generalize arc T.L (slopes a + (s, s)) = A at one inside count
  refine (gauge_le Rk (T.incl M b) fun v _ => ?_ : _ ≤ Rk (.map (ρ (arc T.L (slopes b))) ⊤) ((U ⊔ S).map (ρ A) ⊔ S.map (ρ (arc T.L (slopes b))))).trans
    ((Rk.triangle _ (.map (ρ A) ⊤ ⊔ S.map (ρ (arc T.L (slopes b)))) _).trans (add_le_add ?_ ((Rk.sup_sup ..).trans (add_le_of_le_of_nonpos (Rk.map_le ..) (Rk.self _).le))))
  · refine ⟨⟨_, trivial, (T.mem_row (rows _)).1 v.2⟩, fun m => ?_⟩
    obtain ⟨_, ⟨_, m, rfl⟩, _, ⟨z, k, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨x, i, y, j, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨w, g, eq⟩ := one x
    refine Submodule.mem_sup.2 ⟨w, ⟨(congrArg (· ∈ U) eq).mpr ((keeps _).1 i), g⟩, v - w, ?_, add_sub_cancel ..⟩
    rw [Submodule.mem_comap, map_sub, eq, ← e, map_add, add_assoc, add_sub_cancel_left]
    exact add_mem ((keeps _).2 j) ((keeps _).2 k)
  rw [← Rk.ofReal_real]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (count.trans_le (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 (gap.trans_eq ?_)) (ex_nonneg ..))))
  · have sum : ex (S.map (ρ (arc T.L (slopes b)))) (S.map (ρ A)) ≤ ex (.map (ρ A) ⊤ ⊔ S.map (ρ (arc T.L (slopes b)))) (.map (ρ A) ⊤) :=
      ENNReal.toReal_mono (Rk.ne_top _ _) (gauge_le Rk .id fun v m => ⟨Submodule.mem_sup_right m, by
        rintro ⟨w, -, rfl⟩; exact ⟨_, Submodule.map_le_iff_le_comap.2 (keeps _).2 m, (mul' ..).trans (by rw [Set.inter_self])⟩⟩)
    replace sum := sum.trans_eq (ex_of_le le_sup_left)
    change ex _ _ ≤ _
    rw [ex_of_le (sup_le (by rintro _ ⟨w, -, e⟩; exact ⟨_, trivial, by rw [mul' _ _ w, Set.inter_eq_right.2 inside, e]⟩) (Submodule.map_mono le_top))]
    linarith only [sum, ex_triangle (S.map (ρ (arc T.L (slopes b)))) (S.map (ρ A)) ⊥]
  congr 3; simp [breadth]; ring

end FormsAsCovers.Summit.Prime.StrongRankDescent
