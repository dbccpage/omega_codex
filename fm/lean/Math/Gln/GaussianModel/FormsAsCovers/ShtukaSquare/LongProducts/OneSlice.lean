import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.CubeRulings
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.BogomolovInequality

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Volume Grand.Count Filter Topology QuaternionForms Ruled
open Submodule (subset_span)
open scoped Pointwise

variable {E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I}
  {𝓢 : Counting k 𝒰} {d D e : ℕ} {X Y G : Fam k 𝒰} {𝓜 : Monos E 𝓢.counter} {M N : I → Finset (Op Ω)} {p σ Λ ε : ℝ} {ψ : E} {q u v b : I → Op Ω}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem exists_kill (s : share k 𝒰 N = p) : ∃ q : I → Op Ω, Tendsto (‖q ·‖) 𝒰 (𝓝 (1 - p)) ∧ (∀ n, ∀ s ∈ N n, q n * s = 0) ∧
    ∀ n x, (∀ s ∈ N n, x * s = 0) → ∃ a, a * q n = x := by
  choose z m dvd using fun n => exists_sample («K» := K) (N n).finite_toSet
  choose q ker r using fun n => exists_cokernel (z n)
  refine ⟨q, ((s ▸ tendsto_share k 𝒰 N).const_sub 1).congr fun n => by rw [r, tail_one_eq (m n) (dvd n)], fun n s o => (ker n s).2 (dvd n s o), fun n x h => ?_⟩
  obtain ⟨w, reg⟩ := OpField.regular (q n)
  obtain ⟨a, e⟩ := (ker n (1 - w * q n)).1 (by simp [mul_sub, ← mul_assoc, reg])
  have : x * z n = 0 := (finsetSpan_le (Y := (lmul K x).ker)).2 h (m n)
  exact ⟨x * w, (sub_eq_zero.1 (by rw [mul_assoc, ← mul_one_sub, e, ← mul_assoc, this, zero_mul])).symm⟩

theorem kill_mul (h : ∀ n, ∀ s ∈ N n, q n * s = 0) (Z) (n) : ∀ s ∈ (N * Z) n, q n * s = 0 :=
  Finset.forall_mem_image₂.2 fun s m _ _ => by rw [← mul_assoc, h n s m, zero_mul]

namespace Counting.Spans

theorem normal (s : 𝓢.Spans p X N) : ∃ Y, 𝓢.Spans p Y N ∧ (p = 0 → Y = 1) ∧ ∀ (g : HullFunction (Fam k 𝒰)) u, p * g X u = p * g Y u := by
  by_cases z : p = 0
  exacts [⟨1, ⟨s.share, absurd z⟩, by simp [z]⟩, ⟨X, s, by simp [z]⟩]

theorem exists_quot (s : 𝓢.Spans 1 Y M) (o : 1 ≤ M) (t : Tendsto (‖q ·‖) 𝒰 (𝓝 p)) : ∃ Z, 𝓢.Spans p Z (single q * M) ∧ (p = 0 → Z = 1) ∧ 𝓢.meter.Quot p Z Y :=
  have ⟨_, z⟩ := 𝓢.exists_spans ((share_mul o _).trans (share_single t))
  z.normal.imp fun _ z => ⟨z.1, z.2.1, s.quot z.1 rfl t⟩

theorem exists_mix (y : 𝓢.Spans 1 Y M) (one : 1 ≤ M) (x : 𝓢.Spans p X N) (le : ∀ n, sp K (N n) ≤ sp K (M n)) :
    ∃ Z, 𝓢.meter.Mix ![p, 1 - p] ![X, Z] Y ∧ (1 - p = 0 → Z = 1) ∧ 𝓢.meter.Quot (1 - p) Z Y := by
  obtain ⟨q, t, kill, -⟩ := exists_kill x.share
  obtain ⟨Z, z, h⟩ := y.exists_quot one t
  refine ⟨Z, ⟨Fin.forall_fin_two.2 ⟨x.nonneg, z.nonneg⟩, by simp, fun C Λ l => ?_⟩, h⟩
  obtain rfl | l := l.eq_or_lt
  · simp
  obtain ⟨W, c, o, a⟩ := 𝓢.exists_sets C (M ⊔ N ⊔ single q)
  have chain := (𝓢.counter.tail_add_le l (kill_mul kill W) (M * W)).trans (Counter.Sub.of_span (.of_forall le) W (by apt) (by apt) Λ l)
  rw [← mul_assoc] at chain
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Λ * chain + (x.mul c o (by apt)).tail l + (z.mul c o (by apt)).tail l - (y.mul c o (by apt)).tail l

end Counting.Spans

def powers (u : I → Op Ω) (D : ℕ) (n : I) : Finset (Op Ω) := (Finset.range (D + 1)).image (u n ^ ·)

theorem one_le_powers (u : I → Op Ω) (D) : 1 ≤ powers u D := fun _ => Finset.one_subset.2 (Finset.mem_image.2 ⟨0, by simp⟩)

omit [Module ℚ E] in
theorem fills_powers (m : 𝓜.Mono ψ u) (D) : 𝓜.Fills (powers u D) (D • {0, ψ}) := by
  have (i : ℕ) : 𝓜.Mono (i • ψ) (u ^ i) := by induction i <;> simp [succ_nsmul, pow_succ, 𝓜.one, 𝓜.mul, *]
  convert Monos.Fills.finsetSup (s := .range (D + 1)) fun i _ => .of_mono (this i)
  all_goals ext; simp [powers, nsmul_pair, eq_comm]

omit [Module ℚ E] in
theorem Holds.spans_blade {c : I → K} (g : Holds 𝓜 G {0, ψ}) (m : 𝓜.Mono ψ u) (h : ∀ n, Blade K (u n) D (c n) (v n) (b n)) : 𝓢.Spans (D + 1 : ℝ)⁻¹ (G ^ D) (single v) := by
  have r n : Rep k (sys (ι (c n)).range (Op.ker 1)) (single (fun n => ι (c n)) n) := ⟨ι (c n), 1, one_ne_zero, ⟨1, c n, rfl, by simp⟩, by simp only [Volume.Sep, map_one, Finset.mem_singleton, forall_eq]; exact fun _ _ => Apart.one.symm, by simp⟩
  have s := 𝓢.spans_toFam r
  rw [Counting.share_single (σ := (D + 1 : ℝ)⁻¹) (by simp [(h _).rank])] at s
  have o n : (sys (ι (c n)).range (Op.ker 1)).Over k k := Sys.over_sys.2 ⟨const_range k _, by rw [show Op.ker (1 : Op Ω) = ⊥ by ext; simp [funext_iff, Unique.forall_iff]]; exact k.bot, by rw [exc_range_ker_eq_norm_mul]; simp [(h n).rank]; positivity⟩
  rw [toFam_eq (.of_forall fun n => (o n).top)] at s
  replace s : 𝓢.Spans _ 1 _ := ⟨s.share, fun z => (s.rep z).imp fun _ h => ⟨h.1, .of_dvd (one_dvd _), h.2.2.trans (𝓢.le_one (.of_forall o))⟩⟩
  replace s := s.mul ((g.pow D).spans (one_le_powers u D) (fills_powers m D)) (one_le_powers u D) ⟨fun n => by simp [Volume.Sep, powers, (h n).apart.pow.symm]⟩
  rw [one_mul] at s
  exact s.congr (.trans (congrArg (limUnder _) (funext fun n => (tail_mono (h n).span.le).antisymm (tail_mono (h n).span.ge))) s.share)
    (.of_span (.of_forall fun n => (h n).span.ge)) (.of_span (.of_forall fun n => (h n).span.le))

namespace Cube
variable (Q : Cube 𝓜 d)

include Q in
theorem big (Λ) (p : 0 < Λ) : ∃ W, 1 ≤ 𝓢.counter.tail W Λ := by
  have := Q.vol_pos
  obtain ⟨W, s, -⟩ := 𝓢.exists_sets (Q.ruled.W ^ ⌈Λ / Q.vol⌉₊) ⊥
  refine ⟨W, le_of_mul_le_mul_left ?_ p⟩
  rw [← s.tail p, Q.cube (by positivity) p.le, one_mul, mul_one]
  exact le_min ((div_le_iff₀' this).1 ((Nat.le_ceil _).trans (le_self_pow₀ (Nat.one_le_cast.2 (Nat.ceil_pos.2 (by positivity))) Q.pos.ne'))) le_rfl

include Q in
theorem mix_blade {c : I → K} {w : I → Op Ω} {f : I → ℝ} (y : 𝓢.Spans 1 Y M) (one : 1 ≤ M) (x : 𝓢.Spans p X N) (le : ∀ n, sp K (N n) ≤ sp K (M n)) (g : Holds 𝓜 G {0, ψ})
    (m : 𝓜.Mono ψ u) (h : ∀ n, Blade K (u n) D (c n) (v n) (b n)) (a : Apt M (single u ⊔ single b)) (zero : ∀ n, ∀ s ∈ N n, w n * v n * s = 0)
    (lim : Tendsto f 𝒰 (𝓝 σ)) (large : ∀ n, f n ≤ ‖w n * v n‖) :
    ∃ Z r, 𝓢.meter.Mix ![p, r, 1 - p - r] ![X * G, Z, G ^ D] (Y * G) ∧ σ ≤ 1 - p - r ∧ 1 - p - r ≤ (D + 1 : ℝ)⁻¹ ∧ (r = 0 → Z = 1) ∧ 𝓢.meter.Quot r Z Y := by
  obtain ⟨q, tq, kill, factor⟩ := exists_kill x.share
  obtain ⟨r, -, tr⟩ := exists_tendsto_norm 𝒰 (q * b)
  obtain ⟨Z, z, quot⟩ := y.exists_quot one tr
  choose q' ker rank using fun n => exists_cokernel (q n * b n)
  choose s es using fun n => (h n).exact (q := q' n * q n) (by rw [mul_assoc, ker])
  obtain ⟨t, -, ts⟩ := exists_tendsto_norm 𝒰 fun n => s n * ι (c n)
  have top : 1 - p - r ≤ t := le_of_tendsto_of_tendsto' (tq.sub tr) ts fun n => by
    have := rank_mul_le_left (s n * ι (c n)) (v n)
    rw [mul_assoc, (h n).left, es] at this
    rw [Pi.mul_apply]; linarith [rank_sylvester (q' n) (q n), rank n]
  refine ⟨Z, r, ⟨Fin.forall_fin_succ.2 ⟨x.nonneg, Fin.forall_fin_two.2 ⟨z.nonneg, ge_of_tendsto' (tq.sub tr) fun n => sub_nonneg.2 (rank_mul_le_left ..)⟩⟩,
    by simp [Fin.sum_univ_three], fun C Λ l => ?_⟩, le_of_tendsto_of_tendsto' lim (tq.sub tr) fun n => (large n).trans ?_,
    top.trans (le_of_tendsto' ts fun n => (rank_mul_le_right ..).trans (by simp [(h n).rank])), quot⟩
  swap
  · obtain ⟨a, e⟩ := factor n _ (zero n)
    obtain ⟨i, ker, r⟩ := exists_exact a (q n)
    obtain ⟨j, o⟩ := (ker (q n * b n)).2 ⟨dvd_mul_right .., by rw [← mul_assoc, e, mul_assoc, (h n).zero, mul_zero]⟩
    rw [← e, Pi.mul_apply, o]; linarith [rank_mul_le_left i j]
  obtain rfl | l := l.eq_or_lt
  · simp
  obtain ⟨P, sp', op, fp, ap⟩ := g.sets (M ⊔ N)
  obtain ⟨V, sv, -, fv, av⟩ := (g.pow D).sets (single fun n => s n * ι (c n))
  obtain ⟨W, sw, o, aw⟩ := 𝓢.exists_sets C (M ⊔ N ⊔ P ⊔ V ⊔ powers u D ⊔ single q ⊔ single q' ⊔ single b ⊔ single fun n => s n * ι (c n))
  have inside : 𝓢.counter.Sub (N * P ⊔ (single b * M ⊔ 1)) (M * P) := by
    refine ((Counter.Sub.of_span (.of_forall le)).mul_right (by apt) (by apt)).sup (.sup ?_ (.of_le (one.trans (le_mul_of_one op _))))
    rw [(show Apt M P by apt).commute]
    exact ((Counter.Sub.of_span (M' := 1 ⊔ single u) (.of_forall fun n => finsetSpan_le.2 (by simpa using (h n).pencil))).trans
      ((Monos.Fills.one.sup (.of_mono m)).sub fp le_rfl)).mul_right (by apt) (by apt)
  have first := (𝓢.counter.tail_add_le l (kill_mul (kill_mul kill P) W) ((single b * M ⊔ 1) * W)).trans (sup_mul' _ _ W ▸ (inside W (by apt) (by apt)).tail_le l)
  have second := 𝓢.counter.tail_add_le l (kill_mul (kill_mul (N := single (q * b)) (q := q') (by simp [ker]) M) W) (single q * W)
  have row : 𝓢.counter.Sub ((single fun n => s n * ι (c n)) * powers u D) (single q' * single q) := .of_span <| .of_forall fun n => by
    have := Submodule.map_mono (f := lmul K (s n)) (h n).span.ge
    simpa only [← finsetSpan_smul, ← Finset.singleton_mul, ← mul_assoc, Finset.singleton_mul_singleton, es, Pi.mul_apply, single_apply, powers] using this
  have third := (𝓢.counter.le_tail_mul (M := V * W) l ts (by apt)).trans <| ((le_quot Q.big (fv.sub (fills_powers m D) le_rfl W (by apt) (by apt)) _).tail_le l).trans
    (mul_assoc _ _ W ▸ (row W (by apt) (by apt)).tail_le l)
  have middle := (z.mul sw o (by rw [map_mul]; apt)).tail l
  simp only [sup_mul', mul_sup', map_mul, ← mul_assoc, one_mul] at first second middle
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  linear_combination Λ * (first + second + third) + ((x.mul sp' op (by apt)).mul sw o (by apt)).tail l + middle + t * (sv.mul sw o (by apt)).tail l -
    ((y.mul sp' op (by apt)).mul sw o (by apt)).tail l + mul_le_mul_of_nonneg_right top (𝓢.meter.nonneg (G ^ D * C) l.le)

theorem tame_of_mix {n} {P : Fin n → ℝ} {Z} (y : Q.ruled.Tame Y) (m : 𝓢.meter.Mix P Z Y) (j) (z : P j = 0 → X = 1) (l : X ∣ Z j) : Q.ruled.Tame X :=
  (eq_or_ne (P j) 0).elim (fun e => z e ▸ .one) fun e => (y.of_mix m e).of_le (.of_dvd l)

variable [Unbounded (𝒰 : Filter I)]

theorem exists_layer (e) (s : 𝓢.Spans σ X M) (x : σ ≠ 0 → Q.ruled.Tame X) (l : 0 < Λ) (z : 0 < ε) (U) : ∃ B Z Y N p, (Q.ruled.Tame B ∧ Below e (Q.ruled.cls B) 0) ∧
    𝓢.Spans 1 B Z ∧ 1 ≤ Z ∧ Apt (M ⊔ U) Z ∧ 𝓢.Spans p Y N ∧ (p = 0 → Y = 1) ∧ (∀ n, sp K (N n) ≤ sp K (M n * Z n)) ∧ p * (Λ - Q.ruled.hull e Y Λ) ≤ ε ∧
      ∀ u ≥ 0, σ * Q.ruled.hull e X u ≤ p * Q.ruled.hull e Y u + (σ - p) * Λ := by
  obtain rfl | s0 := s.nonneg.eq_or_lt
  · exact ⟨1, 1, 1, M, 0, ⟨.one, .one⟩, 𝓢.spans_of_rep (fun _ => .one) le_rfl, le_rfl, Apt.one.symm, ⟨s.share, by simp⟩, by simp [z.le]⟩
  obtain ⟨_, pads, late⟩ := Q.exists_pads e
  obtain ⟨B, Z, Y, N, y, p, ρ, c, good, b, o, a, t, le, norm, -, hi, near, lo⟩ := s.exists_minimiser (v := 1) (Y := X) (P := fun B => Q.ruled.Tame B ∧ Below e (Q.ruled.cls B) 0)
    (by simpa) pads late (.level ·) (fun _ => (x s0.ne').of_le) s0 s0 l z U
  obtain ⟨Y, t, one, same⟩ := t.normal
  simp only [same] at lo
  have : p ≤ ρ := le_of_tendsto_of_tendsto' (t.share ▸ tendsto_share k 𝒰 N) norm fun n => tail_le_norm fun s m => by simpa using (le n (subset_span m)).2
  exact ⟨B, Z, Y, N, p, good, b, o, a, t, one, fun n => (le n).trans inf_le_left, by linear_combination near + lo Λ l.le + Λ * this, fun u z => by linear_combination lo u z + hi + Λ * this⟩

instance : Q.ruled.Cuts where
  split e Y Λ ζ y l z := by
    obtain ⟨M, s, one, -⟩ := 𝓢.exists_sets Y ⊥
    obtain ⟨B, Z, X, N, p, ⟨b, frozen⟩, t, o, a, x, x1, le, full, lo⟩ := Q.exists_layer e s (fun _ => y) l z ⊥
    obtain ⟨X', mix, z1, quot⟩ := (s.mul t o (by apt)).exists_mix (one.trans (le_mul_of_one o _)) x le
    refine ⟨X, X', p, Q.tame_of_mix (y.mul b) mix 0 x1 dvd_rfl, Q.tame_of_mix (y.mul b) mix 1 z1 dvd_rfl, x.nonneg, sub_nonneg.1 (mix.nonneg 1),
      ((((Below.mix (y.mul b) mix).trans (.mul_le y b)).add frozen).add (.of_le (Q.ruled.nef_rulings.smul z.le).1)).congr ?_, full, fun u z => ⟨?_, by simpa using lo u z⟩⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val]; module
    · have : (Q.ruled.hull e).Quot _ _ _ := quot.level
      exact le_trans (by simpa only [mul_one] using this 1 z) (sub_le_sub_left ((Q.ruled.hull e).dvd (dvd_mul_right Y B) z) _)
  step {e Y δ c Λ ε} lt y d0 c0 l e0 := by
    obtain ⟨D, j, D0, j0, ratio, tiny, near⟩ : ∃ D j : ℕ, 0 < D ∧ 0 < j ∧ D * δ = j ∧ (3 * c + 1) / (D + 1) ≤ ε ∧
        Q.ruled.hull (e + 1) (Y * Q.F e ^ j) (c * j) / j ≤ Q.ruled.hull e Y c + ε / 3 := by
      obtain ⟨i, (i0 : 0 < i), near⟩ := (((eventually_gt_atTop 0).filter_mono HullFunction.hyperfilter_le_atTop_nat).and
        (((Q.ruled.hull (e + 1)).tendsto_freeze (Q.F e) Y c0.le).eventually_le_const (lt_add_of_pos_right _ (div_pos e0 three_pos)))).exists
      lift δ to ℚ≥0 using d0.le
      have a := Nat.mul_pos i0 (NNRat.num_pos.2 (mod_cast d0 : 0 < δ))
      have b := Nat.mul_pos i0 δ.den_pos
      obtain ⟨m, large⟩ := exists_nat_gt ((3 * c + 1) / ε)
      have m0 : 0 < m := Nat.cast_pos.1 (large.trans' (by positivity))
      refine ⟨i * δ.den * m, i * δ.num * m, by positivity, Nat.mul_pos a m0, by rw [NNRat.cast_def]; push_cast; field_simp,
        (div_le_comm₀ (by positivity) e0).2 (large.le.trans (mod_cast (Nat.le_mul_of_pos_left _ b).trans (Nat.le_succ _))), ?_⟩
      rw [show Q.ruled.hull e = _ from HullFunction.level_of_lt lt]
      have : (Q.ruled.hull (e + 1)).Concave (Q.F e) := .level (by simpa using Q.ruled.concave e 1)
      exact le_trans (by simpa only [HullFunction.zero, sub_zero, zero_add] using this.anti Y le_rfl c0.le i0 (Nat.le_of_dvd (Nat.mul_pos a m0) (by simp [mul_assoc]))) near
    obtain ⟨G, g, -⟩ := exists_pencil 𝓜 (δ • Q.ψ e)
    have tg := Q.tame_pencil g d0.le
    have ⟨below, above⟩ := Q.below_pencil (e := e + 1) g d0.le ratio
    replace near := (HullFunction.HullLe₂.le (h := Q.ruled.hull (e + 1)) ((Q.pencil_le g d0.le ratio.le).mul_left Y).level (by positivity)).trans ((div_le_iff₀ (by positivity)).1 near)
    replace ratio : (j : ℝ) = D * δ := mod_cast ratio.symm
    replace d0 : (0 : ℝ) < δ := mod_cast d0
    rw [ratio] at below above near
    obtain ⟨M, s, one, -⟩ := 𝓢.exists_sets Y ⊥
    obtain ⟨u, m, au⟩ := 𝓜.exists_mono_separatedFamilies_single (δ • Q.ψ e) M
    choose κ v b blade av ab using fun n => exists_blade («K» := K) (u n) D (M n) (au.1 n)
    replace ab : Apt (single b) M := ⟨ab⟩
    obtain ⟨_, pads, late⟩ := Q.exists_pads (e + 1)
    obtain ⟨B, Z, Y₁, N₁, y', σ₁, ρ, c₁, ⟨tb, frozen⟩, sb, o, a, s₁, le, norm, c1, hi, min, lo⟩ := s.exists_minimiser (Λ := c * (D * δ)) (ε := ε / 3 * δ)
      (P := fun B => Q.ruled.Tame B ∧ Below (e + 1) (Q.ruled.cls B) 0) (mul_comm _ Y ▸ (g.spans_blade m blade).mul s one ⟨av⟩) pads late (.level ·) (fun _ => y.of_le) one_pos
      (by positivity) (by positivity) (by positivity) (single u ⊔ single b)
    replace s := s.mul sb o (by apt)
    replace one := one.trans (le_mul_of_one o _)
    obtain ⟨_, mix₁, -⟩ := s.exists_mix one s₁ fun n => (le n).trans inf_le_left
    obtain ⟨B', Z', X, N, p, ⟨tb', frozen'⟩, sb', o', a', x, x1, le', full, lo'⟩ :=
      Q.exists_layer (e + 1) s₁ ((y.mul tb).of_mix mix₁ (j := 0)) l e0 (M ⊔ Z ⊔ single u ⊔ single b)
    choose w ker rank using fun n => exists_cokernel (y' n)
    obtain ⟨X', r, mix, large, small, z1, quot⟩ := Q.mix_blade (w := w) (s.mul sb' o' (by apt)) (one.trans (le_mul_of_one o' _)) x
      (fun n => (le' n).trans (hull_mul_le_of_sep ((le n).trans inf_le_left) ((show Apt N₁ Z' by apt).1 n) ((show Apt (M * Z) Z' by apt).1 n))) g m blade (by apt)
      (fun n s m => (le' n).trans ((finsetSpan_le (Y := (lmul K (w n * v n)).ker)).2 (kill_mul (N := N₁) (q := w * v)
        (fun n s m => (mul_assoc ..).trans ((ker n _).2 (le n (subset_span m)).2)) Z' n)) (subset_span m))
      (((g.spans_blade m blade).share ▸ tendsto_share k 𝒰 (single v)).sub norm)
      fun n => by linarith [rank n, rank_sylvester (w n) (v n), tail_le_norm («K» := K) (S := single v n) (Λ := 1) (y := v n) (by simp)]
    have ty := (y.mul tb).mul tb'
    have σ0 : 0 ≤ (D + 1 : ℝ)⁻¹ - ρ := le_of_mul_le_mul_left (a := c * (D * δ)) (by linarith) (by positivity)
    have inv : (D + 1 : ℝ)⁻¹ * (D + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have pos : 0 ≤ (D + 1 : ℝ)⁻¹ := by positivity
    rw [div_eq_mul_inv] at tiny
    generalize (D + 1 : ℝ)⁻¹ = τ at *
    have tx := Q.tame_of_mix (ty.mul tg) mix 0 x1 (dvd_mul_right X G)
    refine ⟨X, X', p, r, D * (τ - ρ), tx, Q.tame_of_mix (ty.mul tg) mix 1 z1 dvd_rfl, x.nonneg, mix.nonneg 1,
      by linarith, by linarith [mul_nonneg c0.le pos], le_of_mul_le_mul_right ?_ d0, fun u z => ?_, full, fun u z => ?_, ?_⟩
    · linear_combination min + c1 + τ * near + δ * (Q.ruled.hull e Y c + ε / 3 - c) * inv + δ / 3 * tiny + δ * τ * (Q.ruled.hull e).nonneg Y c0.le + δ * (1 + ε) / 3 * pos
    · have : 0 ≤ 1 - σ₁ := mix₁.nonneg 1
      linear_combination lo u z + lo' u z + hi + Λ * this
    · have : (Q.ruled.hull (e + 1)).Quot _ _ _ := quot.level
      exact le_trans (by simpa only [mul_one] using this 1 z) (sub_le_sub_left ((Q.ruled.hull _).dvd ((dvd_mul_right Y B).mul_right B') z) _)
    replace below := below.smul (inv_nonneg.2 D.cast_nonneg)
    simp only [mul_smul, inv_smul_smul₀ (show (D : ℝ) ≠ 0 by positivity)] at below
    refine (((((((((Below.mix (ty.mul tg) mix).add (.mul_le ty tg)).add (.mul_le (y.mul tb) tb')).add ((Below.mul_le y tb).add ((Below.le_mul tx tg).smul x.nonneg))).add frozen).add frozen').add (above.smul σ0)).add
      (below.smul (c := 1 - p) (by linarith [show 0 ≤ r from mix.nonneg 1]))).add (.of_le ((Nef.cls (G ^ D)).smul (sub_nonneg.2 large)).1)).congr ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val]; module

end Cube
end FormsAsCovers.Blur.Long
