import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.IntersectionNumbers
import Gln.GaussianModel.AllRanks.Volume.SystemsNearUnits
import Gln.GaussianModel.AllRanks.Volume.VolumeGrowth
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.ClassPolynomials

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Count Grand.Volume Filter Topology
open Grand.Toric (points seg points_sum)
open Chow (of)
open scoped Pointwise

variable {E : Type} [AddCommGroup E] {d : ℕ} {P R : Val E → ℝ} {ε : ℝ}

theorem exists_edges (Y : Numbers E d) (pos : 0 < d) (p : IsPolytope P) (big : 0 < vol Y P) : ∃ e : Fin d → E, (∀ j, e j ∈ points P) ∧ 0 < vol Y (Lower.cube e) := by
  classical
  have expand {α : Type} [Fintype α] (e : α → E) : 0 < vol Y (Lower.cube e) ↔ ∃ f : Fin d → α, 0 < Y.num (∏ j, of (seg (e (f j)))) := by
    rw [Volume.vol, div_pos_iff_of_pos_right (by positivity), Lower.cube, Chow.of_sum (by simp), Fintype.sum_pow, map_sum,
      Finset.sum_pos_iff_of_nonneg fun _ _ => Y.prod_nonneg ⟨⟨0, pos⟩, by simp⟩ (by simp)]
    simp
  obtain ⟨s, n, rfl⟩ := id p
  obtain ⟨f, h⟩ := (expand ((↑) : s → E)).1 <| big.trans_le <| Volume.vol_mono Y p (Lower.isPolytope_cube _) fun G => Finset.sup'_le _ _ fun φ m =>
    by exact (le_max_left _ 0).trans (Finset.single_le_sum (f := fun φ : s => seg φ.1) (fun _ _ => Toric.seg_nonneg _) (Finset.mem_univ (Subtype.mk φ m)) G)
  exact ⟨(f ·), fun j G => s.le_sup' G (f j).2, (expand _).2 ⟨id, h⟩⟩

theorem exists_vol_lt (Y : Numbers E d) (p : IsPolytope P) (r : IsPolytope R) (e : 0 < ε) : ∃ C > 0, vol Y (P + (C : ℕ) • R) < C ^ d * (vol Y R + ε) := by
  have := ((Cycles.continuous_line Y.num (of R) (of P) 1 d).div_const d.factorial).tendsto' 0 (vol Y R) (by simp [Volume.vol])
  obtain ⟨C, q, h⟩ := ((eventually_gt_atTop 0).and ((this.comp tendsto_inv_atTop_nhds_zero_nat).eventually_lt_const (lt_add_of_pos_right _ e))).exists
  refine ⟨C, q, (mul_lt_mul_of_pos_left h (by positivity)).trans_eq' ?_⟩
  rw [Function.comp, mul_one, ← mul_div_assoc, ← smul_eq_mul, ← map_smul, ← smul_pow, smul_add, smul_inv_smul₀ (by positivity), Volume.vol,
    Chow.of_add p.toric (r.nsmul C).toric, Chow.of_nsmul r.toric, add_comm, Nat.cast_smul_eq_nsmul]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I} (𝓢 : Counting k 𝒰) {X Y W : Fam k 𝒰}

local notation "K" => Op k.lin

namespace Counting

def Under (W X : Fam k 𝒰) : Prop := ∀ ε > 0, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, 𝓢.meter.Cov ε (X ^ m) (W ^ (C * m))

variable {𝓢}

theorem Under.of_le {j : ℕ} (h : 𝓢.meter.HullLe₂ X (W ^ j)) : 𝓢.Under W X := fun _ e => ⟨j, .of_forall fun m => pow_mul W j m ▸ (h.pow m).cov e.le⟩

theorem Under.mul (x : 𝓢.Under W X) (y : 𝓢.Under W Y) : 𝓢.Under W (X * Y) := fun ε e =>
  have ⟨C, a⟩ := x _ (half_pos e)
  have ⟨D, b⟩ := y _ (half_pos e)
  ⟨C + D, by filter_upwards [a, b] with m a b; simpa only [mul_pow, add_mul, pow_add, add_halves] using a.mul b⟩

theorem Under.trans (y : 𝓢.Under W Y) (x : 𝓢.Under Y X) : 𝓢.Under W X := fun ε e => by
  obtain ⟨C, a⟩ := x _ (half_pos e)
  obtain ⟨D, b⟩ := y _ (half_pos e)
  refine ⟨D * (C + 1), ?_⟩
  filter_upwards [a, (tendsto_id.const_mul_atTop' C.add_one_pos).eventually b] with m a b
  simpa only [mul_assoc, add_halves, id] using (a.right (.of_dvd (pow_dvd_pow _ (by simp [add_mul])))).trans b

variable (𝓢)

def finite (W : Fam k 𝒰) : Submonoid (I → Sys Ω) := .map (Fam k 𝒰).subtype ⟨⟨{X | 𝓢.Under W X}, Under.mul⟩, Under.of_le (j := 0) (.of_dvd (one_dvd _))⟩

theorem exists_cov [Unbounded (𝒰 : Filter I)] (e : 0 < ε) : ∃ θ > 0, ∀ ⦃X W v⦄, 0 < v → (∀ Λ > 0, 𝓢.meter W Λ = min v Λ) → 𝓢.meter (X * W) (v + v) < v + θ * v →
    𝓢.meter.Cov ε X W := by
  obtain ⟨θ, q, move⟩ := Volume.exists_move («K» := K) (F := Op Ω) (𝒰 := 𝒰) e
  refine ⟨θ, q, fun X W v pos pure small T Λ l => ?_⟩
  obtain rfl | p := l.eq_or_lt
  · simp
  obtain ⟨N, x, on, -⟩ := 𝓢.exists_sets X ⊥
  obtain ⟨V, w, ov, a⟩ := 𝓢.exists_sets W N
  obtain ⟨B, κ, ob, neg, b⟩ := 𝓢.counter.bases (Set.toFinite {V, N * V ⊔ V, N}).countable
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at b
  obtain ⟨⟨b, -⟩, ⟨b', -⟩, ⟨-, off, -⟩, -⟩ := b
  have mult : 𝓢.counter.HasMult V v := fun Λ p => by rw [← w.tail p, one_mul, pure Λ p]
  have le := le_mul_of_one ob V
  have h := move _ N V V B κ _ _ mult mult pos (ov.trans le) (by apt) b b b'
    (by rwa [sup_eq_left.2 (a.commute ▸ le_mul_of_one on V), ← (x.mul w ov a).tail (by positivity), one_mul])
  replace w := w.congr (share_of_one (ov.trans le)) (.of_le le) (.of_base ob neg b.apart)
  simp only [skolem, ← exists_and_left] at h
  obtain ⟨σ, y, h⟩ := h
  obtain ⟨ρ, -, norm⟩ := exists_tendsto_norm 𝒰 y
  obtain ⟨Z, t, oz, az⟩ := 𝓢.exists_sets T (N ⊔ V ⊔ B ⊔ single σ ⊔ single y)
  have unit := 𝓢.counter.tail_mono p (M := N * Z) (N := single (fun n => Ring.inverse (σ n)) * (N * single σ * Z)) <| h.mono fun n h => by
    simp only [Pi.mul_apply, single_apply, h.2.2.1.commute.eq, ← mul_assoc, Finset.singleton_mul_singleton, Ring.inverse_mul_cancel _ h.2.1, Finset.singleton_one, one_mul, le_rfl]
  have inside := (unit.trans (𝓢.counter.tail_single_mul p _ _)).trans <| 𝓢.counter.tail_le_add p (N := V * B * Z) norm <| h.mono fun n h =>
    hull_mul_le_sup_ideal h.2.2.2.2 ((show Apt (N * single σ) Z by apt).1 n) ((show Apt (V * B) Z by apt).1 n) ((show Apt (single y) Z by apt).1 n)
  linear_combination Λ * inside + Λ * le_of_tendsto norm (h.mono fun _ h => h.2.2.2.1) + (x.mul t oz (by apt)).tail p - (w.mul t oz (by apt)).tail p

end Counting

variable [Module ℚ E] {𝓢}

theorem points_nsmul (p : IsPolytope P) (j : ℕ) : points (j • P) = j • points P := by simpa only [Finset.sum_const, Finset.card_range] using points_sum (s := .range j) fun _ => p

structure Polytopes (𝓜 : Monos E 𝓢.counter) (Y : Numbers E d) : Prop where
  pos : 0 < d
  fill {P : Val E → ℝ} : IsPolytope P → 0 ≤ P → ∃ X, Holds 𝓜 X (points P)
  mult {P : Val E → ℝ} {V : I → Finset (Op Ω)} : IsPolytope P → 𝓜.Fills V (points P) → 𝓢.counter.HasMult V (vol Y P)

namespace Polytopes
variable {𝓜 : Monos E 𝓢.counter} {Y : Numbers E d} (h : Polytopes 𝓜 Y)
include h

omit [Module ℚ E] in
theorem hull (p : IsPolytope P) (x : Holds 𝓜 X (points P)) (Λ) (l : 0 < Λ) : 𝓢.meter X Λ = min (vol Y P) Λ := by
  obtain ⟨V, s, -, f, -⟩ := x.sets ⊥
  rw [← h.mult p f Λ l, ← s.tail l, one_mul]

theorem exists_cube {e : Fin d → E} (big : 0 < vol Y (Lower.cube e)) : ∃ Q : Cube 𝓜 d, Holds 𝓜 Q.ruled.W (points (Lower.cube e)) := by
  choose F f using fun j => h.fill (Toric.isPolytope_seg (e j)) (Toric.seg_nonneg _)
  have holds : Holds 𝓜 (∏ i ∈ .range d, if o : i < d then F ⟨i, o⟩ else 1) (points (Lower.cube e)) := by
    simp only [Finset.prod_range, Fin.is_lt, dite_true, Lower.cube, points_sum fun j => Toric.isPolytope_seg (e j)]
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => exact .one
    | cons j s _ h => rw [Finset.prod_cons, Finset.sum_cons]; exact (f j).mul h
  refine ⟨⟨fun i => if o : i < d then e ⟨i, o⟩ else 0, fun i => if o : i < d then F ⟨i, o⟩ else 1, h.pos, _, big, fun i o => dite_eq_right o.not_gt, fun i => ?_,
    fun {j Λ} _ l => ?_, _, HullFunction.hyperfilter_le_atTop_nat⟩, holds⟩
  · split_ifs
    exacts [f _, by simpa [show seg (0 : E) = 0 by ext; simp [seg]] using Holds.one]
  obtain rfl | p := l.eq_or_lt
  · simp; positivity
  have c := Lower.isPolytope_cube e
  rw [h.hull (c.nsmul j) (points_nsmul c j ▸ holds.pow j) Λ p, Lower.vol_nsmul Y c, mul_comm]

variable [Unbounded (𝒰 : Filter I)] (p : IsPolytope P) (big : 0 < vol Y P) (w : Holds 𝓜 W (points P))
include p big w

theorem under (r : IsPolytope R) (x : Holds 𝓜 X (points R)) : 𝓢.Under W X := fun ε e => by
  obtain ⟨θ, q, cov⟩ := 𝓢.exists_cov e
  obtain ⟨C, c, lt⟩ := exists_vol_lt Y r p (mul_pos q big)
  refine ⟨C, (eventually_gt_atTop 0).mono fun m m0 => cov (by rw [Lower.vol_nsmul Y p]; positivity) (h.hull (p.nsmul _) (points_nsmul p _ ▸ w.pow _)) ?_⟩
  have s := r.add (p.nsmul C)
  rw [Lower.vol_nsmul Y p, pow_mul, ← mul_pow, h.hull (s.nsmul m) (by rw [points_nsmul s, Toric.points_add r (p.nsmul C), points_nsmul p]; exact (x.mul (w.pow C)).pow m) _ (by positivity),
    Lower.vol_nsmul Y s]
  exact min_lt_of_left_lt ((mul_lt_mul_of_pos_left lt (by positivity)).trans_eq (by push_cast; ring))

theorem exists_inner (z : 0 ≤ P) : ∃ Q : Cube 𝓜 d, 𝓢.Under Q.ruled.W W ∧ 𝓢.meter.HullLe₂ Q.ruled.W (W ^ d) := by
  obtain ⟨e, mem, pos⟩ := exists_edges Y h.pos p big
  obtain ⟨Q, q⟩ := h.exists_cube pos
  refine ⟨Q, h.under (Lower.isPolytope_cube e) pos q p w, q.le (w.pow d) (points_nsmul p d ▸ Toric.points_mono ?_)⟩
  simpa only [Finset.card_fin, Lower.cube] using Finset.univ.sum_le_card_nsmul (fun j => seg (e j)) P fun j _ G => max_le (mem j G) (z G)

theorem exists_volumes (z : 0 ≤ P) {𝓑} (m : W.1 ∈ 𝓑) (le : 𝓑 ≤ 𝓢.finite W) : Nonempty (Volumes k 𝒰 𝓢.hull W 𝓑 d) :=
  have ⟨Q, u, l⟩ := h.exists_inner p big w z
  (Q.exists_volumes m ⟨Cube.Covers.tame u, d, h.pos, l⟩ fun _ x => (le x).imp fun _ => .imp_left u.trans).nonempty

end Polytopes
end FormsAsCovers.Blur.Long
