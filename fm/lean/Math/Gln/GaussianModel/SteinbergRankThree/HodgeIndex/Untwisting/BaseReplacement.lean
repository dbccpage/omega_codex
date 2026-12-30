import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.KernelProduct
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.GeneratingCut

namespace SteinbergRankThree.Hodge.Untwist
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family Riemann
open Pads (Step)

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {E X Y N O S T : ℕ → Sys Ω} {σ σ' τ τ' v w Λ : ℝ}

structure Steps (E X S : ℕ → Sys Ω) (σ τ : ℝ) : Prop where
  left : 𝓕.Over E
  whole : 𝓕.Over X
  step : ∃ e : ℕ → ℝ, Tendsto e 𝓕.𝒰 (𝓝 τ) ∧ ∀ᶠ n in 𝓕.𝒰, Step V.const (E n) (e n * ((X n).rank * (E n).size)) (X n) (S n)
  share : 𝓕.HasShare S (X * fun n => plain (E n)) σ

def Generates (E X : ℕ → Sys Ω) (σ : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, ∃ S,
  Step V.const (E n) (δ * ((X n).rank * (E n).size)) (X n) S ∧ (σ - δ) * ((X n).rank * (E n).size) ≤ S.rank

variable {𝓕}

theorem size_pos {k F : SubField Ω} {X : Sys Ω} (x : X.Over k F) : 0 < X.size := x.pos.trans_le X.rank_le_size

theorem exists_step {k : SubField Ω} {K X W : Sys Ω} (h : K.IsSub k (X * W)) : ∃ S, Step k W K.rank X S ∧ S.size = K.size := by
  obtain ⟨N, A, M, B, U, -, n, a, m, b, rfl, rfl⟩ := X.exists_pair W
  obtain ⟨C, c, l, rfl⟩ := Sys.isSub_sys_iff.1 (sys_mul n a m b ▸ h)
  exact ⟨_, ⟨U, N, A, M, B, C, ⟨n, a, m, b⟩, c, l, by simp, rfl, rfl, rfl⟩, by simp⟩

theorem exists_steps {e : ℕ → ℝ} (o : 𝓕.Over E) (x : 𝓕.Over X) (t : Tendsto e 𝓕.𝒰 (𝓝 τ))
    (h : ∀ᶠ n in 𝓕.𝒰, Step V.const (E n) (e n * ((X n).rank * (E n).size)) (X n) (S n)) : ∃ σ, Steps 𝓕 E X S σ τ :=
  (exists_hasShare (h.mono fun _ => Step.isSub)).imp fun _ => .mk o x ⟨e, t, h⟩

namespace Steps
variable (h : Steps 𝓕 E X S σ τ)
include h

theorem mul (y : 𝓕.Over Y) : Steps 𝓕 E (Y * X) (Y * S) σ τ := by
  refine ⟨h.left, y.mul h.whole, h.step.imp fun e => .imp_right fun s => ?_, mul_assoc Y X _ ▸ h.share.mul_left y⟩
  filter_upwards [s, y] with n s y
  simp only [mul_comm Y]
  exact (s.mul y.source).mono (le_of_eq (by simp; ring))

theorem sup (h' : Steps 𝓕 E X T σ' τ') :
    ∃ R ρ a b, Steps 𝓕 E X R ρ (τ + τ') ∧ 𝓕.HasShare S R a ∧ 𝓕.HasShare T R b ∧ σ = a * ρ ∧ σ' = b * ρ := by
  obtain ⟨e, t, s⟩ := h.step; obtain ⟨e', t', s'⟩ := h'.step
  obtain ⟨R, r⟩ := ((s.and s').mono fun _ h => h.1.sup h.2).choice
  simp only [← add_mul, eventually_and] at r
  obtain ⟨ρ, c⟩ := exists_steps h.left h.whole (t.add t') r.1
  obtain ⟨a, p⟩ := exists_hasShare r.2.1; obtain ⟨b, q⟩ := exists_hasShare r.2.2
  exact ⟨R, ρ, a, b, c, p, q, tendsto_nhds_unique h.share.share (p.trans c.share).share, tendsto_nhds_unique h'.share.share (q.trans c.share).share⟩

variable [Complete Ω]

theorem hull_le (r : Tendsto (fun n => (E n).rank / (E n).size) 𝓕.𝒰 (𝓝 w)) (l : 0 ≤ Λ) : σ * 𝓕.hull S Λ + w * 𝓕.hull (X * E) Λ ≤ 𝓕.hull X Λ + τ * Λ := by
  obtain ⟨e, t, s⟩ := h.step
  have late := 𝓕.tendsto_fst_ultrafilter
  refine le_of_tendsto_of_tendsto (((h.share.share.comp late).mul (tendsto_term h.share.sourced l)).add
    ((r.comp late).mul (tendsto_term (h.whole.mul h.left).sourced l))) ((tendsto_term h.whole.sourced l).add ((t.comp late).mul_const Λ)) ?_
  filter_upwards [late.eventually (s.and (h.whole.and h.left)), 𝓕.eventually_over_and_pos] with ⟨n, p⟩ ⟨s, x, q⟩ ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term, Function.comp, mul_comm p.1, Pi.mul_apply, Sys.rank_mul, rank_plain] at u s x q o ⊢
  generalize p.2 * 𝓕.unit n ^ 2 = κ at u ⊢
  have l := mul_nonneg u.le l
  have k := s.rawHull_add_le_size_mul V.polarised_const_rich x.source q.source o.source l
  rw [mul_comm p.1, ← mul_assoc, ((x.mul q).mul o).raw_eq_rank_mul_hull, (x.mul o).raw_eq_rank_mul_hull, ← Sys.rank_mul_hull (Sys.source_mem_mul s.isSub.source o.source) l] at k
  simp only [Sys.rank_mul] at k
  have := o.pos; have := x.pos; have := size_pos q
  linear_combination (norm := (apply le_of_eq; field)) k / ((X n).rank * (E n).size * p.1.rank * κ)

end Steps

variable [Complete Ω]

theorem exists_full (e : 𝓕.Over E) (x : 𝓕.Over X) (r : Tendsto (fun n => (E n).rank / (E n).size) 𝓕.𝒰 (𝓝 w)) : ∃ O, Thin 𝓕 O ∧ ∀ Λ ≥ 0, ∃ S σ τ,
    Steps 𝓕 E (O * X) S σ τ ∧ τ * Λ ≤ w * 𝓕.hull (X * E) Λ ∧ 𝓕.hull X Λ + τ * Λ ≤ σ * 𝓕.hull S Λ + w * 𝓕.hull (X * E) Λ := by
  have c := (null_plain e).over
  obtain ⟨p, b, late, highIterateCombination_smul, thin⟩ := exists_thin (x.mul e) (x.mul c)
  refine ⟨_, thin, fun Λ l => ?_⟩
  obtain ⟨K, a, k, t⟩ := Riemann.exists_minimiser late b (x.mul e) l
  obtain ⟨S, s⟩ := (k.sub.mono fun n h => exists_step (mul_assoc _ (X n) (E n) ▸ h)).choice
  obtain ⟨σ, h⟩ := exists_steps (S := S) e (b.over.mul x) (k.share.mul r) <| by
    filter_upwards [s, x, e, b.over] with n s x e o
    have := o.pos; have := x.pos; have := e.pos; have := size_pos e
    exact s.1.mono (le_of_eq (by simp; field))
  have f := hull_le_of_tendsto (K := S) (σ := σ) highIterateCombination_smul b (x.mul c) l (mul_assoc _ X (fun n => plain (E n)) ▸ h.share :) <| (t.mul r).congr' <| by
    filter_upwards [s, e] with n s e
    have := e.pos
    simp [s.2]; field
  have g := h.share.hull_le ((b.over.mul x).mul c) l
  rw [mul_assoc, b.null.mul_hull (x.mul c) l] at g
  exact ⟨S, σ, _, h, by linarith, by linarith [hull_le_mul x c l]⟩

theorem Steps.transfer (h : Steps 𝓕 E (O * X) S σ 0) (o : 𝓕.Null O) (e : 𝓕.Rational E) (x : 𝓕.Rational X) (n : 𝓕.Rational N) (s0 : 0 < σ) (v0 : 0 < v)
    (full : v ≤ 𝓕.hull N v) : ∃ P, Thin 𝓕 P ∧ Generates 𝓕 E (P * (N * X)) σ := by
  obtain ⟨w, ⟨w0, -⟩, r⟩ : ∃ w ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => (E n).rank / (E n).size) 𝓕.𝒰 (𝓝 w) :=
    isCompact_Icc.ultrafilter_le_nhds' (𝓕.𝒰.map _) (mem_map.2 <| Eventually.mono e.over fun n e =>
      ⟨(div_pos e.pos (size_pos e)).le, div_le_one_of_le₀ (E n).rank_le_size (size_pos e).le⟩)
  have y := (n.mul x).over
  obtain ⟨P, thin, cuts⟩ := exists_full e.over y r
  have p := thin.null
  refine ⟨P, thin, fun δ d => ?_⟩
  obtain ⟨t, t0, big, le⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.const_mul_atTop d).eventually_gt_atTop (w * √(𝓕.vol (N * X * E)))).and
    ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop v))).exists
  have l := sq_nonneg t
  obtain ⟨T, σ', τ, c, error, count⟩ := cuts _ l
  have small : τ < δ := lt_of_mul_lt_mul_right (a := t ^ 3)
    (by dsimp at big; linear_combination t * error + w / 2 * hull_add_hull_le ((n.mul x).mul e) t0 le_rfl + t ^ 2 * big) (by positivity)
  have share : σ ≤ σ' := by
    obtain ⟨R, ρ, a, b, k, sa, sb, rfl, rfl⟩ := (c.mul o.over).sup (T := P * N * S) (by convert h.mul (p.over.mul n.over) using 1; ac_rfl)
    have r0 := pos_of_mul_pos_right s0 sb.nonneg
    have oR := k.share.over (k.whole.mul (null_plain e.over).over) r0
    have oS := h.share.over (h.whole.mul (null_plain e.over).over) s0
    have top := k.hull_le r l
    rw [o.mul_hull c.whole l, p.mul_hull y l, mul_assoc O, o.mul_hull (c.whole.mul e.over) l, mul_assoc P, p.mul_hull (y.mul e.over) l] at top
    have same : a * 𝓕.hull T (t ^ 2) = a * 𝓕.hull (O * T) (t ^ 2) := by
      obtain rfl | z := sa.nonneg.eq_or_lt
      exacts [by simp, by rw [o.mul_hull (c.share.over (c.whole.mul (null_plain e.over).over) (by positivity)) l]]
    have low := full.trans (hull_le_mul n.over oS v0.le)
    rw [← p.mul_hull (n.over.mul oS) v0.le, ← mul_assoc] at low
    have := sa.nonneg; have := sb.nonneg
    refine le_of_mul_le_mul_right ?_ v0
    linear_combination top + count + ρ * (same + sa.hull_sub_le oR v0.le le + sb.hull_le oR v0.le + b * low + a * (isHull_hull sa.sourced).le v0.le)
  obtain ⟨f, lim, s⟩ := c.step
  filter_upwards [s, lim.eventually_le_const small, c.share.share.eventually_const_le ((sub_lt_self σ d).trans_le share), c.whole, c.left] with n s f g x e
  have z := mul_pos x.pos (size_pos e)
  exact ⟨_, s.mono (by gcongr), (le_div_iff₀ z).1 (by simpa using g)⟩

end SteinbergRankThree.Hodge.Untwist
