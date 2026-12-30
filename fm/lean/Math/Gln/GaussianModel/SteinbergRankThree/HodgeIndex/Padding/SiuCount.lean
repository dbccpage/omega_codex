import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.LongCutSequences

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Family
open Riemann (plain over_plain plain_sys rank_plain size_plain)

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] {Λ σ τ : ℝ}

section
variable {k F : SubField Ω} {W X Y J S T : Sys Ω}

def Exact (k : SubField Ω) (S X T : Sys Ω) : Prop := T.rank = X.rank - S.rank ∧
  ∃ N A C A', k N ∧ k C ∧ C ≤ N ∧ A ⊔ C ≤ A' ∧ sys N A = X ∧ sys C A = S ∧ sys N A' = T

namespace Exact
variable (h : Exact k S X T)
include h

theorem source : k T.source := by obtain ⟨-, N, A, C, A', n, -, -, -, -, -, rfl⟩ := h; simpa

theorem mul (y : k Y.source) : Exact k (Y * S) (Y * X) (Y * T) := by
  simp only [mul_comm Y]
  obtain ⟨e, N, A, C, A', kn, kc, l, i, rfl, rfl, rfl⟩ := h
  obtain ⟨M, B, U, n, a, c, a', m, b, rfl⟩ := Y.exists_apart₄ N A C A'
  rw [Sys.source_mem_sys] at y
  exact ⟨by simp only [Sys.rank_mul, e, sub_mul], N ⊓ M, A ⊔ B, C ⊓ M, A' ⊔ B, k.inf kn y, k.inf kc y, inf_le_inf_right M l,
    by grw [← i, inf_le_left, sup_right_comm], (sys_mul n a m b).symm, (sys_mul c a m b).symm, (sys_mul n a' m b).symm⟩

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_join (swaps : k.Swaps F) (w : W.Over k F) : ∃ Q E : Sys Ω, (Q.Over k F ∧ Sys.Covers k 0 1 Q) ∧ Q.rank = W.rank ∧ E.rank = X.rank * W.rank ∧
    (X * Q).IsSub k E ∧ E.IsSub k (X * W) ∧ ∀ Y : Sys Ω, k Y.source → ∀ Λ ≥ 0,
      (S * W * Y).raw k Λ + (T * Y).raw k Λ * W.rank ≤ (E * Y).raw k Λ ∧
        (E * Y).raw k Λ + (S * Y).raw k Λ * W.rank ≤ (S * W * Y).raw k Λ + (X * Q * Y).raw k Λ := by
  obtain ⟨-, N, A, C, A', kn, kc, l, i, rfl, rfl, rfl⟩ := h
  obtain ⟨M, B, P, U, o, m, b, p, kp, j, z, e, rfl⟩ : ∃ (M B P : Ω.Sub Unit) (U : Set Site), (∀ a, On U (![N, A, C, A'] a)) ∧ On Uᶜ M ∧ On Uᶜ B ∧ On Uᶜ P ∧
      k P ∧ P ≤ M ∧ P ⊓ B = ⊥ ∧ rk P = exc M B ∧ sys M B = W := by
    obtain ⟨M, B, U, u, o, m, b, rfl⟩ := W.exists_apart ![N, A, C, A']
    obtain ⟨km, kb, -⟩ := Sys.over_sys.1 w
    obtain ⟨P, kp, j, z, -, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 swaps kb) km
    obtain ⟨g, f, p⟩ := exists_perm_off_family u (X := ![M, B]) (by simp [Fin.forall_fin_succ, m, b]) fun _ : Unit => P
    obtain ⟨f, f'⟩ : perm g M = M ∧ perm g B = B := ⟨f 0, f 1⟩
    exact ⟨M, B, _, U, o, m, b, p (), k.perm_mem g kp, ((perm g).mono j).trans f.le, by rw [← f', ← Hom.map_inf, inf_comm, z]; simp, by simpa, rfl⟩
  have e' : exc P B = exc M B := by simp [excess_eq_rank_sub_rank_inf₂ P, z, e, rk_bot]
  have small : C ⊓ M ⊔ N ⊓ P ≤ N ⊓ M := sup_le (inf_le_inf_right M l) (inf_le_inf_left N j)
  have lo := sys_mul (N := N) (A := A) (o 0) (o 1) p b ▸ Sys.isSub_sys (k.inf kn kp) (le_sup_right (a := C ⊓ M)) (A ⊔ B)
  have hi := sys_mul (N := N) (A := A) (o 0) (o 1) m b ▸ Sys.isSub_sys (k.sup (k.inf kc (Sys.over_sys.1 w).1) (k.inf kn kp)) small (A ⊔ B)
  refine ⟨sys P B, _, ⟨Sys.over_sys.2 ⟨kp, e' ▸ (Sys.over_sys.1 w).2⟩, fun Y y Λ z' => ?_⟩, by simpa,
    le_antisymm (by simpa using hi.rank_le) (by simpa [e'] using lo.rank_le), lo, hi, fun Y y Λ z' => ?_⟩
  · rw [Sys.hull_mul_congr (A' := ⊥) kp y.source z' (by simpa), mul_comm,
      Sys.hull_mul_const r y.source (Sys.over_sys.2 ⟨kp, Class.bot _, by simpa [e] using w.pos⟩) z']
    simp
  have grow {N A : Ω.Sub Unit} (kn : k N) (n : On U N) (a : On U A) : (sys N A * Y).raw k Λ * (sys M B).rank ≤ (sys (N ⊓ P) (A ⊔ B) * Y).raw k Λ := by
    rw [← sys_mul n a p b, mul_right_comm, Sys.rank_sys, ← e', ← Sys.rank_sys]
    exact Sys.unnormalizedHull_le_mul r (Sys.source_mem_mul (by simpa) y) (by simpa) z'
  obtain ⟨n, a, c, a'⟩ : On U N ∧ On U A ∧ On U C ∧ On U A' := ⟨o 0, o 1, o 2, o 3⟩
  rw [sys_mul c a m b, sys_mul n a p b]
  constructor
  · grw [grow kn n a', ← Sys.mul_add_quot (k.inf kc (Sys.over_sys.1 w).1) z' (le_sup_left (b := N ⊓ P))]
    exact add_le_add le_rfl (Sys.unnormalizedHull_mul_mono z' le_sup_right (by grw [← i, inf_le_left, sup_right_comm]) Y)
  grw [grow kc c a]
  obtain ⟨D, E, R, -, o, d, v, rfl⟩ := Y.exists_apart ![C ⊓ M, N ⊓ P, C ⊓ P, A ⊔ B]
  obtain ⟨o₀, o₁, o₂, o₃⟩ : On R (C ⊓ M) ∧ On R (N ⊓ P) ∧ On R (C ⊓ P) ∧ On R (A ⊔ B) := ⟨o 0, o 1, o 2, o 3⟩
  rw [sys_mul o₀ o₃ d v, sys_mul o₁ o₃ d v, sys_mul o₂ o₃ d v, sys_mul (Class.sup _ o₀ o₁) o₃ d v]
  simp only [Sys.raw_sys_eq_unnormalisedHull]
  refine le_trans (add_le_add (unnormalisedHull_mono z' le_rfl ?_ (sup_idem _).le) (unnormalisedHull_mono z' le_rfl (le_inf (by gcongr) (by gcongr)) (inf_idem _).le))
    (unnormalisedHull_submodular z' ..)
  exact (Indep.sup_inf (by sites) (by sites)).le

theorem exists_next (w : k W.source) (j : J.IsSub k (S * W)) : ∃ S' T' : Sys Ω, Exact k S' (X * plain W) T' ∧ Step k W J.rank S S' ∧ S'.size = J.size ∧
    ∀ Y : Sys Ω, k Y.source → ∀ Λ ≥ 0, (T * Y).raw k Λ * W.size + (S * W * Y).raw k Λ ≤ (T' * Y).raw k Λ + Λ * (J.rank * Y.rank) := by
  obtain ⟨-, N, A, C, A', kn, kc, l, i, rfl, rfl, rfl⟩ := h
  obtain ⟨M, B, U, n, a, c, a', m, b, rfl⟩ := W.exists_apart₄ N A C A'
  rw [sys_mul c a m b, Sys.isSub_sys_iff] at j
  obtain ⟨J, kj, j, rfl⟩ := j
  rw [Sys.source_mem_sys] at w
  have l' := j.trans (inf_le_inf_right M l)
  refine ⟨sys J A, sys (N ⊓ M) (A ⊔ J), ?_, ⟨U, C, A, M, B, J, ⟨c, a, m, b⟩, kj, j, by simp, rfl, rfl, rfl⟩, by simp, fun Y y Λ z => ?_⟩
  · rw [plain_sys, sys_mul n a m (Class.bot _), sup_bot_eq]
    exact ⟨by simpa using Hulls.exc_sup_eq_sub_of_le l' A, _, _, _, _, k.inf kn w, kj, l', le_rfl, rfl, rfl, rfl⟩
  have e := Sys.unnormalizedHull_mul_const (X := sys N A' * Y) (Y := sys M ⊥) r (Sys.source_mem_mul (by simpa) y) (by simpa) (Sys.kernel_mem_sys.2 (Class.bot _)) z
  rw [mul_right_comm, sys_mul n a' m (Class.bot _), sup_bot_eq, Sys.rank_sys, excess_bot₂] at e
  rw [sys_mul c a m b, Sys.size_sys, Sys.rank_sys]
  linarith [Sys.mul_le_quot_add z (k.inf kc w) y (A ⊔ B) J, Sys.mul_add_quot (k.inf kc w) z (inf_le_inf_right M l) (A ⊔ J) Y,
    Sys.unnormalizedHull_mul_mono (k := k) z (le_refl (C ⊓ M)) (sup_le_sup_right (le_sup_left (a := A) (b := B)) J) Y,
    Sys.unnormalizedHull_mul_mono (k := k) z (le_refl (N ⊓ M)) (show A ⊔ J ⊔ C ⊓ M ≤ A' by grw [j, inf_le_left, sup_right_idem, i]) Y]

end Exact
end

variable [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W X Y Z L O S T : ℕ → Sys Ω} {k : ℕ → ℕ} {i m t : ℕ}

theorem sum_hull_nonneg (X : Fin m → ℕ → Sys Ω) (w : ℕ → Fin m → ℝ) (c : Fin m → ℝ) (r : ℕ → ℝ) (l : 0 ≤ Λ) (x : ∀ a, 𝓕.Sourced (X a))
    (t : ∀ a, Tendsto (fun n => w n a * (X a n).rank / r n) 𝓕.𝒰 (𝓝 (c a))) (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, 0 < r n ∧
      ∀ M : Sys Ω, V.const M.source → ∀ Λ ≥ 0, -(ε * Λ * (r n * M.rank)) ≤ ∑ a, w n a * (X a n * M).raw V.const Λ) :
    0 ≤ ∑ a, c a * 𝓕.hull (X a) Λ := by
  obtain rfl | p := l.eq_or_lt
  · simp [fun a => (isHull_hull (x a)).zero]
  refine le_of_forall_sub_le fun ε e => ge_of_tendsto (tendsto_finsetSum _ fun a _ => ((t a).comp 𝓕.tendsto_fst_ultrafilter).mul (tendsto_term (x a) l)) ?_
  filter_upwards [𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually ((h _ (div_pos e p)).and (eventually_all.2 x))] with ⟨n, M, κ⟩ ⟨m, z⟩ ⟨⟨r0, h⟩, x⟩
  have := 𝓕.unit_pos n
  have := m.pos
  replace h := h M m.source (κ * 𝓕.unit n ^ 2 * Λ) (by positivity)
  refine le_of_mul_le_mul_right ((le_of_eq (by field)).trans (h.trans_eq ?_)) (show 0 < κ * 𝓕.unit n ^ 2 * (r n * M.rank) by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul (x a) m.source) (by positivity), Sys.rank_mul, Family.term, mul_comm (X a n)]
  dsimp only [Function.comp] at *
  field

theorem Cuts.hull_le (h : Cuts 𝓕 W 1 i X S σ) (l : 0 ≤ Λ) : σ * 𝓕.hull S Λ ≤ 𝓕.hull X Λ := by
  have := sum_hull_nonneg (𝓕 := 𝓕) ![X, S] (fun n => ![(W n).rank ^ i, -1]) ![1, -σ] (fun n => (W n).rank ^ i * (X n).rank) l
    (by simp [Fin.forall_fin_succ, h.whole.sourced, h.sourced]) (Fin.forall_fin_two.2 ⟨tendsto_const_nhds.congr'
      (h.pos.mono fun n ⟨_, _⟩ => (div_self (by dsimp; positivity)).symm), by simpa [neg_div] using h.share.neg⟩) fun ε e => by
    filter_upwards [h.long (ε / (i + 1)) (by positivity), h.whole, h.pencil.over, h.pencil.size] with n h x w s
    have := x.pos; have := w.pos
    refine ⟨by positivity, fun M m Λ l => ?_⟩
    have a := h.rawHull_le_rank_pow_mul V.polarised_const_rich x.source w.source s m l
    have := M.rank_nonneg
    simp only [Pi.one_apply, mul_one, Nat.cast_one, Fin.sum_univ_two, Matrix.cons_val] at a ⊢
    have b : i * (ε / (i + 1)) ≤ ε := by field_simp; linarith
    linear_combination a + (W n).rank ^ i * Λ * (X n).rank * M.rank * b
  simpa using this

variable (𝓕) in
def Closed (Λ : ℝ) (S L : ℕ → Sys Ω) : Prop := ∃ O T τ, 𝓕.Null O ∧ 0 < τ ∧ 𝓕.HasShare S (O * L) τ ∧
  (∀ᶠ n in 𝓕.𝒰, Exact V.const (S n) ((O * L) n) (T n)) ∧ 𝓕.vol L ≤ τ * 𝓕.hull S Λ + (1 - τ) * 𝓕.hull T Λ

theorem pure_null (l : 𝓕.Pure L) (o : 𝓕.Null O) : 𝓕.Pure (L * O) :=
  ⟨l.rational.mul o.rational, fun z => by rw [o.hull_mul l.rational.over z, o.vol_mul l.rational, l.hull_eq z]⟩

theorem Closed.convex (h : Closed 𝓕 Λ S L) (l : 𝓕.Pure L) (w : 𝓕.Rational W) (z : 𝓕.Rational Z) (p : 0 < Λ) (b : 𝓕.BoundedBy (L * W * Z) Λ) :
    𝓕.hull (S * W) Λ - 𝓕.hull S Λ ≤ 𝓕.hull (S * W * Z) Λ - 𝓕.hull (S * Z) Λ := by
  obtain ⟨O, T, τ, o, pos, s, ex, full⟩ := h
  have x := mul_comm L O ▸ pure_null l o
  replace b := (((within_null o l.rational.over).mul_right w.over).mul_right z.over).boundedBy ((l.rational.mul w).mul z).over one_pos p.le b
  rw [← o.vol_mul l.rational, mul_comm L] at full
  generalize O * L = X at *
  have r := x.rational
  obtain ⟨Q, h⟩ := skolem.1 ((ex.and w.over).mono fun n h => h.1.exists_join V.polarised_const_rich V.swaps h.2)
  obtain ⟨E, h⟩ := skolem.1 h
  simp only [eventually_and] at h
  obtain ⟨q, rq, re, lo, hi, h⟩ := h
  replace q := (covers_of_zero (X := 1) q.2).null .one q.1
  have ranks : ∀ᶠ n in 𝓕.𝒰, 0 < (X n).rank ∧ 0 < (W n).rank ∧ (Q n).rank = (W n).rank ∧ (E n).rank = (X n).rank * (W n).rank ∧
      (T n).rank = (X n).rank - (S n).rank := by
    filter_upwards [r.over, w.over, rq, re, ex] with n x w a b c using ⟨x.pos, w.pos, a, b, c.1⟩
  have lim (a b : ℝ) {f : ℕ → ℝ} {c} (e : ∀ᶠ n in 𝓕.𝒰, a + b * ((S n).rank / (X n).rank) = f n) (e' : a + b * τ = c) : Tendsto f 𝓕.𝒰 (𝓝 c) :=
    e' ▸ ((s.share.const_mul b).const_add a).congr' e
  obtain ⟨lo, hi⟩ : 𝓕.HasShare (X * Q) E 1 ∧ 𝓕.HasShare E (X * W) 1 := by
    refine ⟨⟨lo, ?_⟩, hi, ?_⟩ <;> exact lim 1 0 (ranks.mono fun n ⟨_, _, e⟩ => by simp only [Pi.mul_apply, Sys.rank_mul, e]; field) (by simp)
  have gap := (pure_null x q).hull_sub_le lo (hi.rational (r.mul w) one_pos) z ((hi.mul_right z.over).boundedBy ((r.mul w).mul z).over one_pos p.le b) p
  have t : 𝓕.Sourced T := ex.mono fun _ h => h.source
  have a := sum_hull_nonneg (𝓕 := 𝓕) ![E, S * W, T] (fun n => ![1, -1, -(W n).rank]) ![1, -τ, τ - 1] (fun n => (X n).rank * (W n).rank) p.le
    (by simp [Fin.forall_fin_succ, hi.sourced, s.sourced.mul w.over.sourced, t])
    (fun a => lim (![1, 0, -1] a) (![0, -1, 1] a) (ranks.mono fun n ⟨_, _, e⟩ => by fin_cases a <;> simp [e] <;> field) (by fin_cases a <;> simp; ring))
    fun ε e => by
      filter_upwards [h, ranks] with n h ⟨_, _, _⟩
      refine ⟨by positivity, fun M m Λ l => (neg_nonpos.2 (by have := M.rank_nonneg; positivity)).trans ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val, Pi.mul_apply]
      linarith [(h M m Λ l).1]
  have c := sum_hull_nonneg (𝓕 := 𝓕) (![E, S * W, S, X * Q] · * Z) (fun n => ![-1, 1, -(W n).rank, 1]) ![-1, τ, -τ, 1]
    (fun n => (X n).rank * (W n).rank * (Z n).rank) p.le
    (fun a => .mul (by revert a; simp [Fin.forall_fin_succ, hi.sourced, s.sourced.mul w.over.sourced, s.sourced, lo.sourced]) z.over.sourced)
    (fun a => lim (![-1, 0, 0, 1] a) (![0, 1, -1, 0] a) ((z.over.and ranks).mono fun n ⟨⟨_, _, _⟩, _, _, e⟩ => by fin_cases a <;> simp [e] <;> field)
      (by fin_cases a <;> simp))
    fun ε e => by
      filter_upwards [h, ranks, z.over] with n h ⟨_, _, _⟩ ⟨z, _, _⟩
      refine ⟨by positivity, fun M m Λ l => (neg_nonpos.2 (by have := M.rank_nonneg; positivity)).trans ?_⟩
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.mul_apply, mul_assoc _ (Z n)]
      linarith [(h _ (Sys.source_mem_mul z m) Λ l).2]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val] at a c
  exact le_of_mul_le_mul_left (by linarith [q.vol_mul r]) pos

theorem Closed.next (h : Closed 𝓕 Λ S L) (l : 𝓕.Over L) (w : Pencil 𝓕 W) (p : 0 < Λ) (b : 𝓕.BoundedBy (L * W) Λ) :
    ∃ O S' ρ, 𝓕.Null O ∧ Cuts 𝓕 W 1 1 (O * S) S' ρ ∧ (0 < ρ → Closed 𝓕 Λ S' L) ∧ 2 * 𝓕.hull S Λ - 𝓕.hull (S * W) Λ ≤ ρ * 𝓕.hull S' Λ := by
  obtain ⟨O, T, τ, o, pos, s, ex, full⟩ := h
  have x := o.over.mul l
  have so := s.over x pos
  have sw := so.mul w.over
  replace b := (Within.mul_right ⟨O, o, s⟩ w.over).boundedBy (l.mul w.over) pos p.le b
  have const := w.over.mono fun n w => over_plain w V.const
  have null : 𝓕.Null fun n => plain (W n) := by simpa using (covers_mul_const .one const).null .one (Over.one.mul (w.over.mono fun n w => over_plain w _))
  obtain ⟨q, base, late⟩ := exists_base (𝓕 := 𝓕) (X := ![S, S * W]) (Fin.forall_fin_two.2 ⟨so, sw⟩)
  obtain ⟨late, highIterateCombination_smul⟩ : 𝓕.Late q S ∧ 𝓕.Late q (S * W) := ⟨late 0, late 1⟩
  have p' : 0 ≤ 2 * Λ := by positivity
  obtain ⟨J, σ, j⟩ := exists_minimises (base.over.mul sw) base.pos p'
  obtain rfl : 0 = σ := j.nonneg.eq_of_not_lt fun z => by
    have i : Within 𝓕 J (S * W) σ := ⟨_, base.null, j.toHasShare⟩
    linarith [j.hull_eq base highIterateCombination_smul sw p' z, i.boundedBy sw z p.le b _ p', price_hull_le_parameter₄ (i.over sw z) p.le]
  obtain ⟨S', h⟩ := skolem.1 (((ex.and w.over).and (base.over.and j.sub)).mono fun n h =>
    (h.1.1.mul h.2.1.source).exists_next V.polarised_const_rich h.1.2.source ((mul_assoc (q n).1 (S n) (W n)).symm ▸ h.2.2))
  obtain ⟨T', h⟩ := skolem.1 h
  simp only [eventually_and] at h
  obtain ⟨ex', step, size, h⟩ := h
  obtain ⟨ρ, s'⟩ := exists_hasShare (𝓕 := 𝓕) (X := (fun n => (q n).1) * S * fun n => plain (W n)) (step.mono fun _ h => h.isSub)
  have ranks : ∀ᶠ n in 𝓕.𝒰, (0 < (O n).rank ∧ 0 < (L n).rank ∧ 0 < (W n).rank ∧ 0 < (S n).rank ∧ 0 < (q n).1.rank) ∧ (W n).size = 2 * (W n).rank ∧
      (T n).rank = (O n * L n).rank - (S n).rank ∧ (T' n).rank = ((q n).1 * (O n * L n) * plain (W n)).rank - (S' n).rank := by
    filter_upwards [o.over, l, w.over, so, base.over, w.size, ex, ex'] with n a b c d e f g h using ⟨⟨a.pos, b.pos, c.pos, d.pos, e.pos⟩, f, g.1, h.1⟩
  have few {δ} (d : 0 < δ) : ∀ᶠ n in 𝓕.𝒰, (J n).rank ≤ δ * ((q n).1.rank * ((S n).rank * (W n).rank)) := by
    filter_upwards [j.share.eventually_le_const d, base.over.mul sw] with n h o using by simpa using (div_le_iff₀ o.pos).1 h
  have count : 𝓕.hull S Λ ≤ ρ * 𝓕.hull S' Λ + 𝓕.hull (S * W) Λ / 2 := le_of_forall_pos_le_add fun ε e => by
    rw [← null.hull_mul so p.le, add_assoc]
    refine (late.mul_const base so const).hull_le_sub p.le (by rw [mul_assoc] at s'; exact s') ?_
    filter_upwards [j.le, size, base.over.mul sw, base.pos, w.size, (tendsto_hullIn (base.over.mul sw) base.pos p').eventually_le_const
      (u := 𝓕.hull (S * W) Λ + 2 * ε) ((highIterateCombination_smul.hull_eq p').trans_lt (by linarith [b _ p']))] with n le size o z two h
    rw [div_le_iff₀ (mul_pos z (𝓕.sq_unit_pos n)), Sys.hull_eq_div, div_le_iff₀ o.pos] at h
    simp only [Pi.mul_apply, Sys.rank_mul, Sys.size_mul, size_plain, rank_plain, size, two] at le h ⊢
    linarith [mul_nonneg (mul_nonneg (mul_pos z (𝓕.sq_unit_pos n)).le p') (J n).rank_nonneg]
  refine ⟨_, S', 2 * ρ, base.null, ⟨w, base.over.mul so, fun δ d => ?_, (s'.share.const_mul 2).congr' (ranks.mono fun n ⟨⟨_, _, _, _, _⟩, e⟩ => by
    simp [e]; field)⟩, fun z => ⟨(fun n => (q n).1) * O * fun n => plain (W n), T', ρ * τ, (base.null.mul o).mul null, mul_pos (by linarith) pos, ?_⟩, by linarith⟩
  · filter_upwards [step, few d] with n s f using ⟨_, s.mono (f.trans_eq (by simp; ring)), .refl s.isSub.source⟩
  rw [mul_right_comm, mul_assoc _ O]
  refine ⟨s'.trans ((s.mul_left base.over).mul_right null.over), ex', ?_⟩
  have a := sum_hull_nonneg (𝓕 := 𝓕) ![T', (fun n => (q n).1) * (S * W), T] (fun n => ![1, -1, -((q n).1.rank * (W n).size)]) ![1 - ρ * τ, -(τ / 2), τ - 1]
    (fun n => (q n).1.rank * ((O n).rank * (L n).rank) * (2 * (W n).rank)) p.le
    (by simpa [Fin.forall_fin_succ] using ⟨ex'.mono fun _ h => h.source, (base.over.mul sw).sourced, ex.mono fun _ h => h.source⟩)
    (by
      simp only [Fin.forall_fin_succ]
      refine ⟨((s'.share.mul s.share).const_sub 1).congr' ?_, (s.share.div_const 2).neg.congr' ?_, (s.share.sub_const 1).congr' ?_, nofun⟩ <;>
        exact ranks.mono fun n ⟨⟨_, _, _, _, _⟩, e⟩ => by simp [e]; field)
    fun ε e => by
      filter_upwards [h, ranks, few e, s.sub, ex, base.over] with n h ⟨⟨_, _, _, z, _⟩, two, _⟩ f s t o
      refine ⟨by positivity, fun M m Λ l => ?_⟩
      have a := Sys.unnormalizedHull_le_mul V.polarised_const_rich (Sys.source_mem_mul t.source m) o.source l
      have b := s.rank_le
      have := M.rank_nonneg
      replace h := h M m Λ l
      rw [mul_comm (T n * M)] at a
      simp only [Fin.sum_univ_three, Matrix.cons_val, Pi.mul_apply, mul_assoc, two, Sys.rank_mul] at h b ⊢
      linear_combination h + 2 * (W n).rank * a + Λ * M.rank * (f + ε * (q n).1.rank * (W n).rank * (2 * b + z.le))
  simp only [Fin.sum_univ_three, Matrix.cons_val, base.null.mul_hull sw p.le] at a
  linear_combination a + full + τ * count

variable (𝓕) in
def Stage (W : ℕ → Sys Ω) (Λ : ℝ) (m : ℕ) (L S : ℕ → Sys Ω) (σ : ℝ) : Prop :=
  (∃ O, 𝓕.Null O ∧ Cuts 𝓕 W 1 m (O * L) S σ) ∧ (0 < σ → Closed 𝓕 Λ S L)

variable (l : 𝓕.Pure L) (w : Pencil 𝓕 W)
include l w

theorem Stage.zero (b : 𝓕.vol L ≤ Λ) : Stage 𝓕 W Λ 0 L L 1 := by
  have o := l.rational.over
  refine ⟨⟨1, .one, by simpa using w.cuts 1 o⟩, fun _ => ⟨1, fun n => sys (L n).source ⊤, 1, .one, one_pos, by simpa using .refl o, o.mono fun n o =>
    ⟨by simp, _, (L n).kernel, _, _, o.source, o.source, le_rfl, le_top, by simp, by simp, rfl⟩, ?_⟩⟩
  simpa [l.hull_eq ((vol_nonneg l.rational).trans b)]

theorem Stage.next (h : Stage 𝓕 W Λ m L S σ) (r : 𝓕.Rational W) (p : 0 < Λ) (t0 : 0 < t) (b : ∀ j ≤ t, 𝓕.BoundedBy (L * W ^ j) Λ) (j : ℕ) :
    ∃ T τ, Stage 𝓕 W Λ (m + j) L T τ ∧ t * (σ * 𝓕.hull S Λ - τ * 𝓕.hull T Λ) ≤ j * (σ * 𝓕.hull (S * W ^ t) Λ) ∧
      τ * 𝓕.hull (T * W ^ t) Λ ≤ σ * 𝓕.hull (S * W ^ t) Λ := by
  induction j with
  | zero => exact ⟨S, σ, h, by simp⟩
  | succ j ih =>
    obtain ⟨T, τ, ⟨⟨O, o, c⟩, closed⟩, f, d⟩ := ih
    push_cast
    obtain rfl | z := c.nonneg.eq_or_lt
    · exact ⟨_, 0, ⟨⟨O, o, (w.exists_zero 1 _ c.whole).choose_spec⟩, by simp⟩, by linarith, by linarith⟩
    obtain ⟨P, S', ρ, q, c', closed', count⟩ := (closed z).next l.rational.over w p (by simpa using b 1 t0)
    have convex (j) (le : j ≤ t) : j * (𝓕.hull (T * W) Λ - 𝓕.hull T Λ) ≤ 𝓕.hull (T * W ^ j) Λ := by
      induction j with
      | zero => simpa using hull_nonneg (c.over z) p.le
      | succ j ih =>
        have := (closed z).convex l r (r.pow j) p
        simp only [mul_assoc, ← pow_succ'] at this
        push_cast
        linarith [this (b _ le), ih (by omega)]
    have mono := (c'.mul_right (w.over.pow t)).hull_le p.le
    rw [mul_assoc, q.mul_hull ((c.over z).mul (w.over.pow t)) p.le] at mono
    exact ⟨S', ρ * τ, ⟨⟨P * O, q.mul o, by simpa only [mul_assoc, add_comm 1, add_assoc] using (c.mul_left q.over).trans c'⟩,
      fun h => closed' (pos_of_mul_pos_left h z.le)⟩, by linear_combination f + d + τ * (convex t le_rfl + (t : ℝ) * count), by linear_combination d + τ * mono⟩

end SteinbergRankThree.Hodge.Pads
