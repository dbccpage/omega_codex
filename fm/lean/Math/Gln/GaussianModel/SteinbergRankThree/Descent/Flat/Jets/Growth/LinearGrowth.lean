import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Growth.Petridis
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Minimisers

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {m u ε θ Λ U D : ℝ} {j N : ℕ}

theorem holds_of_controls {p q : Sys Ω × ℝ} {P Q W : Sys Ω} (h : V.Controls ε p q) (a : p.1.Over V.const V.field ∧ 0 < p.2)
    (b : q.1.Over V.const V.field ∧ 0 < q.2) (o : P.Over V.const V.field) (c : Q.Over V.const V.field) (w : W.Over V.const V.field) (l : 0 ≤ Λ)
    (full : q.2 * (m + ε * Λ) ≤ (q.1 * P).hull V.const (q.2 * Λ)) :
    Holds V.const (q.2 / p.2) (p.2 * Λ) (q.1 * W) (p.1 * P * Q) (p.2 * (p.1 * P).rank * m * Q.rank) := fun C s => by
  obtain ⟨a, a0⟩ := a; obtain ⟨b, b0⟩ := b
  have l' := mul_nonneg b0.le l
  have t := (a.mul o).pos; have := c.pos; have := b.pos; have := w.pos
  have n := Sys.source_mem_mul b.source s.source
  replace h := h ((o.mul c).mono le_rfl le_top) (mul_assoc p.1 P Q ▸ s) l
  grw [← mul_assoc q.1, ← Sys.hull_le_mul V.polarised_const_rich (b.mul o).source c l', ← full, ← mul_assoc p.1, Sys.rank_mul _ Q] at h
  grw [← mul_assoc _ p.2 Λ, div_mul_cancel₀ _ a0.ne', ← mul_assoc C, mul_comm C, ← Sys.unnormalizedHull_le_mul V.polarised_const_rich n w.source l', ← Sys.rank_mul_hull n l']
  simp only [Sys.rank_mul q.1]
  linear_combination (norm := skip) q.2 * q.1.rank * W.rank * (p.1 * P).rank * Q.rank * h
  exact le_of_eq (by field_simp; ring)

theorem exists_term {p q : Sys Ω × ℝ} {P X : Sys Ω} {W : ℕ → Sys Ω} (h : V.Controls ε p q) (a : p.1.Over V.const V.field ∧ 0 < p.2)
    (b : q.1.Over V.const V.field ∧ 0 < q.2) (o : P.Over V.const V.field) (x : X.Over V.const V.field) (l : 0 ≤ Λ) (d : 0 < D) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (long : 1 ≤ θ * j) (many : 2 < N * θ ^ 3) (full : q.2 * (m + ε * Λ) ≤ (q.1 * P).hull V.const (q.2 * Λ))
    (slow : (p.1 * (P * X)).hull V.const (p.2 * Λ) ≤ p.2 * (m + D))
    (few : ∀ J ∈ Finset.Icc j (2 ^ N * j), (W J).Over V.const V.field ∧ (q.1 * (P * W J * p.1)).hull V.const (q.2 * Λ) ≤ q.2 * (m + θ ^ 2 * (J * D))) :
    ∃ J ∈ Finset.Icc j (2 ^ N * j), ∃ B : Sys Ω, B.IsSub V.const (p.1 * P) ∧ (p.1 * P).size - B.size ≤ 3 * θ * (J * D) * p.2 * (p.1 * P).rank ∧
      B.rank / (p.1 * P).rank * (q.1 * (B * (X ^ J * W J))).hull V.const (q.2 * Λ) ≤ q.2 * (m + (1 + 14 * θ) * (J * D)) := by
  have t := a.1.mul o
  have t0 := t.pos; have a0 := a.2; have b0 := b.2; have := x.pos
  have price : q.2 / p.2 * (p.2 * Λ) = q.2 * Λ := by field_simp
  have lo := (holds_of_controls h a b o .one .one l full).le_rawHull₂ (t.mul .one).source (b.1.mul .one) (by positivity) (by positivity)
  simp only [mul_one, Sys.rank_one] at lo
  obtain ⟨J, mem, B, s, large, g⟩ := exists_large (Δ := p.2 * (p.1 * P).rank * D) V.polarised_const_rich V.swaps t.source x (by positivity) (by positivity) θ0 θ1
    (Nat.cast_pos.1 (pos_of_mul_pos_right (one_pos.trans_le long) θ0.le)) many lo (by grw [(t.mul x).raw_eq_rank_mul_hull, Sys.rank_mul _ X, mul_assoc p.1, slow]; linarith only)
  obtain ⟨w, few⟩ := few J mem
  have z := b.1.mul w
  have z0 := z.pos
  grw [(Finset.mem_Icc.1 mem).1] at long
  obtain ⟨C, c, small, g⟩ := exists_finer V.polarised_const_rich V.swaps s (x.pow J) z (by positivity) (by positivity) θ0 θ1 (by positivity)
    (fun Q c => holds_of_controls h a b o c w l full)
    (by grw [price, (t.mul z).raw_eq_rank_mul_hull, Sys.rank_mul (p.1 * P), show p.1 * P * (q.1 * W J) = q.1 * (P * W J * p.1) by ac_rfl, few]
        exact le_of_eq (by field_simp)) large (by rw [Sys.rank_pow]; linear_combination g + X.rank ^ J * (p.2 * (p.1 * P).rank * D) * long)
  refine ⟨J, mem, C, c, by linarith only [small], ?_⟩
  rw [price, ← Sys.rank_mul_hull (Sys.source_mem_mul (Sys.source_mem_mul c.source (x.pow J).source) z.source) (by positivity),
    Sys.rank_mul (C * _), Sys.rank_mul C, show C * X ^ J * (q.1 * W J) = q.1 * (C * (X ^ J * W J)) by ac_rfl] at g
  rw [div_mul_eq_mul_div, div_le_iff₀ t0]
  exact le_of_mul_le_mul_left (le_of_eq_of_le (by ring) (g.trans_eq (by field_simp))) (mul_pos z0 (x.pow J).pos)

theorem exists_linear {P X : ℕ → Sys Ω} {W : ℕ → ℕ → Sys Ω} (o : 𝓕.Over P) (x : 𝓕.Over X) (U0 : 0 ≤ U) (le : U ≤ Λ) (d : 0 < D) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (long : 1 ≤ θ * j) (many : 2 < N * θ ^ 3) (full : u ≤ 𝓕.hull P U) (slow : 𝓕.hull (P * X) Λ < u + D)
    (few : ∀ J ∈ Finset.Icc j (2 ^ N * j), 𝓕.Over (W J) ∧ 𝓕.hull (P * W J) Λ < u + θ ^ 2 * (J * D)) :
    ∃ J ∈ Finset.Icc j (2 ^ N * j), ∃ B, ∃ σ ∈ Set.Icc (0 : ℝ) 1, (0 < σ → 𝓕.Over B) ∧ u ≤ σ * 𝓕.hull B U + 3 * θ * (J * D) ∧
      σ * 𝓕.hull (B * (X ^ J * W J)) Λ ≤ u + (1 + 14 * θ) * (J * D) := by
  have l := U0.trans le
  have unit := 𝓕.unit_pos
  have near {a b : ℝ} (h : a < u + b) : ∀ᶠ m in 𝓝 u, a < m + b := (tendsto_id.add_const b).eventually_const_lt h
  obtain ⟨m, lt, slow, less⟩ := ((near slow).and ((eventually_all_finset _).2 fun J i => near (few J i).2)).exists_lt
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) Λ
  obtain ⟨C, width⟩ := V.pad_width
  have narrow (J) (i : J ∈ Finset.Icc j (2 ^ N * j)) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Z : ℕ → Sys Ω, (∀ᶠ n in 𝓕.𝒰, V.Width (Z n) (C * (η * 𝓕.unit n))) →
      𝓕.hull (P * W J * Z) Λ < m + θ ^ 2 * (J * D) := by
    obtain ⟨δ, δ0, h⟩ := hull_mul_le (o.mul (few J i).1) l (half_pos (sub_pos.2 (less J i)))
    filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const δ0)] with η (k : C * η ≤ δ) Z z
    linarith [less J i, h Z (z.mono fun n z => .of_width (V.width_mono z (by have := unit n; grw [← k, mul_assoc])) δ0.le)]
  obtain ⟨η, η0, narrow, slow⟩ := (eventually_mem_nhdsWithin.and (((eventually_all_finset _).2 narrow).and
    (𝓕.eventually_iff_eventually_pads.1 ((tendsto_term (o.mul x).sourced l).eventually_le_const slow)))).exists
  have := 𝓕.neBot_pads fun n => mul_pos η0 (unit n)
  obtain ⟨i₀, controls⟩ := eventually_atTop.1 (tendsto_inv_nat.eventually (𝓕.eventually_pads_controls η0 e))
  obtain ⟨p, pad, wide, slow, controls⟩ := ((𝓕.eventually_isPad η0).and ((pads_of_eventually (.of_forall fun n => width _ (mul_pos η0 (unit n)))).and
    ((pads_of_eventually slow).and (eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 fun h => pads_of_eventually (controls i h))))).exists
  obtain ⟨i, late, pos, less⟩ := ((eventually_ge_atTop i₀).and (tendsto_inv_nat.eventually (eventually_mem_nhdsWithin.and (𝓕.eventually_iff_eventually_pads.1 <|
    (eventually_all_finset _).2 fun J i => (𝓕.tendsto_fst_ultrafilter.eventually (few J i).1).and <|
      (tendsto_term ((o.mul (few J i).1).mul pad.over).sourced l).eventually_le_const (narrow J i _ (wide.mono fun _ => And.left)))))).exists
  have := 𝓕.neBot_pads fun n => mul_pos pos (unit n)
  obtain ⟨q, last, controls, less, lo⟩ := ((𝓕.eventually_isPad pos).and ((pads_of_eventually (controls i late)).and ((pads_of_eventually less).and
    (pads_of_eventually (eventually_lt_term (c := m + ε * Λ) o.sourced pos l (by linarith [hull_mono o U0 le])))))).exists
  have key : ∀ᶠ n in 𝓕.𝒰, ∃ J ∈ Finset.Icc j (2 ^ N * j), ∃ B : Sys Ω, B.IsSub V.const ((p n).1 * P n) ∧
      ((p n).1 * P n).size - B.size ≤ 3 * θ * (J * D) * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * P n).rank ∧
        B.rank / ((p n).1 * P n).rank * 𝓕.term (fun n => B * (X n ^ J * W J n)) Λ (n, q n) ≤ m + (1 + 14 * θ) * (J * D) := by
    filter_upwards [controls, less, lo, slow, pad.over, pad.pos, last.over, last.pos, o, x] with n h less lo slow a a0 b b0 o x
    have s := 𝓕.sq_unit_pos n
    simp only [term, Pi.mul_apply, div_le_iff₀ (mul_pos a0 s), div_le_iff₀ (mul_pos b0 s), lt_div_iff₀ (mul_pos b0 s), mul_assoc _ _ Λ, ← mul_div_assoc] at less lo slow ⊢
    obtain ⟨J, i, B, sub, g, k⟩ := exists_term (m := 𝓕.unit n ^ 2 * m) (W := (W · n)) h ⟨a, a0⟩ ⟨b, b0⟩ o x (mul_nonneg s.le l) (mul_pos s d) θ0 θ1 long many
      (by linarith only [lo]) (by linarith only [slow]) fun J i => ⟨(less J i).1, by linarith only [(less J i).2]⟩
    exact ⟨J, i, B, sub, by linarith only [g], by linarith only [k]⟩
  obtain ⟨J, i, key⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 key
  obtain ⟨B, key⟩ := key.choice
  obtain ⟨σ, s⟩ := exists_hasShare (key.mono fun _ h => h.1)
  refine ⟨J, i, B, σ, ⟨s.nonneg, s.le_one⟩, s.over (pad.over.mul o), full.trans (pad.hull_le_sub o U0 s (key.mono fun _ h => h.2.1)), ?_⟩
  have y := (x.pow J).mul (few J i).1
  have h := le_of_tendsto (s.share.mul ((last.over.sourced.mul (s.sourced.mul y.sourced)).tendsto_hullIn last.pos l)) (key.mono fun _ h => h.2.2)
  grw [← lt, ← h]
  obtain rfl | z := s.nonneg.eq_or_lt
  exacts [by simp, mul_le_mul_of_nonneg_left (last.hull_le ((s.over (pad.over.mul o) z).mul y) l) z.le]

end SteinbergRankThree.Hodge.Growth
