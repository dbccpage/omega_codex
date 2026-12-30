import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.RoofExistence
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.MapsFromRoofs
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovHulls

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ε : ℝ}

namespace Pads
variable {𝓕 : Family V} {N R : ℕ → Sys Ω} {a γ η : ℝ}

variable (V) in
def Maps (ε η m : ℝ) (X Z : Sys Ω) : Prop := ∀ᶠ p in V.pads (η * m), ∃ (Q : _) (Y : Sys Ω), V.const Q ∧ Q ≠ ⊥ ∧
  Y.IsSub V.const (p.1 * X * sys Q ⊥) ∧ Y.rank = (p.1 * X * sys Q ⊥).rank ∧
    (p.1 * X * sys Q ⊥).size - Y.size ≤ ε * (p.2 * m ^ 2) * Y.rank ∧ MapsInto V.const ε Y (p.1 * Z)

theorem eventually_term_le (n : 𝓕.Rational N) (v : 𝓕.vol N = 1) (r : 𝓕.Rational R) (a0 : 0 < a) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (w : 0 < η)
    (full : a ^ 2 ≤ 𝓕.hull R (a ^ 2)) (le : 𝓕.inter N R + η < a * (1 + γ ^ 2)) (h : ∀ᶠ p in 𝓕.pads (η * 𝓕.unit ·), Good 𝓕 N (fun n => (p n).1) η) :
    ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (η * 𝓕.unit n), 𝓕.term R (2 * a ^ 2) (n, p) ≤ (1 + 5 * γ) * a ^ 2 := eventually_of_pads <| by
  filter_upwards [h, r.hullIn_le_sqrt w, 𝓕.pads_over fun n => mul_pos w (𝓕.unit_pos n)] with p g own ⟨o, z⟩
  have x := g.rational.mul r
  have l : 0 < (a * (1 + γ)) ^ 2 := by positivity
  obtain ⟨K, σ, s, big, few⟩ := exists_hasShare_hullIn_le x z own l (by positivity : 0 ≤ 2 * a ^ 2)
  have small : σ < γ := by
    obtain rfl | pos := s.nonneg.eq_or_lt
    · exact γ0
    have := (within s).stable n v x (full.trans (mul_comm R _ ▸ hull_le_mul r.over o (sq_nonneg a)))
    rw [inter_mul n g.rational r] at this
    exact lt_of_mul_lt_mul_right (by linear_combination this + le + g.degree + σ * le_inter n v (s.rational x pos) (big pos)) (mul_pos a0 γ0).le
  exact (tendsto_hullIn x.over z (by positivity)).eventually_le_const (by linear_combination few + a ^ 2 * (2 * small + γ * γ1))

variable (V) in
theorem eventually_maps (e : 0 < ε) : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ (𝓕 : Family V) (N L R X Y) (a η σ : ℝ), 𝓕.Rational N → 𝓕.vol N = 1 → Good 𝓕 N L a →
    𝓕.Rational R → 𝓕.Over X → 𝓕.Over Y → 𝓕.Incl L R → 𝓕.HasShare (Y * X) R σ → 1 - γ ≤ σ → 𝓕.inter N R ≤ a * (1 + γ) →
      4⁻¹ * a ^ 2 ≤ 𝓕.hull X (4⁻¹ * a ^ 2) → η ∈ Set.Ioc 0 γ → (∀ᶠ p in 𝓕.pads (η * a * 𝓕.unit ·), Good 𝓕 N (fun n => (p n).1) (η * a)) →
        ∀ᶠ n in 𝓕.𝒰, Maps V ε η (a * 𝓕.unit n) (X n) (L n) := by
  obtain ⟨δ, d, maps⟩ := exists_mapsInto (t := 4⁻¹) V.polarised_const_rich V.swaps e (by norm_num)
  obtain ⟨β, b0, b1⟩ := exists_between (lt_min one_pos (by positivity : 0 < δ / 6))
  rw [lt_min_iff] at b1
  filter_upwards [eventually_lt_nhds (half_pos d), eventually_lt_nhds (half_pos (pow_pos b0 2))]
    with γ γ1 γ2 𝓕 N L R X Y a η σ n v g r x y l s big le full ⟨w, w'⟩ h
  have a0 := g.pos
  have o := g.rational.over
  have w₀ := mul_pos w a0
  filter_upwards [eventually_term_le n v r a0 b0 b1.1.le w₀ (g.le_hull.trans ((l.covers o r.over).hull_le r.over o (sq_nonneg a)))
    (by linear_combination le + a * (w' + 2 * γ2)) h,
    eventually_lt_term o.sourced w₀ (sq_nonneg a) ((sub_lt_self _ (mul_pos b0 (pow_pos a0 2))).trans_le g.le_hull),
    eventually_lt_term x.sourced w₀ (by positivity) ((sub_lt_self _ (mul_pos d (pow_pos a0 2))).trans_le full),
    x, y, o, r.over, l δ d, s.sub, s.share.eventually_const_le (u := 1 - δ / 2) (by linarith)] with n h₁ h₂ h₃ x y o r l sub s
  have incl : Sys.Incl V.const (δ / 2) ((Y * X) n) (R n) := by
    obtain ⟨C, N, A, -, l, e, e'⟩ := sub
    rw [le_div_iff₀ r.pos] at s
    simp only [← e, ← e', Sys.rank_sys] at s ⊢
    exact Sys.incl_sys l (by have := exc_nonneg N A; rw [dist_self]; positivity) (by linarith)
  rw [mul_comm] at incl
  filter_upwards [mul_assoc η a _ ▸ h₁, mul_assoc η a _ ▸ h₂, mul_assoc η a _ ▸ h₃, mul_assoc η a _ ▸ 𝓕.pad_over w₀ n] with p h₁ h₂ h₃ ⟨q, z⟩
  have := 𝓕.unit_pos n
  simp only [Family.term] at h₁ h₂ h₃
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [lt_div_iff₀ (by positivity)] at h₂ h₃
  refine maps _ _ _ _ (q.mul x) (q.mul o) (q.mul r) ((((Sys.incl_mul V.polarised_const_rich V.swaps _ y).trans incl le_rfl).mono (by linarith)).mul_left _)
    (l.mul_left _) (by positivity) ?_ ?_
  · convert h₁.trans (le_trans (by linear_combination 6 * p.2 * 𝓕.unit n ^ 2 * a ^ 2 * b1.2) (add_le_add_left h₂.le (δ * (p.2 * (a * 𝓕.unit n) ^ 2)))) using 1 <;> ring_nf
  · convert h₃.le using 1 <;> ring_nf

end Pads

open Pads in
theorem Variety.frequently_mapsInto_pad (a : V.IsAdditive) (e : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ᶠ m : ℕ in atTop, ∃ X, V.Finite X ∧
      (∀ᶠ p in V.pads (η * m), p.2 * m ^ 2 * (1 - ε) ≤ (p.1 * X).hull V.const (p.2 * m ^ 2)) ∧
      ∀ᶠ z in V.pads m, ∀ᶠ p in V.pads (η * m), ∃ (Q : _) (Y : Sys Ω), V.const Q ∧ Q ≠ ⊥ ∧
        Y.IsSub V.const (p.1 * X * sys Q ⊥) ∧ Y.rank = (p.1 * X * sys Q ⊥).rank ∧
          (p.1 * X * sys Q ⊥).size - Y.size ≤ ε * (p.2 * m ^ 2) * Y.rank ∧ MapsInto V.const ε Y (p.1 * z.1) := by
  obtain ⟨γ, γ0, maps, γ1, γ2⟩ := ((eventually_maps V e).and ((eventually_lt_nhds one_half_pos).and (eventually_lt_nhds (half_pos e)))).exists_gt
  filter_upwards [Ioc_mem_nhdsGT γ0] with η w
  obtain ⟨q, 𝓕, u, A, i, fin, unit, n, big, near, h⟩ := exists_roofed (T := fun _ _ => True) a one_pos γ0 (by linarith) w.1 (by simp)
  obtain ⟨k, ⟨r, narrow⟩, p, pure, -⟩ := (h.and (slow_pos.and (n.pow i).slow_pure)).exists
  replace pure : (𝓕.scale k).Pure ((fun n => (q n ^ u n) ^ k n) ^ i) := by simpa only [Pi.pow_def, pow_right_comm _ i] using pure
  have a0 := pos_of_mul_pos_right (one_pos.trans_le big) γ0.le
  have cast (n) : ((A * (u n * k n) : ℕ) : ℝ) = A * (𝓕.scale k).unit n := by simp only [𝓕.unit_scale p, unit, Nat.cast_mul, one_mul]
  generalize 𝓕.scale k = 𝓖 at *
  have vol : (1 - γ) ^ 2 * A ^ 2 ≤ 𝓖.vol ((fun n => (q n ^ u n) ^ k n) ^ i) := by
    rw [vol_pow r.rational, r.vol, mul_one, ← mul_pow]
    have : 0 < 1 - γ := by linarith
    gcongr
  refine (tendsto_natCast_atTop_iff.1 ((𝓖.large.const_mul_atTop a0).congr fun n => (cast n).symm)).frequently (Eventually.frequently ?_)
  filter_upwards [eventually_of_pads (P := fun n z => Maps V ε η (A * 𝓖.unit n) (((q n ^ u n) ^ k n) ^ i) z.1)
    (r.late.mono fun L ⟨g, R, Y, σ, x, y, f, s, lo, hi⟩ => maps _ _ _ R _ _ _ η σ r.rational r.vol g x pure.rational.over y f.incl s lo hi
      ((le_min (le_trans (by gcongr; nlinarith) vol) le_rfl).trans (pure.hull_eq (by positivity)).ge) w narrow),
    eventually_lt_term (c := (1 - ε) * A ^ 2) pure.rational.over.sourced (mul_pos w.1 a0) (sq_nonneg (A : ℝ)) (by
      rw [pure.hull_eq (sq_nonneg _)]
      exact lt_min (lt_of_lt_of_le (by gcongr; nlinarith) vol) (mul_lt_of_lt_one_left (by positivity) (by linarith)))] with n maps full
  rw [cast]
  refine ⟨_, (((fin n).2.pow _).pow _).pow _, ?_, maps⟩
  rw [← mul_assoc]
  filter_upwards [full, 𝓖.pad_over (mul_pos w.1 a0) n] with p h ⟨_, z⟩
  rw [Family.term, lt_div_iff₀ (mul_pos z (sq_unit_pos ..))] at h
  exact le_trans (le_of_eq (by ring)) (h.le.trans_eq (congrArg _ (by ring)))

end SteinbergRankThree.Hodge
