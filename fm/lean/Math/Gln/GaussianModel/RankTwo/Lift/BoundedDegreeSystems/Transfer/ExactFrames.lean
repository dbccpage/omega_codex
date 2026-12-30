import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lift Points Set Filter Topology

namespace Fine

def filter : Filter (ℝ × ℝ × ℝ) := atTop.curry ((𝓝[>] 0).curry atTop)

def exactly (x : ℝ × ℝ × ℝ) (a : Fin 2 → ℝ) : Multiset Member := blocks x.2.1 x.2.2 ⌊a 0 / x.2.1⌋₊ ⌊a 1 / x.2.1⌋₊

def Near (x : ℝ × ℝ × ℝ) (c : ℝ) (a : Fin 2 → ℝ) (s : Multiset Member) : Prop :=
  ∃ n : Fin 2 → ℕ, blocks x.2.1 x.2.2 (n 0) (n 1) = s ∧ ∀ i, n i * x.2.1 ∈ Icc (a i - c * x.2.1) (a i)

variable {x : ℝ × ℝ × ℝ} {a b : Fin 2 → ℝ} {s t : Multiset Member} {c d δ A : ℝ}

theorem near_exactly (p : 0 < x.2.1) (h : ∀ i, 0 ≤ a i) : Near x 1 a (exactly x a) := ⟨fun i => ⌊a i / x.2.1⌋₊, rfl, fun i =>
  ⟨by linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one (a i / x.2.1))], (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (h i) p.le))⟩⟩

theorem Near.add : Near x c a s → Near x d b t → Near x (c + d) (a + b) (s + t) := fun ⟨n, e, h⟩ ⟨m, f, k⟩ =>
  ⟨n + m, by simp only [← e, ← f, blocks, Pi.add_apply, Multiset.replicate_add]; abel, fun i => by
    simp only [Pi.add_apply, Nat.cast_add]; constructor <;> linarith [(h i).1, (h i).2, (k i).1, (k i).2]⟩

theorem Near.nsmul (h : Near x c a s) : ∀ n : ℕ, Near x (n * c) (n • a) (n • s)
  | 0 => ⟨0, by simp [blocks]⟩
  | n + 1 => by simpa only [succ_nsmul, Nat.cast_succ, add_mul, one_mul] using (h.nsmul n).add h

theorem eventually_ge (c : ℝ) : ∀ᶠ x in filter, c ≤ x.1 := eventually_curry_iff.2 <| (eventually_ge_atTop c).mono fun _ h => .of_forall fun _ => h

theorem tendsto_inv : Tendsto (·.1⁻¹) filter (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop.2 eventually_ge)

theorem eventually_scale (p : 0 < δ) : ∀ᶠ x in filter, x.2.1 ∈ Ioc 0 δ :=
  eventually_curry_iff.2 <| .of_forall fun _ => eventually_curry_iff.2 <| Eventually.mono (Ioc_mem_nhdsGT p) fun _ h => .of_forall fun _ => h

theorem eventually_pos : ∀ᶠ x in filter, 0 < x.2.1 := (eventually_scale one_pos).mono fun _ h => h.1

theorem tendsto_skew (H : ℝ) : Tendsto (fun r : ℝ => 2 * H * ((1 + r.log) / r)) atTop (𝓝 0) := by
  simpa [add_div] using (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (2 * H)

theorem eventually_plain (p : 0 < δ) (H : ℝ) : ∀ᶠ x in filter, ∀ a, (∀ i, a i ∈ Icc 0 H) → Plain δ δ a (exactly x a) := by
  have : ∀ᶠ x in filter, 1 ≤ x.2.2 ∧ 2 * H * ((1 + x.2.2.log) / x.2.2) < δ / 2 := eventually_curry_iff.2 <| .of_forall fun _ =>
    eventually_curry_iff.2 <| .of_forall fun _ => (eventually_ge_atTop 1).and ((tendsto_skew H).eventually_lt_const (half_pos p))
  filter_upwards [this, eventually_scale (half_pos p)] with x ⟨r, l⟩ ⟨d, e⟩ a h
  obtain ⟨n, f, k⟩ := near_exactly d fun i => (h i).1
  have := Real.log_nonneg r
  have : (n 0 + n 1) * x.2.1 * ((1 + x.2.2.log) / x.2.2) ≤ 2 * H * ((1 + x.2.2.log) / x.2.2) := by
    gcongr ?_ * _; linarith [(k 0).2, (k 1).2, (h 0).2, (h 1).2]
  refine f ▸ ((plain_blocks d r _ _).near fun i => ?_).mono le_rfl (by linarith)
  rw [show ![n 0 * x.2.1, n 1 * x.2.1] i = n i * x.2.1 by fin_cases i <;> rfl, abs_of_nonpos (sub_nonpos.2 (k i).2)]
  linarith [(k i).1]

theorem eventually_isBlock (p : 0 < δ) (q : 0 ≤ A) : ∀ᶠ x in filter, IsBlock 1 δ A (exactly x (Pi.single 1 A)) := by
  have : ∀ᶠ x in filter, 1 ≤ x.2.2 := eventually_curry_iff.2 <| .of_forall fun _ => eventually_curry_iff.2 <| .of_forall fun _ => eventually_ge_atTop 1
  filter_upwards [this, eventually_pos, eventually_plain p A] with x r d h
  replace h := h (Pi.single 1 A) (by simpa)
  refine ⟨h, le_trans (Multiset.sum_map_le_sum_map _ _ fun m i => le_min le_rfl ?_) h.skew⟩
  obtain ⟨-, e⟩ : _ ∧ m = (skew x.2.1 x.2.2).mirror := by simpa [exactly, blocks, Multiset.mem_replicate] using i
  have := m.skew_nonneg
  unfold Member.sizeIn; gcongr
  simpa [e, d, div_pos d (one_pos.trans_le r)] using div_le_self d.le r

end Fine

open Fine
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝒰 : Set (Set Lattices.Lat)}
  {V : Multiset Member} {a a' : Fin 2 → ℝ} {u : MainLog} {κ A A' H H' B c d l ε ε' θ ζ σ : ℝ} {Y : Samp ℋ.K ℋ.Q.P} {N : Space ℋ.K ℋ.Q.P} {T : Set Site}

namespace Huge

theorem exists_plain_copy (ℋ : Huge S j) (u s) (c : T.Countable) : ∃ N, ℋ.Holds u (prod S j s) N ∧ Disjoint T N.sites ∧ N.toSample₂ = ℋ.plain u s :=
  let ⟨N, n, d, _, e⟩ := Space.exists_off (X := ℋ.plain u s) (r := (1 / 2) ^ s.card) (fun _ => Sample.rank_plain ..) (by positivity) c
  ⟨N, ⟨n, e ▸ ℋ.isLattice_plain u s⟩, d, e⟩

theorem Holds.exists_mul_plain {X} (n : ℋ.Holds u X N) (s) : ∃ M, ℋ.Holds u (X * prod S j s) M ∧ M.toSample₂ = N.toSample₂ * ℋ.plain u s :=
  let ⟨_, m, d, e⟩ := ℋ.exists_plain_copy u s n.valid.countable; ⟨_, n.mul m d, e ▸ Space.toSample_mul n.valid m.valid d⟩

namespace Models

theorem mono (h : ℋ.Models 𝒰 u V κ a A H ε Y) (l : H' ≤ H) (e : ε ≤ ε') : ℋ.Models 𝒰 u V κ a A H' ε' Y := ⟨h.1.mono l e, h.2.mono l e, h.3.mono l e⟩

theorem near (h : ℋ.Models 𝒰 u V κ a A H ε Y) (k : 0 ≤ κ) (e : 0 ≤ ε) (i : u.1.exp ≤ c) (o : 1 ≤ c) (o' : 1 ≤ B) (l : c * B ≤ H)
    (p : ∀ i, a i ∈ Icc 0 B ∧ a' i ∈ Icc 0 B ∧ |a i - a' i| ≤ d) (q : A ∈ Icc 0 B ∧ A' ∈ Icc 0 B ∧ |A - A'| ≤ d) :
    ℋ.Models 𝒰 u V κ a' A' H (ε + 40 * H ^ 3 * (c * d)) Y := by
  have f {t x y} (t0 : 0 ≤ t) (t1 : t ≤ c) (h : x ∈ Icc 0 B ∧ y ∈ Icc 0 B ∧ |x - y| ≤ d) : Close H (c * d) (t * x) (t * y) := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ := h
    exact .of_mem ⟨by positivity, by grw [← l]; gcongr⟩ ⟨by positivity, by grw [← l]; gcongr⟩ (by rw [← mul_sub, abs_mul, abs_of_nonneg t0]; gcongr)
  have g {x y} (h : x ∈ Icc 0 B ∧ y ∈ Icc 0 B ∧ |x - y| ≤ d) : Close H (c * d) x y := by simpa using f zero_le_one o h
  have H1 : 1 ≤ H := by nlinarith
  have := (abs_nonneg _).trans q.2.2; have b := mul_nonneg u.1.exp_pos.le (p 0).1.1
  exact ⟨(h.1.near (g (p 1)) (f u.1.exp_pos.le i (p 0)) (p 1).1.1 b H1).mono le_rfl (by rw [max_self]; gcongr <;> norm_num),
    h.2.mono le_rfl (le_add_of_nonneg_right (by positivity)), h.3.near (by positivity) e (g (p 1)) (f u.1.exp_pos.le i (p 0)) (g q) (p 1).1.1 b q.2.1.1 H1⟩

theorem _root_.RankTwoForms.Samp.Hulls.balancedAt {𝒱} (h : N.toSample₂.Hulls ℋ.Q.w ℋ.γ 𝒱 (κ / u.1.exp) (a 1) (u.1.exp * a 0) H ε) (n : N.Valid)
    (k : 0 < κ) (t : θ ∈ Ioc 0 H) (p : ∀ i, 0 ≤ a i) (e : ε ≤ u.1.exp * (a 0 * a 1 * (θ * ζ))) :
    N.toSample₂.BalancedAt ℋ.Q.w θ ζ (a 0 * a 1 * κ) := by
  have := p 0; have := p 1; have t0 := t.1; have := n.rank_pos
  refine n.balancedAt_of_le_len fun J l _ w => ?_
  have x := (h N n rfl).lower ⟨le_rfl, t0.le.trans t.2⟩ (by positivity) ⟨t0.le, t.2⟩ l ⟨θ, w⟩
  grw [e] at x
  rw [← sub_nonneg] at x ⊢
  convert mul_nonneg x (by positivity : 0 ≤ κ / u.1.exp * N.rank) using 1
  simp only [Amb.colen, Lift.diagonal, Space.share_amb_eq_share_const, Space.amb_source, Space.amb_rank]; field_simp; ring

end Models

structure IsFine (ℋ : Huge S j) (𝒰 : Set (Set Lattices.Lat)) (x : ℝ × ℝ × ℝ) (u : MainLog) (p : Sys (Fun E) × ℝ) (M : Space ℋ.K ℋ.Q.P) : Prop
    extends ℋ.Holds u p.1 M where
  pos : 0 < p.2
  exact : ℋ.IsExact 𝒰 x.1 x.1⁻¹ x.2.1 x.2.2 p.2 u M.toSample₂

end Huge

namespace Legs
variable [Complete E] [IsRich E] (𝓛 : Legs S j)

theorem exists_exp_le : ∃ c ≥ (1 : ℝ), ∀ u ∈ legBox 𝓛.lo 𝓛.hi, u.1.exp ≤ c ∧ 1 ≤ u.1.exp * c :=
  ⟨(|𝓛.lo| + |𝓛.hi|).exp, Real.one_le_exp (by positivity), fun u h => by
    rw [← Real.exp_add, Real.exp_le_exp, Real.one_le_exp_iff]; grind [fst_mem_of_legBox h]⟩

variable (𝒰)

theorem eventually_models (p : 0 < l) (e : 0 < ε) (B H C : ℝ) : ∀ᶠ x in filter, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ ⦃p M⦄, 𝓛.IsFine 𝒰 x u p M →
    ∀ ⦃c a s⦄, Near x c a s → c ≤ C → (∀ i, a i ∈ Icc l B) → ∀ A ∈ Icc l B,
      𝓛.Models 𝒰 u (exactly x (Pi.single 1 A)) p.2 a A H ε (M.toSample₂ * 𝓛.plain u s) := by
  obtain ⟨k, o, ex⟩ := 𝓛.exists_exp_le
  set G := max H (k * max B 1)
  have : 0 < G := by positivity
  obtain ⟨d, d0, d1, d2⟩ : ∃ d > 0, d ≤ l / 2 ∧ 40 * G ^ 3 * (k * d) ≤ ε / 2 :=
    ⟨min (l / 2) (ε / (80 * G ^ 3 * k)), by positivity, min_le_left .., by grw [min_le_right]; field_simp; norm_num⟩
  filter_upwards [eventually_ge G, eventually_ge B, tendsto_inv.eventually (Ioc_mem_nhdsGT (lt_min d0 (half_pos e))),
    eventually_scale (by positivity : 0 < d / max C 1)] with x g b ⟨_, i⟩ ⟨δ0, δ⟩ u m p M f c a s ⟨n, q, h⟩ lc la A lA
  obtain ⟨_, _⟩ := le_min_iff.1 i
  rw [le_div_iff₀ (by positivity)] at δ
  have key {t y c} (h : t ∈ Icc (y - c * x.2.1) y) (_ : c ≤ max C 1) (i : y ∈ Icc l B) :
      t ∈ Icc x.1⁻¹ x.1 ∧ t ∈ Icc 0 (max B 1) ∧ y ∈ Icc 0 (max B 1) ∧ |t - y| ≤ d := by
    have : c * x.2.1 ≤ d := by nlinarith
    simp only [mem_Icc, abs_le] at h i ⊢; and_intros <;> linarith [le_max_left B 1]
  have κ (i) := key (h i) (le_max_of_le_left lc) (la i)
  have v := key (t := ⌊A / x.2.1⌋₊ * x.2.1) (c := 1) ⟨by linarith [(div_lt_iff₀ δ0).1 (Nat.lt_floor_add_one (A / x.2.1))],
    (le_div_iff₀ δ0).1 (Nat.floor_le (div_nonneg (by linarith [lA.1]) δ0.le))⟩ (le_max_right ..) lA
  obtain ⟨h₁, h₂, h₃⟩ := f.exact _ _ (κ 0).1 (κ 1).1
  have : 𝓛.Models 𝒰 u (exactly x (Pi.single 1 A)) p.2 (fun i => n i * x.2.1) (⌊A / x.2.1⌋₊ * x.2.1) _ _ _ := ⟨h₁, h₂, by simpa [exactly] using h₃ _ v.1⟩
  exact q ▸ ((this.mono g le_rfl).near f.pos.le (by linarith) (ex u m).1 o (le_max_right ..) (le_max_right ..) (κ · |>.2) v.2).mono (le_max_left ..) (by linarith)

theorem eventually_balanced (p : 0 < l) (t : 0 < θ) (z : 0 < ζ) (B C : ℝ) : ∀ᶠ x in filter, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ ⦃p M⦄, 𝓛.IsFine 𝒰 x u p M →
    ∀ ⦃c a s⦄, Near x c a s → c ≤ C → (∀ i, a i ∈ Icc l B) → (M.toSample₂ * 𝓛.plain u s).BalancedAt 𝓛.Q.w θ ζ (a 0 * a 1 * p.2) := by
  filter_upwards [𝓛.eventually_models 𝒰 p (by positivity : 0 < 𝓛.lo.exp * (l * l * (θ * ζ))) B θ C] with x h u m _ M f c a s n lc la
  obtain ⟨N, v, e⟩ := f.exists_mul_plain s
  replace h := h u m f n lc la _ (la 0); have o (i) := p.le.trans (la i).1
  rw [← e] at h ⊢
  exact h.hulls.balancedAt v.valid f.pos ⟨t, le_rfl⟩ o (by have := o 0; gcongr; exacts [m.1.1, (la _).1, (la _).1])

theorem eventually_isBaseOn (p : 0 < σ) (z : 0 < ζ) : ∀ᶠ x in filter, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ ⦃p M⦄, 𝓛.IsFine 𝒰 x u p M →
    𝓛.IsBaseOn u σ ζ (exactly x fun _ => σ) p M := by
  filter_upwards [𝓛.eventually_balanced 𝒰 p p z 1 (1 / σ), eventually_pos] with x h d u m _ M f
  refine ⟨f.toHolds, fun {n} o l => ?_⟩
  simpa [sq] using h u m f ((near_exactly d fun _ => p.le).nsmul n) (by rwa [mul_one, le_div_iff₀ p]) fun _ => by simpa [l, p] using Nat.succ_le_of_lt o

end Legs
end RankTwoForms.Heights
