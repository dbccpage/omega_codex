import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.MainComponent.Frames.NearKernels
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Exponent
import Gln.GaussianModel.RankTwo.Points.Grid.Filling.Multiples

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Points Frames

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {I : Type}
  {𝓢 : Surface K Q.P} {𝒰 : Ultrafilter I} {s t : Multiset Member} {a b a' b' c δ θ Λ : ℝ}

namespace Frames
section
variable {P : Type} {w g : Weight P} {G : Grids K w} {Γ : G.Gauss g} {X V : Samp K P}

omit [ValuedField K] in
theorem mean_rank_nonneg : 0 ≤ w X.rank := w.nonneg X.rank_nonneg

theorem rowBound_mono (h : G.RowBound X b) (l : b ≤ b') : G.RowBound X b' := fun Θ p η e => (h Θ p η e).mono fun _ h r =>
  (h r).trans (by gcongr; exact mean_rank_nonneg)

theorem sees_mono (h : Γ.Sees X b) (l : b ≤ b') : Γ.Sees X b' := fun k q Θ p η e Y y => (h k q Θ p η e Y y).mono fun _ h r =>
  (h r).trans (by gcongr; exact mean_rank_nonneg)

theorem mul_hullAt_le (X : Samp K P) (r : ∀ z, V.rank z = c) (p : 0 < θ) (l : 0 ≤ Λ) (q : 0 ≤ c) : c * X.hullAt w θ Λ ≤ (X * V).hullAt w θ Λ := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := Samp.exists_pair X V
  simp only [Samp.rank_sampledSystem] at r
  simpa [sampledSystem_mul n a n' a', r, lat_mul_lat (Q := N') (Q' := N), inf_comm] using w.mul_hullAt_le_smul a a' c θ Λ (lat N') (lat N)

end
variable {w : Weight Q.P} {X : Samp K Q.P}

theorem mean_rank_mul_plain : w (X * Q.plain s).rank = (1 / 2) ^ s.card * w X.rank := by
  simp only [Samp.rank_mul', Sample.rank_plain, w.mul_const]; ring

theorem le_hullAt_of_le (i : s ≤ t) (p : 0 < θ) (l : 0 ≤ Λ) (h : a * (c * w (X * Q.plain s).rank) ≤ (X * Q.plain s).hullAt w θ Λ) :
    a * (c * w (X * Q.plain t).rank) ≤ (X * Q.plain t).hullAt w θ Λ := by
  obtain ⟨u, rfl⟩ := exists_add_of_le i
  grw [Sample.plain_add, ← mul_assoc X, mean_rank_mul_plain, ← mul_hullAt_le _ (fun _ => Q.rank_plain) p l (by positivity), ← h]; linarith

theorem hull_le_of_le (i : s ≤ t) (l : 0 ≤ Λ) (h : (X * Q.plain t).hull w Λ ≤ a * (c * w (X * Q.plain t).rank)) :
    (X * Q.plain s).hull w Λ ≤ a * (c * w (X * Q.plain s).rank) := by
  obtain ⟨u, rfl⟩ := exists_add_of_le i
  grw [Sample.plain_add, ← mul_assoc X, mean_rank_mul_plain, mul_comm _ (Q.plain u), ← (Samp.RankGE.of_forall fun _ => Q.rank_plain.ge).mul_hull_le _ l] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (by positivity)

theorem pair_mono {m : Member × Member} {j k j' k' : ℕ} (h : k * m.2.scale 1 ≤ k' * m.2.scale 1) (l : j * m.1.scale 0 ≤ j' * m.1.scale 0) : pair m j k ≤ pair m j' k' :=
  add_le_add (Multiset.replicate_mono _ (Nat.cast_le.1 (le_of_mul_le_mul_right l (m.1.pos 0))))
    (Multiset.replicate_mono _ (Nat.cast_le.1 (le_of_mul_le_mul_right h (m.2.pos 1))))

theorem small (φ : ℝ → ℝ) (c : ℝ) (h : φ 0 < c := by simpa) (k : ContinuousAt φ 0 := by fun_prop) : ∀ᶠ η in 𝓝[>] 0, φ η < c :=
  (k.eventually_lt_const h).filter_mono nhdsWithin_le_nhds

theorem of_small {p : Prop} (h : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η → p) : p := (h.and self_mem_nhdsWithin).exists.elim fun _ h => h.1 h.2

end Frames

variable {m : I → Member × Member} {M : I → Samp K Q.P} {κ : I → ℝ} {j k j' k' : I → ℕ}

variable (𝒰 m j k a b) in
structure Degrees : Prop where
  fst : Tendsto (fun i => k i * (m i).2.scale 1) 𝒰 (𝓝 a)
  snd : Tendsto (fun i => j i * (m i).1.scale 0) 𝒰 (𝓝 b)

theorem Degrees.add (h : Degrees 𝒰 a b m j k) (h' : Degrees 𝒰 a' b' m j' k') : Degrees 𝒰 (a + a') (b + b') m (j + j') (k + k') :=
  ⟨by simpa [add_mul] using h.1.add h'.1, by simpa [add_mul] using h.2.add h'.2⟩

namespace Surface
namespace Fits
variable (F : 𝓢.Fits Q)
include F

theorem exists_exponent {m : Level} (p : 0 ≤ m) (d : 0 < δ) : ∃ s, HasExponent 𝓢.w (Q.plain s) (fun z => m (𝓢.plane z)) (δ * (1 / 2) ^ s.card) := by
  classical
  rw [show (fun z => m (𝓢.plane z)) = ∑ v ∈ m.range, {z | m (𝓢.plane z) = v}.indicator fun _ => v by ext; simp [Set.indicator_apply]]
  have zero : ∀ δ > 0, ∃ s, HasExponent 𝓢.w (Q.plain s) 0 (δ * (1 / 2) ^ s.card) := fun δ d => ⟨0, HasExponent.one.congr (by simp) (by positivity)⟩
  refine Finset.sum_induction _ (fun e => ∀ δ > 0, ∃ s, HasExponent 𝓢.w (Q.plain s) e (δ * (1 / 2) ^ s.card)) (fun e e' h k δ d => ?_) zero (fun v i => ?_) δ d
  · obtain ⟨⟨s, h⟩, t, k⟩ := And.intro (h _ (half_pos d)) (k _ (half_pos d))
    exact ⟨s + t, Q.plain_add ▸ (h.mul k (by simp) (by simp)).congr (by simp) (by simp [pow_add])⟩
  obtain rfl | v0 := (m.forall_mem_range.2 p v i : 0 ≤ v).eq_or_lt
  · rwa [Set.indicator_zero]
  intro δ d
  obtain ⟨s, -, J, j, h⟩ := F.separate (m.measurableSet_fiber v).compl (half_pos (div_pos d v0))
  have k := HasExponent.of_fibre (F.shallow s) Q.size_plain (fun _ => Q.rank_plain) j (U := {z | m (𝓢.plane z) = v}) (δ := δ / v * (1 / 2) ^ s.card) <| by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right (h.trans_lt (half_lt_self (div_pos d v0))) (by positivity))
    rw [← Weight.mul_const]
    refine 𝓢.w.congr fun z => ?_
    rw [← abs_of_pos (a := (1 / 2 : ℝ) ^ s.card) (by positivity), ← abs_mul]
    congr 1; simp [Set.indicator_apply]; split_ifs <;> field_simp <;> ring
  obtain ⟨n, n0, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat v,
    (eventually_gt_atTop 0).mono fun n p => div_pos v0 (Nat.cast_pos.2 p)⟩).eventually k)).exists
  rw [← mul_assoc] at k
  refine ⟨n • s, Q.plain_nsmul ▸ (k.pow (by simp) n).congr (fun z => ?_) (le_of_eq ?_)⟩
  · simp only [Set.indicator_apply]; split_ifs <;> field_simp; simp
  · rw [Multiset.card_nsmul, pow_mul']; field_simp

theorem rect {X : I → Samp K Q.P} (p : ∀ i, ∃ s σ, 𝓢.Piece s σ (X i)) (d : Degrees 𝒰 a b m j k)
    (h : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ i in 𝒰, 𝓢.Obeys (X i) (k i * (m i).2.scale 1) (j i * (m i).1.scale 0) ε) : 𝓢.Rect 𝒰 X a b := by
  choose s σ p using p
  have o (ε) (e : 0 < ε) : ∀ᶠ i in 𝒰, 𝓢.Obeys (X i) a b ε := of_small <| by
    filter_upwards [h, small (2 * ·) ε] with η h l p
    filter_upwards [h, eventually_abs_sub_lt a p |> d.1.eventually, eventually_abs_sub_lt b p |> d.2.eventually] with i h x y
    rw [abs_lt] at x y
    exact ⟨fun i => rowBound_mono (h.rows i) (by linarith), fun i => rowBound_mono (h.columns i) (by linarith), h.fills.mono (by linarith) (by linarith) (by linarith),
      sees_mono h.sees (by linarith)⟩
  exact {
    rank_eq i := (p i).rank_eq
    rank_pos i := (p i).rank_pos
    fst_nonneg := ge_of_tendsto' d.1 fun i => mul_nonneg (by simp) (Member.pos ..).le
    snd_nonneg := ge_of_tendsto' d.2 fun i => mul_nonneg (by simp) (Member.pos ..).le
    rows ε e := (o ε e).mono fun _ h _ => h.rows
    columns ε e := (o ε e).mono fun _ h => h.columns (.refl _)
    fills ε e := (o ε e).mono fun _ h => h.fills
    sees := (o 1 one_pos).mono fun _ h => h.sees
    old i := ((p i).1.mono le_sup_right).old F.gauss
    points_condition i := ((p i).1.mono le_sup_left).old F.generic
    steady i := F.steady (p i) }

end Fits

namespace Bases
variable (B : 𝓢.Bases 𝒰 m M κ)
include B

theorem exists_degrees (p : 0 ≤ a) (q : 0 ≤ b) : ∃ j k, Degrees 𝒰 a b m j k := by
  have h {δ : I → ℝ} {a} (p : 0 ≤ a) (d : ∀ i, 0 < δ i) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, δ i ≤ ε) : Tendsto (fun i => ⌊a / δ i⌋₊ * δ i) 𝒰 (𝓝 a) :=
    tendsto_order.2 ⟨fun c l => (h _ (sub_pos.2 l)).mono fun i h => by linarith [(div_lt_iff₀ (d i)).1 (Nat.lt_floor_add_one (a / δ i))],
      fun c l => .of_forall fun i => ((le_div_iff₀ (d i)).1 (Nat.floor_le (div_nonneg p (d i).le))).trans_lt l⟩
  exact ⟨_, _, h p (fun _ => Member.pos ..) fun ε e => (B.slight ε e).mono fun _ h => h.snd,
    h q (fun _ => Member.pos ..) fun ε e => (B.slight ε e).mono fun _ h => h.fst⟩

theorem piece_mul (i t) : ∃ s σ, 𝓢.Piece s σ (M i * Q.plain t) := let ⟨_, _, p⟩ := B.piece i; ⟨_, _, p.mul (.plain 𝓢 t)⟩

variable (d : Degrees 𝒰 a b m j k)
include d

theorem obeys : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ X ∈ [1, M i],
    𝓢.Obeys (X * Q.plain (pair (m i) (j i) (k i))) (k i * (m i).2.scale 1) (j i * (m i).1.scale 0) ε := by
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually_gt_atTop a, tendsto_inv_nhdsGT_zero.eventually_gt_atTop b] with ε e x y
  filter_upwards [B.slight ε e, d.1.eventually_le_const x, d.2.eventually_le_const y] with i h x y using h.obeys y x

theorem rect_blocks (F : 𝓢.Fits Q) : 𝓢.Rect 𝒰 (fun i => Q.plain (pair (m i) (j i) (k i))) a b :=
  F.rect (fun _ => ⟨_, _, .plain 𝓢 _⟩) d <| (B.obeys d).mono fun _ h => h.mono fun _ h => by simpa using h 1 (by simp)

theorem rect (F : 𝓢.Fits Q) : 𝓢.Rect 𝒰 (fun i => M i * Q.plain (pair (m i) (j i) (k i))) a b :=
  F.rect (fun i => B.piece_mul i _) d <| (B.obeys d).mono fun _ h => h.mono fun _ h => h _ (by simp)

variable (a0 : 0 < a) (b0 : 0 < b)
include a0 b0

theorem generic_le {ε} (l : 0 < Λ) (e : 0 < ε) : ∀ᶠ i in 𝒰, letI X := M i * Q.plain (pair (m i) (j i) (k i))
    X.hull 𝓢.w (Λ * κ i) ≤ (a * b + ε) * (κ i * 𝓢.w X.rank) := of_small <| by
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop Λ, small (fun η => (a + η) * (b + η) + η) (a * b + ε)] with η u v p
  filter_upwards [B.hull_le _ (add_pos a0 p) _ (add_pos b0 p) η p, d.1.eventually_le_const (lt_add_of_pos_right a p),
    d.2.eventually_le_const (lt_add_of_pos_right b p)] with i ⟨j', k', x', y', h⟩ x y
  have := B.pos i
  refine hull_le_of_le (pair_mono (x.trans x') (y.trans y')) (by positivity) ?_
  dsimp only at h; grw [u, h]; gcongr; exact mul_nonneg this.le mean_rank_nonneg

theorem flat (F : 𝓢.Fits Q) : 𝓢.Flat 𝒰 (fun i => M i * Q.plain (pair (m i) (j i) (k i))) κ a b where
  toRect := B.rect d F
  fst_pos := a0
  snd_pos := b0
  unit_pos := B.pos
  hull_le θ t Λ l ε e := (B.generic_le d a0 b0 l e).mono fun i => (Samp.hullAt_le_hull _ _ _ _ t (mul_pos l (B.pos i)).le).trans
  le_hull θ t ε e := of_small <| by
    filter_upwards [small (·) a, small (·) b, small (·) θ, small (fun η => a * b - (a - η) * (b - η) + η) ε] with η u v l k p
    filter_upwards [B.le_hull _ (sub_pos.2 u) _ (sub_pos.2 v) η p, d.1.eventually_const_le (sub_lt_self a p),
      d.2.eventually_const_le (sub_lt_self b p)] with i ⟨j', k', x', y', h⟩ x y
    have := B.pos i; have := sub_pos.2 u; have := sub_pos.2 v
    refine le_hullAt_of_le (pair_mono (x'.trans x) (y'.trans y)) t (by positivity) (le_trans ?_ (h.trans ?_))
    · exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (B.pos i).le mean_rank_nonneg)
    · exact Samp.hullAt_mono _ _ l.le (by gcongr <;> linarith)

omit d a0 b0

theorem absorbs_all (F : 𝓢.Fits Q) (s) {ε : ℝ} (e : 0 < ε) : ∃ C, ∀ ⦃a b j k⦄, Degrees 𝒰 a b m j k → 0 < a → 0 < b → C ≤ a → C ≤ b → ∀ᶠ i in 𝒰,
    letI X := M i * Q.plain (pair (m i) (j i) (k i))
    (X * Q.plain s).hull 𝓢.w (a * b * κ i / ε) ≤ a * b * κ i * ((1 + ε) ^ 3 + ε) * ((1 / 2) ^ s.card * 𝓢.w X.rank) := by
  obtain ⟨D, d, h⟩ := B.absorbs
  obtain ⟨t, i, c, n⟩ := exists_dense F.generic d s (δ := ε ^ 2 * (1 / 2) ^ s.card) (by positivity)
  refine (h t i ε e).imp fun C h a b j k d a0 b0 u v => ?_
  have l {a : ℝ} (p : 0 < a) : a < (1 + ε) * a := by nlinarith
  filter_upwards [h _ (u.trans (l a0).le) _ (v.trans (l b0).le), d.1.eventually_le_const (l a0), d.2.eventually_le_const (l b0)] with i ⟨j', k', x', y', h⟩ x y
  have := B.pos i
  obtain ⟨_, _, p⟩ := B.piece_mul i (pair (m i) (j i) (k i))
  have h := hull_le_of_le (add_le_add (pair_mono (x.trans x') (y.trans y')) (le_refl t)) (by positivity) h
  rw [Sample.plain_add, ← mul_assoc (M i), mean_rank_mul_plain, c] at h
  grw [n _ _ p.rank_pos.le _ (by positivity) p.rank_eq, (Samp.hull_mono _ _ (by grw [← l a0, ← l b0, div_mul_eq_mul_div])).trans h]
  apply le_of_eq; field_simp

theorem frames_of_fits (F : 𝓢.Fits Q) :
    𝓢.Stock 𝒰 κ fun X a b => 0 < a ∧ 0 < b ∧ ∃ j k, Degrees 𝒰 a b m j k ∧ (fun i => M i * Q.plain (pair (m i) (j i) (k i))) = X where
  flat := fun ⟨p, q, _, _, d, e⟩ => e ▸ B.flat d p q F
  block := by
    rintro _ a b A ⟨p, q, j, k, d, rfl⟩ u
    obtain ⟨j', k', d'⟩ := B.exists_degrees u.le le_rfl
    exact ⟨_, B.rect_blocks d' F, add_pos p u, q, _, _, add_zero b ▸ d.add d', by ext; simp [pair_add, mul_assoc]⟩
  mirror := by
    rintro _ a b A ⟨p, q, j, k, d, rfl⟩ u
    obtain ⟨j', k', d'⟩ := B.exists_degrees le_rfl u.le
    exact ⟨_, B.rect_blocks d' F, p, add_pos q u, _, _, add_zero a ▸ d.add d', by ext; simp [pair_add, mul_assoc]⟩
  separate {n ε} n0 e := of_small <| by
    obtain ⟨T, T0, le⟩ : ∃ T > 0, ∀ Λ, n Λ ≤ T := n.exists_forall_le.elim fun T h => ⟨max T 1, by simp, fun _ => le_max_of_le_left (h _)⟩
    let E (η : ℝ) := T * ((1 + η) ^ 3 + 2 * η - 1) + 2 * η
    filter_upwards [small E ε (by simpa [E]), small (fun η => η * (T + E η)) ε, small (·) 1 one_pos] with η h₁ h₂ η1 p
    obtain ⟨s, g⟩ := F.exists_exponent (m := .const _ T - n) (fun Λ => sub_nonneg.2 (le Λ)) (pow_pos p 2)
    refine (B.absorbs_all F s p).imp ?_
    rintro C h _ a b ⟨a0, b0, j, k, d, rfl⟩ u v
    have X := B.flat d a0 b0 F
    filter_upwards [h d a0 b0 u v, X.le_hull T T0 (a * b * η) (by positivity)] with i hi lo N A _ eq σ Y y
    have r := X.rank_eq i; have x0 := X.rank_pos i; have := B.pos i
    have bd : Bdd fun z => n (𝓢.plane z) := .of_mem (a := 0) fun _ => ⟨n0 _, le _⟩
    have all : lat N ≲ᵤ vanish (lat N) A fun z => n (𝓢.plane z) := .vanish bd (by within)
    have top : σ Y ≤ T * 𝓢.w (sampledSystem₂ N A).rank := by
      grw [Samp.mean_rank_sampled, ← 𝓢.w.share_mono (fun _ => le_rfl) (le_lat_iff.1 y).1]; exact 𝓢.w.lenShare_vanish_le y A (fun _ => le _) (d := bd)
    simp only [← eq, Samp.rank_sampledSystem] at hi lo r x0 ⊢
    generalize 𝓢.w (sampledSystem₂ N A).rank = x at *
    have μ0 : 0 < a * b * κ i := by positivity
    have k := g.lenHull_le (m := fun z => n (𝓢.plane z)) (fun _ => Q.rank_plain) r y T0 μ0.le (le_div_self μ0.le p η1.le) x0.le (by positivity)
    obtain ⟨J, j, -⟩ := 𝓢.w.exists_isLenMinimiser (a * b * κ i / η) Y (vanish (lat N) A fun z => n (𝓢.plane z))
    grw [hi, ← lo, ← j.eq] at k
    have k : len Y J + a * b * κ i / η * σ J ≤ a * b * κ i * (σ Y + E η * x) :=
      le_of_mul_le_mul_left (k.trans_eq (by simp only [E, σ]; field_simp; ring)) (by positivity)
    have s0 : 0 ≤ σ J := have := j.le.trans y; 𝓢.w.lenShare_nonneg ..
    refine ⟨J, j.le, j.within, le_of_mul_le_mul_left ?_ (div_pos μ0 p), by grw [← h₁, ← k]; exact le_add_of_nonneg_right (by positivity)⟩
    grw [← len_nonneg, zero_add, top] at k
    grw [k, ← h₂]; apply le_of_eq; field_simp

theorem isFrame (F : 𝓢.Fits Q) (d : Degrees 𝒰 a b m j k) (a0 : 0 < a := by positivity) (b0 : 0 < b := by positivity) :
    𝓢.IsFrame 𝒰 (fun i => M i * Q.plain (pair (m i) (j i) (k i))) κ a b := ⟨_, B.frames_of_fits F, a0, b0, j, k, d, rfl⟩

end Bases
end Surface
end RankTwoForms.Component
