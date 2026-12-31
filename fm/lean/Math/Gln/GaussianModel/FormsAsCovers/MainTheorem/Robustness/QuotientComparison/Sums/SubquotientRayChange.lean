import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.RayChangeChains
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.EventualTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.EventualTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.RankHypotheses

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound QuaternionForms Filter
open Transport (IsAmple AreSmall)
open Robustness.Values (Bed Hall)
open Robustness.Covers (Cvx)
open Robustness.Compare (hit)
open Robustness.Link (kos)
open Robustness.Exact (off)

variable {P ι : Type} [Grand.Limit.Divisors P] {d n : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {𝓞 : AddSubmonoid (Deg H)}
  {a b h B W : Deg H} {η m c x : ℝ} {V Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {X Y : Generic.Part V} {Γ : Bed H 𝕋}

variable (𝓞 h B c a) in
def IsBetweenRays (p : Prop) : Prop := ∃ b, (∀ x ≥ (0 : ℝ), x • b ∈ 𝓞 ∧ x • (c • B - b) ∈ 𝓞) ∧ (Cvx (a - b) ∧ Cvx (c • h - (a - b))) ∧ (p → Weak.ample H (a - b)) ∧
  0 ≤ a.1 ∧ b.1 ∈ Set.Icc 0 (c • B.1) ∧ (p → ∃ δ > (0 : ℝ), δ • H.1 ≤ a.1)

theorem ample_times (am : Weak.ample H a) (z : 0 < x) : Weak.ample H (x • a) :=
  let ⟨θ, p, k⟩ := am; ⟨x * θ, mul_pos z p, show Cvx _ from (Cvx.smul (.of k) z.le).congr (by unfold Summit.Model.Over.lower; module)⟩

theorem IsBetweenRays.add {p q} : IsBetweenRays 𝓞 a h B c p → IsBetweenRays 𝓞 b h B x q → IsBetweenRays 𝓞 (a + b) h B (c + x) p := fun ⟨u, k, l, am, pos, s, eff⟩ ⟨v, i, j, _, more, t, _⟩ =>
  ⟨u + v, fun y z => ⟨smul_add y u v ▸ add_mem (k y z).1 (i y z).1, by convert add_mem (k y z).2 (i y z).2 using 1; module⟩, ⟨(l.1.add j.1).congr, (l.2.add j.2).congr⟩,
    fun p => sub_add_sub_comm a u b v ▸ (Weak.ample H).add (am p) j.1, add_nonneg pos more, ⟨add_nonneg s.1 t.1, (add_le_add s.2 t.2).trans (add_smul ..).ge⟩,
    fun p => (eff p).imp fun _ => .imp_right (le_add_of_le_of_nonneg · more)⟩

theorem IsBetweenRays.smul {p} (z : 0 ≤ x) : IsBetweenRays 𝓞 a h B c p → IsBetweenRays 𝓞 (x • a) h B (x * c) (p ∧ 0 < x) := fun ⟨u, k, l, am, pos, s, eff⟩ =>
  ⟨x • u, fun y w => by simpa only [mul_smul, smul_sub] using k _ (mul_nonneg w z), ⟨(l.1.smul z).congr, (l.2.smul z).congr⟩, fun p => smul_sub x a u ▸ ample_times (am p.1) p.2,
    smul_nonneg z pos, ⟨smul_nonneg z s.1, (smul_le_smul_of_nonneg_left s.2 z).trans (mul_smul ..).ge⟩,
    fun p => let ⟨δ, q, r⟩ := eff p.1; ⟨x * δ, mul_pos p.2 q, (mul_smul ..).trans_le (smul_le_smul_of_nonneg_left r z)⟩⟩

structure SummandHypotheses (Γ : Bed H 𝕋) (Y X : Generic.Part V) (𝓞 : AddSubmonoid (Deg H)) (W h : Deg H) (n : ℕ) (η m : ℝ) : Prop where
  odd : ∃ ι, Γ.R.IsRowMatrixModel V ι ∧ ∀ a, Weak.ample H a → Weak.Invariant ((Y.row a).map (ι a))
  finite (a : Deg H) : Cvx a → elen (V.obj a) ≠ ⊤
  kills (a : Deg H) : Cvx a → Cvx (a + W) → V.act a (a + W) (𝕐.all.of W 1) = 0
  calm : Robustness.Compare.HasSmallDefect (Y.mod X) h n (.ofReal η)
  poles : ∀ u ∈ 𝓞, ∃ y, Pairs.IsInverted u (Y.mod X) y
  size (a : Deg H) : Weak.ample H a → Cvx (n • h - a) → elen ((Y.mod X).obj a) ≤ .ofReal m

variable (d) in
theorem exists_ray_change_poles : ∃ k : ℕ, ∀ {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H} {Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
    {a u b v h : Deg H} {n η y z w} {c : ℝ}, Robustness.Compare.HasSmallDefect Q h n η → Cvx h ∧ 0 ≤ c ∧ (k + 1) * c ≤ n → Pairs.IsInverted b Q y → Pairs.IsInverted v Q z →
    Weak.ample H a ∧ Cvx (c • h - a) → Weak.ample H u ∧ Cvx (c • h - u) → Products.Lat.Divides 𝕐 (κ := Fin (d + 1)) w ↑(u + v) (d • (u + v).1) →
    kos Rk Q (𝕐.all.cen (u + v) <| w ·) (u + v) (a + b) ≤ k * η := by
  refine (Robustness.Compare.exists_kos_tiny (d + 1) d).imp fun k main P K _ _ 𝕏 𝕐 H Q a u b v h n η y z w c calm ⟨ch, c0, room⟩ p q row step div => ?_
  have ca : Cvx a := Weak.isConvex_of_ample row.1; have cu : Cvx u := Weak.isConvex_of_ample step.1; have cv : Cvx v := q.1
  obtain ⟨x, chart, mem, -⟩ := 𝕐.all.params cu
  have left (i : ℕ) (l : i ≤ k) := ch.smul (x := n - (i + 1) * c) (sub_nonneg.2 (by grw [l, room]))
  refine main (y := y) (z := z) mem (Summit.Model.Over.mem_step p.2.1 a) div (fun i l => ⟨calm ((Weak.ample H).add row.1 (Products.Rough.convex_nsmul cu i))
    ((row.2.add (step.2.smul i.cast_nonneg)).add (left i l)).congr step.1 (step.2.add (left 0 k.zero_le)).congr (Products.Spans.divides_of_isChart _ chart), fun j le => ?_⟩) q.2.1
  have low : Cvx (a + i • u) := (ca.add (cu.smul i.cast_nonneg)).congr
  have high (j : ℕ) : Cvx (a + b + j • v + i • u) := ((low.add (.of p.1)).add (cv.smul j.cast_nonneg)).congr
  suffices (z ^ j * y).1 ∈ 𝕐.all.sec ↑(a + b + j • v + i • u - (a + i • u)) ∧ off Rk (hit Q (a + i • u) (a + b + j • v + i • u) (z ^ j * y).1) ≤ 0 from
    ⟨this.2.trans zero_le, (q.2.2 (high j) rfl).trans_le zero_le⟩
  clear le
  induction j with
  | zero => rw [pow_zero, one_mul]; exact ⟨𝕐.sec_le (le_of_eq (by push_cast; module)) p.2.1, (p.2.2 low (by module)).le⟩
  | succ j ih =>
    have next : z.1 ∈ 𝕐.all.sec ↑(a + b + (j + 1) • v + i • u - (a + b + j • v + i • u)) := 𝕐.sec_le (le_of_eq (by push_cast; module)) q.2.1
    rw [pow_succ', mul_assoc, Subring.coe_mul, show hit Q (a + i • u) _ (z.1 * (z ^ j * y).1) = _ ∘ₗ _ from LinearMap.ext fun v => (Robustness.Compare.sectionAction_sectionAction ih.1 next v).symm]
    exact ⟨𝕐.all.mul_mem_sub ih.1 next, (Robustness.Compare.off_both ..).trans (add_nonpos ih.2 (q.2.2 (high j) (by module)).le)⟩

variable (𝓞 h B W c) in
def intermediateDegrees : Set (Deg H) := {a | Cvx (a + W) ∧ ∃ x ≤ c, IsBetweenRays 𝓞 a h B x True}

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_known [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ c ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {Γ : Bed H 𝕋}
    {V} {Y X : Generic.Part V} {𝓞 W h B η m}, SummandHypotheses Γ Y X 𝓞 W h n η m → Weak.ample H h → (∀ x ≥ (0 : ℝ), x • B ∈ 𝓞) → Cvx ((c + 1) • (h + B) + W) → 0 ≤ η →
    IsKnown Γ Y X W (intermediateDegrees 𝓞 h B W c) (C * η) ∧ ∀ ⦃u x⦄, x ≤ c → IsBetweenRays 𝓞 u h B x True → ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = u ∧
      ∀ a ∈ intermediateDegrees 𝓞 h B W c, (d + 2) * kos Rk (Y.mod X) 𝔸.cen 𝔸.h a ≤ .ofReal (C * η) ∧ elen ((Y.mod X).obj a) ≤ .ofReal m := by
  obtain ⟨k, main⟩ := exists_ray_change_poles d
  refine ⟨(d + 2) * (k + 1), mod_cast Nat.mul_pos (d + 1).succ_pos k.succ_pos,
    fun c c0 => (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((k + 1) * (height d * (c + 1)))).mono ?_⟩
  rintro n room P _ 𝕏 𝕐 H 𝕋 Γ V Y X 𝓞 W h B η m ⟨odd, fin, kills, calm, poles, size⟩ am base top η0
  have ch : Cvx h := Weak.isConvex_of_ample am
  have one : (1 : ℝ) ≤ height d := Nat.one_le_cast.2 (height_pos d)
  have less : c + 1 ≤ height d * (c + 1) := le_mul_of_one_le_left (by positivity) one
  let G (a : Deg H) := ∃ b ∈ 𝓞, Weak.ample H (a - b) ∧ Cvx ((height d * (c + 1)) • h - (a - b))
  have inside {a x} (l : x ≤ c) : IsBetweenRays 𝓞 a h B x True → G a ∧ G ((c + 1) • (h + B) - a) := fun ⟨b, p, q, r, _⟩ =>
    ⟨⟨b, one_smul ℝ b ▸ (p 1 zero_le_one).1, r trivial, (q.2.add (ch.smul (x := height d * (c + 1) - x) (by linarith only [l, less]))).congr⟩,
      _, add_mem (p 1 zero_le_one).2 (base (c + 1 - x) (by linarith only [l])), by convert (Weak.ample H).add (ample_times am (show 0 < c + 1 - x by linarith only [l])) q.2 using 1; module,
      (q.1.add (ch.smul (sub_nonneg.2 less))).congr⟩
  have ray {a} (x : ℝ) (p : 0 < x) (q : x ≤ height d * (c + 1)) (e : a = x • (h + B)) : G a :=
    ⟨_, base x p.le, by rw [e, smul_add, add_sub_cancel_right]; exact ⟨ample_times am p, (ch.smul (sub_nonneg.2 q)).congr⟩⟩
  have big {a} : G a → IsAmple (𝕐.all.rich H) a := fun ⟨b, p, q, _⟩ => sub_add_cancel a b ▸ (Weak.ample H).add q (poles b p).choose_spec.1
  have flaw {u a w} : G u → G a → Products.Lat.Divides 𝕐 (κ := Fin (d + 1)) w u (d • u.1) → (d + 2) * kos Rk (Y.mod X) (𝕐.all.cen u <| w ·) u a ≤ .ofReal ((d + 2) * (k + 1) * η) := by
    rintro ⟨v, p, step⟩ ⟨b, q, row⟩ div
    have := main (w := w) calm ⟨ch, by positivity, room⟩ (poles b q).choose_spec (poles v p).choose_spec row step
    rw [sub_add_cancel, sub_add_cancel] at this
    grw [this div, ENNReal.ofReal_mul' η0, ← mul_assoc]; gcongr; norm_cast; gcongr; omega
  have clear {a b} (p : G a) (q : G (b - a)) : Clear (Y.mod X) a b ((d + 2) * (k + 1) * η) := by
    obtain ⟨w, chart, -⟩ := 𝕐.all.params (big q).nef
    exact ⟨(𝕐.all.of (b - a) <| w ·), fun _ => Tests.Filtration.of_mem .., (le_mul_of_one_le_of_le (le_add_left one_le_two)
      (StrongRankDescent.socle_le_kos (h := b - a) (c := a) (𝕐.all.cen (b - a) <| w ·) (by simp) (by simp))).trans (flaw q p (Products.Spans.divides_of_isChart _ chart))⟩
  have last := ray (c + 1) (by positivity) less rfl
  refine ⟨⟨odd, fin, kills, _, big last, top, ?_, fun a ⟨cv, x, l, i⟩ => ⟨⟨big (inside l i).1, cv⟩, (big (inside l i).2).nef, clear (inside l i).1 (inside l i).2⟩⟩, fun u x l i => ?_⟩
  · obtain e | lt := one.eq_or_lt
    · rw [← Nat.cast_smul_eq_nsmul ℝ, ← e, one_smul]
      exact ⟨fun _ => 1, fun _ => by rw [sub_self]; exact SetLike.one_mem_graded _, by rw [iInf_const, GrMod.act_one]; exact (Rk.eq_zero LinearMap.ker_id.le).trans_le zero_le⟩
    exact clear last (ray ((height d - 1) * (c + 1)) (mul_pos (sub_pos.2 lt) (by positivity)) (by linarith only [c0]) (by module))
  replace i := (inside l i).1
  obtain ⟨w, chart, -⟩ := 𝕐.all.params (big i).nef
  refine ⟨Robustness.Values.axesOf (big i) w, rfl, fun a ⟨_, _, l, j⟩ => ⟨flaw i (inside l j).1 (Products.Spans.divides_of_isChart _ chart), ?_⟩⟩
  obtain ⟨b, p, q, r⟩ := (inside l j).1
  obtain ⟨y, -, -, null⟩ := poles b p
  refine le_trans ?_ (size _ q (r.add (ch.smul (sub_nonneg.2 ((le_mul_of_one_le_left (by positivity) (by simp)).trans room)))).congr)
  rw [elength_eq_rank_top_bot, elength_eq_rank_top_bot]
  exact (Rk.triangle ..).trans (add_le_of_nonpos_of_le (le_add_self.trans (null (Weak.isConvex_of_ample q) (sub_add_cancel a b)).le) (le_self_add.trans (Rk.range_add_ker _).le))

theorem IsBetweenRays.mono {p q : Prop} (k : IsBetweenRays 𝓞 a h B c p) (l : q → p) : IsBetweenRays 𝓞 a h B c q := k.imp fun _ => .imp_right (.imp_right fun k => ⟨k.1 ∘ l, k.2.1, k.2.2.1, k.2.2.2 ∘ l⟩)

theorem routes_mem_intermediateDegrees {K N : ℕ} {r e u : Deg H} (c0 : 0 ≤ c) (p : IsBetweenRays 𝓞 r h B c True) (q : IsBetweenRays 𝓞 e h B c False) (s : IsBetweenRays 𝓞 u h B c False) (cv : Cvx r ∧ Cvx e ∧ Cvx u)
    (small : Cvx (r + e + W)) : ∀ l ∈ routes d K r e, (∃ x ≤ 2 * c, IsBetweenRays 𝓞 l.1 h B x True) ∧ ∀ n ∈ Set.Icc 1 N, n • l.1 + l.2 + u ∈ intermediateDegrees 𝓞 h B W ((2 * N + K + 2 * d + 4) * c) := by
  suffices ∀ l ∈ routes d K r e, (∃ x ≤ 2 * c, IsBetweenRays 𝓞 l.1 h B x True) ∧ (∃ x ≤ (K + 2 * d + 3) * c, IsBetweenRays 𝓞 l.2 h B x False) ∧ Cvx l.1 ∧ Cvx (l.1 + l.2 - (r + e)) by
    refine fun l m => ⟨(this l m).1, fun n ⟨one, le⟩ => ?_⟩
    obtain ⟨⟨x, a, i⟩, ⟨y, b, j⟩, low, high⟩ := this l m
    exact ⟨(((small.add high).add cv.2.2).add (low.smul (sub_nonneg.2 (Nat.one_le_cast.2 one)))).congr, n * x + y + c, by grw [a, b, le]; linarith only,
      Nat.cast_smul_eq_nsmul ℝ n l.1 ▸ (((i.smul n.cast_nonneg).add j).add s).mono (⟨·, Nat.cast_pos.2 one⟩)⟩
  have x0 : 0 < (K + (d + 2) : ℝ)⁻¹ := by positivity
  have x1 : (K + (d + 2) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  simp only [routes, List.forall_mem_cons]
  generalize (K + (d + 2) : ℝ)⁻¹ = x at x0 x1
  have rest := sub_nonneg.2 x1
  refine ⟨⟨⟨_, (two_mul c).ge, p.add q⟩, ⟨0 * c, by rw [zero_mul]; positivity, zero_smul ℝ e ▸ (q.smul le_rfl).mono nofun⟩, cv.1.add cv.2.1, Cvx.zero.congr⟩,
    ⟨⟨_, by linarith only [c0], p⟩, ⟨(K + (2 * d + 3) : ℕ) * c, by push_cast; linarith only, Nat.cast_smul_eq_nsmul ℝ _ e ▸ (q.smul (Nat.cast_nonneg _)).mono nofun⟩, cv.1,
      (cv.2.1.smul (K + 2 * d + 2).cast_nonneg).congr⟩,
    ⟨⟨x * c + c, by grw [x1]; linarith only, ((p.smul x0.le).add q).mono (⟨·, x0⟩)⟩, ⟨(d + 1) * (1 - x) * c, ?_, (p.smul (by positivity)).mono nofun⟩, (cv.1.smul x0.le).add cv.2.1,
      ((cv.1.smul rest).smul d.cast_nonneg).congr⟩, nofun⟩
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (sub_le_self _ x0.le)).trans (by norm_cast; omega)) c0

structure IsStep (𝒰 : Ultrafilter ι) {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐} (Γ : ∀ i, Bed H (𝕋 i)) (𝓞 : AddSubmonoid (Deg H)) (h : Deg H) (B W : ι → Deg H) (J : ℕ) (c : ℝ) (r e u : ι → Deg H) : Prop where
  degrees (i : ι) : IsAmple (𝕐.all.rich H) (r i) ∧ Cvx (e i) ∧ Cvx (u i)
  isBetweenRays₂ (i : ι) : IsBetweenRays 𝓞 (r i) h (B i) c True ∧ IsBetweenRays 𝓞 (e i) h (B i) c False ∧ IsBetweenRays 𝓞 (u i) h (B i) c False
  small : ∀ᶠ i in 𝒰, AreSmall 𝕐 {(W i).1} ((J : ℝ)⁻¹ • (r i + e i))
  uniform : ∃ B, ∀ ω > 0, ∀ᶠ θ : ℝ in nhdsWithin 0 (.Ioi 0), ∀ᶠ i in 𝒰, ∀ x ∈ Set.Icc (1 : ℝ) J, (Γ i).R.dim (x • (r i + e i) + u i) ≤ B ∧ Hall (Γ i).R (x • (r i + e i) + u i) (θ • (r i + e i)) ω

variable (d) in
theorem exists_steps [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ J K : ℕ, ∀ c ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P ι : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H} {𝒰 : Ultrafilter ι}
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐} {Γ : ∀ i, Bed H (𝕋 i)} {V : ∀ i, GrMod (𝕐.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} {Y X : ∀ i, Generic.Part (V i)} {𝓞 h η m} {W B : ι → Deg H},
    (∀ᶠ i in 𝒰, SummandHypotheses (Γ i) (Y i) (X i) 𝓞 (W i) h n η m ∧ (∀ x ≥ (0 : ℝ), x • B i ∈ 𝓞) ∧ Cvx (B i) ∧ Cvx (h + B i + W i)) → Weak.ample H h → 0 < η → 0 ≤ m →
    ∃ v : (Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ) → (ι → Deg H) → ℝ, ∀ ⦃k r e u x ε ρ ρ' W'⦄, Agrees (H := fun _ => H) 𝒰 J k r e W' x ε ρ ρ' → k ≤ K → IsStep 𝒰 Γ 𝓞 h B W' J c r e u →
      (∀ i, (W i).1 ∈ Set.Icc 0 (W' i).1) → (∀ᶠ i in 𝒰, Cvx (r i + e i + W i)) → letI w := (k + (2 * d + 3)) • e + u
      |x * v ρ w - v ρ' u| ≤ J * (subquotientRuleConstant d * (C * η) + ε * (m + subquotientRuleConstant d * (C * η))) ∧
        ∀ j ≤ J, Reads (H := fun _ => H) j ((d + 4) * (C * η)) (v ρ w) 𝒰 r ρ fun i => ((Y i).mod (X i)).twist (w i) := by
  refine (exists_known d).imp fun C ⟨C0, main⟩ => ⟨C0, fun J K c c0 => (main ((2 * (J + (d + 2) : ℕ) + K + 2 * d + 4) * c) (by positivity)).mono ?_⟩
  intro n main P ι _ 𝕏 𝕐 H 𝒰 𝕋 Γ V Y X 𝓞 h η m W B all am η0 m0
  obtain ⟨L, eq⟩ : ∃ L, (2 * (J + (d + 2) : ℕ) + K + 2 * d + 4) * c = L := ⟨_, rfl⟩
  rw [eq] at main
  have two : 2 * c ≤ L := eq ▸ mul_le_mul_of_nonneg_right (by norm_cast; omega) c0
  replace all := all.mono fun i k => main k.1 am k.2.1 (k.2.2.2.add ((Cvx.add (Weak.isConvex_of_ample am) k.2.2.1).smul (x := L) (by linarith only [two, c0]))).congr η0.le
  obtain ⟨v, reads, agree⟩ := exists_value (H := fun _ => H) (all.mono fun _ => And.left) (mul_pos (one_pos.trans_le C0) η0) m0
  refine ⟨v, fun k r e u x ε ρ ρ' W' same le s deep small => ?_⟩
  have leg : ∀ᶠ i in 𝒰, ∀ l ∈ routes d k (r i) (e i), (∀ j ∈ Set.Icc 1 (J + (d + 2)), j • l.1 + l.2 + u i ∈ intermediateDegrees 𝓞 h (B i) (W i) L) ∧
      Runs (((Y i).mod (X i)).twist (u i)) (J + (d + 2)) (C * η) m l := by
    filter_upwards [all, small] with i known small l mem
    obtain ⟨⟨y, less, step⟩, rows⟩ := routes_mem_intermediateDegrees (N := J + (d + 2)) c0 (s.isBetweenRays₂ i).1 (s.isBetweenRays₂ i).2.1 (s.isBetweenRays₂ i).2.2 ((s.degrees i).imp_left (·.nef)) small l mem
    replace rows j p : _ ∈ intermediateDegrees 𝓞 h (B i) (W i) L := (rows j p).imp_right (.imp fun _ => .imp_left (le_trans · (by grw [le, eq])))
    obtain ⟨𝔸, axes, good⟩ := known.2 (less.trans two) step
    exact ⟨rows, 𝔸, axes, fun j p => (good _ (rows j p)).imp_left fun k => (Robustness.Link.Wide.koszul_le_kos 𝔸 _ _).trans ((congrArg (_ * ·) Robustness.Compare.koszul_twist_eq_add).trans_le k)⟩
  refine ⟨agree same deep le_rfl ⟨s.degrees, s.uniform, (leg.and s.small).mono fun i l => ⟨fun _ ⟨q, m, j, p, e⟩ => e ▸ (l.1 q m).1 j p, (l.1 · · |>.2), l.2⟩⟩,
    fun j few => reads ρ (leg.mono fun i l t p => ?_)⟩
  replace p : t ∈ Set.Icc 1 (J + (d + 2)) := (Finset.mem_Icc.1 p).imp_right fun _ => by omega
  obtain ⟨rows, _, -, run⟩ := l _ (.tail _ (.head _))
  rw [Pi.add_apply, ← add_assoc]; exact ⟨rows t p, (run t p).2⟩

end FormsAsCovers.Summit.Prime.Rays
