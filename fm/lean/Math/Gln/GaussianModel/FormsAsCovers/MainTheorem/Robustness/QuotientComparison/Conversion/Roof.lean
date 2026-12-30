import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.FreeSheafConversion

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

theorem exists_diagonal {p : ℕ → I → Prop} (h : ∀ n, ∀ᶠ q in tripleUltrafilter.1, p n q) : ∃ n : I → ℕ, Tendsto n tripleUltrafilter.1 atTop ∧ ∀ᶠ q in tripleUltrafilter.1, p (n q) q := by
  classical
  exact ⟨fun q => Nat.findGreatest (p · q) q.1, tendsto_atTop.2 fun n => ((h n).and ((tendsto_stage.mono_right Nat.hyperfilter_le_atTop).eventually_ge_atTop n)).mono fun q k =>
    Nat.le_findGreatest (P := (p · q)) k.2 k.1,
    (h 0).mono fun q => Nat.findGreatest_spec (P := (p · q)) q.1.zero_le⟩

theorem exists_clears {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (big : X.IsBig H) {W : ℕ → P → ℝ} (cv : ∀ n, IsConvex (W n)) :
    ∃ σ : I → Y.Fn, Weak.IsSmall H σ ∧ IsUnit (mk₃ σ) ∧ ∀ n, Clears H (W n) σ := by
  choose Q near using fun n => X.exists_near (cv n)
  let Good (n) (σ : I → Y.Fn) := ∀ ε > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, ∃ y, ‖y‖ ≤ ε ∧ ∀ a ∈ pad Y (Q n) q, ∃ β ∈ Y.all.sec (W n + ε • H.1), y ∣ σ q * a - Y.fn β
  let Small (σ : I → Y.Fn) := ∀ ε > (0 : ℝ), ∀ᶠ q in tripleUltrafilter, σ q ∈ Y.secs (ε • H.1)
  have mul {U σ τ} (s : Small τ) : Good U σ → Good U (τ * σ) := fun h ε p => by
    filter_upwards [s _ (half_pos p), h _ (half_pos p)] with q ⟨t, m, (e : Y.fn t = _)⟩ ⟨y, l, h⟩
    refine ⟨τ q * y, by linarith [rank_mul_le_right (τ q) y], fun a i => let ⟨β, n, k⟩ := h a i; ⟨t * β, Y.sec_le (le_of_eq (by module)) (Y.all.mul m n), ?_⟩⟩
    rw [map_mul, e, Pi.mul_apply, mul_assoc, ← mul_sub]; exact mul_dvd_mul_left _ k
  suffices ∀ Δ : Set ℕ, Δ.Finite → ∃ σ, Small σ ∧ IsUnit (mk₃ σ) ∧ ∀ U ∈ Δ, Good U σ by
    choose σ small unit good using fun n => this _ (finite_Iic n)
    have pos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨n, top, h⟩ := exists_diagonal fun n => ((tendsto_mk₃ (σ n)).eventually_const_le ((sub_lt_self 1 (pos n)).trans_le (isUnit_iff_rank.1 (unit n)).ge)).and
      ((small n _ (pos n)).and ((finite_Iic n).eventually_all.2 fun i m => good n i m _ (pos n)))
    have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
    refine ⟨fun q => σ (n q) q, fun ε p => (h.and (lim.eventually_le_const p)).mono fun q k => k.1.2.1.imp fun _ => .imp_left (Y.sec_le (smul_le_smul_of_nonneg_right k.2 big.nonneg) ·),
      isUnit_iff_rank.2 (le_antisymm (rank_le_one _) ((sub_zero 1).ge.trans (le_of_tendsto_of_tendsto (lim.const_sub 1) (tendsto_mk₃ _) (h.mono fun _ => And.left)))),
      fun i => ⟨_, near i, fun ε p => ?_⟩⟩
    filter_upwards [h, top.eventually_ge_atTop i, lim.eventually_le_const p] with q h k l
    exact (h.2.2 i k).imp fun y h => ⟨h.1.trans l, fun a m => (h.2 a m).imp fun _ => .imp_left (Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)) ·)⟩
  intro Δ fin
  induction Δ, fin using Finite.induction_on with
  | empty => exact ⟨1, fun _ p => .of_forall fun _ => ⟨1, Y.all.one (big.smul p).nonneg, map_one Y.fn⟩, by simp, nofun⟩
  | @insert U _ _ _ ih =>
    obtain ⟨σ, small, unit, old⟩ := ih
    obtain ⟨δ, τ, y, u, h⟩ := exists_clear (N := fun q => (Y.variety q.1).pad (Q U q.1) q.2.2) big (near U) (fun n => ((Y.variety n).tendsto_pad _).comp tendsto_snd_pairFilter) σ
    have tiny : Small (Y.fn <| τ ·) := fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, Y.sec_le (smul_le_smul_of_nonneg_right l big.nonneg) (h q).1, rfl⟩
    refine ⟨σ * (Y.fn <| τ ·), fun ε p => ((small _ (half_pos p)).and (tiny _ (half_pos p))).mono fun q m => ?_, map_mul mk₃ σ _ ▸ unit.mul u,
      forall_mem_insert.2 ⟨mul small (fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, (h q).2.2.1.trans l, fun a m => ((h q).2.2.2 a m).imp fun _ =>
        .imp_left (Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right l big.nonneg)) ·)⟩),
        fun V m => (congrArg _ (funext (h · |>.2.1))).mpr (mul tiny (old V m))⟩⟩
    simpa only [← add_smul, add_halves] using! mul_mem_sections_add m.1 m.2

end FormsAsCovers.Summit.Near

namespace FormsAsCovers.Summit.Robustness.Values

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange Y} {a b h u v : Deg H}

namespace Space

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory Finset
open Summit.Model.Over (mem_step)
open Summit.Near (Clears Fits clearing eventually_clears eventually_unit clearing_neBot)
open Free (FreeAmbientModule)

variable [big : Fact (X.IsBig H)] {A : Space H 𝕋} {r ω D : ℝ}

set_option maxHeartbeats 800000 in
theorem exists_roofs (good : ample H h) (gen : Gen A.R h b ω D) (e : h + v = b) (cv : IsConvex v.1) (cu : IsConvex u.1) (fits : Fits u.1 v) (vol : 0 < X.vol u) (pos : 0 < r)
    {S : Set (Deg H)} (count : S.Countable) : ∃ ρ : A.Roof pos, (∀ c ∈ S, IsConvex (c - b).1 → Free.rows 𝕋.base pos ↑(c + (u - b)) ≤ bwd (ρ.row c) ⊤ ∧ fwd (ρ.row c) ⊥ = ⊥) ∧
      A.R.dim h * (1 - D / (r * X.vol u)) - ω ≤ dm (fwd (ρ.row b) (Free.rows 𝕋.base pos u)) := by
  classical
  let T := {c ∈ insert b S | IsConvex (c - b).1}
  have conv {c} (m : c ∈ T) : IsConvex (c + (u - b)).1 := by rw [show c + (u - b) = c - b + u by abel]; exact Divisors.add_mem m.2 cu
  have am {c} (m : c ∈ T) : ample H c := add_sub_cancel b c ▸ (ample H).add (e ▸ (ample H).add good cv) m.2
  have fit c : Fits (c + (u - b)).1 (c - h) := fits.imp fun _ => .imp_right fun l p => by have := l p; simp [← e] at this ⊢; linarith
  have first : b ∈ T := ⟨.inl rfl, by simpa using convex_nsmul cu 0⟩
  obtain ⟨f, every⟩ := ((count.insert b).mono (Set.sep_subset _ _) : T.Countable).exists_surjective ⟨b, first⟩
  obtain ⟨σ, narrow, unit, k⟩ := Summit.Near.exists_clears (Y := Y) big.out fun n => conv (f n).2
  have all c (m : c ∈ T) : Clears H (c + (u - b)).1 σ := (every.forall (p := fun c : T => Clears H (c.1 + (u - b)).1 σ)).2 k ⟨c, m⟩
  have cl : Clears H u.1 σ := add_sub_cancel b u ▸ all b first
  obtain ⟨t, W, rfl, rfl, large, cols⟩ := A.ready.exists_seed big.out good e (A.spans gen e) cl unit narrow fits vol pos
  let φ {c} := push (α := Fin (A.n c)) (MulSemiringAction.toRingHom 𝔖 𝕋.base.flat.C regroup⁻¹)
  have act a b s w : φ (A.rows.act a b s *ᵥ w) = (A.ready.action big.out).act a b s *ᵥ φ w := (push_mulVec ..).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => inv_smul_smul ..))
  have inj c : Function.Injective (@φ c) := MulAction.injective regroup⁻¹
  have onto c : Function.Surjective (@φ c) := MulAction.surjective regroup⁻¹
  have zero {c} (m : c ∈ T) : t.Sends σ c 0 0 := by simpa using (t.exists_sends big.out (all c m) (fit c) (zero_mem _)).choose_spec.smul 0
  let ρ : A.Roof t.pos := ⟨fun a =>
    { carrier := {p | A.rows.act a a 1 *ᵥ p.2 = p.2 ∧ ∀ c ∈ T, ∀ s ∈ 𝕋.base.flat.all.sec ↑(c - a), t.Sends σ c (𝕋.base.flat.fn s • p.1) (φ (A.rows.act a c s *ᵥ p.2))}
      zero_mem' := ⟨mulVec_zero _, fun _ m _ _ => by simpa using zero m⟩
      add_mem' p q := ⟨(mulVec_add ..).trans (congrArg₂ _ p.1 q.1), fun c m s n => by simpa [mulVec_add] using (p.2 c m s n).add (q.2 c m s n)⟩
      smul_mem' x y p := ⟨((Mx.lin (A.rows.act a a 1)).map_smul x y.2).trans (congrArg (x • ·) p.1), fun c m s n => (congrArg₂ (t.Sends σ c) ((Free.times t.pos _).map_smul x y.1)
        ((congrArg φ ((Mx.lin _).map_smul x y.2)).trans (φ.map_smulₛₗ ..))).mpr ((p.2 c m s n).smul x.unop)⟩ },
    And.left, fun g m p => ⟨by rw [mulVec_mulVec, Rows.one_mul _ m], fun c i s n => by
      simpa only [mulVec_mulVec, A.rows.mul g m n, _root_.map_mul, mul_smul] using p.2 c i _ (𝕋.base.flat.all.mul_mem_sub m n)⟩⟩
  have key {a x w} (m : a ∈ T) (i : x ∈ Free.rows _ t.pos ↑(a + (u - b))) (k : t.Sends σ a x (φ w)) : (x, w) ∈ ρ.row a := by
    refine ⟨inj a (by rw [act, A.ready.action_one big.out le_rfl]; exact k.proj), fun c n s mem => ?_⟩
    obtain ⟨w', l⟩ := t.exists_sends big.out (all c n) (fit c) (x := 𝕋.base.flat.fn s • x) (by convert Free.smul_mem_rows mem i using 2; push_cast; abel)
    rwa [act, ← sends_eq big.out (conv m) (all a m) (am m) (am n) mem (.inr ⟨fit a, i⟩) k l]
  refine ⟨ρ, fun c m k => ?_, ?_⟩
  · replace m : c ∈ T := ⟨.inr m, k⟩
    refine ⟨fun x i => mem_relationPreimage_iff.2 (((onto c).exists.1 (t.exists_sends big.out (all c m) (fit c) i)).imp fun _ k => ⟨trivial, key m i k⟩), bot_unique fun w i => ?_⟩
    obtain ⟨_, rfl, one, k⟩ := mem_fwd.1 i
    have := sends_eq big.out cu cl (am m) (am m) (A.rows.one c) (.inl rfl) (zero m) (k c m 1 (A.rows.one c))
    exact inj c (by simpa [one] using this)
  rw [Rows.dim, ← Weak.Action.rk_map lifted]
  refine large.trans ((Weak.Action.rk_map regroupRingHom W).ge.trans (dim_submodule_mono (Mx.img_le.2 fun j => ?_)))
  obtain ⟨x, m, k⟩ := cols j
  exact mem_fwd.2 ⟨x, m, key first (by rwa [add_sub_cancel]) ((congrArg _ (inv_smul_smul regroup (W · j))).mpr k)⟩

theorem single_of_dense {pos : 0 < r} {ρ : A.Roof pos} (g : ample H a) (h : ∀ δ > (0 : ℝ), ∃ c, ample H c ∧ fwd (ρ.row c) ⊥ = ⊥ ∧ c.1 ∈ Set.Icc a.1 (a.1 + δ • H.1)) :
    fwd (ρ.row a) ⊥ = ⊥ := by
  refine bot_unique (saturated_bot ?_)
  rw [← Rk.ofReal_real, ENNReal.ofReal_eq_zero]
  refine le_of_forall_gt_imp_ge_of_dense fun ε z => ?_
  obtain ⟨δ, ⟨-, ker⟩, p⟩ := ((A.upper g z).and self_mem_nhdsWithin).exists
  obtain ⟨c, gc, single, x, y⟩ := h δ p
  replace ker : Mx.rk (A.R.act a a 1) ≤ _ := ker 1 (Y.all.one (big.out.smul p).nonneg) (by simp)
  replace y : c.1 ≤ (a + δ • Tests.Space.polar H).1 := y
  generalize a + δ • Tests.Space.polar H = b at y ker
  have one {a b : Deg H} (l : a.1 ≤ b.1) : 1 ∈ 𝕋.base.flat.all.sec ↑(b - a) := 𝕋.base.flat.all.one (sub_nonneg.2 l)
  have rank := dim_map_eq_sub_dim_inf_ker (Mx.lin (A.rows.act a b 1)) (Mx.img (A.rows.act a a 1))
  rw [← Mx.img_mul, A.rows.mul_one (one (x.trans y)), dim_img_eq_rank, dim_img_eq_rank] at rank
  have eq {b : Deg H} (l : a.1 ≤ b.1) : Mx.rk (A.rows.act a b 1) = Mx.rk (A.R.act a b 1) := by rw [Space.rows_one l, Weak.Action.rk_map]
  refine (dim_submodule_mono (show _ ≤ Mx.img (A.rows.act a a 1) ⊓ Mx.ker (A.rows.act a b 1) from fun w m => ?_)).trans (by
    simp only [Mx.ker] at rank ⊢; linarith only [rank, ker, eq (x.trans y), eq le_rfl])
  obtain ⟨u, n, r⟩ := mem_fwd.1 m
  refine ⟨⟨w, ρ.one r⟩, show _ *ᵥ w = 0 from ?_⟩
  rw [← _root_.mul_one 1, ← A.rows.mul gc (one x) (one y), ← mulVec_mulVec, show A.rows.act a c 1 *ᵥ w = 0 from single.le (mem_fwd.2 ⟨u, n, Compare.act_one_mulVec_mem_row gc x r⟩), mulVec_zero]

end Space

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory
open RamanujanBound (GrMod Axes)
open Products.Rough (HasLengths submoduleKoszulLength)

def IsUnder (S : Set (Deg H)) (p a : Deg H) : Prop := ∀ δ > (0 : ℝ), ∃ c ∈ S, IsConvex (c - p).1 ∧ c.1 ∈ Set.Icc a.1 (a.1 + δ • H.1)

set_option maxHeartbeats 800000 in
theorem exists_dense (d K : ℕ) [NeZero d] (B : ℝ) {η : ℝ} (pos : 0 < η) : ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m > 0,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {A : Space H 𝕋} {p : Deg H} {D}, Generated A.R → ample H p →
    (∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) → (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, A.R.dim (x • p) ≤ B ∧ A.R.Kernels (x • p) (θ • p) ω) → D ∈ Set.Icc 0 B → Gen A.R ((1 - θ) • p) p (ω + ω) D →
    ∀ S : Set (Deg H), S.Countable → ∃ (r : ℝ) (pos : 0 < r) (ρ : A.Roof pos), r * X.vol p = m ∧
      ∀ a, IsUnder S p a → ample H (a - p) → IsConvex (K • p - a).1 → ρ.Fits ((θ / 2) • p - p) η a := by
  obtain ⟨k, many⟩ := exists_gt (d * (d + 2) * K)
  obtain ⟨ω, ω0, small⟩ := exists_pos_mul_lt pos ((d + 1) ^ k * (2 * d + 5))
  obtain ⟨j, large⟩ := exists_lt_nsmul ω0 (max B 0)
  rw [nsmul_eq_mul, max_lt_iff] at large
  have j0 : (0 : ℝ) < j := pos_of_mul_pos_left large.2 ω0.le
  have k0 : (0 : ℝ) < k := mod_cast many.pos
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 / ((d + 1) * j + 1) by positivity)] with θ ⟨θ0, θ1⟩
  rw [le_div_iff₀ (by positivity)] at θ1
  have dθ : 0 ≤ θ * (d * j) := by positivity
  have jθ := mul_pos θ0 j0
  refine ⟨(B ^ 2 + 1) / ω / (θ / 2) ^ d, by positivity, fun {P _ X Y H 𝕋} big A p D gen am ⟨δ, δ0, eff⟩ hall top seed S count => ?_⟩
  have cp := Weak.isConvex_of_ample am
  have amp {x : ℝ} (z : 0 < x) : ample H (x • p) := Transport.IsAmple.smul (A := Y.all.rich H) am z
  have cθ : IsConvex (θ • p).1 := Divisors.smul_mem θ0.le cp
  have vol : 0 < X.vol p := (big.out.smul δ0).pos.trans_le (Free.vol_mono X (big.out.smul δ0).convex cp eff)
  have vu : X.vol ↑((θ / 2) • p) = (θ / 2) ^ d * X.vol p := X.vol_smul cp (by positivity)
  obtain ⟨low, -⟩ := hall (1 - θ) ⟨by linarith only [θ1, dθ, jθ], by linarith only [θ0]⟩
  have sum : (1 - θ) • p + θ • p = p := by module
  have growth := gen.growth (b := (1 - θ) • p) (k := j) (ω := ω) cθ (by convert amp (x := 1 - θ * ((d + 1) * j + 1)) (by linarith only [θ1]) using 1; module) fun i l => by
    have := mul_le_mul_of_nonneg_left (show (i + 1 : ℝ) ≤ j from mod_cast l) θ0.le
    convert (hall (1 - θ - θ * (i + 1)) ⟨by linarith only [θ1, dθ, this], by linarith only [θ0, mul_nonneg θ0.le i.cast_nonneg]⟩).2 using 1; module
  grw [sum, show A.R.dim ((1 - θ) • p) + j * ω ≤ j * (2 * ω) by linarith only [low, large.1], mul_left_comm, mul_le_mul_iff_right₀ j0] at growth
  obtain ⟨r, r0, rank⟩ : ∃ r > 0, r * X.vol ↑((θ / 2) • p) = (B ^ 2 + 1) / ω := ⟨_, by rw [vu]; positivity, div_mul_cancel₀ _ (by rw [vu]; positivity)⟩
  obtain ⟨ρ, map, onto⟩ := Space.exists_roofs (u := (θ / 2) • p) (amp (by linarith only [θ1, dθ, jθ])) seed sum cθ (Divisors.smul_mem (by positivity) cp)
    ⟨θ / 2 * δ, by positivity, fun x => by have := mul_le_mul_of_nonneg_left (eff x) θ0.le; simp at this ⊢; linarith only [this]⟩ (by rw [vu]; positivity) r0 (count.insert p)
  refine ⟨r, r0, ρ, by rw [← rank, vu]; field_simp, fun a mem above near => ?_⟩
  have far := Weak.isConvex_of_ample above
  have single := Space.single_of_dense (ρ := ρ) (a := a) (add_sub_cancel p a ▸ (ample H).add am far) fun δ z => (mem δ z).imp fun c k =>
    ⟨add_sub_cancel p c ▸ (ample H).add am k.2.1, (map c (.inr k.1) k.2.1).2, k.2.2⟩
  refine ⟨?_, single, ?_⟩
  · have start := map p (.inl rfl) (by simpa using convex_nsmul cp 0)
    obtain ⟨n, n0, x, y⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and ((Transport.IsAmple.eventually (A := Y.all.rich H) (amp one_half_pos)
      ((d * (d + 2)) • (a - p))).and (Transport.IsAmple.eventually (A := Y.all.rich H) (amp (half_pos θ0)) (d • (a - p)))))).exists
    have div {u v : Deg H} (k : Transport.Dom (Y.all.rich H) ((n : ℝ) • u) v) : Covers.Cvx (u - (n : ℝ)⁻¹ • v) :=
      ((Covers.Cvx.of (a := (n : ℝ) • u - v) k.2).smul (inv_pos.2 n0).le).congr (by match_scalars <;> field_simp)
    exact (Compare.fits_pow_mul (e := (n : ℝ)⁻¹ • (a - p)) ⟨start.1, start.2, le_rfl⟩ gen (Transport.IsAmple.smul above (inv_pos.2 n0))
      (by convert (ample H).add (amp one_half_pos) (div x) using 1; module) (show Covers.Cvx _ from (div y).congr) am n
      (by rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0.ne', add_sub_cancel]) single).total
  let V a := fwd (ρ.row a) (Free.rows 𝕋.base r0 ↑(a + ((θ / 2) • p - p)))
  have keeps : A.rows.Keeps V := ⟨fun _ m => (mem_fwd.1 m).elim fun _ h => ρ.one h.2, fun {a b s v} _ _ m n => by
    by_cases g : ample H b; swap; simp [A.rows.off s (g ·.2)]
    obtain ⟨v, i, r⟩ := mem_fwd.1 n
    exact mem_fwd.2 ⟨_, by convert Free.smul_mem_rows m i using 2; push_cast; abel, ρ.mem g m r⟩⟩
  have first : ex (Mx.img (A.rows.act p p 1)) (V p) ≤ (2 * d + 5) * ω := by
    rw [ex_of_le (show V p ≤ Mx.img (A.rows.act p p 1) from fun v m => ⟨v, keeps.one cp m⟩), ← Space.grow_whole, dim_grow_of_fg _ (Mx.fg_img _)]
    have : A.R.dim ((1 - θ) • p) * (D / ((B ^ 2 + 1) / ω)) ≤ ω := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_div_cancel₀ _ ω0.ne']
      linarith only [mul_le_mul low top.2 top.1 ((A.R.dim_nonneg _).trans low)]
    rw [rank] at onto
    simp only [V, add_sub_cancel]
    change A.R.dim p - _ ≤ _
    linarith only [this, onto, growth]
  have coker := Space.coker_le (a := p) (b := a) (g := (k : ℝ)⁻¹ • (a - p)) gen keeps (Divisors.smul_mem (by positivity) far) (by
    have lt : (d * (d + 2) / k * K : ℝ) < 1 := by rw [div_mul_eq_mul_div, div_lt_one k0]; exact_mod_cast many
    have z : (0 : ℝ) ≤ d * (d + 2) / k := by positivity
    convert (ample H).add (v := (d * (d + 2) / k : ℝ) • (K • p - a)) (amp (x := 1 - d * (d + 2) / k * (K - 1)) (by linarith only [lt, z]))
      (Divisors.smul_mem z near) using 1; module) k (by rw [← Nat.cast_smul_eq_nsmul ℝ k, smul_inv_smul₀ k0.ne', add_sub_cancel])
  grw [first, ← mul_assoc, small] at coker
  exact coker.le

end FormsAsCovers.Summit.Robustness.Values
