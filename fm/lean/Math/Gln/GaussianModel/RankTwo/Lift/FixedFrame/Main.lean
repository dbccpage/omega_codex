import Gln.GaussianModel.RankTwo.Lift.FixedFrame.BasisChoice

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Filter Topology ValuedField Heights MeasureTheory

theorem eventually_exists_parameters {B ε : ℝ} (b : 1 ≤ B) (e : ε ∈ Set.Ioc 0 1) : ∀ᶠ θ in 𝓝[>] 0, ∃ p : MultiplicityParameters, p.B = B ∧ p.ε = ε ∧ p.θ = θ := by
  obtain ⟨e₀, e₁⟩ := e
  have small (a c : ℝ) (p : 0 < c) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ a * x ≤ c :=
    eventually_mem_nhdsWithin.and (((continuous_const_mul a).tendsto' 0 0 (by simp)).eventually_le_const p |>.filter_mono nhdsWithin_le_nhds)
  obtain ⟨Λ, a⟩ : ∃ Λ, 99 * (B + 2) ^ 2 = ε * Λ := ⟨_, (mul_div_cancel₀ _ e₀.ne').symm⟩
  have l : 99 * (B + 2) ^ 2 ≤ Λ := a.trans_le (mul_le_of_le_one_left (pos_of_mul_pos_right (a ▸ by positivity) e₀.le).le e₁)
  obtain ⟨x, ⟨x₀, x₁⟩, -, x₂⟩ := ((small (999 * Λ ^ 2) ε e₀).and (small 999 ε e₀)).exists
  obtain ⟨σ, ⟨σ₀, σ₁⟩, -, σ₂⟩ := ((small 999 (ε * x) (by positivity)).and (small 999 ε e₀)).exists
  obtain ⟨τ, ⟨τ₀, τ₁⟩, ⟨-, _⟩, ⟨-, _⟩, -, τ₂⟩ := ((small (999 * Λ) ε e₀).and ((small 1 x x₀).and ((small 99 (σ ^ 3) (by positivity)).and
    (small (99 * max Λ ((σ ^ 3)⁻¹ + 30) ^ 2) σ σ₀)))).exists
  have s : τ ^ 2 ≤ τ := pow_le_of_le_one τ₀.le (by linarith) (by simp)
  have _ : σ ^ 3 ≤ σ := pow_le_of_le_one σ₀.le (by linarith) (by simp)
  exact (eventually_small x).mono fun θ ⟨θ₀, θ₁⟩ => ⟨⟨B, ε, Λ, x, θ, σ, max Λ ((σ ^ 3)⁻¹ + 30), τ, ⟨b, e₀, e₁, a.le, l, by nlinarith only [l, b], x₁, θ₀, θ₁, x₂⟩,
    ⟨σ₁, σ₂, le_max_left .., τ₀, s, by linarith, τ₁⟩, σ₀, by linarith, le_inv_of_le_inv₀ (by positivity) (by linarith), le_max_right .., by positivity, by linarith,
    by linarith, by grw [s, τ₂]⟩, rfl, rfl, rfl⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem IsEventualBaseForProducts.mono {t s ε ε' X κ} (h : IsEventualBaseForProducts S j t s ε X κ) (l : ε ≤ ε') : IsEventualBaseForProducts S j t s ε' X κ := h.imp fun _ h => ⟨h.1, h.2.mono subset_rfl l⟩

theorem IsBaseProductFrame.mono {V ε ε' θ u T O L a s X κ C R} (h : IsBaseProductFrame (𝓛 := 𝓛) V ε θ u T O L a s X κ C R) (l : ε ≤ ε') (p : 0 < ε) (t : 0 < θ) (k : 0 < κ)
    (n : ∀ i, 0 ≤ a i) : IsBaseProductFrame V ε' θ u T O L a s X κ C R :=
  have ⟨_, _, _⟩ := And.intro (n 0) (And.intro (n 1) h.rel.1.rank_pos)
  { h with
    balanced := h.balanced.mono (by gcongr) l
    balanced' := h.balanced'.mono (by gcongr) l
    rel := ⟨h.rel.1, h.rel.2, by grw [h.rel.3, l], by grw [h.rel.4, l]⟩
    len_le := fun i o => by grw [h.len_le i o, l]
    pages := fun i => (h.pages i).imp fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, by grw [d, l], fun I i o => by grw [e I i o, l]⟩ }

theorem hasFixed (twisted : HasTwisted 𝓛) (bases : 𝓛.HasBases) (frames : 𝓛.HasFrames) (links : 𝓛.HasMultipliers) (seeds : 𝓛.HasSeeds) (lo : 𝓛.lo ≤ 0)
    (hi : 0 < 𝓛.hi) : HasFixed 𝓛 := by
  intro V mV vol n B B₀ ε ε₀
  filter_upwards [eventually_exists_parameters (le_max_right B 1) ⟨lt_min ε₀ one_pos, min_le_right ..⟩]
  rintro _ ⟨p, eB, eε, rfl⟩ u₀ pos
  have ⟨lB, lε⟩ : B ≤ p.B ∧ p.ε ≤ ε := by simp [eB, eε]
  obtain ⟨⟨_, _, _, -, -, -, -, _, _, _⟩, ⟨-, -, -, _, _, _, -⟩, _, _, -⟩ := And.intro p.outer (And.intro p.inner p.slack)
  obtain ⟨K, K₁, K₂⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (2 * (p.B + 2) / p.τ ^ 2))).exists
  obtain ⟨σ, ⟨σ₀, σ₁⟩, -, σ₂⟩ := ((eventually_small p.σ).and (eventually_small B⁻¹)).exists
  obtain ⟨C, π, π₀, main⟩ := Early.eventually_serves (Λ := K + p.B + 2) bases twisted seeds lo hi mV vol p n (by positivity) pos
  obtain ⟨ζ, ζ₀, h⟩ := exists_sounds (Λ := K + p.B + 2) (θ := p.ε * p.θ) (e := p.τ ^ 2) frames links (by linarith) σ₀ ⟨by positivity, by nlinarith⟩
    ⟨by positivity, by linarith⟩ π₀
  obtain ⟨γ, h, _, _⟩ := (h.and (eventually_small (p.ε / 9))).exists
  filter_upwards [h, eventually_small γ] with δ sounds small a b s Z t U cU ha hb
  have ⟨δ₀, _⟩ := small
  choose hb sub D s' dD plain is using hb
  have near {D s a} (d : Degrees S j (fun _ => δ) D) (h : Plain δ δ a s) : Kind.Near S j γ δ 1 (degree 0 a) ⟨D, s⟩ :=
    ⟨d.mono (by simpa), h.near fun i => by fin_cases i <;> simp [degree]⟩
  have one : Degrees S j (fun _ => δ) 1 := Degrees.one.mono fun _ => δ₀.le
  have make (a : Bool → ℝ) (l : ∀ i, a i ∈ Set.Icc 0 (K + 1)) : ∃ s, Plain δ δ (fun i => a (i = 1)) s := by
    obtain ⟨L, o, h⟩ := exists_plain (by positivity : 0 < δ / (K + 1))
    exact (h (K + 1) (by positivity) δ δ₀ _ fun _ => l _).imp fun _ h => h.1.mono (by rw [div_mul_cancel₀ _ (by positivity)]; exact div_le_self δ₀.le o)
  choose half plain₁ using fun i => make (halfFrameDegree p.σ i) (by grind [halfFrameDegree])
  obtain ⟨huge, plain₂⟩ := make (fun _ => K) (by grind)
  obtain ⟨z, h, z₀, z₁⟩ := (sounds.and (eventually_small γ)).exists
  obtain ⟨y, y₀, _⟩ := bases z z₀ z z₀
  obtain ⟨seed, plain₃, -, h⟩ := h y y₀
  let b' (k : Option (Fin n)) := k.elim 0 b
  let pad (k : Option (Fin n)) : Kind E := k.elim ⟨1, 0⟩ fun k => ⟨D k, s' k⟩
  let Z' (k : Option (Fin n)) := k.elim 1 Z
  have mem : ∀ k i, b' k i ∈ Set.Icc 0 p.B := Option.rec (fun _ => ⟨le_rfl, zero_le_one.trans ‹_›⟩) fun k i => ⟨(hb k i).1, (hb k i).2.trans lB⟩
  have near₁ : ∀ k, (pad k).Near S j γ δ 1 (degree 0 (b' k)) := Option.rec (near one (Plain.zero.mono δ₀.le)) fun k => near (dD k) (plain k)
  have near₂ : Kind.Near S j γ δ 1 (fun _ => K) ⟨1, huge⟩ := ⟨one.mono (by simpa), by simpa⟩
  have near₃ : Kind.Near S j γ δ 2 (fun _ => 2) ⟨1, half true + half false⟩ :=
    ⟨one.mono fun _ => by linarith, ((plain₁ true).add (plain₁ false)).near fun i => by fin_cases i <;> simp [halfFrameDegree, two_mul]⟩
  have isZ : ∀ k, (Z' k).Is (pad k).D (pad k).s ∧ (Z' k).sites ⊆ U := Option.rec ⟨Form.is_one, Set.empty_subset _⟩ fun k => ⟨is k, sub k⟩
  replace h {c l} (k) (m : c ∈ Set.Icc 2 (2 + K)) (i : Kind.Near S j γ δ 99 (degree c (b' k)) l) := (h _ l l 1).mono fun _ h =>
    h (fun i => by rw [degree]; grind [mem k (bif i then 1 else 0)]) i i (one.mono fun _ => ‹_›)
  have ds : Degrees S j (fun _ => γ) _ := plain₃.degrees.mono (by simp)
  obtain ⟨⟨O, κ⟩, base, size, late, h⟩ := (𝓛.eventually_isBaseAt ∅).and (𝓛.eventually_hasSize.and
    ((eventually_isEventualBaseForProducts (ε := ε) t (half true + half false) ds (by linarith)).and (eventually_all.2 fun k =>
      (h (c := 2) k (by grind) ((near₃.mul (near₁ k)).mono small (by simp [degree, add_comm]))).and
        (h (c := 2 + K) k (by grind) (((near₃.mul (near₁ k)).mul near₂).mono small fun _ => by simp only [degree]; ring))))) |>.exists
  obtain ⟨C₁, -, sized⟩ := eventually_size 𝓛
  replace size (i) := (size i).mul (sized plain₃ le_rfl i)
  obtain ⟨T, is₁, _⟩ := Form.exists_is (size 0).1 (half true) cU
  obtain ⟨T', is₂, _⟩ := Form.exists_is (𝓛 := 𝓛) (U := U ∪ T.sites) .one (half false) (by valid)
  obtain ⟨F, is₃, _⟩ := Form.exists_is (𝓛 := 𝓛) (U := U ∪ T.sites ∪ T'.sites) .one huge (by valid)
  have sound {G : Form 𝓛} {D s c a k} (h : Sound 𝓛 (p.ε * p.θ) (p.τ ^ 2) ζ π (O * 1, κ) seed (degree c a) k k) (i : G.Is D s)
      (e : D * Heights.prod S j s = O * 1 * k.D * Heights.prod S j (seed + k.s)) : Heights.Fits S j (p.τ ^ 2 / 2) ((a 0 + c) * (a 1 + c) * κ) G.whole ∧
        𝓛.Likely π fun u => (G.space u).toSample₂.BalancedAt 𝓛.Q.w (p.ε * p.θ) (p.τ ^ 2) ((a 0 + c) * (a 1 + c) * κ) := by
    rw [Sound, degree_mul, ← e, ← i.eq] at h
    exact ⟨h.1, h.2.mono fun u h => h.1 _ (i.1.reduces_space u)⟩
  have iT (k) := (is₁.mul is₂).mul (isZ k).1 (by sites [(isZ k).2])
  have h₁ (k) := sound (h k).1 (iT k) (by simp only [mul_D, mul_s, prod_add]; ac_rfl)
  have h₂ (k) := sound (h k).2 ((iT k).mul is₃ (by sites [(isZ k).2])) (by simp only [mul_D, mul_s, prod_add]; ac_rfl)
  have a₀ (k i) : a k i ∈ Set.Icc 0 p.B := ⟨(inv_pos.2 B₀).le.trans ((ha k).1 i).1, ((ha k).1 i).2.trans lB⟩
  have κ₀ : 0 < κ := base.pos
  choose R rel _ using fun k => (iT k).1.exists_rel (h₁ k).1 (by positivity) (by linarith) (by have := (mem k 0).1; have := (mem k 1).1; positivity) 0
  let 𝓔 : Early 𝓛 p n := ⟨a, s, b', Z', pad, (cond · T T'), (cond · ⟨O * Heights.prod S j seed, half true⟩ ⟨1, half false⟩), F, ⟨1, huge⟩, K, κ, R, U, cU,
    ⟨κ₀, by positivity, (div_le_iff₀' (by positivity)).1 K₂⟩, a₀, mem, ⟨rfl, rfl⟩, isZ, Bool.rec is₂ is₁, is₃,
    by dsimp only [cond]; exact ⟨by sites, by sites, by sites⟩, rel, fun k => (h₂ k).1⟩
  refine ⟨T * T', κ, (R ·), C, by sites, base.one_le.trans (by rw [mul_comm]; gcongr; nlinarith), ⟨_, _, late, near₃.2.mono (by linarith) (by linarith),
    by simpa using is₁.mul is₂⟩, fun k => ⟨(rel k).2, (rel k).4.trans (mul_le_mul_of_nonneg_right (by linarith) (iT k).1.rank_pos.le)⟩, ?_⟩
  filter_upwards [main 𝓔 t ζ₀ sounds ⟨small, ⟨σ₀, σ₁, by linarith, K₁, le_rfl⟩, Bool.rec ⟨near₃.1, (plain₁ _).mono (by linarith)⟩
      ⟨(base.isUpperBaseAt_of_isBaseAt.degrees.mul ds).mono fun _ => by linarith, (plain₁ _).mono (by linarith)⟩, near₂, near₁, fun k => ⟨near one (ha k).2, fun i => σ₂.trans ((ha k).1 i).1⟩⟩
    (fun i => (congrArg _ (is₁.mul is₂).eq).mpr (((size i).mul .one).mul (sized near₃.2 le_rfl i)))
    ((Legs.Likely.all fun k => (h₁ k).2.and (h₂ k).2).of_le (by simp)), eventually_gt_atTop 0] with Θ ⟨Q, W, Y, x, y, d, lift, x₀, y₁, long, G, bad, good⟩ _
  have ⟨_, _, _⟩ := And.intro lift.pos (And.intro (is₁.mul is₂).1.rank_pos (third_pos x₀))
  refine ⟨Q, W, Y, x, y, d, { lift with rank := lift.rank.trans (mul_le_mul_of_nonneg_right lε (show 0 ≤ κ * (T * T').rank * rk W by positivity)) }, x₀, y₁, long, G,
    by grw [bad, lε], fun u m => ?_⟩
  obtain ⟨O, v, e, l, bal, hull, later, pads⟩ := good u m
  refine ⟨O, v, e, l, bal.mono le_rfl lε (l := show 0 ≤ 4 * κ by positivity), by grw [← lε]; exact hull, fun k => ?_,
    fun k => by have := (is k).1.rank_pos; grw [← lε]; exact pads k⟩
  obtain ⟨X, κ', M, R, d, l, l', h⟩ := later k
  exact ⟨X, κ', M, R, d, l.mono lε, l'.mono lε, h.mono lε ‹_› ‹_› l.choose_spec.2.pos fun i => (a₀ k i).1⟩

end RankTwoForms.Lift.Fixed
