import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.FinitelyManyKeys
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.MixedRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n N K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn]

theorem eventually_mul (t : ℝ) {y : ℝ} (z : 0 < y := by positivity) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ t * x ≤ y :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_const_mul t).tendsto 0).eventually_le_const (by simpa)))

theorem eventually_rat_mul (t : ℝ) {y : ℝ} (z : 0 < y := by positivity) : ∀ᶠ x : ℚ in 𝓝[>] 0, 0 < x ∧ t * x ≤ y :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((Rat.continuous_coe_real.const_mul t).tendsto 0).eventually_le_const (by simpa)))

variable (N K) in
def Data.Links (j : ℕ) (b : Numbers) (T l : ℚ) (k : ℕ) (𝓣 : Finset ℚ) (δ θ : ℝ) (G : Finset (Key c)) (Φ : ℚ → Tolerance n L → Prop) (cell : Set c.𝔾) (u : ℚ) (ε e δ₀ δ₁ : ℝ) : Prop :=
  ∀ {H far} {E : Middle.Scene c.toSetup X N far} {p : PolarisationData D H} {A : Covers.Setting E H b T k 𝓣 δ} {S} (h : IsRun p A S) (γ), p.j = j → A.stretch = l →
    (∀ g ∈ G, A.Keeps θ g.1 g.2.1 fun i => D.hosts.hom (QuaternionForms.move sharing (g.2.2 i))) → ∀ ⦃v : Bool → ℝ⦄ ⦃C⦄,
    (∀ a t, Φ a t → Weighs (A.input γ) (fun j => Inner.IsInner K δ₀ a E.T.𝒰 (A.cover h.window j)) v cell u a ε C t) → |v true - v false| ≤ 2 * (C * e) + δ₁

set_option maxHeartbeats 1600000 in
theorem Data.exists_links (N0 : 0 < N) (wide : N + 3 ≤ K) : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ⦃cell u ε δ₀ δ₁⦄, cell ∈ 𝓝 1 → 0 < u → 0 < ε → δ₀ ∈ Ioc 0 8⁻¹ → 0 < δ₁ → ∃ x > (0 : ℝ),
    ∀ ξ > (0 : ℝ), ∃ (T l : ℚ) (𝓣 : Finset ℚ) (J : ℕ), ∃ δ ∈ Ioc (0 : ℝ) T, T ≤ ξ ∧ (T : ℝ) ≤ 1 / 16 ∧ 1 ∈ 𝓣 ∧ (∀ t ∈ 𝓣, (2 * T : ℝ) ≤ t ∧ (t : ℝ) ≤ K) ∧
    ∀ᶠ j in atTop, ∀ Z ∈ D.bases, ∀ b : Numbers, b.K = K + d + 4 → b.T = T → b.η ≤ T → b.s = s → ∀ (k) (Φ : ℚ → Tolerance n L → Prop),
    (∀ a : ℚ, 8 * (K * x) ≤ a → ReachesTolerance N (Φ a)) → ∀ᶠ θ in 𝓝[>] 0,
    ∃ 𝓛 : Finset ℚ, ↑𝓛 ⊆ Icc (1 / 16 : ℚ) N ∧ ∃ G : Finset (Key c), G.card ≤ J ∧ (∀ g ∈ G, g.1 ∈ 𝓣 ∧ g.2.1 ∈ 𝓣 ∧ ∀ᶠ i in late, IsKey X (D.π (c.Θ.Q D.χ j)) Z θ (g.2.1 - g.1) (D.hosts.hom (g.2.2 i))) ∧
      D.Links N K j b T l k 𝓣 δ θ G (fun a t => Φ a t ∧ t.𝓛 ⊆ 𝓛) cell u ε (C * ε) δ₀ δ₁ := by
  classical
  obtain ⟨A, C, joins⟩ := Middle.joins X (blursTwice c.toSetup)
  obtain ⟨Λ, Λ0, plateau⟩ := Fine.exists_plateau X K A
  have room : (N + 3 : ℝ) ≤ K := mod_cast wide
  have N1 : (1 : ℝ) ≤ N := mod_cast N0
  refine ⟨max 1 C, ((eventually_mul 1 one_pos).and (eventually_mul (N * Summit.Transport.cost d ((d + 2) * (K + d + 4 + 8))) (y := 1 / 4))).mono
    fun s ⟨⟨_, s₁⟩, _, s₂⟩ cell u ε δ₀ δ₁ near u0 ε0 mem pos => ?_⟩
  obtain ⟨w, w0, joins⟩ := joins (τ := N + 1) (N * Λ) N0 (lt_add_one _) u0 ε0 near
  have w0' : (0 : ℝ) < w := mod_cast w0
  obtain ⟨y, ⟨y0, y₁⟩, -, y₂⟩ := ((eventually_mul N (y := 1 / 8)).and (eventually_mul N (y := w / 4))).exists
  have yN := le_mul_of_one_le_left y0.le N1
  obtain ⟨𝓥, inside, plateau⟩ := plateau δ₀ mem y y0 _ (joins.and ((eventually_rat_mul A y0).and (eventually_rat one_pos)))
  choose δ δ0 count 𝓢 rows joins using fun v : 𝓥 => (inside v v.2).2.1 δ₁ pos
  obtain ⟨z, ⟨z0, z₁⟩, z₂⟩ := ((eventually_mul 1 y0).and (eventually_all.2 fun v => (eventually_mul (5 * N) (δ0 v)).and
    ((𝓢 v).eventually_all.2 fun t m => eventually_mul 2 (Rat.cast_pos.2 (rows v m).1)))).exists
  obtain ⟨𝓞, plateau⟩ := plateau z z0
  obtain ⟨x, plateau, x₀⟩ := (plateau.and (Ioc_mem_nhdsGT (show (0 : ℝ) < K by linarith only [room, N1]))).exists
  obtain ⟨η₀, plateau, η₀0 : 0 < η₀⟩ := (plateau.and self_mem_nhdsWithin).exists
  obtain ⟨ξ₀, ξ₀0, close⟩ := exists_close K D x₀ η₀0
  refine ⟨x, x₀.1, fun ξ ξ0 => ?_⟩
  obtain ⟨T, ⟨T0, T₁⟩, ⟨-, T₂⟩, -, T₃⟩ := ((eventually_rat_mul 1 ξ0).and ((eventually_rat_mul K ξ₀0).and (eventually_rat_mul (11 * K) z0))).exists
  have T0' : (0 : ℝ) < T := mod_cast T0
  have TK : (T : ℝ) ≤ K * T := le_mul_of_one_le_left T0'.le (by linarith only [room, N1])
  have Tz : 11 * (T : ℝ) ≤ z := by linarith only [TK, T₃]
  rw [one_mul] at z₁ T₁
  let Ω := {o : 𝓥 × 𝓞 // o.2.1 ∈ Icc (o.1.1 / 2) o.1.1 ∧ 8 * (K * x) ≤ o.2.1}
  have power (o : Ω) : o.1.2.1 ∈ Icc 0 o.1.1.1 := ⟨(half_pos (inside _ o.1.1.2).1).le.trans o.2.1.1, o.2.1.2⟩
  have range (o : Ω) (t) (m : t ∈ 𝓢 o.1.1) : z + T ≤ t ∧ (t + o.1.2.1 : ℝ) ≤ K - 1 := ⟨by linarith only [((z₂ _).2 t m).2, Tz, T0'], by
    linarith only [room, show (t : ℝ) ≤ N + 1 from mod_cast (rows _ m).2, (Rat.cast_le (K := ℝ)).2 (power o).2, (inside _ o.1.1.2).2.2.2.2]⟩
  have long : ((1 + T : ℚ) : ℝ) ∈ Ioc 1 2 := by push_cast; constructor <;> linarith only [T0', Tz, z₁, yN, y₁]
  refine ⟨T, 1 + T, insert 1 (.biUnion .univ fun o : Ω => stops (1 + T) o.1.2 (𝓢 o.1.1)), ∑ o : Ω, ((𝓢 o.1.1).card + (𝓢 o.1.1).card + count o.1.1), T, ⟨T0', le_rfl⟩,
    T₁, by linarith only [Tz, z₁, yN, y₁], Finset.mem_insert_self .., (Finset.forall_mem_insert ..).2 ⟨by push_cast; constructor <;> linarith only [Tz, z₁, yN, y₁, room, N1], fun t m => ?_⟩, ?_⟩
  · simp only [stops, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at m
    obtain ⟨o, -, r, m, e⟩ := m
    obtain ⟨lo, hi⟩ := range o r m
    have a0 : (0 : ℝ) ≤ o.1.2.1 := mod_cast (power o).1
    obtain rfl | rfl | rfl := e <;> push_cast <;> constructor <;> linarith only [lo, hi, a0, Tz, T0', T₃, z₁, yN, y₁, mul_le_mul_of_nonneg_left hi T0'.le,
      mul_nonneg T0'.le a0, mul_nonneg T0'.le ((add_pos z0 T0').le.trans lo)]
  filter_upwards [close, exists_keys D long] with j close keys Z base b eK eT eη es k Φ tolerates
  filter_upwards [Ioc_mem_nhdsGT b.mem.1, eventually_mul (b.m * (3 * b.K) ^ d * (3 + d / b.T)) (half_pos z0)] with θ θ₀ θ₁
  have each (o : Ω) := ((tolerates _ o.2.2).and ((keys base (fun t m => (rows o.1.1 m).1.le) (power o).1 θ₀.1).and self_mem_nhdsWithin)).exists
  choose w₂ first keys w₂0 using each
  choose τ₂ δ₂ δ₂0 first using first
  choose K₂ η₂ η₂0 joins using fun o : Ω => joins o.1.1 _ (power o) (b.thickness d k c.M.X.tower.v).toNNReal T
    ⟨T0.le, (Rat.cast_le (K := ℝ)).1 (by push_cast; linarith only [Tz, z₁, yN, y₂, w0'])⟩ _ (w₂0 o) (τ₂ o) _ (δ₂0 o)
  choose 𝓐 𝓛 heights first using fun o => first o (K₂ o) _ (η₂0 o)
  choose F fin few spec r r0 ν ν0 joins using fun o => joins o (𝓐 o)
  choose G opens card keys using fun o => keys o (fin o) (spec o)
  refine ⟨.biUnion .univ 𝓛, fun _ m => let ⟨o, _, m⟩ := Finset.mem_biUnion.1 m; heights o m,
    .biUnion .univ G, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun o _ => (card o).trans (add_le_add le_rfl (few o))), fun g m => ?_, fun {H far E p U S} h γ ej el kept v B weighs => ?_⟩
  · obtain ⟨o, i, m⟩ := Finset.mem_biUnion.1 m
    obtain ⟨x, y, key⟩ := keys o g m
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨o, i, x⟩), Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨o, i, y⟩), key⟩
  obtain ⟨close, cover⟩ := close h ej (by linarith only [eT, TK, T₂]) (by linarith only [eη, TK, T₂]) (by linarith only [es, s₁]) eK.ge (by omega)
  obtain ⟨v₀, mv, a, ma, between, large, flat⟩ := plateau (U.cover h.window) cover
  let o : Ω := ⟨(⟨v₀, mv⟩, ⟨a, ma⟩), between, large⟩
  have Nη : N * (2 * b.η) ≤ N * y := by gcongr; linarith only [eη, Tz, z₁, T0']
  obtain ⟨W, M, built, -, blur, linked⟩ := joins o U.scene (U.input γ) fun i =>
    (close y ⟨by linarith only [eT, Tz, z₁, T0'], by linarith only [yN, y₁]⟩).isInner γ (s := A * v₀) (by push_cast; exact (flat i).2.1) Λ0.le y0.le (power o).1
      (mul_nonneg A.cast_nonneg (inside _ mv).1.le) le_rfl (by push_cast; exact (inside _ mv).2.2.1.2) (by linarith only [h.x, eT, Tz, z₁, yN, y₂, w0'])
      (by push_cast; linarith only [room, (Rat.cast_le (K := ℝ)).2 between.2, (inside _ mv).2.2.2.2]) (by rw [Numbers.range, eK, es]; linarith only [s₂, y₁, Nη]) (by linarith only [y₂, Nη])
  obtain ⟨σ, rank, weighs⟩ := weighs a _ ⟨first o, Finset.subset_biUnion_of_mem 𝓛 (Finset.mem_univ o)⟩
  replace linked := linked (h.isLinked (close z ⟨by linarith only [eT, Tz, T0'], by linarith only [z₁, yN, y₁]⟩) (flat · |>.2.2) (power o).1 T0'.le θ₀
    ((le_add_of_nonneg_right T0.le).trans el.ge) (by rw [el]; push_cast; linarith only [T₂])
    (le_trans (b := N * (5 * z)) (by gcongr; rw [Numbers.defect]; linarith only [eη, θ₁.2, Tz, T0']) (by linarith only [(z₂ o.1.1).1.2])) (eT ▸ range o) (by rw [el]; exact opens o)
    (fun g m => kept g (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, m⟩)) γ) σ rank
  replace weighs (i) := abs_le.1 <| weighs i (flat i).1 W (M i) (max 1 C * ε) (le_mul_of_one_le_left ε0.le le_sup_left) _ (r0 o) ⟨built, (blur i).1, (blur i).2.1, (blur i).2.2.1, _, ν0 o,
    fun σ s a b e j => ((blur i).2.2.2 σ s a b e j).trans (by have := r0 o; gcongr; exact le_sup_right)⟩
  refine le_of_mul_le_mul_left ?_ (r0 o)
  rw [← abs_of_pos (r0 o), ← abs_mul, abs_of_pos (r0 o), abs_le]
  constructor <;> linarith only [weighs true, weighs false, abs_le.1 linked]

end FormsAsCovers.Summit.Robustness.Whole
