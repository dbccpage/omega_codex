import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.LayerSizeLowerBoundSignal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.EnoughThetaFunctions

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres Products.Lat Second
open Robustness.Polytopes (Thetas)
open Real (exp exp_pos)

def cancelling {P ι : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {H} (F : Products.Lat.Frame ι X H) (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (D : ι → Deg H) :
    Submodule ℝ (ι → Transport.Test H) where
  carrier := {τ | Products.First.Cancels F ν D τ}
  zero_mem' _ _ _ p := .of_forall fun _ _ _ _ _ => abs_zero.trans_le (mul_nonneg p.le (Transport.size_nonneg ..))
  add_mem' a b h pos ε p := ((a h pos _ (half_pos p)).and (b h pos _ (half_pos p))).mono fun _ k _ _ x y =>
    (abs_add_le ..).trans ((add_le_add (k.1 x y) (k.2 x y)).trans_eq (by ring))
  smul_mem' c _ a h pos ε p := let ⟨δ, q, lt⟩ := exists_pos_mul_lt p |c|; (a h pos δ q).mono fun _ k _ _ x y =>
    (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (k x y) (abs_nonneg c)).trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right lt.le (Transport.size_nonneg ..))))

theorem nonempty_thetas (G : Given) : Nonempty (Thetas G.n) := by
  obtain ⟨T, count, h⟩ := Robustness.Polytopes.exists_thetas (Nat.le_of_succ_le G.rank)
  let γ := (Blur.Equation.mixed 1 · (Blur.Hodge.bell G.n))
  have := (count.union (Set.countable_range γ)).to_subtype
  exact (h (.span ℚ (.range ((↑) : ↥(T ∪ .range γ) → _))) inferInstance (fun x m => Submodule.subset_span ⟨⟨x, .inl m⟩, rfl⟩) ⟨Blur.Hodge.isTheta_bell, by simp, by simp⟩
    (fun i => ⟨γ i, Submodule.subset_span ⟨⟨_, .inr ⟨i, rfl⟩⟩, rfl⟩⟩) fun _ => rfl).nonempty

variable {G : Given} (Θ : Choices G → Thetas G.n) (early : ∀ C A, Θ { C with atlases := A } = Θ C)

section
include early

theorem eventually_thetas : ∀ᶠ C in choices G, ∀ φ : Σ j, (Θ C).Φ j, C.total.InChart fun p => (C.pr p).chain.G ((Θ C).γ 0) - (C.pr p).chain.G φ.2 := eventually_choices.2 fun X => by
  filter_upwards with k; filter_upwards with o; filter_upwards with N; filter_upwards with ε A; filter_upwards with S; filter_upwards with η; filter_upwards with κ K B
  obtain no | ⟨⟨some⟩⟩ := isEmpty_or_nonempty (Atlases X)
  · exact .of_forall fun _ => .of_forall fun _ above spare => no.elim ⟨_, _, above, spare⟩
  let C : Choices G := ⟨X, k, o, N, ε, A, η, κ, S, K, B, some⟩
  have := fun j => ((Θ C).finite j).to_subtype
  refine ((eventually_countable_forall.2 fun φ : Σ j, (Θ C).Φ j => X.T.eventually_inChart (sub_mem (X.T.places.chains.unit ((Θ C).γ 0)) (X.T.places.chains.unit φ.2))).filter_mono
    X.T.counted.aligned_le).mono fun one h => .of_forall fun two above spare => ?_
  rw [early C ⟨one, two, above, spare⟩]; exact h

theorem eventually_shape : ∀ᶠ C in choices G, ∀ (r : ℕ) j i, ∀ᶠ n₀ in atTop, 
    IsShape n₀ C.top (fun _ : ℕ × ℕ => C.polytope (Θ C) r j ∘ C.place i) (Nat.card ((Θ C).Φ j)) := by
  filter_upwards [eventually_thetas Θ early] with C h r j i
  have := ((Θ C).finite j).to_subtype
  filter_upwards [eventually_all.2 fun φ => ((h ⟨j, φ⟩).pull (lifting C i).hom.some).eventually] with n₀ h
  choose v e using h
  refine ⟨(Θ C).Φ j, inferInstance, ((Θ C).nonempty j).to_subtype, rfl, fun _ => (r • v ·), fun _ q => ?_⟩
  simp only [map_nsmul, nsmul_eq_mul, fun φ => congrFun (e φ) q]
  obtain ⟨φ, m, eq⟩ := (((Θ C).nonempty j).image (C.pr (C.place i q)).chain.G).csInf_mem (((Θ C).finite j).image _)
  exact ⟨⟨⟨φ, m⟩, congrArg (fun x => (r : ℝ) * (_ - x)) eq⟩, Set.forall_mem_range.2 fun φ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (csInf_le (((Θ C).finite j).image _).bddBelow ⟨_, φ.2, rfl⟩) _) r.cast_nonneg⟩

structure IsFit (C : Choices G) (k : ℝ) (Q : C.T.P → ℝ) : Prop where
  plus : IsPlus Q
  most : C.total.AtMost (C.fast + C.slow) Q (k • majorant)
  big : ∀ᶠ N : ℝ in atTop, C.total.IsBig (Q + N • (C.fast + C.slow))
  shape : ∃ m, ∀ i, ∀ᶠ n₀ in atTop, IsShape n₀ C.top (fun _ : ℕ × ℕ => Q ∘ C.place i) m

omit early in
theorem IsFit.mono {C : Choices G} {k l Q} (h : IsFit C k Q) (le : k ≤ l) : IsFit C l Q :=
  ⟨h.1, h.2.trans (.of_le (legs_chain C ▸ Robustness.Polytopes.legs_nonneg _) (smul_le_smul_of_nonneg_right le isPlus_majorant.2)), h.3, h.4⟩

theorem eventually_isFit : ∀ᶠ C : Choices G in choices G, ∀ r > (0 : ℕ), ∃ k > 0, ∀ᶠ j in atTop, IsFit C k (C.polytope (Θ C) r j) := (eventually_shape Θ early).mono fun C shape r pr => by
  have true := C.T.isShtukas C.atlases.one
  obtain ⟨⟨k, pk, most⟩, v, pv, vol⟩ := And.intro (true.le_majorant (Θ C)) (true.exists_volume (Θ C))
  refine ⟨r * k, by positivity, (vol.eventually_const_lt pv).mono fun j pos => ?_⟩
  have plus : IsPlus (C.polytope (Θ C) r j) := .smul ⟨((Θ _).isHull true.units j).convex, (Θ _).Q_nonneg _ j⟩ r.cast_nonneg
  refine ⟨plus, by rw [← legs_chain, mul_smul]; exact (most j).smul r.cast_nonneg, ?_, _, shape r j⟩
  filter_upwards [(true.tendsto_vol (C.polytope (Θ C) r j)).eventually_const_lt (u := 0) (by rw [Robustness.Polytopes.volOn_smul]; positivity), eventually_gt_atTop 0] with N l z
  have k := plus.add (.smul ⟨true.convex_legs, Robustness.Polytopes.legs_nonneg _⟩ z.le)
  rw [← legs_chain]; exact ⟨k.1, k.2, (div_pos_iff_of_pos_right (pow_pos z 2)).1 l⟩

end

theorem IsFit.add {C : Choices G} {k l : ℝ} {Q n Δ} (h : IsFit C k Q) (poly : IsPolytope Δ) (pos : 0 ≤ Δ ∘ C.total.val n)
    (most : C.total.AtMost (C.fast + C.slow) (Δ ∘ C.total.val n) (l • majorant)) : IsFit C (k + l) (Q + Δ ∘ C.total.val n) := by
  have plus : IsPlus _ := ⟨C.total.isConvex poly, pos⟩
  refine ⟨h.plus.add plus, by rw [add_smul]; exact h.most.add most, h.big.mono fun N big => ?_, ?_⟩
  · have k := IsPlus.add ⟨big.1, big.2⟩ plus
    rw [add_right_comm]; exact ⟨k.1, k.2, big.pos.trans_le (Free.vol_mono _ big.1 k.1 (le_add_of_nonneg_right pos))⟩
  obtain ⟨⟨s, ne, rfl⟩, m, shape⟩ := And.intro poly h.shape
  refine ⟨m * Nat.card s, fun i => ?_⟩
  filter_upwards [shape i, eventually_all.2 fun φ : s => (Model.InChart.pull (lifting C i).hom.some ⟨n, φ.1, rfl⟩).eventually] with n₀ shape h
  choose v e using h
  refine shape.add ⟨s, inferInstance, ne.to_subtype, rfl, fun _ => v, fun _ q => ?_⟩
  simp only [fun φ => congrFun (e φ) q]
  exact ⟨let ⟨φ, m, e⟩ := s.exists_mem_eq_sup' ne (C.total.val n (C.place i q)); ⟨⟨φ, m⟩, e.symm⟩, Set.forall_mem_range.2 fun φ => s.le_sup' (C.total.val n (C.place i q)) φ.2⟩

variable {C : Choices G} [C.HasGrids] {Q : Fin 2 → C.T.P → ℝ} {H : (convex C.Top).Convex} {A : C.FilterPositions} {𝓛 : (Fin 2 → Choices.signs) → Set (ℕ → PolarisedTester C.Top)}

structure Signals (F : C.Frame Q H) (Ψ : ∀ a, A.FarTestFamily a (𝓛 a)) (Φ : ℝ → ℝ) (g : Point) (s : ℝ) : Prop where
  full : F.frame.IsFull
  lifts (a : Choices.signs) : Products.First.HasLifts F.frame 1 (width C.dim) (bound C.dim) (weights C.dim) (second F a)
  stages : ∃ e ≤ C.dim, ∃ K, ∀ δ ∈ Set.Ioc 0 1, ∃ x : _ → F.ι → ℝ,
    Tendsto (fun n => ∑ a, x a n - filtered A.weights (fun j => meanAt (fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2) Φ (A.y₁ + j)) (2 * F.L n)) F.frame.𝒰 (𝓝 0) ∧ ∀ a, ∃ E : Bool → Stage F.frame,
      letI ν := second F (a 0); letI τ := F.τ₂ (Ψ a) (Ψ a).plain
      (∀ σ, Products.First.IsCone (E σ) e K δ ∧ Products.IsWellBehaved ν (E σ) (F.t₂ (Ψ a)) ∧ Stage.Sub.size (⊤ : (E σ).Sub) g ≤ s) ∧
        ∀ g n, Products.signal ν (E true) τ g n - Products.signal ν (E false) τ g n = x a n

set_option maxHeartbeats 3200000 in
theorem exists_signals_of : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], C.IsUncorrelated → ∃ Φ : ℝ → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ A : C.FilterPositions,
    ∃ 𝓛 : _ → _, (∀ a, A.Enough a (𝓛 a)) ∧ ∀ k > 0, ∀ g, ∃ s, ∀ Q₁, IsFit C k Q₁ → ∃ r₁, ∀ Q : Fin 2 → _, Q 1 = Q₁ → IsFit C k (Q 0) →
      ∀ (Ψ : ∀ a, A.FarTestFamily a (𝓛 a)) p (𝒰 : Filter ℕ) [𝒰.NeBot], 𝒰 ≤ periodic C.S → ∀ᶠ H in polars C.Top, C.top.IsBig H.1 →
        ∃ F : C.Frame Q H, F.frame.r₁ = r₁ ∧ F.pad = p ∧ Tendsto F.L F.frame.𝒰 𝒰 ∧ Signals F Ψ Φ g s := by
  filter_upwards [eventually_ready G] with C ready _ null
  obtain ⟨Φ, μ, κ, pκ, h₁, h₂, h₃, close, mean⟩ := ready.exists_mean
  refine ⟨Φ, h₁, h₂, h₃, fun A => ?_⟩
  obtain ⟨S⟩ : Nonempty (Support A) := inferInstance
  refine ⟨_, ready.enough S null, fun k pk w => ?_⟩
  obtain ⟨B, pB, edge⟩ := ready.exists_edge S
  choose V edge dom using edge
  obtain ⟨c, fits, layer⟩ := ((ready.eventually_fits pk pB).and (ready.eventually_layer S)).exists
  obtain ⟨m, pm, em⟩ : ∃ m > 0, (fdeg G.n : ℝ) / (∫ t, C.bandData.window (frank G.n) t) = m := ⟨_, div_pos (by simp [G.bases.two]) (C.bandData.integral_window_pos _), rfl⟩
  have pg := gain_pos (C := C); have p : 0 < gain C * m * κ := by positivity
  obtain ⟨e, low, K, s, stages⟩ := ready.exists_stages p c w
  refine ⟨s, fun Q₁ first => ?_⟩
  obtain ⟨k₁, s₁⟩ := first.shape
  refine ⟨k₁ * 8 - 1, ?_⟩
  rintro Q rfl other Ψ pad 𝒰 _ le
  have fit : ∀ i, IsFit C k (Q i) := Fin.forall_fin_two.2 ⟨other, first⟩
  obtain ⟨⟨k₀, s₀⟩, N, big⟩ := And.intro other.shape (eventually_all.2 (fit · |>.big)).exists
  have := fun a => (Ψ a).second.countable
  obtain ⟨M, lim, slow, quiet⟩ := exists_ratio S (J := Σ a, (Ψ a).second.J) le _ fun j => ((Ψ j.1).second.mem j.2).2
  filter_upwards [exists_frame C ready.charts (k := ![k₀, k₁]) (fit · |>.plus.1) (Fin.forall_fin_two.2 ⟨s₀ 0, s₁ 1⟩)
    pad ⟨B, pB, edge⟩ (le.trans inf_le_left) lim slow, quiet, layer, eventually_all.2 stages,
    eventually_all.2 fun a : Choices.signs => ready.hasLifts a, eventually_countable_forall.2 fun n => eventually_deg (C.top.isBig_chart n).1,
    eventually_countable_forall.2 fun i : ℕ × ℕ => mean (A.y₁ + i.2) (S.core i.1),
    eventually_countable_forall.2 fun L => (eventually_deg (edge L).1.1).and (eventually_deg (dom L).1)] with H frame quiet layer stages lifts chart mean mem large
  obtain ⟨F, count, same, rim, ours⟩ := frame large
  replace fits := fits (F := F) p (fit · |>.plus) (fit · |>.most) ours fun L => rim ▸ (edge L).2
  refine ⟨F, count, same, ours.lim, isFull fits ours ours.polytope big chart, (lifts · ours fits), e, low, K, fun δ o => ?_⟩
  obtain ⟨h, g, R, layer, eq⟩ := layer F p δ o
  have depth (n) := mul_nonneg o.1.le (F.pos n).2.1.le
  have eff (n) := (smul_nonneg (depth n) (S.core _).nonneg).trans (eq n).2.1.ge
  obtain ⟨D, eD⟩ : ∃ D : _ → Deg H, ∀ n, (D n).1 = (δ * F.N' n) • (S.W (F.L n) ⊔ 0) :=
    ⟨fun n => ⟨_, Submodule.smul_mem _ _ ((Submodule.add_mem_iff_right _ (mem (F.L n)).1).1 (mem _).2)⟩, fun _ => rfl⟩
  have sub (n) : (R n).1 ≤ D n := (eq n).2.1.trans_le ((smul_le_smul_of_nonneg_left (S.le _).1 (depth n)).trans (eD n).ge)
  have wall (n) : Transport.Dom (C.top.self.all.rich H) (F.frame.deg Products.First.ray n) (D n) := by
    have k := Divisors.add_mem (F.frame.two.isConvex n) (((plus_lens C 0 (F.pos n).2.1.le).add (plus_rest F n)).add ((edge (F.L n)).1.smul (mul_nonneg (sub_nonneg.2 o.2) (F.pos n).2.1.le))).1
    change IsConvex ((F.frame.deg _ n).1 + (D n).1) ∧ IsConvex ((F.frame.deg _ n).1 - (D n).1)
    rw [deg_ray, ours.round, eD, rim]
    refine And.imp (fun c => ?_) (fun c => ?_) (dom (F.L n)) <;> exact (congrArg IsConvex (by module)).mp (Divisors.add_mem k (Divisors.smul_mem (depth n) c))
  refine ⟨fun a n => filtered A.weights (fun j => plain C a (A.y₁ + j) H (twice C a 0 (R n)) / (δ * F.N' n * κ)) (2 * F.L n), ?_, fun a =>
    (stages a ours fits layer fun n => ⟨(eq n).1, eff n, (eq n).2.2⟩).imp fun E ⟨each, signal⟩ => ⟨fun σ => ⟨(each σ).1, 
      ⟨D, fun n => ⟨(eff n).trans (sub n), ?_⟩, fun ψ => ?_⟩, (each σ).2.2⟩, fun x n => ?_⟩⟩
  · obtain ⟨B, bound⟩ := A.weights.bounded
    have late (j) := (tendsto_position A.y₁ j).comp (ours.lim.mono_right (le.trans inf_le_left))
    refine (Finset.sum_const_zero (M := ℝ) ▸ tendsto_finsetSum .univ fun (j : Fin A.weights.m) _ => bdd_le_mul_tendsto_zero' B (.of_forall fun n => bound ↑(2 * F.L n) j) (close.comp (late j))).congr' ?_
    filter_upwards [eventually_all.2 fun j : Fin A.weights.m => ((late j).eventually_gt_atTop 1).and ((ours.lim.mono_right le).eventually (avoids_position (A := A) (y := A.y₁) (by simp) j (c := 3) (by norm_num)))] with n k
    simp only [filtered]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_div, mean (F.L n, _) (k j).1 (k j).2 large _ (depth n) _ (eq n).2.1, mul_div_cancel_left₀ _ (mul_pos (mul_pos o.1 (F.pos n).2.1) pκ).ne']
    exact mul_sub ..
  · have kills : Model.Over.Kills ((E σ).M n) (D n) := fun _ _ l => (each σ).2.1 n _ _ ((add_le_add_right (sub n) _).trans l)
    exact ⟨kills, wall n⟩
  · rw [show F.t₂ (Ψ a) ψ = ((Ψ a).second.c ψ.1).sum fun j c => c • F.scaled 2 ((Ψ a).second.x j).1 from funext fun n => by
      simp [Choices.Frame.t₂, Choices.Frame.scaled, Flight.test, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm (legUnit * _ * _)]]
    exact (cancelling ..).sum_mem fun j _ => Submodule.smul_mem _ _ (quiet ⟨a, j⟩ ours fun n => ⟨_, depth n, eD n⟩)
  obtain ⟨y, signal⟩ := signal (F.τ₂ (Ψ a) (Ψ a).plain) x n
  rw [signal, Choices.Frame.τ₂, (Ψ a).test_plain, em]
  simp only [Choices.Frame.scaled, FactorWithLines.basic, filtered, Option.elim, Pi.smul_apply, Finset.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum, scales, Scales.unit]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨_, _, -⟩, _⟩ := And.intro (F.pos n) o.1
  rw [← ready.plain_twist large a _ y]; field_simp [legUnit_pos.ne']

include early in
theorem exists_signals : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], C.IsUncorrelated → ∃ Φ : ℝ → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ A : C.FilterPositions,
    ∃ 𝓛 : _ → _, (∀ a, A.Enough a (𝓛 a)) ∧ ∀ r > (0 : ℕ), ∀ g, ∃ s, ∀ᶠ j in atTop, ∀ n₁ R₁, IsPolytope R₁ → R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant →
      ∃ r₁, ∀ᶠ j₂ in atTop, ∀ n R, IsPolytope R → R ∘ C.total.val n ∈ Set.Icc 0 majorant →
      ∀ (Ψ : ∀ a, A.FarTestFamily a (𝓛 a)) p (𝒰 : Filter ℕ) [𝒰.NeBot], 𝒰 ≤ periodic C.S →
      ∀ᶠ H in polars C.Top, C.top.IsBig H.1 →
        ∃ F : C.Frame ![C.polytope (Θ C) r j₂ + R ∘ C.total.val n, C.polytope (Θ C) r j + R₁ ∘ C.total.val n₁] H,
          F.frame.r₁ = r₁ ∧ F.pad = p ∧ Tendsto F.L F.frame.𝒰 𝒰 ∧ Signals F Ψ Φ g s := by
  filter_upwards [exists_signals_of, eventually_isFit Θ early] with C h fit _ null
  refine (h null).imp fun Φ ⟨a, b, c, h⟩ => ⟨a, b, c, fun A => (h A).imp fun 𝓛 => .imp_right fun h r p g => ?_⟩
  obtain ⟨k, pos, fit⟩ := fit r p
  have more {Q n R} (x : IsFit C k Q) (poly : IsPolytope R) (m : R ∘ C.total.val n ∈ Set.Icc 0 majorant) :=
    x.add (l := 1) poly m.1 (.of_le (legs_chain C ▸ Robustness.Polytopes.legs_nonneg _) (m.2.trans (one_smul ..).ge))
  exact (h (k + 1) (by positivity) g).imp fun s h => fit.mono fun j x _ _ poly m => (h _ (more x poly m)).imp fun _ h => fit.mono fun j₂ y n R poly m => h ![_, _] rfl (more y poly m)

end FormsAsCovers.Summit.Near.Top
