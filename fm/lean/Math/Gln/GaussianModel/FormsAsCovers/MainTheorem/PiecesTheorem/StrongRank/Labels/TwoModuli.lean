import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThickRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ScaleComparison

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram RamanujanBound.Axes Filter Topology Transport Finset
open Products.Rough (HasLengths ex dm)
open Products.Rough.Remote (Agrees)
open Products (GradedSubmodules)
open Generic (reach)
local notation "Cvx" => Grand.Limit.IsConvex

theorem len_le_rank {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} [HasLengths M] (S : GradedSubmodules M) {c g o : Deg H} {s} {x : ℝ}
    (m : s ∈ Y.all.deg H g) (h : ex ⊤ (M.act (c + o) (c + g + o) s).hom.range ≤ x) :
    len (((Prime.Split.sq ⊤ S).twist o).obj (c + g)) + 0 ≤ RamanujanBound.rank (((Prime.Split.sq ⊤ S).twist o).act c (c + g) s) + x + 0 := by
  rw [add_zero, add_zero]
  refine (Prime.Split.len_sq ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + x) (Prime.Split.rank_sq (a := c + o) (b := c + g + o) (by simpa using m))).symm)
  exact (Products.Rough.ex_triangle ⊤ _ _).trans ((add_comm ..).trans_le (add_le_add (Products.Rough.ex_mono (Submodule.map_top _).ge le_rfl) h))

set_option maxHeartbeats 400000 in
theorem eventually_middle (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} [HasLengths M] (S : GradedSubmodules M)
    {l o : Deg H} {μ η : ℝ} {ν : ℝ → ℝ} {E : Y.Cx H} (p : M ⟶ Frame.rowsOf E), IsAmple (Y.all.rich H) l → (∀ δ ≥ 0, δ ≤ ν δ) →
    (∀ c, Cvx (c - l).1 → Cvx (N • l - c).1 → ex ⊤ ((⊥ : GradedSubmodules M).1 (c + o)) ≤ μ) → (∀ k ∈ Icc 1 (reach d + N + d + 2), Agrees p (k • l + o) (S.1 _) η) →
    ∃ Q : Y.Cx H, Reads l ((Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ S).twist o)) Q (N * (6 * Robustness.Ranks.weight d * η)) ∧ size l Q ≤ N * μ ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ injective Y H, s ∈ Y.all.deg H (θ • l) → (∀ δ ≥ (0 : ℝ), Cvx (δ • l - θ • l).1 → ∀ c, Cvx (c - l).1 → Cvx (N • l - (c + θ • l)).1 →
        ex ⊤ (M.act (c + o) (c + θ • l + o) s).hom.range ≤ ν δ * μ) → loss l (θ • l) s Q ≤ ν θ * (N * μ) := by
  filter_upwards [Fibres.Finer.eventually_rounding d (reach d)]
  intro N round P _ X Y H M _ S l o μ η ν E p am le size agrees
  obtain ⟨𝔸, -, same, deg, -⟩ := Products.Rough.exists_axes am
  have short (c p q) : len (((Prime.Split.sq ⊤ S).twist o).obj c) + 0 ≤ μ :=
    ((add_zero _).trans (Prime.Split.len_sq ..)).trans_le ((Products.Rough.ex_mono le_top bot_le).trans (size c p q))
  have thick {c g s x} := len_le_rank S (c := c) (g := g) (o := o) (s := s) (x := x)
  have flaws {k n : ℕ} (m : k ∈ Icc 1 (reach d + 1)) (le : n ≤ N) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 ((Prime.Split.sq ⊤ S).twist o) (k • l + n • l) ≤ 6 * Robustness.Ranks.weight d * η := by
    rw [Robustness.Hodge.koszulHomologyLength_twist]; refine Fibres.Finer.FibreRefinement.defect_le_weight_of_agrees (p := p) 𝔸 fun j i => ?_
    rw [show k • l + n • l + o + j • 𝔸.h = (k + n + j) • l + o by rw [deg]; module]; exact agrees _ (by rw [mem_Icc] at m ⊢; omega)
  generalize (Prime.Split.sq ⊤ S).twist o = V at short thick flaws
  obtain ⟨U, iff⟩ : ∃ U : Set (Y.all.Alg H), ∀ s, s ∈ U ↔ ∀ g, s ∈ Y.all.deg H g → ∀ δ ≥ (0 : ℝ), Cvx (δ • l - g).1 → ∀ c, Cvx (c - l).1 → Cvx (N • l - (c + g)).1 →
    len (V.obj (c + g)) + 0 ≤ RamanujanBound.rank (V.act c (c + g) s) + ν δ * μ + 0 := ⟨.ofPred _, fun _ => Set.mem_ofPred⟩
  replace flaws (a) (m : a ∈ insert l {a | ∃ n ∈ Icc 1 (reach d), a = n • l}) (n) (le : n ≤ N) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 V (a + n • l) ≤ 6 * Robustness.Ranks.weight d * η := by
    obtain ⟨k, small, e⟩ : ∃ k ∈ Icc 1 (reach d + 1), a = k • l := m.elim (fun e => ⟨1, by simp, e.trans (one_smul ..).symm⟩) (.imp fun _ => .imp_left (Icc_subset_Icc_right (by omega) ·))
    rw [e]; exact flaws small le
  obtain ⟨Q, all⟩ := @round ⟨⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩, Frame.moves Y H, l, am, ⟨U, ∅, ∅⟩⟩ 𝔸 same deg {a | ∃ n ∈ Icc 1 (reach d), a = n • l} V μ
    (6 * Robustness.Ranks.weight d * η) ν (by rintro _ ⟨n, m, rfl⟩; exact ⟨nsmul_mem am.nef n, Robustness.Ranks.nef_sub am.nef (mem_Icc.1 m).2⟩)
    ⟨fun _ m => m.elim, ⟨fun _ => 0, fun c m => ⟨⟨le_rfl, short c m.1 m.2⟩, fun s g δ u mem δ0 dom top => (iff s).1 u g mem δ δ0 dom.2 c m.1 top.2⟩⟩, le _, flaws⟩
  have shades : Fibres.Finer.IsNearIsoOn {a | ∃ n ∈ Icc 1 (reach d), a = n • l} V (Language.Thick.coh (𝔸 := Y.all.axes H) 0 Q) _ := all.1.1
  have reg := all.1.2
  have dom {θ : ℝ} (p : 0 ≤ θ) : Dom (Y.all.rich H) (θ • l) (θ • l) := .refl ((Y.all.rich H).nef.smul_mem p am.nef)
  refine ⟨Q, ?_, all.2.2.1, fun θ m s inj mem k => all.2.2.2 ((iff s).2 fun g n => ?_) mem m.1 m.2 (dom m.1)⟩
  · have inside : Generic.window (bare Y H) l (reach d) ⊆ {a | ∃ n ∈ Icc 1 (reach d), a = n • l} := fun _ => .imp fun _ => .imp_right (by simp)
    refine ⟨⟨_, (Fibres.Finer.IsNearIsoOn.mono inside le_rfl shades).casts, _, 𝟙 _, 𝟙 _, fun n m => ⟨⟨nofun, nofun, nofun⟩, and_self_iff.2 ?_⟩⟩, fun n m => reg _ ⟨n, m, rfl⟩⟩
    exact (isoError_eq_zero_iff.2 (IsIso.id _)).trans_le ((Frame.irreg_nonneg Q _).trans (reg _ ⟨n, m, rfl⟩))
  obtain ⟨_, t, sec, u, rfl⟩ := inj
  obtain rfl : θ • l = g := DirectSum.degree_eq_of_mem_mem (Y.all.deg H) mem n fun z => u.ne_zero (by simpa [Tests.Filtration.value_of sec] using congrArg Y.all.value z)
  exact fun δ a b c x y => thick (c := c) (g := θ • l) mem (k δ a b c x y)

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {b g k l : Deg H} {a r η ε : ℝ} {U : P → ℝ}

omit [NeZero d] in
theorem loss_factor (n : l ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) l k) {s t} (x : s ∈ Y.all.deg H g) (y : t ∈ Y.all.deg H k) (Q : Y.Cx H) :
    loss l g s Q ≤ loss l (g + k) (t * s) Q + cost d 1 * loss l (g + k) (s * t) Q := by
  grw [← loss_tw (a := -k) n (by rw [one_smul]; exact dom.neg), loss_eq_sum, loss_eq_sum, loss_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [lossAt_tw, show i • l + (g + k) + -k = i • l + g by abel]; exact lossAt_factor (by simpa) (by simpa)

set_option maxHeartbeats 800000 in
theorem HasNorm.both {𝒯} (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 < a) (nb : Cvx b.1) (r0 : 0 < r) {ω} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (η0 : 0 ≤ η) (n₀ : ℕ) (ε0 : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {Y : X.Over} {l : Deg H} {Q : Bool → Y.Cx H} {V} {m : ℝ}, letI g := r • (Tests.Space.polar H + N • b)
    0 < m → l ≠ 0 → Cvx (l.1 - U) → Cvx (l - g).1 → (∀ j, (Thick (Q j) l ∧ size l (Q j) ≤ m) ∧ Reads l V (Q j) (η * m)) →
    (∀ n ≥ n₀, ∃ z ∈ injective Y H, z ∈ Y.all.deg H ((n : ℝ)⁻¹ • (l - g)) ∧
      ∀ j, thin (injective Y H) l ((n : ℝ)⁻¹ • g) (Q j) + loss l ((n : ℝ)⁻¹ • (l - g)) z (Q j) ≤ (ω (n : ℝ)⁻¹ + N⁻¹) * m) →
    ∀ τ ∈ 𝒯 l, |τ (Q true).obj.chi - τ (Q false).obj.chi| ≤ (a * Generic.Scale.slack d * η + ε) * m := by
  filter_upwards [norm.agree a0 nb r0 lim η0 n₀ ε0] with N agree Y l Q V m m0 ne has rest each mild
  lift m to NNReal using m0.le
  have fin {a} (i : a ∈ Generic.window (bare Y H) l (reach d)) := (each true).2.1.choose_spec.1.1 i
  refine agree ⟨Y, l, fun _ => Y.Cᵐᵒᵖ, Q, fun _ => V, m, m0, ne, has, rest, (each · |>.1), mild, ⟨fun _ a i => ⟨m⁻¹ * (elen (V.obj a)).toNNReal, .of_forall fun _ => by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (fin i)]⟩, fun a b t _ => ⟨(m⁻¹ : NNReal) * Grand.ParametrisedFamilies.gauge _ (Generic.matrix V (a ·) (b ·) t).range ⊥, ?_, fun _ => tendsto_const_nhds⟩⟩,
    (each · |>.2.1), (each · |>.2.2)⟩
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_ ((Generic.erank_gauge (ModuleCat.ofHom (Generic.matrix V (a ·) (b ·) t))).ge.trans (imageLength_le_tgt _)))
  refine ne_top_of_le_ne_top ?_ (objectLength_le_of_mono (ModuleCat.biproductIsoPi (V.obj <| b ·)).inv)
  rw [objectLength_biproduct]; exact ENNReal.sum_ne_top.2 fun j _ => fin (b j).2

end FormsAsCovers.Summit.Strong
