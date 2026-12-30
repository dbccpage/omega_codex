import Gln.GaussianModel.RankTwo.Leaf.Columns.ColumnDegree
import Gln.GaussianModel.RankTwo.Leaf.Columns.ExponentTruncation
import Gln.GaussianModel.RankTwo.Leaf.Columns.NeighbourMixing

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {X : Marked 𝓛} {M : Bool → K.Mod Unit} {B C H η ε r n n₂ k δ w a : ℝ} {t : ℚ} {s d o W : G → ℝ}

variable (T) in
structure Ready (A : G × Pt → K.Sub Unit) (M : Bool → K.Mod Unit) (s d o : G → ℝ) (r n C η k : ℝ) : Prop where
  system : T.System A r n
  tame_o : Tame o
  tame_s : Tame s
  le : n - mean T.𝒰 o ≤ C
  abs_le (g) : |d g| ≤ C
  near (g) : |avg T.V.p s g - d g| ≤ η
  mem : η ∈ Set.Ioc 0 1
  based (b : Bool) : T.Based A (fun g => r * (o g - b.toNat * s g)) (2 * η * r) (M b) (ball k)

theorem Ready.avg_le (h : T.Ready A M s d o r n C η k) (g) : |avg T.V.p s g| ≤ C + 1 := by
  linarith [h.abs_le g, h.near g, h.mem.2, abs_sub_abs_le_abs_sub (avg T.V.p s g) (d g)]

theorem Ready.slack (h : T.Ready A M s d o r n C η k) (b : Bool) :
    r * n + 2 * (2 * η * r) ≤ (mean T.𝒰 fun g => r * (o g - b.toNat * s g)) + r * (2 * C + 5) := by
  have := (mean T.𝒰).abs_le_const h.avg_le
  rw [mean_avg s h.tame_s] at this
  have : b.toNat * mean T.𝒰 s ≤ C + 1 := by cases b <;> simp <;> grind
  simp only [Weight.const_mul, Weight.map_sub]
  nlinarith [h.system.pos, h.le, h.mem.2]

theorem Ready.carry (h : T.Ready A M s d o r n C η k) (u : T.Outer t δ) (small : δ * (17 * C + 41) ≤ η) (b : Tame W)
    (l : (mean T.𝒰 fun g => |tubeExp (T.S.point T.ρ) A (M true ⊔ ball k) (M false ⊔ ball k) g / r + T.κ * s g + a - W g|) ≤ η) :
    (mean T.𝒰 fun g => |tubeExp (T.S.point t) A (M true ⊔ ball k) (M false ⊔ ball k) g / r + a - W g|) ≤ 2 * η := by
  have r₀ := h.system.pos
  have C₀ := (abs_nonneg _).trans (h.abs_le 1)
  have e g : r * (o g - true.toNat * s g) - r * (o g - false.toNat * s g) = -(r * s g) := by simp; ring
  have key := h.system.carry (h.based true).self (h.based false).self (h.slack _) (h.slack _) (by positivity) u.level (C := r * (C + 1))
    fun g => by simpa only [e, avg_neg, avg_mul, abs_neg, abs_mul, abs_of_pos r₀, mul_le_mul_iff_right₀ r₀] using h.avg_le g
  have v t := h.system.tame_exp t _ _ ((h.based true).self.1.trans (h.based false).self.1.symm)
  have := v t; have := v T.ρ; have := h.tame_s
  generalize tubeExp (T.S.point t) A (M true ⊔ ball k) (M false ⊔ ball k) = V at *
  generalize tubeExp (T.S.point T.ρ) A (M true ⊔ ball k) (M false ⊔ ball k) = V' at *
  simp only [e] at key
  refine (Weight.mono _ (g := fun g => |V g - V' g + T.κ * -(r * s g)| / |r| + |V' g / r + T.κ * s g + a - W g|) fun g => ?_).trans ?_
  · grw [← abs_div, ← abs_add_le]; exact le_of_eq (by congr 1; field_simp; ring)
  · grw [Weight.map_add, Weight.div_const, key, l, u.eq, abs_of_pos r₀]; field_simp; linarith

theorem Ready.bound {c : ℕ} {cell : Lattices.Lat → Fin c} {χ : Fin c → Bool} (h : T.Ready (T.V.tube X) M s d o r n C η k) (u : T.Outer t δ)
    (P : ∀ i, T.Probe X (M (χ i)) (cell ⁻¹' {i}) w η B ε) (m : Measurable cell) (B₀ : 0 < B) (H₀ : 0 ≤ H) (hδ : reach ε = δ)
    (s₁ : B * δ ≤ B⁻¹) (s₂ : 8 * δ * (2 * C + 5 + B) * B ≤ η) (tW : Tame W)
    (l : (mean T.𝒰 fun g => |tubeExp (T.S.point t) (T.V.tube X) (M true ⊔ ball k) (M false ⊔ ball k) g / r + a - W g|) ≤ 2 * η) :
    (mean T.𝒰 fun g => if |W g| ≤ H then (P (cell (neighbour T.V.p g))).gain g / r else -C) ≤ n - mean T.𝒰 o + η * (c * (4 * w + 8) + 13) +
      mean T.𝒰 fun g => (χ (cell (neighbour T.V.p g))).toNat * (d g + T.Δ t 1 (fun g => clip H (W g)) g) := by
  have r₀ := h.system.pos; have δ₀ := u.pos; have η₀ := h.mem.1
  have C₀ := (abs_nonneg _).trans (h.abs_le 1)
  have D₀ i := (inv_pos.2 B₀).trans_le (P i).degree.1
  have mi i := m (measurableSet_singleton i)
  obtain ⟨S₀, c₀, oA, oI, oM⟩ : ∃ S : Set Site, S.Countable ∧ (∀ z, On S (T.V.tube X z)) ∧ (∀ i z, On S ((P i).I z)) ∧ ∀ b, Lies S (M b) := by
    obtain ⟨S, k, o⟩ := exists_lies_family M
    exact ⟨_, (X.countable.union (Set.countable_iUnion fun i => (P i).Z.countable)).union k, fun z => On.inl (On.inl (T.V.on_tube X z)),
      fun i z => On.inl (On.inr (On.mono ((P i).Z.on_block z) (Set.subset_iUnion (P · |>.Z.sites) i))), fun b => Lies.mono (o b) Set.subset_union_right⟩
  obtain ⟨R, ϱ, Λ, S, aux, off, lifts⟩ := exists_common univ c₀ oI fun i => (hδ ▸ (P i).calibrated) t u
  have ϱ₀ := aux.1.pos
  have oA' z := On.compl (oA z) off.symm
  have sys := h.system.aux aux oA'
  have ord b := ((h.based b).mul h.system aux oA' (by sites [oM b]) (by sites)).self
  have e b : M b * Λ ⊔ ball k * Λ = (M b ⊔ ball k) * Λ := by have := oM b; have := aux.4; rw [sup_mul_eq]
  simp only [e] at ord
  choose M' L E wM oL tE E₀ hE term using fun i => (h.based (χ i)).exists_term (e := (P i).e) h.system (P i).rebased (P i).Z aux c₀ off oA (oI i) (oM _)
    (lifts i (mem_univ _)) (mi i) u η₀.le (D₀ i) (by grw [← (P i).le_e, (P i).degree.2, s₁]) (ord false).1
  have tg t i {M} (Z : Witness M _ _ η) := h.system.tame_gain (P i).rebased t Z (P i).e
  let E' i g := E i g / (r * ϱ) + (P i).D / r * max 0 (T.gainAt T.ρ (P i).Z (P i).e g - T.gainAt t (full (P i).Z k) (P i).e g)
  have hE' i : T.above (cell ⁻¹' {i}) (E' i) ≤ η * (4 * w + 5) := by
    have := D₀ i; have := (P i).rebased.isSystem.pos
    simp only [E', Weight.map_add, Weight.div_const, Weight.const_mul]
    grw [hE, T.above_le _ (fun _ => le_max_left ..) ((Tame.const 0).max ((tg ..).sub (tg ..))).2, (h.based _).carry_gain h.system (P i).rebased _
      (N := r * (2 * C + 5 + B)) (by positivity) (by linarith [h.slack (χ i)]) u ((inv_pos.2 B₀).trans_le (P i).le_e), ← (P i).le_e]
    calc _ = (P i).Z.length * ((P i).D * (P i).v) * (3 * η + 8 * δ * (2 * C + 5 + B) * B) + 5 * η := by field_simp; ring
      _ ≤ _ := by grw [s₂, (P i).width]; linarith
  have tV := h.system.tame_exp t _ _ ((h.based true).self.1.trans (h.based false).self.1.symm)
  have eV := funext fun g => aux.1.exp_mul t oA (fun z => On.compl (aux.3 z) off) (by sites [aux.4]) aux.5 (M true ⊔ ball k) (M false ⊔ ball k) g
    (by sites [oM true]) (by sites [oM false]) ((h.based true).self.1.trans (h.based false).self.1.symm)
  generalize tubeExp (T.S.point t) (T.V.tube X) (M true ⊔ ball k) (M false ⊔ ball k) = V at *
  have := aux.1.tame_rank
  let Z g := (r * ϱ)⁻¹ * (rankAt R g * V g) + -1 * (W g - a)
  have tZ : Tame Z := by fun_prop
  have hZ : (mean T.𝒰 fun g => |Z g|) ≤ 2 * η := by
    refine (Weight.mono _ (g := fun g => |rankAt R g * V g - ϱ * V g| / |r * ϱ| + |V g / r + a - W g|) fun g => ?_).trans ?_
    · grw [← abs_div, ← abs_add_le]; exact le_of_eq (by congr 1; simp only [Z]; field_simp; ring)
    · rwa [Weight.map_add, Weight.div_const, aux.1.mean_abs_mul V, zero_div, zero_add]
  have R₀ := u.level.pos
  obtain ⟨U, tU, side⟩ := exists_clipped (p := T.V.p) R₀ H₀ tW 1
  have pick {f : Fin c → G → ℝ} (b : ∀ i, Bdd (f i)) : Bdd fun g => f (cell (neighbour T.V.p g)) g := by
    simpa using Bdd.sum univ fun i => (b i).ite (fun g => cell (neighbour T.V.p g) = i) (.const 0)
  have key := sys.green u.level (Sum.elim M' fun b => (M b ⊔ ball k) * Λ) (Sum.elim L fun b => (M b ⊔ ball k) * Λ)
    (fun i g => ϱ * (r * (o g - (Sum.elim χ id i).toNat * s g))) (ord false).1 (Sum.forall.2 ⟨wM, (ord · |>.1)⟩) (Sum.forall.2 ⟨oL, ord⟩)
    (φ := fun g => r * ϱ * (avg T.V.p o g + (if |W g| ≤ H then (P (cell (neighbour T.V.p g))).gain g / r else -C) - η -
      (χ (cell (neighbour T.V.p g))).toNat * (d g + T.Δ t 1 (fun g => clip H (W g)) g) - T.Δ t 1 U g - |T.Δ t 1 Z g| - E' (cell (neighbour T.V.p g)) g)) ?_ ?_
  · have : (mean T.𝒰 fun g => E' (cell (neighbour T.V.p g)) g) = ∑ i, T.above (cell ⁻¹' {i}) (E' i) := by
      simp only [Weight.restrict_apply, ← Weight.map_sum]; simp [Set.indicator]
    simp only [Weight.const_mul, Weight.map_sub, Weight.map_add, mean_avg o h.tame_o, Δ, Column.mean_lap R₀ tU, this] at key
    grw [u.mean_lap tZ, hZ, sum_le_sum fun i _ => hE' i] at key
    refine le_of_mul_le_mul_left ?_ (mul_pos r₀ ϱ₀)
    simp [Δ] at key ⊢; linarith
  · have : Bdd d := ⟨C, h.abs_le⟩
    have := h.tame_o; have := tU.lap R₀ T.V.p 1; have := tZ.lap R₀ T.V.p 1; have := (tW.clip H).lap R₀ T.V.p 1
    refine (Bdd.const _).mul ((((((Bdd.add ?_ (.ite _ (pick (f := fun i g => (P i).gain g / r) fun i => (((Tame.const _).mul (tg ..)).div_const r).2) ?_)).sub ?_).sub
      ((pick fun i => .const (χ i).toNat).mul ?_)).sub ?_).sub ?_).sub
      (pick fun i => (((tE i).div_const _).add ((Tame.const _).mul ((Tame.const 0).max ((tg ..).sub (tg ..))))).2)) <;> (try unfold Δ) <;> fun_prop
  · intro g
    generalize cell (neighbour T.V.p g) = i
    obtain ⟨b, hb, side⟩ := side g (χ i)
    have f₁ : T.Δ t 1 (tubeExp (T.S.point t) (fun z => T.V.tube X z ⊔ R z) ((M b ⊔ ball k) * Λ) ((M false ⊔ ball k) * Λ)) g ≤
        r * ϱ * (b.toNat * T.Δ t 1 W g + |T.Δ t 1 Z g|) := by
      cases b
      · simp; positivity
      · have : T.Δ t 1 (W · - a) g = T.Δ t 1 W g := by simp [lap]
        unfold Δ at *
        grw [eV, ← le_abs_self, lap_linear R₀ (by fun_prop) (by fun_prop), this]; exact le_of_eq (by simp; field_simp)
    grw [Δ, side] at f₁
    have f₂ : b.toNat * avg T.V.p s g ≤ (χ i).toNat * d g + η + if |W g| ≤ H then 0 else C := by
      have := _root_.abs_le.1 (h.near g); have := _root_.abs_le.1 (h.abs_le g)
      split_ifs with q
      · rw [← hb q]; cases b <;> simp <;> linarith
      · cases b <;> cases χ i <;> simp <;> linarith
    rw [← mul_le_mul_iff_right₀ (mul_pos r₀ ϱ₀)] at f₂
    have f₃ : r * ϱ * E' i g = E i g + ϱ * (P i).D * max 0 (T.gainAt T.ρ (P i).Z (P i).e g - T.gainAt t (full (P i).Z k) (P i).e g) := by
      simp only [E']; field_simp
    have q := (mul_pos ϱ₀ (D₀ i)).le
    have f₄ := max_le_iff.1 (mul_max_of_nonneg 0 (T.gainAt T.ρ (P i).Z (P i).e g - T.gainAt t (full (P i).Z k) (P i).e g) q).ge
    have f₅ : r * ϱ * ((P i).gain g / r) = ϱ * ((P i).D * T.gainAt T.ρ (P i).Z (P i).e g) := by rw [Probe.gain, gainAt]; field_simp
    have f₆ := term i g
    simp only [pow_one, avg_mul, avg_sub, Δ] at f₆ ⊢
    split_ifs at f₂ ⊢ with q
    · cases hb q; exact ⟨.inl i, by simp only [Sum.elim_inl]; linear_combination f₆ + f₁ + f₂ - f₃ + f₄.2 + f₅⟩
    · exact ⟨.inr b, by simp only [Sum.elim_inr, rise_self, avg_const, id]; linarith [E₀ i g]⟩

theorem Outer.above_truncation_le (u : T.Outer t δ) {U μ} (m : T.Mixed U μ) (b : Tame W) (H₀ : 0 ≤ H) :
    T.above U (T.Δ t 1 fun g => clip H (W g)) ≤ (mean T.𝒰 fun g => (T.ind U g - volume.real U) * clip H (W g)) + 2 * H * (δ + μ) := by
  have h := u.above_lap m (b.clip H) (.const H) H₀ (fun _ => abs_clip_le H₀ _) (by simp)
  have k := (mean T.𝒰).abs_le_const (f := fun g => (T.ind U g - volume.real U) * clip H (W g)) (c := 1 * H) fun g => by
    rw [abs_mul]; gcongr
    · by_cases c : neighbour T.V.p g ∈ U <;> simp [ind, c, abs_of_nonneg]
    · exact abs_clip_le H₀ _
  simp only [sub_mul, Weight.map_sub, Weight.const_mul, ← above_eq] at k ⊢
  have := (le_inv_mul_iff₀ u.level.pos).2 (sub_le_iff_le_add.1 (abs_le.1 h).2)
  obtain ⟨a, b⟩ := u.inv
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 k).2 (sub_nonneg.2 a), (abs_nonneg _).trans h, u.le]

instance : ColumnsHalf := ⟨fun C w c γ γ₀ => by
  have small {f : ℝ → ℝ} {a} (p : 0 < a) (h : Continuous f := by fun_prop) (e : f 0 = 0 := by simp) : ∀ᶠ x in 𝓝[>] 0, f x ≤ a :=
    ((h.tendsto' 0 0 e).eventually_le_const p).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT one_pos, small (f := (4 * ·)) γ₀, small (f := (· * (c * (4 * w + 8) + 14))) γ₀] with η hη g₁ g₂ B B₀ H H₀
  have ev {q : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, q δ) := tendsto_reach.eventually h
  filter_upwards [ev self_mem_nhdsWithin, ev (small (f := id) one_half_pos), ev (small (f := (B * ·)) (inv_pos.2 B₀)),
    ev (small (f := (8 * · * (2 * C + 5 + B) * B)) hη.1), ev (small (f := (· * (17 * C + 41))) hη.1), ev (small (f := fun δ => 2 * H * (δ + δ)) hη.1)]
    with ε δ₀ s₀ s₁ s₂ s₃ s₄
  set δ := reach ε
  filter_upwards [eventually_mixed δ₀]
  rintro _ mix τ F K _ _ _ 𝒜 𝓛 T X r M s d n₂ rfl κ ⟨⟨n, o, tn, sized, h₁, h₀, slack⟩, le, hd, near⟩
  filter_upwards [h₁.based, h₀.based] with k b₁ b₀ W a tW l
  have h : T.Ready (T.V.tube X) M s d o r _ C η k := ⟨sized.system' tn, h₀.tame, by simpa using h₀.tame.sub h₁.tame, slack.trans le, hd, near, hη,
    by simpa using ⟨b₀, b₁⟩⟩
  have u : T.Outer (T.ρ - δ) δ := ⟨by simp, δ₀, s₀, κ.trans (le_reach δ₀)⟩
  have mixed U (m : MeasurableSet U) : T.Mixed U δ := ⟨m, integral_indicator_one (μ := volume) m ▸
    mix T.𝒰 (U.indicator 1) T.le (measurable_one.indicator m) fun Λ => by by_cases c : Λ ∈ U <;> simp [c]⟩
  replace l := h.carry u s₃ tW l
  refine ⟨onColumns_truncation (((h.system.tame_exp (T.ρ - δ) _ _ (b₁.self.1.trans b₀.self.1.symm)).div_const r).add (.const a)) tW
    (by simp [h.system.periodic u.level.outside b₁.self.1 b₀.self.1]) (by linarith), fun cell χ P m => ?_⟩
  have key := h.bound u P m B₀ H₀ rfl s₁ s₂ tW l
  have := u.above_truncation_le (mixed {Λ | χ (cell Λ)} (m (.of_discrete (s := {i | χ i})))) tW H₀
  have e g : T.ind {Λ | χ (cell Λ)} g = (χ (cell (neighbour T.V.p g))).toNat := by cases c : χ (cell (neighbour T.V.p g)) <;> simp [ind, c]
  simp only [above_eq, e, mul_add, Weight.map_add] at this key ⊢
  linarith⟩

theorem Sized.aux {Y v} (h : T.Sized Y v fun _ => n) : T.Aux (T.V.tube Y) v n (ball 0) Y.sites := ⟨h.system, Y.countable, T.V.on_tube _, by sites, .refl _⟩

theorem Typed.mul {M Y v} (h : T.Typed X r o η M) (x : T.System (T.V.tube X) r n) (y : T.Sized Y v fun _ => B) (d) (l : Lies Y.sitesᶜ M) :
    T.Typed (X.mul Y d) (r * v) o η M := by
  obtain ⟨b, a, Z, m, m₀, e, h, k, h'⟩ := h
  have oX z := On.compl (T.V.on_tube X z) d.symm
  have := y.pos
  refine ⟨b, a, Z, m, m₀, e, ?_, k, ?_⟩
  · simp only [← orderOf_tube _ 1, perm_one, Place.tube_mul, mul_comm r v, mul_assoc v, x.order_sup y.system oX (by simpa using T.V.on_tube Y)
      (Y := T.V.emb Z) (by rw [e]; sites)] at h ⊢
    grw [y.system.mean_short (by fun_prop) (x.tame_order Z m₀), h]; linarith
  · have e := y.aux.len_mul T.ρ oX (ball k) (M ⊔ ball (k + 1))
    simp only [mul_ball_eq, twist_zero] at e
    grw [length, Place.tube_mul, e, y.system.mean_mul _ (bdd_tubeLen _ _), mul_left_comm, h']; linarith

theorem Types.mul {Y v} (h : T.Types X r M s d n₂ C η) (y : T.Sized Y v fun _ => B) (e) (l : ∀ b, Lies Y.sitesᶜ (M b)) (le : n₂ + B ≤ C) :
    T.Types (X.mul Y e) (r * v) M s d (n₂ + B) C η :=
  have ⟨_, o, a, x, h₁, h₀, k⟩ := h.typed
  ⟨⟨_, o, a.add (.const B), x.mul y e, h₁.mul (x.system' a) y e (l _), h₀.mul (x.system' a) y e (l _), by simp; linarith⟩, le, h.abs_le, h.near⟩

theorem Sized.mean_exp {Y v} {L L' : K.Mod Unit} (y : T.Sized Y v fun _ => B) (d) (l : Lies Y.sitesᶜ L) (l' : Lies Y.sitesᶜ L') (w : L ≋ L') (r : ℝ) :
    (mean T.𝒰 fun g => |tubeExp (T.S.point T.ρ) (T.V.tube (X.mul Y d)) L L' g / (r * v) - tubeExp (T.S.point T.ρ) (T.V.tube X) L L' g / r|) = 0 := by
  rw [← y.system.mean_abs_mul _ ((bdd_tubeExp (T.S.point T.ρ) (T.V.tube X) w.1 w.2).div_const (r * v))]
  refine Weight.congr _ fun g => ?_
  rw [Place.tube_mul, mul_div, mul_div, mul_comm v, mul_div_mul_right _ _ y.pos.ne', ← y.system.exp_mul (Λ := ball 0) _
    (fun z => On.compl (T.V.on_tube X z) d.symm) (by simpa using T.V.on_tube Y) (by sites) (.refl _) L L' g]
  simp

end RankTwoForms.Leaf.Column.Setting
