import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SheetShortLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle.Input.Sheet
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Submodule Topology FormsAsCovers.Summit.Robustness.Join
open FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od emb)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N ν : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T t a w τ e₀ : ℚ} {m K B δ : ℝ≥0} {D : Input E T m} {b b' : E.β} {S : D.Sheet}
  {M : Formal (Robustness.Bridge.Terms E.f) S.k} {x : Row (Robustness.Bridge.Terms E.f) S.k M.Ω}
set_option maxHeartbeats 1000000

theorem len_copies {I : Type} {R V W : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (W q)] [∀ q, Module (R q) (W q)]
    (T : Robustness.Bridge.Limit R) (ν : ℕ) (A : ∀ q, Submodule (R q) (V q)) (B : ∀ q, Submodule (R q) (W q)) :
    T.len (fun q => (Submodule.pi .univ fun _ : Fin ν => A q).prod (B q)) (fun _ => ⊥) = ν * T.len A (fun _ => ⊥) + T.len B fun _ => ⊥ := by
  simpa [Module.End.one_eq_id, LinearMap.prodMap_map_prod, show ∀ q, (LinearMap.id : Module.End (R q) (V q)).compLeft (Fin ν) = .id from fun _ => rfl] using
    (len_box T ν 1 1 A (fun _ => ⊥) B fun _ => ⊥).1

section
variable {I : Type} {R V W : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (W q)] [∀ q, Module (R q) (W q)]
  (T : Robustness.Bridge.Limit R) {U U' top bot : ∀ q, Submodule (R q) (V q)} {A Z row row' G K : ∀ q, Submodule (R q) (W q)} {S S' : ∀ q, Submodule (R q) ((Fin ν → V q) × W q)}
local notation "𝛑" U:max => Submodule.pi Set.univ fun _ : Fin ν => U

theorem len_restrict (row : ∀ q, Submodule (R q) (W q)) (S S' : ∀ q, Submodule (R q) ((Fin ν → V q) × W q)) (f : ∀ q, Module.End (R q) ((Fin ν → V q) × W q)) (null : T.len U U' = 0) :
    T.len (fun q => ((𝛑 (U q)).prod (row q) ⊓ S q).map (f q)) S' ≤ T.len (fun q => ((𝛑 (U' q)).prod (row q) ⊓ S q).map (f q)) S' := by
  refine le_trans ?_ (show ν * T.len U U' + _ ≤ _ by rw [null, mul_zero, zero_add])
  simp only [Limit.len, ← ultralimit_add₂, ← ultralimit_const_mul (ENNReal.natCast_ne_top ν)]
  exact ultralimit_mono₂ fun q => ((T.ℓ q).triangle ..).trans (add_le_add (((T.ℓ q).map_le ..).trans (((T.ℓ q).inf_inf ..).trans (by simp))) le_rfl)

theorem len_graph_le {δ} (h : ∀ᶠ q in T.𝒰, Relates (T.ℓ q) (S q) (𝛑 (top q)) (𝛑 (bot q)) (A q) (Z q) δ)
    (mono : ∀ q, (𝛑 (U q)).prod (row q) ⊓ S q ≤ (𝛑 (U' q)).prod (row' q) ⊓ S' q) (single : T.len (fun q => S' q ⊓ comap (.fst ..) ⊥) (fun _ => ⊥) = 0) (sub : T.len U top = 0)
    (inside : T.len A row = 0) : T.len (fun q => (𝛑 (U' q)).prod (row' q) ⊓ S' q) (fun q => (𝛑 (U q)).prod (row q) ⊓ S q) ≤ ν * T.len U' U + δ := by
  refine le_trans ?_ (show ν * T.len U' U + (ν * T.len U top + ulim T.𝒰 (fun _ => δ) + T.len A row) + T.len (fun q => S' q ⊓ comap (.fst ..) ⊥) (fun _ => ⊥) ≤ _ by
    rw [sub, inside, single]; simp)
  simp only [Limit.len, ← ultralimit_add₂, ← ultralimit_const_mul (ENNReal.natCast_ne_top ν)]
  refine ultralimit_mono (h.mono fun q h => gauge_step (Y := comap (.fst ..) (((𝛑 (U q)).prod (row q) ⊓ S q).map (.fst ..))) ?_ (fun v ⟨m, w, i, e⟩ => ?_) ((T.ℓ q).anti_right bot_le))
  · exact le_trans (gauge_image (.fst (R q) (Fin ν → V q) (W q)) (A' := 𝛑 (U' q)) (fun _ m => m.1.1) inf_le_right)
      (((T.ℓ q).triangle _ (𝛑 (U q)) _).trans ((add_le_add le_rfl h.total).trans (by simp)))
  exact mem_sup.2 ⟨v - w, ⟨sub_mem m.2 (mono q i).2, sub_eq_zero.2 e.symm⟩, w, i, by simp⟩

theorem eventually_relation_length_bound [∀ q, RamanujanBound.BigLength (R q)] [∀ q, Gauged (R q)] {η : ℝ≥0} (h : ∀ᶠ q in T.𝒰, Relates (T.ℓ q) (S q) (𝛑 (top q)) (𝛑 (bot q)) (A q) (Z q) δ) (lt : δ < η)
    (near : T.len U top = 0 ∧ ν * T.len top (fun q => U q ⊔ bot q) ≤ δ) (cut : U' ≤ U) (null : T.len U U' = 0) (inside : T.len A row = 0) (into : T.len A G ≤ ↑(η / 2))
    (onto : T.len G (fun q => A q ⊔ K q) ≤ ↑(η / 2)) (low : T.len (fun q => K q ⊓ A q) Z ≤ ↑(η / 2)) (high : T.len (fun q => G q ⊓ Z q) K ≤ ↑(η / 2)) (le : K ≤ G)
    (single : T.len (fun q => S q ⊓ comap (.fst ..) ⊥) (fun _ => ⊥) = 0) (gauge : ∀ q, T.ℓ q = Gauged.gauge := by exact Scene.gauge _) :
    ∀ᶠ q in T.𝒰, Compare.IsNearIsoToQuotients ((𝛑 (U' q)).prod (G q)) ((𝛑 (U q)).prod (row q) ⊓ S q) (fun k => (cond k (𝛑 (U' q) ⊓ 𝛑 (bot q)) (𝛑 (U' q))).prod (cond k (G q) (K q))) (12 * η) := by
  have pos := pos_of_gt lt
  have half {f} (l : ulim T.𝒰 f ≤ ↑(η / 2)) : ∀ᶠ q in T.𝒰, f q ≤ η := (tendsto_ultralimit₂ ..).eventually_le_const (l.trans_lt (ENNReal.coe_lt_coe.2 (half_lt_self pos)))
  have copies {A B : ∀ q, Submodule (R q) (V q)} (l : ν * T.len A B ≤ δ) : ∀ᶠ q in T.𝒰, T.ℓ q (𝛑 (A q)) (𝛑 (B q)) ≤ η := by
    simpa using (tendsto_ultralimit₂ ..).eventually_le_const (((ultralimit_const_mul (ENNReal.natCast_ne_top ν)).trans_le l).trans_lt (ENNReal.coe_lt_coe.2 lt))
  filter_upwards [h, copies (A := U) (B := top) (by simp [near.1]), copies near.2, copies (A := U) (B := U') (by simp [null]), half (inside.trans_le bot_le), half into, half onto, half low,
    half high, half (single.trans_le bot_le)] with q h a b c d e f g i o
  exact Relates.hasFormalLengths_prod ⟨h.1.trans (mod_cast lt.le), h.2.trans (mod_cast lt.le), h.3.trans (mod_cast lt.le), h.4.trans (mod_cast lt.le)⟩ (fam_eq'.trans (gauge q).symm) a
    (((T.ℓ q).anti_right fun v m => by
      choose x p y r e using fun i => mem_sup.1 (m i trivial)
      exact mem_sup.2 ⟨x, fun i _ => p i, y, fun i _ => r i, funext e⟩).trans b) c (((T.ℓ q).eq_zero (pi_mono fun _ _ => cut q)).trans_le bot_le) d e f g i (le q) o
end

theorem len_zone {I : Type} {R V : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] (T : Robustness.Bridge.Limit R)
    (ψ : (X.self.Fn →+* X.self.Fn) → ∀ q, X.self.Fn × X.self.Fn →+* Module.End (R q) (V q)) (eq : ∀ J K q u, ψ (J.comp K) q u = ψ J q (K u.1, K u.2)) (U W : ∀ q, Submodule (R q) (V q))
    (full : ∀ J : Site ↪ Site, Set.range J ⊆ zone → ∀ q k, letI f := ψ (QuaternionForms.moveHom J) q (emb X.self.C _ k, emb X.self.C _ k); U q ≤ (U q).comap f ∧ W q ≤ (W q).comap f) (a) (b : I → _) :
    letI ℓ J := T.len (fun q => (U q).map (ψ J q a)) fun q => W q ⊔ (ψ J q (b q)).range; ℓ (od.comp ev) ≤ ℓ (((ev.comp ev).comp ev).comp ev) := ultralimit_mono₂ fun q => by
  obtain ⟨J, on, sites⟩ := exists_zone X.self.Fn
  rw [show od.comp ev = (QuaternionForms.moveHom J).comp od from RingHom.ext (sites · |>.2.symm), show ((ev.comp ev).comp ev).comp ev = (QuaternionForms.moveHom J).comp ev from RingHom.ext (sites · |>.1.symm)]
  simp only [eq]; exact gauge_odd (T.ℓ q) (full J on q · |>.1) (full J on q · |>.2) a (b q)

theorem ev_four {F : Type} [OpField F] : ∃ J : Site ↪ Site, Set.range J ⊆ zone ∧ ((ev.comp ev).comp ev).comp (ev (F := F)) = QuaternionForms.moveHom J :=
  ⟨even.trans (even.trans (even.trans even)), Set.range_subset_iff.2 fun s => .inr ⟨_, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    RingHom.ext fun _ => by simp only [QuaternionForms.moveHom_apply, ← Variety.move_move']; rfl⟩

variable (c m K w τ δ B e₀) in
structure IsStep : Prop where
  pos : 0 < e₀ ∧ 0 < δ
  small : e₀ ≤ w ∧ e₀ ≤ 1
  bound : (m : ℝ) * (K + c.M.X.tower.v) * (τ + 1 : ℝ) ^ (2 * frank n - 2) < B
  cheap : 16 * (e₀ : ℝ) * B ≤ δ ∧ (e₀ : ℝ) * ((K : ℝ) * (τ : ℝ) ^ (2 * frank n - 2 : ℕ)) ≤ δ
  step : ∀ t ∈ Icc (0 : ℝ) τ, ∀ s ∈ Icc 0 t, t - s ≤ e₀ → (m : ℝ) * (K + c.M.X.tower.v) * (t ^ (2 * frank n - 2) - s ^ (2 * frank n - 2)) ≤ δ

variable (c m K τ) in
theorem eventually_isStep (w0 : 0 < w) (δ0 : 0 < δ) : ∃ B, ∀ᶠ e₀ in 𝓝[>] 0, IsStep c w τ e₀ m K B δ := by
  obtain ⟨B, lt⟩ := exists_nat_gt (m * (K + c.M.X.tower.v) * (τ + 1 : ℝ) ^ (2 * frank n - 2))
  have lim := Rat.continuous_coe_real.tendsto 0
  refine ⟨B, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [eventually_le_nhds w0, eventually_le_nhds one_pos, ((lim.const_mul 16).mul_const (B : ℝ)).eventually_le_const (u := (δ : ℝ)) (by simpa),
    (lim.mul_const ((K : ℝ) * (τ : ℝ) ^ (2 * frank n - 2 : ℕ))).eventually_le_const (u := (δ : ℝ)) (by simpa), eventually_step (2 * frank n - 2) (m * (K + c.M.X.tower.v)) τ (NNReal.coe_pos.2 δ0)]
    with e p q r s t z using ⟨⟨z, δ0⟩, ⟨p, q⟩, lt, ⟨r, s⟩, t⟩

theorem base_mem {q z} (t : ℚ) (m : z ∈ (E.L q).𝒜 (E.base b' q - E.base b q)) : z ∈ (E.L q).𝒜 (degree E.ω E.base t b' q - degree E.ω E.base t b q) := by
  rwa [add_sub_add_left_eq_sub]

theorem len_top (t b) : E.T.len (S.top ⟨0, {x}, ∅⟩ t b) (fun _ => ⊥) ≤ S.growth x b t := by
  rw [growth, gap_eq E.gauge, E.T.len_lim]
  exact ultralimit_mono₂ fun q => (congrArg (E.T.ℓ q · ⊥) ((S.carrier q).top_one (E.ω q) (E.base b q) x t)).ge.trans (((E.T.ℓ q).map_bot ..).trans_le ((E.T.ℓ q).anti_right bot_le))

theorem pair_eq (J q u) : S.pair M ν J q u = S.both M q ν (J u.1) (J u.2) := rfl

theorem IsStep.commutator {g t'} (k : IsStep c w τ e₀ m K B δ) (W : Frac E.Z E.Q E.f g e₀ (t' - t)) (mem : t' ∈ Icc 0 τ) :
    E.T.G ((D.ambient b).im (ev (ev (E.terms.limit (W.s * W.r - W.r * W.s)))) ((D.ambient b).Γ (t - W.e))) ⊥ ≤ δ := by
  obtain ⟨⟨e₁, e₂⟩, e₃, t₁, t₂⟩ : ((0 : ℝ) < W.e ∧ (W.e : ℝ) ≤ e₀) ∧ (e₀ : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ t' ∧ (t' : ℝ) ≤ τ := mod_cast And.intro W.mem (And.intro k.small.2 mem)
  have v := c.M.X.tower.v_pos
  rw [map_sub E.terms.limit, map_mul E.terms.limit, map_mul E.terms.limit]
  refine (commutator_le _ _ W.den.1.1 W.num.1.1 ((Apart.of_fixed (Far.Halves.Kept.smul_power c · ((t' - t) • c.γ 0))).commute.symm.mul_right W.comm) _).trans
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal (q := 16 * e₀) ((mul_le_mul_of_nonneg_left W.near zero_le_two).trans (by linarith only [e₁, e₂]))) (d := .ofReal B) ?_).trans
      ((ENNReal.ofReal_mul' B.2).ge.trans (ENNReal.ofReal_le_coe.2 k.cheap.1)))
  rw [show W.e + (t' - t + W.e) + (t - W.e) = t' + W.e by ring, len_ambient (add_nonneg mem.1 W.mem.1.le), Rat.cast_add]
  refine ENNReal.ofReal_le_ofReal (k.bound.le.trans' ?_)
  gcongr; exacts [D.small b, le_add_of_nonneg_left K.2, e₂.trans e₃]

namespace IsShort
variable (h : S.IsShort M ν a w τ δ K x) (k : IsStep c w τ e₀ m K B δ) (a0 : 0 ≤ a) (built : S.IsBuilt)
include h k a0

theorem exists_growth : ∃ κ ≤ K, ∀ b, ∀ t ∈ Icc (w + a) τ, (t - a : ℝ) ∈ Icc 0 (t : ℝ) ∧ ν * S.growth x b t = .ofReal (D.rank b * κ * (t - a) ^ (2 * frank n - 2)) := by
  obtain ⟨κ, le, deg, -, h⟩ := h.out
  refine ⟨κ, le, fun b t m => ⟨⟨mod_cast by linarith [m.1, k.pos.1, k.small.1], sub_le_self _ (mod_cast a0)⟩, ?_⟩⟩
  rw [growth, deg, (h b (t - a) ⟨by linarith [m.1], by linarith [m.2]⟩).1, ENNReal.ofReal_mul (by positivity), mul_comm (κ : ℝ≥0∞)]; simp

theorem bounded (mem : t ∈ Icc (w + a) τ) (b) : ∀ᶠ q in E.T.𝒰, E.T.ℓ q (S.box M ν x t b q) ⊥ ≤ B := by
  obtain ⟨κ, le, h⟩ := h.exists_growth k a0
  obtain ⟨⟨z, l⟩, h⟩ := h b t mem
  have := c.M.X.tower.v_pos; have t0 := z.trans l
  have high : (t : ℝ) ≤ τ + 1 := le_add_of_le_of_nonneg (Rat.cast_le.2 mem.2) zero_le_one
  refine (tendsto_ultralimit₂ ..).eventually_le_const (((len_copies E.T ν ..).trans_le (add_le_add ((mul_le_mul' le_rfl (len_top t b)).trans_eq h) (len_row (mod_cast t0)).le)).trans_lt ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_coe_iff (by positivity)]
  refine k.bound.trans_le' ?_
  rw [mul_add, add_mul]; gcongr; exacts [D.small b, l.trans high, D.small b]

include built in
theorem onto (mem : t ∈ Icc (w + w + a) τ) {e r r'} (small : e ∈ Set.Ioc 0 e₀) (good : r ∈ E.terms.good.sec e ∧ r' ∈ E.terms.good.sec e)
    (unit : IsUnit (E.terms.limit r) ∧ IsUnit (E.terms.limit r')) :
    E.T.len (S.box M ν x t b) (fun q => (S.box M ν x (t - e) b q).map (S.terms M ν r' r q)) ≤ δ + δ := by
  obtain ⟨κ, le, h⟩ := h.exists_growth k a0
  obtain ⟨⟨⟨z, l⟩, p⟩, ⟨z', l'⟩, q⟩ := And.intro (h b t ⟨by linarith [mem.1, k.pos.1, k.small.1], mem.2⟩) (h b (t - e) ⟨by linarith [mem.1, small.2, k.small.1], by linarith [mem.2, small.1]⟩)
  have v := c.M.X.tower.v_pos; have high := Rat.cast_le (K := ℝ) |>.2 mem.2
  obtain ⟨e₁, e₂⟩ : (0 : ℝ) < e ∧ (e : ℝ) ≤ e₀ := mod_cast small
  have key {y s u : ℝ} (y0 : 0 ≤ y) (le : y ≤ K + c.M.X.tower.v) (s0 : 0 ≤ s) (eq : u - s = e) (hi : u ≤ τ) :
      ENNReal.ofReal (D.rank b * y * u ^ (2 * frank n - 2)) - .ofReal (D.rank b * y * s ^ (2 * frank n - 2)) ≤ δ := by
    have su : s ≤ u := by linarith only [eq, e₁]
    rw [← ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_le_coe, ← mul_sub]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (NNReal.coe_le_coe.2 (D.small b)) le y0 m.2) (sub_nonneg.2 (pow_le_pow_left₀ s0 su _))).trans
      (k.step u ⟨s0.trans su, hi⟩ s ⟨s0, su⟩ (eq.trans_le e₂))
  refine (built.box_onto ((sub_sub_cancel t e).symm ▸ good) unit).trans ?_
  rw [ENNReal.mul_sub fun _ _ => ENNReal.natCast_ne_top ν, p, q, len_row (mod_cast z.trans l), len_row (mod_cast z'.trans l')]
  exact add_le_add (key κ.2 (le_add_of_le_of_nonneg le v.le) z' (by push_cast; ring) (l.trans high)) (key v.le (le_add_of_nonneg_left K.2) (z'.trans l') (by push_cast; ring) high)

theorem mul_length_top_le (mem : t ∈ Icc (w + a) τ) (rank : (D.rank b' : ℝ) ≤ D.rank b + e₀) (one : ∀ q, ∃ z ∈ (E.L q).𝒜 (E.base b' q - E.base b q), (E.ρ q).val z = 1) :
    ν * E.T.len (S.top ⟨0, {x}, ∅⟩ t b') (S.top ⟨0, {x}, ∅⟩ t b) ≤ δ := by
  obtain ⟨κ, le, h⟩ := h.exists_growth k a0
  obtain ⟨⟨z, l⟩, eq⟩ := h b t mem
  have sum : E.T.len (S.top ⟨0, {x}, ∅⟩ t b') (S.top ⟨0, {x}, ∅⟩ t b) + S.growth x b t ≤ S.growth x b' t := by
    simp only [growth, gap_eq E.gauge, E.T.len_lim, Limit.len, ← ultralimit_add₂]
    refine ultralimit_mono₂ fun q => ?_
    obtain ⟨z, i, e⟩ := one q
    refine (add_le_add ((congrArg₂ (E.T.ℓ q · ·) ((S.carrier q).top_one (E.ω q) (E.base b' q) x t) ((S.carrier q).top_one (E.ω q) (E.base b q) x t)).ge.trans
      ((E.T.ℓ q).map_le ..)) le_rfl).trans_eq ((E.T.ℓ q).add_of_le (fun v m => ?_) bot_le)
    exact Set.mem_of_eq_of_mem (funext fun i => (DFunLike.congr_fun ((congrArg ((D.times q).act odd) e).trans (map_one _)) (v i)).symm)
      (((S.carrier q).lat x.src).stable (base_mem (t - x.deg) i) m)
  refine ENNReal.le_of_add_le_add_right (eq.trans_ne ENNReal.ofReal_ne_top) (((mul_add ..).ge.trans (mul_le_mul' le_rfl sum)).trans ?_)
  rw [eq, (h b' t mem).2, ← ENNReal.ofReal_coe_nnreal (p := δ), ← ENNReal.ofReal_add δ.coe_nonneg (by positivity)]
  have := k.pos.1
  refine ENNReal.ofReal_le_ofReal (le_trans (b := (e₀ : ℝ) * ((κ : ℝ) * (t - a : ℝ) ^ (2 * frank n - 2 : ℕ)) + (D.rank b : ℝ) * κ * (t - a : ℝ) ^ (2 * frank n - 2 : ℕ))
    (by grw [rank]; exact le_of_eq (by ring)) (add_le_add (k.cheap.2.trans' ?_) le_rfl))
  gcongr; exact l.trans (Rat.cast_le.2 mem.2)

omit k a0 in
theorem near (mem : t ∈ Icc w τ) (b) : E.T.len (S.top ⟨0, {x}, ∅⟩ (t + a) b) (S.top M (t + a) b) = 0 ∧
    ν * E.T.len (S.top M (t + a) b) (fun q => S.top ⟨0, {x}, ∅⟩ (t + a) b q ⊔ S.bot M (t + a) b q) ≤ δ := by
  obtain ⟨_, -, -, -, h⟩ := h.out
  simpa only [gap_eq E.gauge, E.T.len_lim, ENNReal.ofReal_coe_nnreal] using! (h b t mem).2

include built in
theorem ratios {g t'} (mem : t ∈ Icc (w + w + a) τ) (mem' : t' ∈ Icc (w + a) τ) (R : ℚ → ∀ q, Submodule (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q))
    (full : ∀ {J : Site ↪ Site}, Set.range J ⊆ zone → ∀ t q z, letI W := S.box M ν x t b q ⊓ R t q; W ≤ W.comap (S.pair M ν (QuaternionForms.moveHom J) q (emb X.self.C _ z, emb X.self.C _ z)))
    (F W : Frac E.Z E.Q E.f g e₀ (t' - t)) (close : ‖F.a - W.a‖ ≤ 2 * e₀)
    (known : E.T.len (fun q => (S.box M ν x (t - W.e) b q ⊓ (R t q).comap (S.terms M ν W.s' W.s q)).map (S.terms M ν W.r' W.r q)) (R t') ≤ δ + δ) : letI φ := S.pair M ν (od.comp ev)
    E.T.len (fun q => (S.box M ν x t b q ⊓ R t q).map (φ q (Join.letters E.f g (t' - t) F.a)))
      (fun q => S.box M ν x t' b q ⊓ R t' q ⊔ (φ q (F.error F.a (E.clock.term q.1))).range) ≤ 4 * (δ + δ) := by
  have main := F.len_le E.T W (ψ := S.pair M ν (((ev.comp ev).comp ev).comp ev)) (term := (E.clock.term ·.1)) (Λ := fun e => S.box M ν x (t - e) b) (U := S.box M ν x t b)
    (U' := S.box M ν x t' b) (S := R t) (S' := R t') (δ := δ + δ) (B := B) close E.free.relative.lattices.runs.term
  have eq (r' r q) : S.pair M ν (((ev.comp ev).comp ev).comp ev) q (Robustness.Bridge.Terms.seq E.f r' (E.clock.term q.1), Robustness.Bridge.Terms.seq E.f r (E.clock.term q.1)) =
    S.terms M ν r' r q := (pair_eq ..).trans (congrArg₂ (S.both M q ν) (by simp only [RingHom.comp_apply]) (by simp only [RingHom.comp_apply]))
  simp only [eq] at main
  replace main := main fun F => h.onto k a0 built (b := b) mem F.mem F.den ⟨F.unit, Set.mem_of_eq_of_mem (s := {x | IsUnit x}) F.moved.1 (F.unit.map _)⟩
  replace main := main (fun F => built.box_keeps (b := b) (x := x) (ν := ν) (by rw [← sub_add]; exact F.num)) known
  obtain ⟨J, on, four⟩ := ev_four (F := X.self.Fn)
  replace main := main (by rw [four]; exact box_full on t' b) (h.bounded k a0 mem' b)
    (le_add_right (by rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul' B.coe_nonneg]; exact ENNReal.ofReal_le_coe.2 k.cheap.1))
  have move := len_zone E.T (S.pair M ν) (fun _ _ _ _ => by simp only [pair_eq, RingHom.comp_apply]) (fun q => S.box M ν x t b q ⊓ R t q) (fun q => S.box M ν x t' b q ⊓ R t' q)
    (fun _ on q k => ⟨full on t q k, full on t' q k⟩) (Join.letters E.f g (t' - t) F.a) (F.error F.a <| E.clock.term ·.1)
  exact move.trans main

end IsShort

variable (S M ν x a e₀ B δ) in
structure IsRelation (j : Bool) (g : c.𝔾) (𝓐 : Finset (Op (Sht (matrices Ω) n))) (𝓣 : Finset ℚ)
    (W : ℚ → E.β → ∀ q, Submodule (E.R q) ((Fin ν → M.Ω → (S.carrier q).V) × D.V q)) : Prop where
  base {t b b' q s} : (E.S q.1).x (od (ev s)) = (E.S q.1).y (od (ev s)) → (∀ t, D.row t b q ≤ (D.row t b' q).comap (D.acts q s)) →
    (∃ z ∈ (E.L q).𝒜 (E.base b' q - E.base b q), (E.ρ q).val z = ev s) → W t b q ≤ (W t b' q).comap (S.pair M ν (od.comp ev) q (s, s))
  full (t b q k) : W t b q ≤ (W t b q).comap (S.pair M ν (od.comp ev) q (emb X.self.C _ k, emb X.self.C _ k))
  bounded : ∀ t ∈ 𝓣, ∀ b, ∀ᶠ q in E.T.𝒰, E.T.ℓ q (W t b q) ⊥ ≤ B
  near : ∀ t ∈ 𝓣, ∀ ⦃b b'⦄, (D.rank b' : ℝ) ≤ D.rank b + e₀ → W t b ≤ W t b' → (∀ q, ∃ z ∈ (E.L q).𝒜 (E.base b' q - E.base b q), (E.ρ q).val z = 1) →
    E.T.len (W t b') (W t b) ≤ δ + δ
  ratios : ∀ b, ∀ t ∈ 𝓣, ∀ t' ∈ 𝓣, ∀ F : Frac E.Z E.Q E.f g e₀ (t' - t), ∀ y ∈ 𝓐, ‖F.a - y‖ ≤ e₀ → letI φ := S.pair M ν (od.comp ev)
    E.T.len (fun q => (W t b q).map (φ q (Join.letters E.f g (t' - t) F.a))) (fun q => W t' b q ⊔ (φ q (F.error F.a (E.clock.term q.1))).range) ≤ 4 * (δ + δ)
  ties {t b η U G K} : t + a ∈ 𝓣 → δ < η → D.Shows j a t b (η / 2) G K → K ≤ G → U ≤ S.top ⟨0, {x}, ∅⟩ (t + a) b → E.T.len (S.top ⟨0, {x}, ∅⟩ (t + a) b) U = 0 →
    ∀ᶠ q in E.T.𝒰, letI U := Submodule.pi .univ fun _ : Fin ν => U q
      Compare.IsNearIsoToQuotients (U.prod (G q)) (W (t + a) b q) (fun k => (cond k (U ⊓ .pi .univ fun _ => S.bot M (t + a) b q) U).prod (cond k (G q) (K q))) (12 * η)

set_option maxHeartbeats 2400000 in
theorem Alike.exists_relation {j g η 𝓐 𝓣} (alike : S.Alike M ν j g a w τ δ K η 𝓐) (h : S.IsShort M ν a w τ δ K x) (k : IsStep c w τ e₀ m K B δ) (a0 : 0 ≤ a) (built : S.IsBuilt)
    (le : e₀ ≤ η) (sub : ∀ t ∈ 𝓣, t ∈ Icc (w + w + a) τ) : ∃ W, S.IsRelation ν a e₀ B δ M x j g 𝓐 𝓣 W := by
  have w0 := k.pos.1.trans_le k.small.1
  have wide {t} (m : t ∈ 𝓣) : t ∈ Icc (w + a) τ := ⟨by linarith only [(sub t m).1, w0], (sub t m).2⟩
  have near {t} (m : t ∈ Icc (w + a) τ) (b) := sub_add_cancel t a ▸ h.near (t := t - a) ⟨by linarith only [m.1], by linarith only [m.2, a0]⟩ b
  obtain ⟨𝓢, count, witness⟩ := exists_witnesses E.Z E.Q E.f g e₀ 𝓐
  obtain ⟨R, single, base, relates, clause⟩ := alike.relation count 𝓣 fun _ => wide
  have full {J : Site ↪ Site} (on : Set.range J ⊆ zone) (t b q z) : S.box M ν x t b q ⊓ R t b q ≤
      (S.box M ν x t b q ⊓ R t b q).comap (S.pair M ν (QuaternionForms.moveHom J) q (emb X.self.C _ z, emb X.self.C _ z)) := fun _ m =>
    ⟨box_full on t b q z m.1, base t b b q _ ((Far.Halves.Kept.lies_range J _).mono on)
      (Diagonal.True.hom_move (emb X.self.C X.self.Fn) J z ▸ (E.F q.1).plain.agree _) (row_const J z · b q) m.2⟩
  have inside {θ t} (good : θ ∈ E.terms.good.sec a) (b) : E.T.len (fun q => (D.row (t - a) b q).map (onValues E.S E.R D.V q (E.letter θ q))) (D.row t b) = 0 :=
    (D.climbs b).keeps ((sub_sub_cancel t a).symm ▸ good)
  refine ⟨fun t b q => S.box M ν x t b q ⊓ R t b q, fun {t b b' q s} same rows ⟨z, mem, e⟩ v m => ⟨⟨fun i o => ?_, rows t m.1.2⟩,
    base t b b' q _ ((Variety.lies_range_odd_oddEmbedding _).mono Set.subset_union_left) same (fun t _ i => rows t i) m.2⟩, ?_,
    fun t m b => (h.bounded k a0 (wide m) b).mono fun q => ((E.T.ℓ q).mono_left inf_le_left).trans, fun t m b b' rank mono one => ?_, fun b t m t' m' F y i close => ?_,
    fun {t b η U G Z} m lt shows le cut null => ?_⟩
  · exact Set.mem_of_eq_of_mem (congrArg (fun s => ((D.times q).x (od s)).compLeft M.Ω (v.1 i)) e.symm)
      (((S.carrier q).top (E.ω q) ⟨0, {x}, ∅⟩).stable (base_mem t mem) (m.1.1 i o))
  · rw [show od.comp ev = QuaternionForms.moveHom (even.trans odd) from RingHom.ext (Variety.move_move' _ _)]; exact full (Set.range_subset_iff.2 fun _ => .inl ⟨_, rfl⟩)
  · obtain ⟨θ, good, eq⟩ := E.free.holds.exists_good (c.Θ_mem a0)
    exact (len_graph_le E.T (relates b t m θ good eq) mono (single b' t m) (near (wide m) b).1 (inside good b)).trans
      (add_le_add (h.mul_length_top_le k a0 (wide m) rank one) ENNReal.ofReal_coe_nnreal.le)
  · obtain ⟨W, close', den, num⟩ := witness F y i close
    have small : (W.e : ℝ) ≤ e₀ := Rat.cast_le.2 W.mem.2
    have known := clause b t m t' m' W.e ⟨W.mem.1.le, W.mem.2.trans k.small.2⟩ y i (Far.Halves.Kept.fam c W.a)
      (((congrArg (‖·‖) ((map_sub (Far.Halves.Kept.fam c) W.a y).trans (congrArg (_ - UltraPower.diag _ ·) (c.Q.fixed_eq y).symm))).symm.trans
        (OpHom.rank_map ..)).trans_le (close'.trans le)) W.s W.den.1 W.s' W.den.2 W.r W.num.1 W.r' W.num.2
      ⟨W.den.1.1, W.num.1.1, W.near.trans (small.trans le)⟩ W.unit W.comm den num W.moved.1 W.moved.2
    replace known := known.trans (add_le_add ENNReal.ofReal_coe_nnreal.le (k.commutator (D := D) (b := b) W ⟨by linarith only [(sub t' m').1, w0, a0], (sub t' m').2⟩))
    have short := len_restrict E.T (D.row (t - W.e) b) (fun q => (R t b q).comap (S.terms M ν W.s' W.s q)) (R t' b) (S.terms M ν W.r' W.r)
      (near (t := t - W.e) ⟨by linarith only [(sub t m).1, W.mem.2, k.small.1], by linarith only [(sub t m).2, W.mem.1]⟩ b).1
    exact h.ratios k a0 built (sub t m) (wide m') (R · b) (full · · b) F W
      ((norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by rw [norm_sub_rev y]; linarith only [close, close'])) (short.trans known)
  obtain ⟨⟨θ, good, eq, into, onto, low⟩, high⟩ := shows
  replace relates := relates b _ m θ good eq
  replace inside := inside (t := t + a) good b
  rw [add_sub_cancel_right] at relates inside
  rw [ENNReal.ofReal_coe_nnreal] at relates
  exact eventually_relation_length_bound E.T relates lt (near (wide m) b) cut null inside into onto low high le (single b _ m)

end FormsAsCovers.Summit.Robustness.Middle.Input.Sheet
