import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.SmallSlopeNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Robustness.Hodge
open Grand.Limit (Divisors IsConvex majorant majorant_pos units)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)
open FormsAsCovers.Summit.Exact (Class modelConstantsCost point Pulls)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d m : ℕ} [NeZero d] {X : Summit.Model Q d} {H : (convex Q).Convex} {Z U : P × ℝ → ℝ} {c : ℝ}

section
variable {l : Filter I} {p q : I → Deg H} {𝒵 : I → Set (Q → ℝ)} {t : I → Test H} {a b K Δ : ℝ}

variable (X l p 𝒵 t a) in
def IsLinear : Prop := ∃ B ≥ 0, ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ i in l, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes H).Mod R⦄, Belongs (𝒵 i) E →
  |t i E.obj.chi| ≤ a * size (p i) E + B * gaugeOf (p i) θ E

theorem IsLinear.of_thin {B} (k : ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ i in l, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes H).Mod R⦄, Belongs (𝒵 i) E →
    |t i E.obj.chi| ≤ a * size (p i) E + B * thinOf (p i) θ E) : IsLinear X l p 𝒵 t a := ⟨|B|, abs_nonneg _, fun θ m => (k θ m).mono fun _ k _ _ _ _ _ e =>
  (k e).trans (add_le_add le_rfl (mul_le_mul (le_abs_self B) (le_add_of_nonneg_right (mul_nonneg m.1.le (size_nonneg ..))) (thin_nonneg ..) (abs_nonneg _)))⟩

theorem AreLinear.isLinear {N θ} (h : AreLinear X l p N 𝒵 θ a) {t : Test H} (k : ∀ F c, (∀ᶠ j in atTop, |Fibres.derive H (FormsAsCovers.Tests.Cox.const d 0) (θ j) F 0| ≤ c) → |t F| ≤ c) :
    IsLinear X l p 𝒵 (N · • t) a := h.elim fun B h => .of_thin (B := B) fun x m => (h x m).mono fun i h _ _ _ _ _ e => by
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h.1, ← le_div_iff₀' h.1]; exact k _ _ (h.2 e)

theorem IsLinear.mono (k : IsLinear X l p 𝒵 t a) (le : a ≤ b) : IsLinear X l p 𝒵 t b := k.imp fun _ => .imp_right fun k θ m => (k θ m).mono fun _ k _ _ _ _ _ e =>
  (k e).trans (add_le_add (mul_le_mul_of_nonneg_right le (size_nonneg ..)) le_rfl)

theorem IsLinear.wider (k : ∃ B ≥ 0, ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ i in l, ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (X.self.all.axes H).Mod R⦄, Belongs (𝒵 i) E →
    |t i E.obj.chi| ≤ a * size (q i) E + B * gaugeOf (p i) θ E) (one : 1 ≤ K) (dom : ∀ i, IsConvex (q i).1 ∧ Dom (X.self.all.rich H) (K • q i) (p i)) : IsLinear X l q 𝒵 t a := by
  obtain ⟨B, B0, k⟩ := k
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d K; have K0 := one_pos.trans_le one
  refine ⟨B * (cost d K * (1 + cost d 1)), by positivity, fun θ ⟨z, le⟩ => (k (θ / K) ⟨by positivity, (div_le_self z.le one).trans le⟩).mono fun i k R _ _ _ E e =>
    (k e).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left ?_ B0).trans (mul_assoc ..).ge))⟩
  have n : q i ∈ (X.self.all.rich H).nef := (dom i).1
  have := size_nonneg (q i) E
  grw [gaugeOf, thinOf, thin_le n (dom i).2, thin_le_thinOf n (θ := θ) (g := (θ / K) • p i) (((dom i).2.smul (div_pos z K0).le).congr (by rw [smul_smul]; field_simp) rfl) le,
    size_le n (dom i).2, div_le_self z.le one, gaugeOf]
  linarith only [show 0 ≤ cost d K * cost d 1 * θ * size (q i) E by positivity]

theorem IsLinear.offset {Ω W V : I → Deg H} (h : IsLinear X l (fun i => q i + Ω i) 𝒵 t a) (edge : IsLinear X l (fun i => q i + Ω i) (fun i => insert (V i).1 (𝒵 i)) t Δ)
    (a0 : 0 ≤ a) (Δ0 : 0 ≤ Δ) (one : 1 ≤ K) (small : ∀ i (g : Deg H), g.1 ∈ 𝒵 i → Dom (X.self.all.rich H) (q i) g)
    (dom : ∀ i, letI A := X.self.all.rich H; IsAmple A (q i) ∧ IsConvex (Ω i).1 ∧ Dom A (q i) (W i) ∧ Dom A (q i) (V i) ∧ Dom A (K • q i) (q i + Ω i))
    (le : ∀ i, (W i - Ω i).1 ∈ Set.Icc 0 (V i).1) : IsLinear X l q 𝒵 t (hodgeCostConstant d * (a + Δ * cost d K)) := by
  obtain ⟨⟨B, B0, h⟩, C, C0, edge⟩ := And.intro h edge
  have := zero_le_hodgeCostConstant d
  refine .wider ⟨(B + C) * (2 * hodgeCostConstant d), by positivity, fun θ m => ?_⟩ one fun i => ⟨(dom i).1.nef, (dom i).2.2.2.2⟩
  filter_upwards [h θ m, edge θ m] with i x y R _ _ _ E e
  obtain ⟨ample, nef, dW, dV, dK⟩ := dom i
  have am := ample.add nef
  obtain ⟨J, N, s, sz⟩ := exists_offset (X.self.all.cox H) nef am (le i).1 (le i).2 dW dV E
  have like {F} (k : Like (X.self.all.rich H) (q i + Ω i) (q i) F E) : Belongs (𝒵 i) F :=
    (has_iff am).1 (k.has am.nef ⟨Set.forall_mem_image.2 fun g m => by rw [Tests.Cox.form_g]; exact small i g m, nofun⟩ ((has_iff am).2 e))
  have under {F} (k : Under (X.self.all.rich H) (q i + Ω i) (hodgeCostConstant d) F E) : gaugeOf (q i + Ω i) θ F ≤ 2 * hodgeCostConstant d * gaugeOf (q i + Ω i) θ E := by
    have := m.1; have := size_nonneg (q i + Ω i) E
    have x := k.thin m.1.le (m.2.trans (by norm_num)) (.refl (by exact Divisors.smul_mem m.1.le am.nef)) (injective X.self H)
    exact x.trans (mul_le_mul_of_nonneg_right (by linarith only [k.1]) (add_nonneg (thin_nonneg ..) (by positivity)))
  grw [s.test (t := (t i ·.obj.chi)) fun _ _ _ e _ _ _ => (congrArg (t _) (funext fun g => GenericFibreTheory.Test.additive_chi g e)).trans (map_add ..), abs_add_le, x (like s.image),
    y (belongs_iff.2 ⟨(like s.kernel).1, fun g => Or.rec (fun m => (Subtype.ext m.symm : _ = g) ▸ s.kills) ((belongs_iff.1 (like s.kernel)).2 g)⟩), sz,
    s.kernel_le.size, size_le ample.nef dK, under s.image_le, under s.kernel_le]
  linarith only

theorem IsLinear.deep (k : IsLinear X l p 𝒵 t a) (good : ∀ i, IsAmple (X.self.all.rich H) (p i) ∧ AreSmall X.self (𝒵 i) ((Hecke.supportFrameCostConst d)⁻¹ • p i)) : Deep X l t 𝒵 p a := by
  obtain ⟨B, B0, k⟩ := k
  have c₁ := cost_twist_constant_pos d 1
  refine .of_linear fun ε z => ⟨B * (1 + cost d 1), fun θ m => (k (θ / 2) ⟨half_pos m.1, by linarith only [m.2]⟩).mono fun i k Y E f => ?_⟩
  have am : IsAmple (Y.all.rich H) (p i) := (good i).1
  have same : SameDegrees H H id := ⟨((convex Q).polar H).2, ample_polar (Y := Y)⟩
  let e := Covers.shift Y (.refl _)
  replace k := k (e.belongs_directImage same (Z' := 𝒵 i) (E := E) (belongs_iff.2 ⟨f.thick, fun g m => by
    obtain ⟨z, g', e, dom⟩ := (good i).2 _ m
    cases Subtype.ext e
    rw [Hecke.supportFrameCostConst] at dom
    exact (Hecke.exists_supportFrameCostConst d).choose_spec.2 am z dom ⟨f.1, f.2, f.3.1, fun _ e => f.3.2 _ (e ▸ m)⟩⟩) fun _ m => ⟨((good i).2 _ m).1, m⟩)
  grw [e.chi_directImage, gaugeOf, e.size_directImage, e.thinOf_cx_le] at k
  change |value (t i) E| ≤ a * size (p i) E + B * (thinAt (p i) (θ / 2) E + θ / 2 * size (p i) E) at k
  have := size_nonneg (p i) E; have := m.1
  grw [k, thinAt_mono am.nef (half_le_self m.1.le) (by linarith only [m.2])]
  change _ ≤ _ + _ * (thinAt (p i) θ E + θ * size (p i) E)
  linarith only [show 0 ≤ (ε + B * θ * (cost d 1 + 1 / 2)) * size (p i) E by positivity]

end

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_narrow : ∃ C > 0, ∀ K ≥ (0 : ℝ), ∀ a > 0, ∃ Δ > 0, ∀ {P Q : Type} [Divisors P] [Divisors Q] {σ : Q → P × ℝ} {Z c}, Pulls σ → IsConvex Z → IsSloped Z c →
    ∀ᶠ H in polars Q, ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {h Z' : Deg H} {N 𝒵 t}, IsSlender X σ Z c K h Z' N 𝒵 →
    (∀ p : I → Deg H, (∀ i, IsConvex ((p i).1 - (h + N i • Z').1 - N i • Z ∘ σ)) → IsLinear X l p 𝒵 t a ∧ ∀ 𝒵', IsEnd H (σ · |>.2) 𝒵 𝒵' → IsLinear X l p 𝒵' t Δ) →
      IsLinear X l (h + N · • Z') 𝒵 t (C * a) := by
  have c₀ := zero_le_hodgeCostConstant d
  refine ⟨hodgeCostConstant d * (hodgeCostConstant d * 2 + 1) + 1, by positivity, fun K K0 a a0 => ?_⟩
  have pos := cost_twist_constant_pos d (K + 1); have one : 1 ≤ K + 1 := by simpa
  refine ⟨a / cost d (K + 1) / cost d (K + 1), by positivity, fun {P Q} _ _ σ Z c s cZ ⟨c0, lip⟩ => ?_⟩
  have mid := Line.isConvex_fst (Line.isConvex_middle cZ)
  have cW : IsConvex (half Z c) := Divisors.sup_mem cZ (Divisors.add_mem mid (Line.isConvex_snd c))
  have cU (e : ℝ) : IsConvex fun x : P × ℝ => 2 * c * max (e * x.2) 0 := .const_mul (Divisors.sup_mem (Line.isConvex_snd e) (convex _).Convex.zero_mem) (by positivity)
  have mem {u} (c : IsConvex u) := Fibres.polars_mem (Tests.Space.mem_div (Y := convex Q) (s c))
  filter_upwards [mem cZ, mem cW, mem mid, mem (cU 1), mem (cU (-1))] with H mZ mW mM mU mV X I l h Z' N 𝒵 t lean good
  let A := X.self.all.rich H
  let z : Deg H := ⟨_, mZ⟩; let w : Deg H := ⟨_, mW⟩; let o : Deg H := ⟨_, mM⟩; let u : Deg H := ⟨_, mU⟩; let v : Deg H := ⟨_, mV⟩
  have N0 i := zero_le_one.trans (lean.one i)
  have nef : z ∈ A.nef ∧ w ∈ A.nef ∧ o ∈ A.nef ∧ u ∈ A.nef ∧ v ∈ A.nef ∧ K • Z' - w - z ∈ A.nef ∧ Z' - (o + u + v) ∈ A.nef :=
    ⟨s cZ, s cW, s mid, s (cU 1), s (cU (-1)), lean.round, lean.flat.congr fun y => by
      change _ = Z'.1 y - (Z _ + 2 * c * max (1 * _) 0 + 2 * c * max (-1 * _) 0)
      rw [← max_zero_add_max_neg_zero_eq_abs_self]; ring_nf⟩
  have le : (w - z).1 ∈ Set.Icc 0 u.1 ∧ (o + (1 / 2 : ℝ) • (u + v) - w).1 ∈ Set.Icc 0 v.1 :=
    have k y := half_mem c0 (lip (σ y)); ⟨⟨(k · |>.1.1), (k · |>.1.2)⟩, (k · |>.2.1), (k · |>.2.2)⟩
  have c2 := mul_nonneg zero_le_two c0
  have ends i : Has H (insert (N i • u).1 (𝒵 i)) (σ · |>.2) ∧ Has H (insert (N i • v).1 (𝒵 i)) (-(σ · |>.2)) :=
    ⟨⟨N i • u, .inl rfl, fun _ => mul_nonneg (N0 i) (mul_nonneg c2 le_sup_right), _, mul_nonneg (N0 i) c2,
      fun y => show N i * (2 * c * max (1 * (σ y).2) 0) ≤ N i * (2 * c) * max (σ y).2 0 by rw [one_mul, ← mul_assoc]⟩,
    ⟨N i • v, .inl rfl, fun _ => mul_nonneg (N0 i) (mul_nonneg c2 le_sup_right), _, mul_nonneg (N0 i) c2,
      fun y => show N i * (2 * c * max (-1 * (σ y).2) 0) ≤ N i * (2 * c) * max (-(σ y).2) 0 by rw [neg_one_mul, ← mul_assoc]⟩⟩
  have eq : z.1 = Z ∘ σ := rfl
  clear_value z w o u v
  obtain ⟨nz, nw, no, nu, nv, round, flat⟩ := nef
  have of {x y : Deg H} (m : x ∈ A.nef) (e : x = y := by module) : y ∈ A.nef := e ▸ m
  have times {x} (m : x ∈ A.nef) i := A.nef.smul_mem (N0 i) m
  have nZ : Z' ∈ A.nef := of (add_mem flat (add_mem (add_mem no nu) nv))
  have dom {g} (x : g ∈ A.nef) (y : o + u + v - g ∈ A.nef) i : Dom A (h + N i • Z') (N i • g) := .of_nef (times x i) (of (add_mem lean.ample.nef (times (add_mem flat y) i)))
  obtain ⟨deep, edge⟩ := good (fun i => h + N i • Z' + N i • w + N i • z) fun i => eq ▸ (of (times nw i) : h + N i • Z' + N i • w + N i • z - (h + N i • Z') - N i • z ∈ A.nef)
  have am i := lean.ample.add (times nZ i)
  have far i : K • (h + N i • Z') - N i • w - N i • z ∈ A.nef := of (add_mem (A.nef.smul_mem K0 lean.ample.nef) (times round i))
  have scale {x y u : Deg H} (k : (x - y).1 ∈ Set.Icc 0 u.1) (i) : (N i • x - N i • y).1 ∈ Set.Icc 0 (N i • u).1 := by
    rw [show N i • x - N i • y = N i • (x - y) by module]; exact k.imp (smul_nonneg (N0 i)) (smul_le_smul_of_nonneg_left · (N0 i))
  have top (i) : Dom A ((K + 1) • (h + N i • Z' + N i • w)) (h + N i • Z' + N i • w + N i • z) :=
    .of_nef (((am i).add (times nw i)).add (times nz i)).nef (of (add_mem (far i) (A.nef.smul_mem (zero_le_one.trans one) (times nw i))))
  have more (i) : h + N i • Z' + N i • w - (h + N i • Z') ∈ A.nef := of (times nw i)
  have first := deep.offset (W := (N · • w)) (V := (N · • u)) (edge _ ⟨fun _ => Set.subset_insert .., .inl (ends · |>.1)⟩) a0.le (by positivity) one
    (fun i g m => (lean.small i g m).mono (more i)) (fun i => ⟨(am i).add (times nw i), times nz i, .of_nef (times nw i) (of (am i).nef),
      (dom nu (of (add_mem no nv)) i).mono (more i), top i⟩) (scale le.1)
  have second : IsLinear X l (fun i => h + N i • Z' + N i • w) (fun i => insert (N i • v).1 (𝒵 i)) t (a / cost d (K + 1)) :=
    .wider ((edge _ ⟨fun _ => Set.subset_insert .., .inr (ends · |>.2)⟩).imp fun _ => .imp_right fun k θ m => (k θ m).mono fun i k _ _ _ _ _ e => (k e).trans
      (add_le_add (by grw [size_le ((am i).add (times nw i)).nef (top i), ← mul_assoc, div_mul_cancel₀ _ pos.ne']) le_rfl)) one fun i => ⟨((am i).add (times nw i)).nef, top i⟩
  have mean := A.nef.smul_mem one_half_pos.le (add_mem nu nv)
  refine (first.offset (W := (N · • (o + (1 / 2 : ℝ) • (u + v)))) (V := (N · • v)) second (by positivity) (by positivity) one lean.small (fun i => ⟨am i, times nw i,
    dom (add_mem no mean) (of mean) i, dom nv (of (add_mem no nu)) i, .of_nef ((am i).add (times nw i)).nef (of (add_mem (far i) (times nz i)))⟩) (scale le.2)).mono ?_
  grw [div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne', div_le_self a0.le (cost_one_le_constant ..)]; linarith only [a0]

variable {ζ : Class P} {z V : P → ℝ} {σ : Q → P × ℝ} {B Δ : ℝ}

theorem eventually_ends (walled : ζ.IsSmallOnWall z V U Z (modelConstantsCost d) m B) (pos : 0 < Δ) : ∀ᶠ j in atTop, ∀ ⦃σ : Q → P × ℝ⦄, HasEnds d m Z U ζ z V σ → ∀ᶠ H in polars Q,
    ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {p : I → Deg H} {N 𝒵 𝒵'}, Tendsto N l atTop → (∀ i, Has H (𝒵 i) (strict z V j ∘ σ)) → IsEnd H (σ · |>.2) 𝒵 𝒵' →
    (∀ i, IsAmple (X.self.all.rich H) (p i) ∧ IsConvex ((1 : ℝ) • (p i).1 - U ∘ σ) ∧ IsConvex ((p i).1 - N i • Z ∘ σ)) →
    ∃ a ≤ Δ, AreLinear X l p N 𝒵' ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ)) a := by
  have := (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const four_pos)).const_mul (B * 1 ^ (m + 1))
  filter_upwards [eventually_ge_atTop 1, this.eventually_le_const ((mul_zero _).trans_lt pos)] with j j1 small σ k
  filter_upwards [eventually_wall walled k.pulls k.convex.1 k.convex.2 k.dom k.div.1 k.div.2 j1 le_rfl, eventually_pole (d := d) k.valid k.div.1 k.unit]
    with H wall pole X I l p N 𝒵 𝒵' top has e fits
  obtain ⟨sub, e | e⟩ := e
  · exact ⟨_, small, wall X top (.of_forall fun i => ⟨(fits i).1, (fits i).2.1, (fits i).2.2, e i, (has i).imp fun _ => .imp_left (sub i ·)⟩)⟩
  · exact ⟨_, pos.le, pole X ((top.eventually_gt_atTop 0).mono fun i z => ⟨z, (fits i).1, e i⟩)⟩

end FormsAsCovers.Summit.Robustness.ExactTestTheory
