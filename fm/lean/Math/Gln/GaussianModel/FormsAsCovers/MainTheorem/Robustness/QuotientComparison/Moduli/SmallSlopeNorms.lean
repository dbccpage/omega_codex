import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.EndpointIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Volume

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Robustness.Hodge
open Grand.Limit (Divisors IsConvex majorant majorant_pos units)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)
open FormsAsCovers.Summit.Exact (Class modelConstantsCost point Pulls)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d m : ℕ} [NeZero d] {X : Summit.Model Q d} {H : (convex Q).Convex} {Z U : P × ℝ → ℝ} {c : ℝ}

def IsSloped (Z : P × ℝ → ℝ) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ x, |Z x - Z (x.1, 0)| ≤ c * |x.2|

theorem eventually_sloped (h : IsConvex Z) : ∀ᶠ c in atTop, IsSloped Z c := by
  obtain ⟨M, le⟩ := Divisors.exists_le h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (M + 1)] with c c0 big
  suffices ∀ p a b, Z (p, a) - Z (p, b) ≤ c * |a - b| from ⟨c0, fun x => abs_sub_le_iff.2 ⟨by simpa using this x.1 x.2 0, by simpa using this x.1 0 x.2⟩⟩
  refine fun p a b => le_of_forall_pos_le_add fun δ z => ?_
  obtain ⟨ε, ⟨small, one⟩, pos⟩ := ((((Tendsto.mul_const (majorant (p, a) + majorant (p, b)) tendsto_id).eventually_le_const ((zero_mul _).trans_lt z)).and
    (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨ι, _, _, A, s, -, net⟩ := Line.exists_net h ε pos
  obtain ⟨i, top⟩ := net.ge (p, a)
  have key υ : s i * υ ≤ c * |υ| + ((M + 1) * majorant p - A i p) := by
    have x := net.le i (p, υ); have y := le_of_abs_le (le (p, υ)); have := mul_le_of_le_one_left (majorant_pos (p, υ)).le one
    rw [Line.majorant_eq] at x y this; dsimp at x y this; nlinarith [abs_nonneg υ]
  have : s i * (a - b) - c * |a - b| ≤ 0 := Line.nonpos_of_bounded (c := (M + 1) * majorant p - A i p) fun υ z => by
    have := key ((a - b) * υ); rw [abs_mul, abs_of_nonneg z] at this; linarith
  have := net.le i (p, b)
  dsimp at *; linarith

def half (Z : P × ℝ → ℝ) (c : ℝ) (x : P × ℝ) : ℝ := max (Z x) (Z (x.1, 0) + c * x.2)

theorem half_mem {x o t : ℝ} (p : 0 ≤ c) (l : |x - o| ≤ c * |t|) : max x (o + c * t) - x ∈ Set.Icc 0 (2 * c * max (1 * t) 0) ∧
    o + 1 / 2 * (2 * c * max (1 * t) 0 + 2 * c * max (-1 * t) 0) - max x (o + c * t) ∈ Set.Icc 0 (2 * c * max (-1 * t) 0) := by
  rw [← abs_of_nonneg p, ← abs_mul] at l
  simp only [mul_assoc, mul_max_of_nonneg _ _ p, one_mul, neg_mul, mul_neg, mul_zero, Set.mem_Icc]
  generalize c * t = s at l; grind

structure IsSlender (X : Summit.Model Q d) (σ : Q → P × ℝ) (Z : P × ℝ → ℝ) (c K : ℝ) (h Z' : Deg H) (N : I → ℝ) (𝒵 : I → Set (Q → ℝ)) : Prop where
  one (i : I) : 1 ≤ N i
  ample : IsAmple (X.self.all.rich H) h
  round : IsConvex (K • Z'.1 - half Z c ∘ σ - Z ∘ σ)
  flat : IsConvex fun y => Z'.1 y - (Z ((σ y).1, 0) + 2 * c * |(σ y).2|)
  small (i : I) (g : Deg H) : g.1 ∈ 𝒵 i → Dom (X.self.all.rich H) (h + N i • Z') g

def IsEnd (H : (convex Q).Convex) (υ : Q → ℝ) (𝒵 𝒵' : I → Set (Q → ℝ)) : Prop := 𝒵 ≤ 𝒵' ∧ ((∀ i, Has H (𝒵' i) υ) ∨ ∀ i, Has H (𝒵' i) (-υ))

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_slender : ∃ C > 0, ∀ K ≥ (0 : ℝ), ∀ a > 0, ∃ Δ > 0, ∀ {P Q : Type} [Divisors P] [Divisors Q] {σ : Q → P × ℝ} {Z c}, Pulls σ → IsConvex Z → IsSloped Z c →
    ∀ᶠ H in polars Q, ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {h Z' : Deg H} {N 𝒵 t}, IsSlender X σ Z c K h Z' N 𝒵 →
      (∀ p : I → Deg H, (∀ i, IsConvex ((p i).1 - h.1 - N i • Z ∘ σ)) → HasDeep X l p 𝒵 t a ∧ ∀ 𝒵', IsEnd H (σ · |>.2) 𝒵 𝒵' → HasDeep X l p 𝒵' t Δ) →
      HasDeep X l (h + N · • Z') 𝒵 t (C * a) := by
  refine (Robustness.Hodge.exists_ends (d := d)).imp fun C => And.imp_right fun k K K0 a a0 => ?_
  obtain ⟨Δ, Δ0, k⟩ := k K K0 a a0
  have pos := cost_twist_constant_pos d (K + 1)
  refine ⟨Δ / cost d (K + 1), by positivity, fun {P Q} _ _ σ Z c s cZ ⟨c0, lip⟩ => ?_⟩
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
  obtain ⟨deep, edge⟩ := good (fun i => h + N i • Z' + N i • w + N i • z) fun i => eq ▸ (of (times (add_mem nZ nw) i) : h + N i • Z' + N i • w + N i • z - h - N i • z ∈ A.nef)
  have am i := lean.ample.add (times nZ i)
  have far i : K • (h + N i • Z') - N i • w - N i • z ∈ A.nef := of (add_mem (A.nef.smul_mem K0 lean.ample.nef) (times round i))
  intro ι 𝒰 f lim R _ _ _
  have upon {u : Deg H} (e) : HasNorm (Y := fun _ => X.self) (R := R) 𝒰 (fun i => h + N (f i) • Z' + N (f i) • w + N (f i) • z) (Upon (fun i => N (f i) • u) (Belongs <| 𝒵 <| f ·))
      (fun i E => t (f i) E.obj.chi) (Δ / cost d (K + 1)) := fun _ x m =>
    edge (fun i => insert (N i • u).1 (𝒵 i)) ⟨fun _ => Set.subset_insert .., e⟩ lim R x (m.mono fun _ ⟨k, z⟩ =>
      belongs_iff.2 ⟨k.1, fun g => Or.rec (fun m => (Subtype.ext m.symm : _ = g) ▸ z) ((belongs_iff.1 k).2 g)⟩)
  refine k (q := fun i => h + N (f i) • Z') (Ω := fun i => N (f i) • z) (W := fun i => N (f i) • w) (Z := fun i => N (f i) • (o + (1 / 2 : ℝ) • (u + v))) (deep lim R)
    ((upon (.inl (ends · |>.1))).mono (div_le_self Δ0.le (cost_one_le_constant ..)))
    (((upon (.inr (ends · |>.2))).change (by positivity) (K := K + 1) (by positivity) (.of_forall fun i => ⟨by exact ((am (f i)).add (times nw (f i))).nef,
      .of_nef (((am (f i)).add (times nw (f i))).add (times nz (f i))).nef (of (add_mem (far (f i)) (A.nef.smul_mem (show 0 ≤ K + 1 by positivity) (times nw (f i))))
        (by rw [Pi.add_apply]; module))⟩)).mono (div_mul_cancel₀ _ pos.ne').le)
    (fun i => ⟨fun _ _ _ am e k => (has_iff am).1 (k.has am.nef ⟨Set.forall_mem_image.2 fun g m => by rw [Tests.Cox.form_g]; exact lean.small (f i) g m, nofun⟩ ((has_iff am).2 e)),
      fun _ _ _ e _ _ _ => (congrArg (t _) (funext fun g => GenericFibreTheory.Test.additive_chi g e)).trans (map_add ..)⟩)
    (fun i => ⟨am _, ⟨times nz _, times nw _, far _⟩, ?_⟩) fun i => ?_
  · have := A.nef.smul_mem one_half_pos.le (add_mem nu nv)
    simp only [List.forall_mem_cons]
    exact ⟨dom (add_mem no this) (of this) _, dom nu (of (add_mem no nv)) _, dom nv (of (add_mem no nu)) _, nofun⟩
  have sub (x y : Deg H) : N (f i) • x - N (f i) • y = N (f i) • (x - y) := by module
  rw [sub, sub]
  exact le.imp (.imp (smul_nonneg (N0 _)) (smul_le_smul_of_nonneg_left · (N0 _))) (.imp (smul_nonneg (N0 _)) (smul_le_smul_of_nonneg_left · (N0 _)))

variable {ζ : Class P} {z V : P → ℝ} {σ : Q → P × ℝ} {B R Δ : ℝ}

variable (d ζ z V U Z σ m) in
structure HasEnds : Prop where
  walled : ∃ B, ζ.IsSmallOnWall z V U Z (modelConstantsCost d) m B
  valid : (ζ.pull (σ · |>.1)).IsValid m
  pulls : Pulls σ
  unit : (σ · |>.2) ∈ units Q
  convex : IsConvex U ∧ IsConvex Z
  dom : (whole _).Dominates Z (point (V ∘ Prod.fst) Prod.snd)
  div : (fun y => V (σ y).1) ∈ (whole Q).Div ∧ (fun y => z (σ y).1) ∈ (whole Q).Div

theorem above {h p : Deg H} {N : ℝ} {u v} (am : IsAmple (X.self.all.rich H) h) (k : IsConvex (p.1 - h.1 - N • v)) (c : IsConvex v) (one : 1 ≤ N) (R1 : 1 ≤ R) (e : IsConvex (R • h.1 - u)) :
    IsAmple (X.self.all.rich H) p ∧ IsConvex (R • p.1 - u) ∧ IsConvex (p.1 - N • v) :=
  have : IsConvex (p - h).1 := (k.add (c.const_mul (zero_le_one.trans one))).congr fun _ => by simp
  ⟨add_sub_cancel h p ▸ am.add this, (e.add (this.const_mul (zero_le_one.trans R1))).congr fun _ => by dsimp; ring, (k.add am.nef).congr fun _ => by dsimp; ring⟩

theorem HasEnds.eventually (k : HasEnds d m Z U ζ z V σ) (R1 : 1 ≤ R) (pos : 0 < Δ) : ∀ᶠ j in atTop, ∀ᶠ H in polars Q, ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {p : I → Deg H} {N 𝒵 𝒵'},
    Tendsto N l atTop → (∀ᶠ i in l, Has H (𝒵 i) (strict z V j ∘ σ)) → IsEnd H (σ · |>.2) 𝒵 𝒵' →
    (∀ i, IsAmple (X.self.all.rich H) (p i) ∧ IsConvex (R • (p i).1 - U ∘ σ) ∧ IsConvex ((p i).1 - N i • Z ∘ σ)) →
    ∃ a ≤ Δ, AreLinear X l p N 𝒵' ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ)) a := by
  obtain ⟨B, walled⟩ := k.walled
  have := (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const four_pos)).const_mul (B * R ^ (m + 1))
  filter_upwards [eventually_ge_atTop 1, this.eventually_le_const ((mul_zero _).trans_lt pos)] with j j1 small
  filter_upwards [eventually_wall walled k.pulls k.convex.1 k.convex.2 k.dom k.div.1 k.div.2 j1 R1, eventually_pole (d := d) k.valid k.div.1 k.unit] with H wall pole X I l p N 𝒵 𝒵' top has e fits
  obtain ⟨sub, e | e⟩ := e
  · exact ⟨_, small, wall X top (has.mono fun i h => ⟨(fits i).1, (fits i).2.1, (fits i).2.2, e i, h.imp fun _ => .imp_left (sub i ·)⟩)⟩
  · exact ⟨_, pos.le, pole X ((top.eventually_gt_atTop 0).mono fun i z => ⟨z, (fits i).1, e i⟩)⟩

theorem polars_le : polars Q ≤ Summit.Exact.polarisations Q :=
  le_countableGenerate_iff_of_countableInterFilter.2 (Set.forall_mem_image.2 fun _ c => Fibres.polars_mem (Tests.Space.mem_div (Y := convex Q) c))

theorem HasEnds.hasDeep (k : HasEnds d m Z U ζ z V σ) (norm : ζ.IsExact V U Z (modelConstantsCost d) m B) (pos : 0 < B) (R1 : 1 ≤ R) (lip : IsSloped Z c) : ∃ a > 0, ∀ K ≥ 0, ∀ᶠ j in atTop,
    ∀ᶠ H in polars Q, ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {h Z' : Deg H} {N 𝒵}, IsSlender X σ Z c K h Z' N 𝒵 → Tendsto N l atTop → IsConvex (R • h.1 - U ∘ σ) →
      (∀ᶠ i in l, Has H (𝒵 i) (strict z V j ∘ σ)) → HasDeep X l (h + N · • Z') 𝒵 (fun i => exact d ζ V σ H (N i)) a := by
  obtain ⟨C, C0, lean⟩ := exists_slender d
  refine ⟨C * (B * R ^ (m + 1)), by positivity, fun K K0 => ?_⟩
  obtain ⟨Δ, Δ0, lean⟩ := lean K K0 (B * R ^ (m + 1)) (by positivity)
  obtain ⟨S, mem, full⟩ := hasFull (d := d) norm pos le_rfl k.pulls k.convex.1 k.convex.2
  filter_upwards [k.eventually R1 Δ0] with j ends
  filter_upwards [ends, lean k.pulls k.convex.2 lip, polars_le mem] with H ends lean mem X I l h Z' N 𝒵 s top dom has
  refine lean s fun p cv => ?_
  have fits i := above s.ample (cv i) (k.pulls k.convex.2) (s.one i) R1 dom
  refine ⟨(full X R1 (.of_forall fun i => ⟨mem, (fits i).1, s.one i, (fits i).2⟩)).deep _, fun 𝒵' e _ _ _ lim R _ _ _ => ?_⟩
  obtain ⟨a, le, h⟩ := ends top has e fits
  exact (h.hasDeep (fun _ _ => Layers.abs_limit_le) lim R).mono le

theorem exists_drift {n} [Grand.HasField n] {pr : P → Graph.Pair n} (calm : ζ.HasSmallDefect pr V U Z (modelConstantsCost d)) (cU : IsConvex U) (cZ : IsConvex Z) (line : IsConvex (Z - FormsAsCovers.Near.Line.pt)) (R1 : 1 ≤ R)
    (lip : IsSloped Z c) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ {σ : Q → P × ℝ} {ρ}, FormsAsCovers.Summit.Exact.Slope.Moved pr g σ (σ ∘ ρ) → HasEnds d m Z U ζ z V σ →
    HasEnds d m Z U ζ z V (σ ∘ ρ) → Z ∘ σ ∘ ρ = Z ∘ σ → ((σ ∘ ρ) · |>.2) = (σ · |>.2) → (∀ j, strict z V j ∘ σ ∘ ρ = strict z V j ∘ σ) → ∀ K ≥ 0, ∀ᶠ j in atTop, ∀ᶠ H in polars Q,
    (∀ v, v ∘ ρ ∈ Deg H ↔ v ∈ Deg H) → ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {h Z' : Deg H} {N 𝒵}, IsSlender X σ Z c K h Z' N 𝒵 → Tendsto N l atTop →
      IsConvex (R • h.1 - U ∘ σ) → IsConvex (R • h.1 - U ∘ σ ∘ ρ) → (∀ᶠ i in l, Has H (𝒵 i) (strict z V j ∘ σ)) →
      HasDeep X l (h + N · • Z') 𝒵 (fun i => exact d ζ V σ H (N i) - moved ρ (exact d ζ V σ H (N i))) ε := by
  obtain ⟨C, C0, lean⟩ := exists_slender d
  obtain ⟨B, B0, drift⟩ := exists_linear (Q := Q) (d := d) calm le_rfl cU cZ R1 (div_pos pos C0)
  refine drift.mono fun g drift lin σ ρ moves k k' eZ eυ eV K K0 => ?_
  obtain ⟨⟨Δ, Δ0, lean⟩, S, mem, drift⟩ := And.intro (lean K K0 _ (div_pos pos C0)) (drift lin moves)
  filter_upwards [k.eventually R1 (half_pos Δ0), k'.eventually R1 (half_pos Δ0)] with j x y
  filter_upwards [x, y, lean k.pulls cZ lip, polars_le mem] with H x y lean mem keeps X I l h Z' N 𝒵 s top dom dom' has
  refine mul_div_cancel₀ ε C0.ne' ▸ lean s fun p cv => ?_
  have fits {u} (dom : IsConvex (R • h.1 - u)) i := above s.ample (cv i) (k.pulls cZ) (s.one i) R1 dom
  refine ⟨(drift X top (.of_forall fun i => ⟨mem, keeps, (fits dom i).1,
    ((fits dom i).2.2.add ((k.pulls line).const_mul (zero_le_one.trans (s.one i)))).congr fun _ => by dsimp; ring, ?_⟩)).hasDeep B0 _, fun 𝒵' e _ _ _ lim R _ _ _ => ?_⟩
  · rintro _ (rfl | rfl); exacts [(fits dom i).2, eZ.symm ▸ (fits dom' i).2]
  obtain ⟨⟨a, la, x⟩, b, lb, y⟩ := And.intro (x top has e (fits dom)) (y top ((eV j).symm ▸ has) (eυ.symm ▸ e) (eZ.symm ▸ fits dom'))
  have same N : exact d ζ V σ H N - moved ρ (exact d ζ V σ H N) = N • (exact d ζ V σ H 1 - moved ρ (exact d ζ V σ H 1)) := by ext; simp [exact, moved, mul_sub]
  simp only [fun i => same (N i)]
  refine ((x.sub y).hasDeep (fun F c h => ?_) lim R).mono (by linarith)
  rw [exact, one_smul]
  exact abs_sub_moved_le keeps (h.mono fun j h => by rwa [← Class.pull_poly, Class.pull_pull])

end FormsAsCovers.Summit.Robustness.ExactTestTheory
