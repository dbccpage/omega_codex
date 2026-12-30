import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.AlongBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.RowConsequences

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Filter Set
open GaussianFoundations.Laurent hiding reach
open Grand Grand.Variety
open Transport (fixed ground)
open RamanujanBound (GrMod)
open Products.Rough (ex dm HasLengths)
open Covers (Cvx)
open Robustness.Exact (off)
open Submodule (span)

variable {P κ J : Type} [Grand.Limit.Divisors P] {d n m D K L : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {w q u h E o : Deg H} {η θ θ₂ C R μ : ℝ}
  {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {O : Order X H} {𝒳 : Set (ℝ × ℝ × ℝ)} {Y : X.F} {𝓛 : κ → Deg H × X.F}

local notation "Scalar" => Subring.center X.self.Ring

structure Grid (O : Order X H) (𝒳 : Set (ℝ × ℝ × ℝ)) (w q u E : Deg H) (R : ℝ) (D : ℕ) (Y : X.F) (𝓛 : κ → Deg H × X.F) : Prop where
  eq : O.k = w + E + u ∧ O.Z = R⁻¹ • E ∧ 1 ≤ R
  nef (l : κ) : Cvx (𝓛 l).1
  free : u ∉ span ℝ {E, w, q} ∧ E ∉ span ℝ {u, w, q}
  first : ∀ a ∈ O.first, ∃ x ∈ 𝒳, a = x.1 • w + x.2.1 • q + x.2.2 • (u + E)
  units : ∀ x ∈ O.units, ∃ n : ℕ, x = ((n / D : ℝ) • (u + E), Y ^ n)
  letters : ∀ x ∈ O.letters, ∃ (l : κ) (n : ℕ) (c : X.k), Lies O.takenᶜ c ∧ (𝓛 l).1 ∈ span ℝ {w, q} ∧ x = ((𝓛 l).1 + (n / D : ℝ) • (u + E), emb X.k X.F c * (𝓛 l).2 * Y ^ n)

theorem Grid.exists_parts (G : Grid O 𝒳 w q u E R D Y 𝓛) (o h : Deg H) (μ : ℝ) : ∃ χ ξ : Deg H → ℝ,
    (∀ ⦃a b l⦄ (s t : ℝ), l ∈ span ℝ {w, q} → b - a = l + s • u + t • E → χ b = χ a + s ∧ ξ b = ξ a + t) ∧
    ∀ a ∈ (O.shift (o + μ • E) h).rows, ∃ x ∈ 𝒳, χ a = x.2.2 ∧ ξ a ∈ Icc (χ a + μ) (χ a + μ + 1) ∧ a = x.1 • w + x.2.1 • q + o + χ a • u + ξ a • E := by
  have key {u E : Deg H} (k : u ∉ span ℝ {E, w, q}) : ∃ f : Deg H →ₗ[ℝ] ℝ, f u = 1 ∧ f E = 0 ∧ ∀ l ∈ span ℝ {w, q}, f l = 0 := by
    obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_notMem k
    exact ⟨(f u)⁻¹ • f, inv_mul_cancel₀ ne, mul_eq_zero_of_right _ (le (Submodule.subset_span (.inl rfl))), fun l m => mul_eq_zero_of_right _ (le (Submodule.span_mono (subset_insert ..) m))⟩
  obtain ⟨⟨f, f₁, f₀, fl⟩, g, g₁, g₀, gl⟩ := And.intro (key G.free.1) (key G.free.2)
  have step ⦃a b l⦄ (s t : ℝ) (m : l ∈ span ℝ {w, q}) (e : b - a = l + s • u + t • E) : f (b - o) = f (a - o) + s ∧ g (b - o) = g (a - o) + t := by
    rw [← sub_add_sub_cancel' a o b, e]; simp only [map_add, map_smul, f₁, f₀, g₁, g₀, fl l m, gl l m]; simp
  refine ⟨(f <| · - o), (g <| · - o), step, ?_⟩
  rintro _ ⟨_, m, b, i, rfl⟩
  obtain ⟨a, k, rfl⟩ := Finset.mem_image.1 m
  obtain ⟨x, mem, rfl⟩ := G.first a k
  obtain ⟨p, r⟩ := @step o (x.1 • w + x.2.1 • q + x.2.2 • (u + E) + (o + μ • E) + b • O.Z) _ x.2.2 (x.2.2 + μ + b / R)
    (Submodule.mem_span_pair.2 ⟨x.1, x.2.1, rfl⟩) (by rw [G.eq.2.1]; module)
  rw [sub_self, map_zero, zero_add] at p r
  have R0 := zero_le_one.trans G.eq.2.2
  dsimp only; rw [p, r]
  exact ⟨x, mem, rfl, ⟨le_add_of_nonneg_right (div_nonneg i.1 R0), add_le_add le_rfl (div_le_one_of_le₀ (i.2.trans G.eq.2.2) R0)⟩, by rw [G.eq.2.1]; module⟩

variable {g : ∀ j, M ⟶ W j} {U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {𝒲 : Wish X H J}

variable (M) in
noncomputable abbrev bulk (a : Deg H) : ℝ := dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))

theorem off_eq {a b} (fin : IsSlim M) (ca : Cvx a) (cb : Cvx b) (f : M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] M.obj b) :
    off Rk f = .ofReal (dm f.ker + ex ⊤ f.range) ∧ dm f.ker - ex ⊤ f.range = bulk M a - bulk M b := by
  obtain ⟨_, _⟩ := And.intro (fin ca) (fin cb)
  have := Products.Rough.dim_map_eq_sub_dim_inf_ker f ⊤; rw [Submodule.map_top, top_inf_eq] at this
  exact ⟨by rw [ENNReal.ofReal_add (Products.Rough.ex_nonneg ..) (Products.Rough.ex_nonneg ..)]; exact (congrArg₂ (· + ·) (Rk.ofReal_real ..) (Rk.ofReal_real ..)).symm,
    by linarith only [this, Products.Rough.ex_of_le (le_top (a := f.range))]⟩

theorem bulk_near {a b} (fin : IsSlim M) (ca : Cvx a) (cb : Cvx b) {f : M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] M.obj b} (z : 0 ≤ η) (l : off Rk f ≤ .ofReal η) : bulk M a - bulk M b ∈ Icc (-η) η := by
  rw [(off_eq fin ca cb f).1, ENNReal.ofReal_le_ofReal_iff z] at l
  constructor <;> linarith only [l, (off_eq fin ca cb f).2, Products.Rough.ex_nonneg f.ker ⊥, Products.Rough.ex_nonneg ⊤ f.range]

theorem IsNearIsoToQuotients.length {a} [(Rk (A := 𝕋.base.C)).IsFinite (M.obj a)] [(Rk (A := 𝕋.base.C)).IsFinite ((W false).obj a)]
    {V : Submodule _ (M.obj a)} (k : IsNearIsoToQuotients ⊤ V (fun j => ((g j).app a).hom.ker) (.ofReal η)) (z : 0 ≤ η) (le : ((g true).app a).hom.ker ⊓ ((g false).app a).hom.ker ≤ V)
    (apart : ((g true).app a).hom.ker ⊔ ((g false).app a).hom.ker = ⊤) (onto : Function.Surjective ((g false).app a).hom) : dm V + bulk (W false) a - bulk M a ∈ Icc (-η) η := by
  simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq, inf_top_eq] at k
  have size : Rk ((g true).app a).hom.ker ((g false).app a).hom.ker = Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W false).obj a)) ⊥ := by
    rw [← LinearMap.range_eq_top.2 onto, ← Submodule.map_top, Rk.map_left, ← apart]; exact (Rk.sup_self ..).symm
  have up := ENNReal.toReal_le_add ((Rk.triangle ⊤ _ V).trans (add_le_add (k true).1 ((Rk.sup_le_add ..).trans (add_le_of_nonpos_of_le (Rk.self _).le
    ((Rk.anti_right le).trans_eq ((Rk.self_inf ..).trans size)))))) ENNReal.ofReal_ne_top (Rk.ne_top _ _)
  have down := ENNReal.toReal_le_add (size.ge.trans ((Rk.triangle ..).trans (add_le_add ((Rk.inf_self ..).trans_le (Rk.mono_left le_top)) ((k true).2 false)))) (Rk.ne_top _ _) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal z] at up down
  change ex ⊤ V ≤ η + bulk (W false) a at up; change bulk (W false) a ≤ ex ⊤ V + η at down
  constructor <;> linarith only [up, down, Products.Rough.ex_of_le (le_top (a := V))]

theorem Facts.gen {s a v} (F : Facts 𝒲 g U s η) (step : v ∈ 𝒲.steps) : ∀ (m : ℕ) {b}, (∀ i < m, a + i • v - d • v ∈ 𝒲.rows) → a + m • v = b →
    Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := a) ⊤).1 b ⊔ ((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker) ≤ (d + 2) ^ m * .ofReal η
  | 0, b, _, e => by
    obtain rfl : a = b := by simpa using e
    exact (Rk.eq_zero fun v _ => Submodule.mem_sup_left (mem_of_eq_of_mem (by rw [GrMod.act_one]; rfl) (mem_gen (M := M) (s := 1) (by simpa using SetLike.one_mem_graded _) v))).trans_le bot_le
  | m + 1, _, rows, rfl => by
    have := F.fills (Products.GradedSubmodules.gen (a := a) ⊤) v step _ (rows m m.lt_succ_self)
    beta_reduce at this
    rw [sub_add_cancel, show a + m • v - d • v + (d + 1) • v = a + (m + 1) • v by module] at this
    exact this.trans ((add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (n := m) (le_add_left one_le_two : 1 ≤ (d + 2 : ENNReal))))
      (mul_le_mul' le_rfl (F.gen step m (rows · <| Nat.lt_succ_of_lt ·) rfl))).trans_eq (by ring))

def Wish.IsRowPlusBaseMultiple (𝒲 : Wish X H J) (E c : Deg H) : Prop := ∃ a ∈ 𝒲.rows, ∃ x ≥ (0 : ℝ), a + x • E = c

structure Still (𝒲 : Wish X H J) (O : Order X H) (g : ∀ j, M ⟶ W j) (U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) : Prop where
  slim : IsSlim M
  apart (a : Deg H) : ((g true).app a).hom.ker ⊔ ((g false).app a).hom.ker = ⊤
  const : ∀ a ∈ 𝒲.all, ∀ c : X.k, Lies O.takenᶜ c → Rk ((U a).map (hit M a a (X.self.const fun _ => UltraPower.diag late c))) (U a) = 0
  level (j : Bool) : ∀ a ∈ 𝒲.rows, ∀ o ∈ 𝒲.poles, ∀ x ≥ (0 : ℝ), bulk (W j) (a + o + x • O.Z) = bulk (W j) a
  kills (j : Bool) (a : Deg H) : Weak.ample H a → ∀ z ∈ O.𝒵, (W j).act a (a + z) (X.self.all.of z 1) = 0

set_option maxHeartbeats 6400000 in
theorem Grid.exists_source {s ε V} {k : Deg H → ℕ} {ι : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (k a) → 𝕋.base.C} {y : Scalar} {σ τ : κ → X.self.Ring} (G : Grid O 𝒳 w q u E R D Y 𝓛)
    {𝒲₀ : Wish X H J} (sub : 𝒲₀.rows ⊆ 𝒲.rows)
    (F : Facts 𝒲 g U s η) (S : Still 𝒲 O g U) (beam : BaseSurjectionDatum ι (fun j a => ((g j).app a).hom.ker) U 𝒲.all O V) (η0 : 0 ≤ η) (four : 4 * η ≤ ε) (costly : (d + 2) ^ m * η ≤ ε)
    (C0 : 0 ≤ C) (light : 4 * C * s ≤ 1) (D1 : 1 ≤ D) (long : K + (n + d + 1) + 7 ≤ L) (box : ∀ x ∈ 𝒳, x.1 ∈ Icc (2 : ℝ) K ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2 ∈ Icc 2 (K - μ))
    (μ0 : 0 ≤ μ) (nef : Cvx q ∧ Cvx (w - q) ∧ Cvx h ∧ Cvx u ∧ Cvx E) (pos : 0 ≤ u.1 ∧ 0 ≤ E.1) (tiny : Cvx (θ • h - K • u)) (pole : (0 ∈ 𝒲.poles ∧ o ∈ 𝒲.poles) ∧ Cvx o ∧ Cvx ((D : ℝ)⁻¹ • E - o) ∧ Cvx (θ • O.p - o))
    (ample : ∀ a ∈ 𝒲₀.rows, Weak.ample H a) (steps : (w + (2 : ℝ)⁻¹ • u) ∈ 𝒲.steps ∧ h ∈ 𝒲.steps)
    (asks : ∀ x ∈ 𝒳, (∀ i ≤ n + d + 1, ∀ l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹], x.1 • w + x.2.1 • q + (4 : ℝ) • h + i • (w + (2 : ℝ)⁻¹ • u) + l • h ∈ 𝒲₀.rows) ∧
      letI c := w + (4 : ℝ) • h - (2 : ℝ)⁻¹ • u; ∃ v ∈ 𝒲.steps, c + m • v = x.1 • w + x.2.1 • q + (4 : ℝ) • h ∧ ∀ i < m, c + i • v - d • v ∈ 𝒲.rows)
    (slight : Cvx (h - (n + d + 1) • (2 : ℝ)⁻¹ • u))
    (val : y.1 = fixed _ Y) (deg : y.1 ∈ X.self.all.sec ↑((D : ℝ)⁻¹ • E))
    (multiple : ∃ x ∈ Icc 0 (1 / D : ℝ), x • E = o)
    (move : ∀ ⦃c b : Deg H⦄ ⦃t : ℝ⦄ (k : ℕ) (π : Scalar), (k : ℝ) ≤ L * D → 𝒲₀.IsRowPlusBaseMultiple E c → c + (k / D : ℝ) • E + t • E = b → 0 ≤ t ∧ 0 ≤ 2 / D - t → π.1 ∈ X.self.all.sec (t • E).1 ∧ IsUnit π.1 →
      Cvx (b - (w + E + (3 : ℝ) • h)) ∧ Cvx (L • (w + E + h) - b) → off Rk (hit M c b (y ^ k * π).1) ≤ .ofReal η)
    (fraction : ∀ l, σ l ∈ X.self.all.sec ↑(u + o) ∧ τ l ∈ X.self.all.sec ↑((𝓛 l).1 + (u + o)) ∧ 1 - θ ≤ ‖X.self.fn (σ l)‖ ∧ ‖ground X.self (𝓛 l).2 * X.self.fn (σ l) - X.self.fn (τ l)‖ ≤ θ₂)
    (solutionsNearlyGenerate₂ : θ₂ ≤ θ) (clean : ∀ ⦃c⦄, 𝒲₀.IsRowPlusBaseMultiple E c → Injects M (O.p + h) θ (ε / 2) c)
    (sends : ∀ x' ∈ 𝒳, letI v := (d + 1 : ℝ)⁻¹ • h - x'.2.2 • u; ∃ z : Fin (d + 1) → Scalar, Products.Lat.Divides X.self z v (d • v.1) ∧ ∀ i, ∀ x ∈ 𝒳, ∀ p ∈ [0, o], ∀ s ∈ insert 1 (range σ ∪ range τ),
      ∀ c b, x.1 • w + x.2.1 • q + (4 : ℝ) • h + p = c → x'.1 • w + x'.2.1 • q + (4 : ℝ) • h + (d + 1 : ℝ)⁻¹ • h + o = b → z i * s ∈ X.self.all.sec ↑(b - c) →
        Rk ((U c).map (hit M c b (z i * s))) (U b) ≤ .ofReal η) :
    ∃ low t₀ t β z, Source (O.shift ((4 : ℝ) • h + μ • E) h) low ((w + (2 : ℝ)⁻¹ • u) + E) ((4 : ℝ) • h + μ • E - u) g U 𝒲.all t₀ t β z (w + (2 : ℝ)⁻¹ • u) h n C ε θ θ₂ ∧
      (∀ a ∈ (O.shift ((4 : ℝ) • h + μ • E) h).rows, Cvx (low a - (w + E + ((4 : ℝ) • h + μ • E)))) ∧ ∀ a ∈ (O.shift ((4 : ℝ) • h + μ • E) h).rows,
      (Weak.ample H (t a + β a • O.Z) ∧ ∃ x ∈ 𝒳, ∃ t ∈ Icc (2 : ℝ) (K + 1), low a = x.1 • w + x.2.1 • q + (4 : ℝ) • h + t • E) ∧
      Cvx (low a - ((2 : ℝ) • (w + E) + (4 : ℝ) • h)) ∧ Cvx ((K + 1 : ℝ) • (w + E) + (4 : ℝ) • h - low a) ∧ ∃ x ∈ Icc (2 : ℝ) K, low a + x • u = a := by
  obtain ⟨⟨cq, cwq, ch, cu, cE⟩, ⟨none, some⟩, co, short, narrow⟩ := And.intro nef pole
  obtain ⟨⟨χ, ξ, step, parts⟩, π, first, unit⟩ := And.intro (G.exists_parts ((4 : ℝ) • h) h μ) (X.self.exists_central short)
  obtain ⟨x₀, small, multiple⟩ := multiple
  have cw : Cvx w := (cwq.add cq).congr
  have R0 := one_pos.trans_le G.eq.2.2
  replace D1 : (1 : ℝ) ≤ D := mod_cast D1; replace long : K + (n + d + 1 : ℕ) + 7 ≤ (L : ℝ) := mod_cast long
  have D0 := one_pos.trans_le D1; have n0 := (n + d + 1).cast_nonneg (α := ℝ)
  have up : ENNReal.ofReal η ≤ .ofReal ε := ENNReal.ofReal_le_ofReal (by linarith only [four, η0])
  have back (x : ℝ) : (x * R) • O.Z = x • E := by rw [G.eq.2.1, smul_smul, mul_inv_cancel_right₀ R0.ne']
  have sec {a b : Deg H} {s} (m : s ∈ X.self.all.sec a) (x t : ℝ) (p : 0 ≤ x ∧ 0 ≤ t) (e : a + (x • u + t • E) = b) : s ∈ X.self.all.sec b :=
    X.self.sec_le (e ▸ le_add_of_nonneg_right (add_nonneg (smul_nonneg p.1 pos.1) (smul_nonneg p.2 pos.2))) m
  have prod {a b : Deg H} {s t} (m : s ∈ X.self.all.sec a) (k : t ∈ X.self.all.sec b) : s * t ∈ X.self.all.sec ↑(a + b) := X.self.all.mul m k
  have pow (k : ℕ) : (y ^ k).1 ∈ X.self.all.sec ((k / D : ℝ) • E).1 := by
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_div, zero_smul]; exact X.self.all.one le_rfl
    | succ k ih => rw [pow_succ]; exact sec (prod ih deg) 0 0 (by simp) (by module)
  have floor {x : ℝ} (z : 0 ≤ x) : (⌊x * D⌋₊ : ℝ) ≤ x * D ∧ 0 ≤ x - ⌊x * D⌋₊ / D ∧ 0 ≤ 1 / D - (x - ⌊x * D⌋₊ / D) := by
    have a := Nat.floor_le (mul_nonneg z D0.le); have b := (lt_div_iff₀ D0).2 (Nat.lt_floor_add_one (x * D))
    exact ⟨a, sub_nonneg.2 ((div_le_iff₀ D0).2 a), by rw [add_div] at b; linarith only [b]⟩
  obtain ⟨r, def'⟩ : ∃ r : Deg H → Deg H, ∀ a, r a + χ a • u + ξ a • E = a := ⟨fun a => a - χ a • u - ξ a • E, fun _ => by module⟩
  generalize rows : (O.shift ((4 : ℝ) • h + μ • E) h).rows = Δ at parts
  replace parts a (m : a ∈ Δ) : ∃ x ∈ 𝒳, χ a = x.2.2 ∧ ξ a ∈ Icc (χ a + μ) (χ a + μ + 1) ∧ r a = x.1 • w + x.2.1 • q + (4 : ℝ) • h :=
    (parts a m).imp fun _ => .imp_right (.imp_right (.imp_right fun e => add_right_cancel (add_right_cancel ((def' a).trans e))))
  have size {a} (m : a ∈ Δ) : (2 ≤ χ a ∧ χ a ≤ K) ∧ ξ a ∈ Icc (χ a) (K + 1) := by
    obtain ⟨x, i, e, k, -⟩ := parts a m
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [e, k.1, k.2, μ0, (box x i).2.2.1, (box x i).2.2.2]
  have bounds {a} (m : a ∈ Δ) : Cvx (r a + ξ a • E - ((2 : ℝ) • (w + E) + (4 : ℝ) • h)) ∧ Cvx ((K + 1 : ℝ) • (w + E) + (4 : ℝ) • h - (r a + ξ a • E)) := by
    obtain ⟨⟨x, i, -, -, e⟩, p, k⟩ := And.intro (parts a m) (size m)
    obtain ⟨b, c, -⟩ := box x i
    rw [e]
    exact ⟨(((cw.smul (sub_nonneg.2 b.1)).add (cq.smul c.1)).add (cE.smul (sub_nonneg.2 (p.1.trans k.1)))).congr,
      ((((cw.smul (sub_nonneg.2 b.2)).add cwq).add (cq.smul (sub_nonneg.2 c.2))).add (cE.smul (sub_nonneg.2 k.2))).congr⟩
  have row {a} (m : a ∈ Δ) (i : ℕ) (l : ℝ) (p : i ≤ n + d + 1) (k : l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹]) {b} (e : r a + i • (w + (2 : ℝ)⁻¹ • u) + l • h = b) : b ∈ 𝒲₀.rows :=
    let ⟨x, j, _, _, q⟩ := parts a m; e ▸ q ▸ (asks x j).1 i p l k
  have own {a} (m : a ∈ Δ) : r a ∈ 𝒲₀.rows := row m 0 0 (by simp) (by simp) (by simp)
  have whole {l : ℕ} (k : l ≤ 2) : (l : ℝ) ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹] := by interval_cases l <;> simp
  have last {a} (m : a ∈ Δ) (i : ℕ) (l : ℝ) (p : i ≤ n + d + 1) (k : l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹]) {v b} (c : Cvx v ∧ Cvx (E - v)) (e : r a + ξ a • E + i • ((w + (2 : ℝ)⁻¹ • u) + E) + l • h - v = b) :
      Cvx (b - (w + E + (3 : ℝ) • h)) ∧ Cvx (L • (w + E + h) - b) := by
    have j : l ∈ Icc 0 2 := by
      revert l; intro l k _; simp only [List.mem_cons, List.not_mem_nil, or_false] at k
      rcases k with rfl | rfl | rfl | rfl; exacts [by simp, by simp, by simp, ⟨by positivity, (inv_le_one_of_one_le₀ (by simp)).trans one_le_two⟩]
    have K0 := K.cast_nonneg (α := ℝ)
    replace p := (Nat.cast_le (α := ℝ)).2 p; subst e
    exact ⟨((((bounds m).1.add c.2).add (((cw.add cE).smul i.cast_nonneg).add cw)).add ((ch.add (ch.smul j.1)).add ((cu.smul (inv_pos.2 two_pos).le).smul i.cast_nonneg))).congr,
      ((((bounds m).2.add c.1).add ((cw.add cE).smul (x := L - K - 1 - i) (by linarith only [long, p]))).add 
        (((ch.smul (x := L - 5 - l) (by linarith only [long, j.2, n0, K0])).add slight).add ((cu.smul (inv_pos.2 two_pos).le).smul (sub_nonneg.2 p)))).congr⟩
  have nothing : Cvx (0 : Deg H) ∧ Cvx (E - 0) := ⟨.zero, cE.congr⟩
  have level j {a p b} (m : a ∈ 𝒲₀.rows) (k : p ∈ 𝒲.poles) {x : ℝ} (z : 0 ≤ x) (e : a + p + x • E = b) : bulk (W j) b = bulk (W j) a := e ▸ back x ▸ S.level j a (sub m) p k _ (mul_nonneg z R0.le)
  have plump {b} (k : Cvx (b - (w + E + (3 : ℝ) • h)) ∧ Cvx (L • (w + E + h) - b)) : Cvx b := (k.1.add ((cw.add cE).add (ch.smul zero_le_three))).congr
  have moves {c b : Deg H} {z : Scalar} (ca : Cvx c) (cb : Cvx b) (mem : z.1 ∈ X.self.all.sec (b - c).1) (l : off Rk (hit M c b z) ≤ .ofReal η) (e : ∀ j, bulk (W j) c = bulk (W j) b) :
      Moves g ε c b z := by
    have eq j := off_eq (S.slim.onto (g j) (F.onto j)) ca cb (hit (W j) c b z)
    refine ⟨mem, ca, l.trans up, fun j => (eq j).1.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
    have : ex ⊤ (hit (W j) c b z).range ≤ η := ENNReal.toReal_le_of_le_ofReal η0 ((coker_onto _ (F.onto j b)).trans (le_add_self.trans l))
    linarith only [this, (eq j).2, e j, four, η0]
  have plain {a c b} (k : ℕ) (m : a ∈ 𝒲₀.rows) {x t : ℝ} (p : 0 ≤ x) (i : 0 ≤ t ∧ 0 ≤ 2 / D - t) (l : (k : ℝ) ≤ L * D) (e : a + x • E = c) (e' : c + (k / D : ℝ) • E + t • E = b) fit : Moves g ε c b (y ^ k) :=
    moves (e ▸ (Cvx.of (Weak.isConvex_of_ample (ample a m))).add (cE.smul p)) (plump fit) (sec (pow k) 0 t ⟨le_rfl, i.1⟩ (by rw [← e']; module))
      (mul_one (y ^ k) ▸ move k 1 l ⟨a, m, x, p, e⟩ e'
      i ⟨X.self.all.one (smul_nonneg i.1 pos.2), isUnit_one⟩ fit)
      fun j => (level j m none p (by rwa [add_zero])).trans (level j m none (x := x + k / D + t) (by have := i.1; positivity) (by rw [← e', ← e]; module)).symm
  have carry {a} (m : a ∈ Δ) {c b} (am : 𝒲₀.IsRowPlusBaseMultiple E c) (e : c + (χ a - 1 / D) • E - o = b) fit : letI z := y ^ ⌊(χ a - 2 / D) * D⌋₊ * π; z.1 ∈ X.self.all.sec (b - c).1 ∧ off Rk (hit M c b z) ≤ .ofReal η :=
    have k := floor (x := χ a - 2 / D) (by linarith only [(size m).1.1, div_le_self zero_le_two D1])
    have mem := sec (b := (χ a - 2 / D - ⌊(χ a - 2 / D) * D⌋₊ / D + (1 / D - x₀)) • E) first 0 _ ⟨le_rfl, k.2.1⟩ (by rw [← multiple]; module)
    ⟨sec (prod (pow _) mem) 0 0 (by simp) (by rw [← e, ← multiple]; module),
      move _ π (k.1.trans (by gcongr; linarith only [(size m).1.2, long, n0, div_pos two_pos D0])) am (by rw [← e, ← multiple]; module)
      ⟨add_nonneg k.2.1 (sub_nonneg.2 small.2), (add_nonneg k.2.2 small.1).trans_eq (by ring)⟩ ⟨mem, unit⟩ fit⟩
  have gap {a} (m : a ∈ Δ) : 0 < ξ a - χ a + 1 / D := add_pos_of_nonneg_of_pos (sub_nonneg.2 (size m).2.1) (one_div_pos.2 D0)
  have amp {a b v} (m : a ∈ Δ) (k : b ∈ 𝒲₀.rows) (c : Cvx v) := (Weak.ample H).add ((Weak.ample H).add (ample b k) c) (cE.smul (gap m).le)
  have flat₀ {a} (m : a ∈ Δ) : 𝒲₀.IsRowPlusBaseMultiple E (r a + 0 + (ξ a - χ a + 1 / D) • E) := ⟨_, own m, _, (gap m).le, by rw [add_zero]⟩
  have flat₁ {a b} (m : a ∈ Δ) (k : b ∈ 𝒲₀.rows) : 𝒲₀.IsRowPlusBaseMultiple E (b + o + (ξ a - χ a + 1 / D) • E) := ⟨b, k, _, add_nonneg small.1 (gap m).le, by rw [← multiple]; module⟩
  have shift {a b l} (t : ℝ) (m : l ∈ span ℝ {w, q}) (e : b - a = l + t • (u + E)) : χ b = χ a + t ∧ ξ b = ξ a + t ∧ r b = r a + l := by
    obtain ⟨x, z⟩ := step t t m (e.trans (by module))
    have := def' b; rw [x, z] at this
    exact ⟨x, z, by linear_combination (norm := module) this - def' a + e⟩
  subst rows
  refine ⟨fun a => r a + ξ a • E, r, (r · + o), fun a => (ξ a - χ a + 1 / D) * R, fun a => y ^ ⌊(χ a - 2 / D) * D⌋₊ * π,
    ⟨F.onto, fun a m v i => ?_, fun a m => ?_, fun a m => ⟨mul_pos (gap m) R0, fun v i => ?_⟩, fun j a m => S.kills j a ?_, fun j f a m b l k => ?_, fun {f} a m b l k => ?_, ?_⟩,
    fun a m => let ⟨x, i, _, k, e⟩ := parts a m; ((((cw.smul (sub_nonneg.2 (box x i).1.1)).add (cq.smul (box x i).2.1.1)).add (cw.add cE)).add
      (cE.smul (add_nonneg (sub_nonneg.2 k.1) (sub_nonneg.2 (size m).1.1)))).congr (by dsimp only; rw [e]; module),
    fun a m => ⟨⟨(back _).symm ▸ amp m (own m) co, (parts a m).imp fun _ => .imp_right fun k => ⟨_, ⟨(size m).1.1.trans (size m).2.1, (size m).2.2⟩, congrArg (· + ξ a • E) k.2.2⟩⟩,
      (bounds m).1, (bounds m).2, _, (size m).1, (add_right_comm ..).trans (def' a)⟩⟩
  · refine (F.windows v (by rcases i with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [steps.1, steps.2])).imp fun x => .imp_right fun k j i p l q => ?_
    have mem := row (b := r a + i • (w + (2 : ℝ)⁻¹ • u) + l • h) m i l (by omega) (whole (by omega)) (by module)
    exact ⟨(k j _ (sub mem)).trans up, le_trans (by gcongr; exact F.size j _ (sub mem)) light⟩
  · obtain ⟨⟨x, i, -, far, e⟩, p, k⟩ := And.intro (parts a m) (size m)
    obtain ⟨_, mem, reach, chain⟩ := (asks x i).2
    obtain ⟨below, rest⟩ := floor (x := ξ a - 1 - μ) (by linarith only [p.1, far.1])
    obtain ⟨under, more⟩ := floor (add_nonneg zero_le_one μ0)
    generalize ⌊(ξ a - 1 - μ) * D⌋₊ = j, ⌊(1 + μ) * D⌋₊ = j₀ at below rest under more
    have one : (y ^ D).1 ∈ X.self.all.sec E := by simpa only [div_self D0.ne', one_smul] using pow D
    refine ⟨w + (4 : ℝ) • h - (2 : ℝ)⁻¹ • u, y ^ D, y ^ j₀, y ^ j, ⟨sec one 0 0 (by simp) (by module), sec (pow j₀) 0 _ ⟨le_rfl, more.1⟩ (by module), sec (pow j) 0 _ ⟨le_rfl, rest.1⟩ (by module)⟩,
      (F.gen mem _ chain (reach.trans e.symm)).trans (by grw [← costly, ENNReal.ofReal_mul' η0]; norm_cast), fun i le l two => ?_⟩
    rw [← pow_mul, ← pow_add, ← pow_add]
    refine plain _ (row m i l le (whole two) rfl) le_rfl ⟨add_nonneg rest.1 more.1, (add_nonneg rest.2 more.2).trans_eq (by ring)⟩ ?_ (by module)
      (by match_scalars <;> field_simp <;> ring) (last m i l le (whole two) nothing (by module))
    grw [← show i + ξ a ≤ L by linarith only [long, p.2, k.2, (Nat.cast_le (α := ℝ)).2 le]]; push_cast; linarith only [below, under]
  · obtain ⟨l, k, rfl⟩ : ∃ l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹], v = l • h := by rcases i with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [⟨0, by simp⟩, ⟨_, by simp, rfl⟩]
    have old := row (b := r a + l • h) m 0 l (by simp) k (by module)
    have mem : r a + o + l • h ∈ 𝒲.all := ⟨_, sub old, o, some, add_right_comm ..⟩
    dsimp only; rw [back]
    have := carry (c := r a + o + l • h + (ξ a - χ a + 1 / D) • E) (b := r a + ξ a • E + l • h) m (add_right_comm (r a) _ o ▸ flat₁ m old) (by module) (last m 0 l (by simp) k nothing (by module))
    exact ⟨mem, (F.ties _ mem).mono up, moves (add_right_comm (r a) _ o ▸ Weak.isConvex_of_ample (amp m old co)) (plump (last m 0 l (by simp) k nothing (by module)))
      this.1 this.2 fun j => (level j old some (gap m).le (by module)).trans
      (level j old none (zero_le_two.trans ((size m).1.1.trans (size m).2.1)) (by module)).symm⟩
  · exact def' a ▸ (Weak.ample H).add ((Weak.ample H).add (ample _ (own m)) (cu.smul (zero_le_two.trans (size m).1.1))) (cE.smul (zero_le_two.trans ((size m).1.1.trans (size m).2.1)))
  · obtain ⟨i, pair⟩ := G.units _ k
    obtain ⟨e, rfl⟩ := Prod.mk.inj pair
    obtain ⟨p, s, t⟩ := shift _ (zero_mem _) (e.trans (zero_add _).symm)
    have := plain (t := 0) (b := r b + ξ b • E) i (own m) (zero_le_two.trans ((size m).1.1.trans (size m).2.1)) ⟨le_rfl, by rw [sub_zero]; positivity⟩
      ((div_le_iff₀ D0).1 (by linarith only [p, (size m).1.1, (size l).1.2, long, n0])) rfl (by rw [s, t]; module) (last l 0 0 (by simp) (by simp) nothing (by module))
    rw [show fixed X.self (Y ^ i) = (y ^ i).1 from .trans (funext fun _ => by simp [fixed]) (congrArg (· ^ i) val.symm)]
    refine ⟨?_, this.mem, this.side j⟩
    rw [show b - (r b + ξ b • E) = a - (r a + ξ a • E) + (i / D : ℝ) • u by rw [s, t]; linear_combination (norm := module) e]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) pos.1)
  swap
  · have key a (x : ℝ) : χ (a + x • O.Z) = χ a ∧ ξ (a + x • O.Z) = ξ a + x / R ∧ r (a + x • O.Z) = r a := by
      obtain ⟨p, s⟩ := @step a (a + x • O.Z) 0 0 (x / R) (zero_mem _) (by rw [G.eq.2.1]; module)
      have := def' (a + x • O.Z); rw [p, s] at this
      exact ⟨p.trans (add_zero _), s, by linear_combination (norm := module) this - def' a + x • G.eq.2.1⟩
    simp only [key]
    exact ⟨fun a x => by rw [G.eq.2.1]; module, fun a _ x => ⟨trivial, by field_simp; ring, trivial⟩⟩
  obtain ⟨j, i, c, on, flat, pair⟩ := G.letters _ k
  obtain ⟨e, rfl⟩ := Prod.mk.inj pair
  obtain ⟨⟨p, s, t⟩, den, num, rank, near⟩ := And.intro (shift _ flat e) (fraction j)
  have cen (z : Scalar) s : s * z.1 = z * s := Subring.mem_center_iff.1 z.2 s
  have const : (X.self.const fun _ => UltraPower.diag late c) ∈ X.self.all.sec (0 : Deg H) := X.self.const_mem_sec _
  have less a : a - (r a + ξ a • E) = χ a • u := by linear_combination (norm := module) -def' a
  have two := (size m).1.1
  have inside : Cvx o ∧ Cvx (E - o) := ⟨co, (short.add (cE.smul (sub_nonneg.2 (inv_le_one_of_one_le₀ D1)))).congr⟩
  have fit := last (b := r a + ξ a • E) m 0 0 (by simp) (by simp) nothing (by module)
  have mem {v} (k : v ∈ 𝒲.poles) : r a + v ∈ 𝒲.all := ⟨_, sub (own m), v, k, rfl⟩
  refine ⟨r a, add_zero (r a) ▸ mem none, σ j, (X.self.const fun _ => UltraPower.diag late c) * τ j, y ^ i, ⟨by simp only [p, s]; ring, ?_, sec (pow i) 0 0 (by simp) (by simp only [s, t]; module)⟩, ?_,
    ⟨clean ⟨_, own m, ξ a - x₀, by linarith only [two, (size m).2.1, small.2, div_le_self zero_le_one D1], by rw [← multiple]; module⟩,
      co.congr, (back _).symm ▸ add_zero (r a) ▸ Weak.isConvex_of_ample (amp m (own m) .zero), plump (last m 0 0 (by simp) (by simp) inside (by module)), ?_, ?_⟩, ?_⟩
  · rw [← mul_assoc, ← pow_add, add_comm i, ← Nat.floor_add_natCast (mul_nonneg (by linarith only [two, div_le_self zero_le_two D1]) D0.le)]
    exact congrArg (fun x : ℝ => y ^ ⌊x⌋₊ * π) (by rw [p]; field_simp; ring)
  · dsimp only; rw [show a - (r a + (r a + ξ a • E - (r a + o))) = χ a • u + o by linear_combination (norm := module) less a, e]
    refine (fun k => ⟨⟨(cu.smul (zero_le_two.trans two)).add co, show Cvx _ from ((tiny.add narrow).add (cu.smul (sub_nonneg.2 (size m).1.2))).congr,
      sec den (χ a - 1) 0 ⟨by linarith only [two], le_rfl⟩ (by module), sec (prod (prod const num) (pow i)) (χ a - 1 + i / D) 0
        ⟨add_nonneg (by linarith only [two]) (by positivity), le_rfl⟩ (by module), rank, le_trans k solutionsNearlyGenerate₂⟩, k⟩) ?_
    rw [map_mul (ground _), map_mul (ground _), map_pow, show ground X.self Y = X.self.fn y from congrArg X.self.fn val.symm, ← map_pow X.self.fn, mul_assoc _ _ (X.self.fn (σ j)), ← map_mul X.self.fn,
      show y.1 ^ i * σ j = σ j * (y ^ i).1 from (cen (y ^ i) _).symm, show ground X.self (emb X.k X.F c) = X.self.fn (X.self.const fun _ => UltraPower.diag late c) from
        congrArg X.self.fn (funext fun _ => (Grand.Variety.emb_mk (fun _ => c)).symm)]
    simp only [map_mul X.self.fn]
    grw [← mul_assoc, ← sub_mul, OpField.rank_mul_le_left, mul_assoc, ← mul_sub, OpField.rank_mul_le_right, near]
  · have key {v} (k : v ∈ 𝒲.poles) (c : Cvx v) : dm (U (r a + v)) + bulk (W false) (r a) - bulk M (r a + v + (ξ a - χ a + 1 / D) • E) ∈ Icc (-η) η := by
      obtain ⟨-, le, same, ties⟩ := beam.row _ (mem k) _ (mul_pos (gap m) R0) _ (congrArg _ (back _))
      have := S.slim (Weak.isConvex_of_ample (amp m (own m) c))
      have := S.slim.onto (g false) (F.onto _) (Weak.isConvex_of_ample (amp m (own m) c))
      rw [← same, ← level false (own m) k (gap m).le rfl]
      exact (ties _ (F.ties _ (mem k))).length η0 le (S.apart _) (F.onto _ _)
    obtain ⟨below, x, z⟩ := floor (x := χ a - 1 / D) (by linarith only [two, div_le_self zero_le_one D1])
    have old := bulk_near S.slim (Weak.isConvex_of_ample (amp m (own m) .zero)) (plump fit) η0
      (move _ 1 (below.trans (by gcongr; linarith only [(size m).1.2, long, n0, one_div_pos.2 D0])) (flat₀ m) (by module)
      ⟨x, (add_nonneg z (one_div_pos.2 D0).le).trans_eq (by ring)⟩ ⟨X.self.all.one (smul_nonneg x pos.2), isUnit_one⟩ fit)
    linarith only [four, (key some co).2, (key none .zero).1, old.1, 
      (bulk_near S.slim (Weak.isConvex_of_ample (amp m (own m) co)) (plump fit) η0 (carry m (flat₁ m (own m)) (by module) fit).2).2, congrArg (fun a => dm (U a)) (add_zero (r a))]
  · dsimp only; rw [back]
    exact (carry m (add_zero (r a) ▸ flat₀ m) (by module) (last m 0 0 (by simp) (by simp) inside (by module))).2.trans up
  have key {b s} (l : b ∈ (O.shift ((4 : ℝ) • h + μ • E) h).rows) (k : s ∈ insert 1 (range σ ∪ range τ)) (on : s ∈ X.self.all.sec (r b - r a + (u + o)).1) : letI e := (d + 1 : ℝ)⁻¹ • h; letI v := e - (b - (r b + ξ b • E))
      ∃ x : Fin (d + 1) → Scalar, Products.Lat.Divides X.self x v (d • v.1) ∧ ∀ i,
        (x i * s ∈ X.self.all.sec ↑(r b + o + e - r a) ∧ Rk ((U (r a)).map (hit M _ (r b + o + e) (x i * s))) (U _) ≤ .ofReal ε) ∧
        (x i).1 ∈ X.self.all.sec e ∧ Rk ((U (r b + o)).map (hit M _ (r b + o + e) (x i))) (U _) ≤ .ofReal ε := by
    obtain ⟨⟨x, i, -, -, p⟩, x', i', e, -, p'⟩ := And.intro (parts a m) (parts b l)
    obtain ⟨z, div, all⟩ := sends x' i'
    rw [← e] at div; rw [less]
    refine ⟨z, div, fun t => ?_⟩
    have m₁ := sec (b := r b + o + (d + 1 : ℝ)⁻¹ • h - r a) (prod (div.1 t) on) (χ b - 1) 0 ⟨by linarith only [(size l).1.1], le_rfl⟩ (by module)
    have m₂ := sec (b := (d + 1 : ℝ)⁻¹ • h) (div.1 t) (χ b) 0 ⟨zero_le_two.trans (size l).1.1, le_rfl⟩ (by module)
    have := all t x' i' o (by simp) 1 (.inl rfl) (r b + o) (r b + o + (d + 1 : ℝ)⁻¹ • h) (by rw [p']) (by rw [p']; module)
    rw [mul_one] at this
    exact ⟨⟨m₁, (all t x i 0 (by simp) s k _ _ (by rw [p, add_zero]) (by rw [p']; module) m₁).trans up⟩, m₂, (this (Summit.Model.Over.mem_step m₂ _)).trans up⟩
  have ce := ch.smul (x := (d + 1 : ℝ)⁻¹) (by positivity)
  refine List.forall_mem_cons.2 ⟨⟨⟨ce, (co.add ce).congr⟩, key m (.inr (.inl ⟨j, rfl⟩)) (by rwa [sub_self, zero_add])⟩, List.forall_mem_singleton.2 ⟨⟨ce, ((co.add ce).add (G.nef j)).congr (by dsimp only; rw [t]; module)⟩,
    (key l (.inr (.inr ⟨j, rfl⟩)) (by rwa [t, add_sub_cancel_left])).imp fun x => .imp_right fun k i => (k i).imp_left fun ⟨m₁, le⟩ => ?_⟩⟩
  have m₀ := Summit.Model.Over.const_mem_sub (Y := X.self) (fun _ => UltraPower.diag late c) (r b + o + (d + 1 : ℝ)⁻¹ • h)
  dsimp only; rw [← mul_assoc, ← cen (x i), mul_assoc]
  refine ⟨X.self.all.mul_mem_sub m₁ m₀, ?_⟩
  rw [← show hit M _ _ _ ∘ₗ hit M _ _ _ = _ from LinearMap.ext (sectionAction_sectionAction m₁ m₀), Submodule.map_comp]
  exact (Rk.triangle ..).trans (add_le_of_le_of_nonpos ((Rk.map_le ..).trans le) (S.const _ ⟨_, sub (row l 0 (d + 1 : ℝ)⁻¹ (by simp) (by simp) rfl), o, some, by module⟩ c on).le)

end FormsAsCovers.Summit.Robustness.Compare
