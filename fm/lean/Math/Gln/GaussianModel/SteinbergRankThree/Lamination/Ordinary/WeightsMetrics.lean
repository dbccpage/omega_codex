import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.NullFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.StepFunctions
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {H H' P Q : Type} [Leaf P] [Leaf Q] [TopologicalSpace H] [MeasurableSpace H] [TopologicalSpace H'] [MeasurableSpace H']
  {ρ τ : σ → H → P → ℝ≥0} {ω : P → ℝ≥0} {𝕜 : Coef} {n : σ → ℕ} {C Z : Set H} {α : Type*}

theorem IsMult.isWeight {f : σ → P → Cl} (h : IsMult f) : IsWeight fun i (_ : H) z => ‖f i z‖₊ := ⟨fun _ => .const _, fun R _ => h.le R⟩

theorem exists_nef_le {R} (h : NefOn 𝕜 (region P R) ω) : ∃ c, ∀ z ∈ region P R, ω z ≤ c := by
  obtain ⟨s, k, e⟩ := h
  choose! n b using fun f m => (k f m).exists_bound
  exact ⟨s.sup fun f => ℓ ^ (n f * (R + 1)), fun z m => e m ▸ Finset.sup_mono_fun fun f k => b f k R z m⟩

namespace IsWeight

theorem uniform (h : IsWeight ρ) (R) (c : IsCompact C) (s : Z ⊆ C) {l : Filter α} {p : α → H → Prop}
    (e : ∀ a g g', (∀ i, EqOn (ρ i g) (ρ i g') (region P R)) → p a g → p a g') (k : ∀ g ∈ Z, ∀ᶠ a in l, p a g) : ∀ᶠ a in l, ∀ g ∈ Z, p a g :=
  (h.step R).uniform c s (fun a g g' h => e a g g' fun i z m => congrFun₂ h i ⟨z, m⟩) k

theorem exists_partition (h : IsWeight ρ) (R) (c : IsCompact C) (s : Z ⊆ C) (m : MeasurableSet Z) :
    ∃ (n : ℕ) (Y : Fin n → Set H) (x : Fin n → H), (∀ k, MeasurableSet (Y k)) ∧ Pairwise (Disjoint on Y) ∧ ⋃ k, Y k = Z ∧ (∀ k, x k ∈ Y k) ∧
      ∀ k, ∀ g ∈ Y k, ∀ i, EqOn (ρ i g) (ρ i (x k)) (region P R) :=
  let ⟨n, Y, x, a, b, c, d, e⟩ := (h.step R).exists_partition c s m; ⟨n, Y, x, a, b, c, d, fun k g h i z m => congrFun₂ (e k g h) i ⟨z, m⟩⟩

theorem eventually_le (h : IsWeight ρ) (R) (c : IsCompact C) : ∀ᶠ t in atTop, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ z ∈ region P R, ρ i g z ≤ size t i := by
  have e {t i g g'} (e : ∀ i, EqOn (ρ i g) (ρ i g') (region P R)) (l : ∀ z ∈ region P R, ρ i g z ≤ size t i) (z m) := (e i m).ge.trans (l z m)
  have : ∀ᶠ t in atTop, ∀ g ∈ C, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ρ i g z ≤ size t i := h.uniform R c le_rfl (fun _ _ _ k h => h.mono fun _ => e k) fun g _ =>
    let ⟨t, h⟩ := h.le R g; (eventually_ge_atTop t).mono fun _ l => h.mono fun _ h z m => (h z m).trans (size_mono l)
  exact this.mono fun _ => h.uniform R c le_rfl fun _ _ _ => e

theorem of_locally (h : ∀ R C, IsCompact C → ∃ τ : σ → H → P → ℝ≥0, IsWeight τ ∧ ∀ i, ∀ g ∈ C, EqOn (ρ i g) (τ i g) (region P R)) : IsWeight ρ := by
  refine ⟨fun R => .of_locally (β := σ → region P R → ℝ≥0) fun C c => ?_, fun R g => ?_⟩
  · obtain ⟨τ, w, e⟩ := h R C c
    exact ⟨_, w.step R, fun g a g' b k => funext₂ fun i z => by rw [e i g a z.2, e i g' b z.2]; exact congrFun₂ k i z⟩
  · obtain ⟨τ, w, e⟩ := h R {g} isCompact_singleton
    exact (w.le R g).imp fun _ h => h.mono fun i h z m => (e i g rfl m).trans_le (h z m)

theorem bind {p : H → α} (s : IsStep p) {ρ : α → σ → H → P → ℝ≥0} (h : ∀ g, IsWeight (ρ (p g))) : IsWeight fun i g => ρ (p g) i g := by
  refine ⟨fun R C c => ?_, fun R g => (h g).le R g⟩
  have := (s.finite_image c).to_subtype
  have k (a : p '' C) : IsWeight (ρ a) := let ⟨g, _, e⟩ := a.2; e ▸ h g
  obtain ⟨S, m, e⟩ := s.prodMk (.pi fun a => (k a).step R) C c
  refine ⟨S, m, fun g a g' b h => ?_⟩
  obtain ⟨x, y⟩ := Prod.mk.inj (e g a g' b h)
  simpa only [x] using congrFun y ⟨_, g, a, rfl⟩

theorem of_bounded (h : ∀ R, ∃ c, ∀ z ∈ region P R, ω z ≤ c) : IsWeight fun (_ : σ) (_ : H) => ω :=
  ⟨fun _ => .const _, fun R _ => let ⟨c, l⟩ := h R; ⟨1, (const_le_size c one_pos).mono fun _ h z m => (l z m).trans h⟩⟩

protected theorem const (c : ℝ≥0) : IsWeight fun (_ : σ) (_ : H) (_ : P) => c := of_bounded fun _ => ⟨c, by simp⟩

theorem map (a : IsWeight ρ) (F : σ → ℝ≥0 → ℝ≥0) (h : ∀ R g, ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, F i (ρ i g z) ≤ size t i) :
    IsWeight fun i g z => F i (ρ i g z) := ⟨fun R => (a.step R).map fun x i z => F i (x i z), h⟩

theorem map₂ (a : IsWeight ρ) (b : IsWeight τ) (F : ℝ≥0 → ℝ≥0 → ℝ≥0) (h : ∀ s t, ∃ u, ∀ i : σ, ∀ x ≤ size s i, ∀ y ≤ size t i, F x y ≤ size u i) :
    IsWeight fun i g z => F (ρ i g z) (τ i g z) := by
  refine ⟨fun R => (a.step R).map₂ (b.step R) fun x y i z => F (x i z) (y i z), fun R g => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a.le R g) (b.le R g)
  exact (h s t).imp fun u h => by filter_upwards [a, b] with i a b z m using h i _ (a z m) _ (b z m)

protected theorem mul (a : IsWeight ρ) (b : IsWeight τ) : IsWeight fun i g z => ρ i g z * τ i g z :=
  a.map₂ b (· * ·) fun s t => ⟨s + t, fun i _ a _ b => size_add s t i ▸ mul_le_mul' a b⟩

protected theorem sup (a : IsWeight ρ) (b : IsWeight τ) : IsWeight fun i g z => ρ i g z ⊔ τ i g z :=
  a.map₂ b (· ⊔ ·) fun s t => ⟨s ⊔ t, fun i x a y b => by grw [a, b]; simp⟩

protected theorem inf (a : IsWeight ρ) (b : IsWeight τ) : IsWeight fun i g z => ρ i g z ⊓ τ i g z := a.map₂ b (· ⊓ ·) fun s _ => ⟨s, fun _ _ a _ _ => inf_le_of_left_le a⟩

protected theorem div (a : IsWeight ρ) (b : IsMetric τ) : IsWeight fun i g z => ρ i g z / τ i g z := by
  refine a.mul (b.map (fun _ x => x⁻¹) fun R g => ?_)
  obtain ⟨t, h⟩ := b.ge R g
  exact ⟨-t, h.mono fun i h z m => size_neg t i ▸ inv_anti₀ (size_pos ..) (h z m)⟩

protected theorem rpow (a : IsWeight ρ) {r : ℝ} (p : 0 ≤ r) : IsWeight fun i g z => ρ i g z ^ r :=
  a.map (fun _ x => x ^ r) fun R g => let ⟨t, h⟩ := a.le R g; ⟨r * t, h.mono fun i h z m => size_rpow t i r ▸ NNReal.rpow_le_rpow (h z m) p⟩

protected theorem pow (a : IsWeight ρ) (n : ℕ) : IsWeight fun i g z => ρ i g z ^ n := by simpa using a.rpow n.cast_nonneg

theorem power {τ : H → P → ℝ≥0} (a : IsWeight fun _ : σ => τ) (c : IsCount n) : IsWeight fun i g z => τ g z ^ n i := by
  refine a.map (fun i x => x ^ n i) fun R g => ?_
  obtain ⟨t, h⟩ := a.le R g
  obtain ⟨j, l⟩ := h.exists
  exact (c.pow_le_size (size t j)).imp fun _ h => h.mono fun i h z m => by grw [l z m, h]

theorem profile {τ : H → P → ℝ≥0} (a : IsWeight fun _ : σ => τ) {p : H → ℝ} (s : IsStep p) : IsWeight fun (i : σ) g z => τ g z ^ expo (p g) i :=
  bind s (ρ := fun t i g z => τ g z ^ expo t i) fun _ => a.power (.expo _)

protected theorem prod {s : Finset α} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a ∈ s, IsWeight (ρ a)) : IsWeight fun i g z => ∏ a ∈ s, ρ a i g z := by
  simpa only [Finset.prod_fn] using s.prod_induction ρ IsWeight (fun _ _ => .mul) (.const 1) h

protected theorem finsetSup {s : Finset α} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a ∈ s, IsWeight (ρ a)) : IsWeight fun i g z => s.sup (ρ · i g z) := by
  convert Finset.sup_induction (p := IsWeight) (.const 0) (fun _ a _ => a.sup) h; simp only [Finset.sup_apply]

protected theorem ite [DecidablePred (· ∈ Z)] (m : MeasurableSet Z) (a : IsWeight ρ) (b : IsWeight τ) :
    IsWeight fun i g z => if g ∈ Z then ρ i g z else τ i g z := by
  classical
  convert bind (isStep_mem m) (ρ := fun p => if p then ρ else τ) fun g => by split_ifs <;> assumption
  split_ifs <;> rfl

protected theorem comp (h : IsWeight ρ) {u : H' → H} (c : Continuous u) (m : Measurable u) {φ : Q → P} (k : IsFn 𝕜 φ) :
    IsWeight fun i g z => ρ i (u g) (φ z) := by
  choose R l using k.exists_mapsTo
  exact ⟨fun S => ((h.step (R S)).comp c m).map fun x i (z : region Q S) => x i ⟨_, l S z.2⟩, fun S g =>
    (h.le (R S) (u g)).imp fun _ h => h.mono fun _ h _ m => h _ (l S m)⟩

theorem leaf (h : IsWeight ρ) (g : H) : IsWeight fun i (_ : H') => ρ i g := ⟨fun _ => .const _, fun R _ => h.le R g⟩

end IsWeight

theorem _root_.SteinbergRankThree.Half.Nef.isWeight (h : Nef 𝕜 ω) : IsWeight fun (_ : σ) (_ : H) => ω := .of_bounded fun R => exists_nef_le (h R)

theorem IsWeight.isMetric (h : IsWeight ρ) (k : ∀ R g, ∃ c > 0, ∀ i, ∀ z ∈ region P R, c ≤ ρ i g z) : IsMetric ρ :=
  ⟨h, fun R g => let ⟨_, p, l⟩ := k R g; ⟨-1, (size_le_const p neg_one_lt_zero).mono fun i h z m => h.trans (l i z m)⟩⟩

theorem _root_.SteinbergRankThree.Half.Nef.isMetric (h : Nef 𝕜 ω) (p : ∀ z, 0 < ω z) : IsMetric fun (_ : σ) (_ : H) => ω :=
  h.isWeight.isMetric fun R _ => ((domain_region 𝕜 R).exists_pos (h R) fun z _ => p z).imp fun _ h => ⟨h.1, fun _ => h.2⟩

theorem _root_.SteinbergRankThree.Half.Ample.isMetric (h : Ample ω) : IsMetric fun (_ : σ) (_ : H) => ω := (h.nef ⊥).isMetric h.1

namespace IsMetric

theorem eventually_ge (h : IsMetric ρ) (R) (c : IsCompact C) : ∀ᶠ t in atBot, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ z ∈ region P R, size t i ≤ ρ i g z := by
  have e {t i g g'} (e : ∀ i, EqOn (ρ i g) (ρ i g') (region P R)) (l : ∀ z ∈ region P R, size t i ≤ ρ i g z) (z m) := (l z m).trans_eq (e i m)
  have : ∀ᶠ t in atBot, ∀ g ∈ C, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, size t i ≤ ρ i g z := h.uniform R c le_rfl (fun _ _ _ k h => h.mono fun _ => e k) fun g _ =>
    let ⟨t, h⟩ := h.ge R g; (eventually_le_atBot t).mono fun _ l => h.mono fun _ h z m => (size_mono l).trans (h z m)
  exact this.mono fun _ => h.uniform R c le_rfl fun _ _ _ => e

theorem eventually_pos (h : IsMetric ρ) (R) (c : IsCompact C) : ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ z ∈ region P R, 0 < ρ i g z :=
  (h.eventually_ge R c).exists.elim fun _ h => h.mono fun _ h g a z b => (size_pos ..).trans_le (h g a z b)

theorem mono (h : IsMetric ρ) (w : IsWeight τ) (l : ∀ R g, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ρ i g z ≤ τ i g z) : IsMetric τ :=
  ⟨w, fun R g => (h.ge R g).imp fun _ h => (h.and (l R g)).mono fun _ h z m => (h.1 z m).trans (h.2 z m)⟩

theorem of_locally (h : ∀ R C, IsCompact C → ∃ τ : σ → H → P → ℝ≥0, IsMetric τ ∧ ∀ i, ∀ g ∈ C, EqOn (ρ i g) (τ i g) (region P R)) : IsMetric ρ :=
  ⟨.of_locally fun R C c => (h R C c).imp fun _ h => ⟨h.1.1, h.2⟩, fun R g => let ⟨_, w, e⟩ := h R {g} isCompact_singleton
    (w.ge R g).imp fun _ h => h.mono fun i h z m => (h z m).trans (e i g rfl m).ge⟩

theorem bind {p : H → α} (s : IsStep p) {ρ : α → σ → H → P → ℝ≥0} (h : ∀ g, IsMetric (ρ (p g))) : IsMetric fun i g => ρ (p g) i g :=
  ⟨.bind s fun g => (h g).1, fun R g => (h g).ge R g⟩

protected theorem const {c : ℝ≥0} (p : 0 < c) : IsMetric fun (_ : σ) (_ : H) (_ : P) => c := (IsWeight.const c).isMetric fun _ _ => ⟨c, p, by simp⟩

protected theorem size (t) : IsMetric fun (i : σ) (_ : H) (_ : P) => size t i := ⟨⟨fun _ => .const _, fun _ _ => ⟨t, by simp⟩⟩, fun _ _ => ⟨t, by simp⟩⟩

protected theorem height : IsMetric fun (_ : σ) (_ : H) (z : P) => height z :=
  (IsWeight.of_bounded fun _ => ⟨_, fun _ => mem_region_iff_height.1⟩).isMetric fun _ _ => ⟨1, by simp⟩

protected theorem mul (a : IsMetric ρ) (b : IsMetric τ) : IsMetric fun i g z => ρ i g z * τ i g z := by
  refine ⟨a.1.mul b.1, fun R g => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a.ge R g) (b.ge R g)
  exact ⟨s + t, by filter_upwards [a, b] with i a b z m; grw [size_add, a z m, b z m]⟩

protected theorem inv (a : IsMetric ρ) : IsMetric fun i g z => (ρ i g z)⁻¹ := by
  refine ⟨by simpa using (IsWeight.const 1).div a, fun R g => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a.ge R g) (a.le R g)
  exact ⟨-t, by filter_upwards [a, b] with i a b z m using size_neg t i ▸ inv_anti₀ ((size_pos ..).trans_le (a z m)) (b z m)⟩

protected theorem div (a : IsMetric ρ) (b : IsMetric τ) : IsMetric fun i g z => ρ i g z / τ i g z := a.mul b.inv

theorem sup_right (a : IsMetric ρ) (b : IsWeight τ) : IsMetric fun i g z => ρ i g z ⊔ τ i g z := a.mono (a.1.sup b) (by simp)

theorem sup_left (a : IsMetric ρ) (b : IsWeight τ) : IsMetric fun i g z => τ i g z ⊔ ρ i g z := a.mono (b.sup a.1) (by simp)

protected theorem inf (a : IsMetric ρ) (b : IsMetric τ) : IsMetric fun i g z => ρ i g z ⊓ τ i g z := by
  refine ⟨a.1.inf b.1, fun R g => ?_⟩
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (a.ge R g) (b.ge R g)
  exact ⟨s ⊓ t, by filter_upwards [a, b] with i a b z m; grw [← a z m, ← b z m]; simp⟩

protected theorem rpow (a : IsMetric ρ) (r : ℝ) : IsMetric fun i g z => ρ i g z ^ r := by
  have k {ρ : σ → H → P → ℝ≥0} (a : IsMetric ρ) {r : ℝ} (p : 0 ≤ r) : IsMetric fun i g z => ρ i g z ^ r :=
    ⟨a.1.rpow p, fun R g => let ⟨t, h⟩ := a.ge R g; ⟨r * t, h.mono fun i h z m => size_rpow t i r ▸ NNReal.rpow_le_rpow (h z m) p⟩⟩
  exact (le_total 0 r).elim (k a) fun p => by simpa [NNReal.rpow_neg] using (k a (neg_nonneg.2 p)).inv

protected theorem pow (a : IsMetric ρ) (n : ℕ) : IsMetric fun i g z => ρ i g z ^ n := by simpa using a.rpow n

theorem power {τ : H → P → ℝ≥0} (a : IsMetric fun _ : σ => τ) (c : IsCount n) : IsMetric fun i g z => τ g z ^ n i := by
  refine ⟨a.1.power c, fun R g => ?_⟩
  obtain ⟨t, h⟩ := a.ge R g
  obtain ⟨j, l⟩ := h.exists
  exact (c.size_le_pow (size_pos t j)).imp fun _ h => h.mono fun i h z m => by grw [h, l z m]

theorem profile {τ : H → P → ℝ≥0} (a : IsMetric fun _ : σ => τ) {p : H → ℝ} (s : IsStep p) : IsMetric fun (i : σ) g z => τ g z ^ expo (p g) i :=
  bind s (ρ := fun t i g z => τ g z ^ expo t i) fun _ => a.power (.expo _)

protected theorem prod {s : Finset α} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a ∈ s, IsMetric (ρ a)) : IsMetric fun i g z => ∏ a ∈ s, ρ a i g z := by
  simpa only [Finset.prod_fn] using s.prod_induction ρ IsMetric (fun _ _ => .mul) (.const one_pos) h

protected theorem ite [DecidablePred (· ∈ Z)] (m : MeasurableSet Z) (a : IsMetric ρ) (b : IsMetric τ) :
    IsMetric fun i g z => if g ∈ Z then ρ i g z else τ i g z :=
  ⟨a.1.ite m b.1, fun R g => by split_ifs; exacts [a.ge R g, b.ge R g]⟩

protected theorem comp (h : IsMetric ρ) {u : H' → H} (c : Continuous u) (m : Measurable u) {φ : Q → P} (k : IsFn 𝕜 φ) :
    IsMetric fun i g z => ρ i (u g) (φ z) :=
  ⟨h.1.comp c m k, fun S g => let ⟨R, l⟩ := k.exists_mapsTo S; (h.ge R (u g)).imp fun _ h => h.mono fun _ h _ m => h _ (l m)⟩

theorem leaf (h : IsMetric ρ) (g : H) : IsMetric fun i (_ : H') => ρ i g := ⟨h.1.leaf g, fun R _ => h.ge R g⟩

end IsMetric

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsMetric _); first
  | ordinary_by IsMetric.size, IsMetric.height, IsMetric.mul, IsMetric.inv, IsMetric.div, IsMetric.sup_right, IsMetric.sup_left, IsMetric.inf,
      IsMetric.pow, IsMetric.rpow, IsMetric.power, IsMetric.profile, IsMetric.prod, IsMetric.ite, Ample.isMetric
  | (with_reducible apply IsMetric.const); first | exact ell_pos | positivity)

macro_rules | `(tactic| ordinary) => `(tactic| (with_reducible show IsWeight _); first
  | (with_reducible solve_by_elim (maxDepth := 3) -exfalso -symm -constructor [IsMetric.toIsWeight, IsNef.toIsWeight, IsWide.toIsWeight, Nef.isWeight])
  | ordinary_by IsWeight.const, IsWeight.mul, IsWeight.div, IsWeight.sup, IsWeight.inf, IsWeight.pow, IsWeight.power, IsWeight.profile, IsWeight.prod,
      IsWeight.finsetSup, IsWeight.ite, IsMult.isWeight, IsMetric.toIsWeight
  | (with_reducible refine IsWeight.rpow ?_ (by positivity)); ordinary)

end SteinbergRankThree.Lam
