import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Koszul

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ κ' : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ}
  {ρ : σ → H → P → ℝ≥0} {τ : κ → σ → H → P → ℝ≥0}

section

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [Fintype κ] {v : κ' → ℤ} {M : κ → κ' → ℤ}

variable (v M) in
private def splitting (X : κ → Submodule R V) : Submodule R V where
  carrier := {s | ∃ x : κ → V, (∀ b, x b ∈ X b) ∧ ∀ a, v a • s = ∑ b, M b a • x b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨x, a, b⟩ ⟨y, c, d⟩ => ⟨x + y, fun k => add_mem (a k) (c k), by simp [b, d, Finset.sum_add_distrib]⟩
  smul_mem' r _ := fun ⟨x, a, b⟩ => ⟨r • x, fun k => Submodule.smul_mem _ r (a k), by simp [← smul_comm r, b, Finset.smul_sum]⟩

end

namespace Label

variable (L : Label K P Γ H)

theorem T_eq_of_same {j' : Cocycle σ P Γ} {ρ'} (h : j.Same j') (e : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z = ρ' i g z) : L.T j ρ = L.T j' ρ' := by
  lamination_instances P Γ H
  rw [T, T, L.sections_congr h]; congr 2; ext
  constructor <;> exact fun l => Cuts.Le.mono l fun _ => e.mono fun _ e => by simp [e]

theorem generate {W : Set H} (C : Colouring p W) (n : IsWide p.ω ρ) (k : j.Keeps ρ) : ∃ δ > (0 : ℝ), ∀ v ≥ 0, ∀ u > (0 : ℝ), C.m * u ≤ δ + v →
    L.T (j * p.cocycle (v + u)) (ρ * p.weight (v + u)) = ⨆ c, (L.T (j * p.cocycle v) (ρ * p.weight v)).map (C.net.scalar L.toCuts u c) := by
  lamination_instances P Γ H
  obtain ⟨δ, n, d : 0 < δ⟩ := ((n.eventually p.ample).and self_mem_nhdsWithin).exists
  exact ⟨δ, d, fun v a u b l => by
    have e (v) (a : 0 ≤ v) : L.T (j / p.cocycle δ * C.net.cocycle (δ + v)) ((fun i g z => ρ i g z / p.ω z ^ expo δ i) * C.net.weight (δ + v)) =
      L.T (j * p.cocycle v) (ρ * p.weight v) := L.T_eq_of_same
      (fun _ => (scaledExponent_add d.le a).mono fun i e => by ext; simp [div_eq_mul_inv, e, pow_add, ← mul_assoc])
      ((scaledExponent_add d.le a).mono fun i e g z => by simp [Polarisation.weight, e, pow_add, ← mul_assoc])
    rw [← e v a, ← e _ (by positivity), ← add_assoc]
    exact (C.net.regular L n (.div (by simpa) (p.keeps_weight δ))).eq_iSup (by positivity) b (by dsimp; linarith)⟩

variable (p) [Fintype κ] {v : κ' → ℤ} {M : κ → κ' → ℤ} {w : ℝ}

theorem split_of_le (n : IsWide p.ω ρ) (k : j.Keeps ρ) (n' : ∀ b, IsWeight (τ b)) (k' : ∀ b, j.Keeps (τ b)) (C)
    (h : ∀ s ∈ L.sections j, L.Le s ρ → ∃ x : κ → L.Fun, (∀ b, L.Le (x b) fun i g z => size C i * τ b i g z) ∧
      ∀ a, v a • s = ∑ b, M b a • x b) (pos : 0 < w) : ∀ s ∈ L.T (j * p.cocycle w) (ρ * p.weight w),
        ∃ x : κ → L.Fun, (∀ b, x b ∈ L.T (j * p.cocycle w) (τ b * p.weight w)) ∧ ∀ a, v a • s = ∑ b, M b a • x b := by
  lamination_instances P Γ H
  obtain ⟨D, -⟩ := L.exists_near p
  obtain ⟨δ, d, gen⟩ := L.generate D n k
  have all (w) (a : 0 < w) : L.T (j * p.cocycle w) (ρ * p.weight w) ≤
      splitting v M fun b => .span _ {s | L.Le s fun i g z => τ b i g z * p.weight w i g z} := by
    obtain ⟨r, u, b, l, rfl⟩ : ∃ r : ℕ, ∃ u > (0 : ℝ), D.m * u ≤ δ ∧ w = r * u := by
      obtain ⟨r, l⟩ := exists_nat_gt (D.m * w / δ)
      have : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) l
      exact ⟨r, w / r, by positivity, by rw [← mul_div_assoc, div_le_comm₀ this d]; exact l.le, by field_simp⟩
    clear a
    induction r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, p.cocycle_zero, p.weight_zero, Pi.one_apply, mul_one]
      intro s m
      obtain ⟨m, t, l⟩ := (L.mem_T n.1).1 m
      obtain ⟨x, a, b⟩ := h (op (dilate K (-t)) • s) (Submodule.smul_mem _ _ m) ((Cuts.le_dilate.2 l).trans fun _ _ _ => by simp [size_neg])
      rw [show s = op (dilate K t) • op (dilate K (-t)) • s by rw [smul_smul, ← op_mul, ← dilate_add]; simp]
      exact Submodule.smul_mem _ _ ⟨x, fun b => Cuts.mem_span_le.2 ⟨C, a b⟩, b⟩
    | succ r ih =>
      have a : 0 ≤ r * u := by positivity
      rw [Nat.cast_succ, add_one_mul, gen _ a u b (by linarith)]
      refine iSup_le fun c => Submodule.map_le_iff_le_comap.2 (ih.trans fun s ⟨x, m, e⟩ => ⟨fun k => D.net.scalar L.toCuts u c (x k), fun k => ?_,
        fun a => by simp only [← map_zsmul, e, map_sum]⟩)
      refine Cuts.mem_span_le.2 ((Cuts.mem_span_le.1 (m k)).imp fun t l => ?_)
      simp only [← mul_assoc] at l ⊢
      exact D.net.le_scalar_add l (by ordinary) a b c
  obtain ⟨u, y, b, l, rfl⟩ : ∃ u y : ℝ, 0 < u ∧ y = D.m * u + u ∧ w = y + u := ⟨w / (D.m + 2), _, by positivity, rfl, by field_simp; ring⟩
  have a : 0 < y := by rw [l]; positivity
  change _ ≤ splitting v M _
  rw [gen y a.le u b (by linarith)]
  refine iSup_le fun c => Submodule.map_le_iff_le_comap.2 fun s m => ?_
  obtain ⟨x, le, eq⟩ := all y a m
  obtain ⟨_, pk⟩ := D.peak c
  have mu := pk.isFn.isMult_pow (.expo (σ := σ) u)
  have this q : let φ := L.only (D.Z c) (L.mul (fun i z => D.θ c z ^ expo u i) (x q))
      L.Decays (j * p.cocycle (y + u)) φ ∧ L.series (j * p.cocycle (y + u)) φ ∈ L.T (j * p.cocycle (y + u)) (τ q * p.weight (y + u)) := by
    obtain ⟨t, l⟩ := Cuts.mem_span_le.1 (le q)
    have wt w := (IsMetric.size t).1.mul ((n' q).mul (p.isMetric w).1)
    replace l := (l.mul (wt y) mu).only (D.measurable c) fun _ => .of_forall fun _ _ _ _ _ => le_rfl
    have kp := ((k' q).mul (p.keeps_weight (y + u))).mul_left (.const (size t))
    have cmp : ∀ᶠ i in σ.𝒰, ∀ η g z, ‖D.θ c z‖₊ ≤ η * p.ω z →
        ‖D.θ c z ^ expo u i‖₊ * (size t i * (τ q i g z * p.weight y i g z)) ≤ η ^ expo u i * (size t i * (τ q i g z * p.weight (y + u) i g z)) :=
      (scaledExponent_add a.le b.le).mono fun i e η g z l => by grw [nnnorm_pow, l]; simp only [Polarisation.weight, e]; exact le_of_eq (by ring)
    refine ⟨L.decays_of_le l (kp.decays_of_ratio (wt _) (mu.isWeight.mul (wt y)) fun T => ?_), (L.mem_T ((n' q).mul (p.isMetric _).1)).2
      ⟨L.series_mem _, t, L.le_series (l.mono fun _ => cmp.mono fun i h g _ z _ => by simpa using h 1 g z (by simp [pk.le])) (wt _) kp⟩⟩
    obtain ⟨η, p, e⟩ := exists_pos_pow_exponent_le_size (σ := σ) b T
    refine (pk.eventually_mem p).exists.imp fun R r _ => ?_
    filter_upwards [e, cmp] with i e cmp g z m; grw [cmp η g z (not_lt.1 (mt (r z) m.2)), e]
  refine ⟨_, fun q => (this q).2, fun r => ?_⟩
  have sc : IsScalar (fun γ : Γ => γ • D.Z c) ((p.cocycle u).orbit fun (i : σ) z => D.θ c z ^ expo u i) := by
    unfold Cocycle.orbit; simpa [mul_pow] using D.net.isScalar b c
  have e := L.scalar_orbit (j'' := j * p.cocycle (y + u)) sc (D.subset c)
    (fun _ => (scaledExponent_add a.le b.le).mono fun i e z => by simp [e]; ring) (zsmul_mem m.1 (v r))
  unfold Cocycle.orbit at e; simp only [Polarisation.cocycle_toFun, ← mul_pow] at e
  refine (map_zsmul ..).symm.trans (e.trans (HasSum.tsum_eq ?_))
  simp only [eq, map_sum, map_zsmul]; exact hasSum_sum fun q _ => (this q).1.hasSum.const_smul _

theorem split [Finite κ'] (n : IsWide p.ω ρ) (k : j.Keeps ρ) (n' : ∀ b, IsWeight (τ b)) (k' : ∀ b, j.Keeps (τ b))
    (h : Splits L.window v M ρ τ) (pos : 0 < w) : ∀ s ∈ L.T (j * p.cocycle w) (ρ * p.weight w),
      ∃ x : κ → L.Fun, (∀ b, x b ∈ L.T (j * p.cocycle w) (τ b * p.weight w)) ∧ ∀ a, v a • s = ∑ b, M b a • x b := by
  lamination_instances P Γ H
  obtain ⟨C, h⟩ := h
  refine L.split_of_le p n k n' k' C (pos := pos) fun s _ l => (Cuts.transfer (s := fun _ => s) (fun a => (Cuts.Models.var ()).intSmul (v a))
    (fun a => .sum (F := .univ) fun b _ => (Cuts.Models.var b).intSmul (M b a)) (fun _ => n.1) (by ordinary) (fun _ => l) ?_).imp
      fun x h => ⟨h.1, fun a => (h.2 a).symm⟩
  filter_upwards [h] with 𝕜 h
  filter_upwards [L.shadow_obeys 𝕜 _ _] with x ob _ R T δ d
  obtain ⟨R', h⟩ := h R T
  replace h := ((n.step R').prodMk (.pi fun b => (n' b).step R)).uniform L.bounded subset_closure (fun i g g' e h f m => by
    simp only [Prod.mk.injEq, funext_iff, Subtype.forall] at e
    exact (h f (Sec_mono le_rfl (fun z r => (e.1 i z r).ge) m)).imp fun x a => ⟨fun b => Sec_mono le_rfl (fun z r => by rw [e.2 b i z r]) (a.1 b), a.2⟩) h
  filter_upwards [h, ob.2.2 () R'] with i h m
  obtain ⟨y, a, b⟩ := h _ (ob.1 i) _ m
  exact ⟨y, fun b => Sec_mono le_rfl (fun z _ => le_mul_of_one_le_left' (one_le_size.2 d.le)) (a b), fun n _ z r => by
    rw [← nnnorm_neg]; simpa using b n z r⟩

end Label

end SteinbergRankThree.Lam
