import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.MonomialBases
import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.CongruentModel
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Main

noncomputable section
namespace SteinbergForms.Legs
open Abelian hiding Model
open GaussianFoundations Maass Theta Ordinary Filter Topology MvPowerSeries Matrix Submodule
open Heights (fld fld_mono)
open Congr (integralSections₂ good)
open GaussianFoundations.Motives (GalQ)
open scoped Kronecker

variable {V V' ι κ α I I' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V'] [Fintype ι] [Fintype κ] [Fintype I] [Fintype I']
  {x : Problem V ι α} {y : Problem V' κ α} {τ : Scale} {p₀ : ℕ} {s ν c H Δ δ : ℝ} {P : QPlace} {σ : Qbar →+* Qbar}

theorem Ordinary.exists_square {k : Type} [Field k] (S : Set (I → k)) : ∃ M : Matrix I I k, (∀ u, M u = 0 ∨ M u ∈ S) ∧ ∀ z, M *ᵥ z = 0 → ∀ r ∈ S, r ⬝ᵥ z = 0 := by
  obtain ⟨v, m, sp, -⟩ := exists_fun_fin_finrank_span_eq k S
  obtain ⟨g⟩ : Nonempty (Fin (Module.finrank k (span k S)) ↪ I) := Function.Embedding.nonempty_of_card_le (by simpa using (span k S).finrank_le)
  refine ⟨Function.extend g v 0, fun u => by classical rw [Function.extend_def]; split <;> simp [m], fun z e r h => ?_⟩
  refine (span_le (p := LinearMap.ker ((dotProductBilin k k).flip z))).2 (Set.range_subset_iff.2 fun j => ?_) (sp.ge (subset_span h))
  rw [← g.injective.extend_apply v 0]; exact congrFun e (g j)

namespace Problem

variable (x τ p₀ s ν H) in
structure Rows where
  basis : x.polarised.Basis τ s
  dim : ∀ᶠ i in τ.𝒰, basis.dim i = x.dim ⌈s * τ.N i⌉₊
  good : ∀ᶠ K in atTop, ∀ᶠ i in τ.𝒰, ∀ P u, basis.sec i u ∈ good P x K ⌈s * τ.N i⌉₊
  K : Finset Qbar
  mat : α → ∀ i, Matrix (Fin (basis.dim i)) (Fin (basis.dim i)) Qbar
  whole (a) : Whole K H (mat a)
  ker (a) : ∀ᶠ i in τ.𝒰, LinearMap.ker (mat a i).mulVecLin = basis.ker (x.site a, ν * x.order a) i
  rows : ∀ᶠ i in τ.𝒰, ∀ a u, ∃ μ, (∀ P : QPlace, p₀ < P.p → x.IsIntegralAt P ⌈s * τ.N i⌉₊ a μ) ∧ (∀ f, x.Vanishes (ν * x.order a * τ.N i) f → μ f = 0) ∧
    ∀ v, mat a i u v = μ (basis.sec i v (x.site a))

theorem mem_ideal {f} : f ∈ x.polarised.ideal ν ↔ x.Vanishes ν f := x.polarised.mem_ideal.trans vanishes_iff.symm

theorem mem_ker {b : x.polarised.Basis τ s} {a i z} : z ∈ b.ker a i ↔ x.Vanishes (a.2 * τ.N i) (∑ u, z u • b.sec i u a.1) := mem_ideal

theorem weight_lt {d : ι →₀ ℕ} {a b o : ℝ} (k : Finsupp.weight x.weight d < o * a) (z : 0 ≤ a) (l : a ≤ b) : Finsupp.weight x.weight d < o * b := by
  have : 0 ≤ Finsupp.weight x.weight d := Finset.sum_nonneg fun i _ => nsmul_nonneg (x.weight_pos i).le _
  have := pos_of_mul_pos_left (this.trans_lt k) z
  grw [← l]; exact k

theorem Vanishes.of_mul_le {f} {a b o : ℝ} (h : x.Vanishes (o * b) f) (z : 0 ≤ a) (l : a ≤ b) : x.Vanishes (o * a) f := fun d k => h d (weight_lt k z l)

theorem tendsto_ceil (h : 0 < s) : Tendsto (fun i => (⌈s * τ.N i⌉₊ / τ.N i : ℝ)) τ.𝒰 (𝓝 s) :=
  (tendsto_nat_ceil_mul_div_atTop h.le).comp (tendsto_natCast_atTop_iff.2 τ.tendsto_N)

theorem HeightLe.nonempty_rows (h : x.HeightLe p₀ c) (τ) (pos : 0 < s) (ν0 : 0 ≤ ν) (ν1 : ν ≤ s) (l : c * s < H) : Nonempty (x.Rows τ p₀ s ν H) := by
  classical
  obtain ⟨S, K, C, gen, h⟩ := h
  obtain ⟨b, mem, -, dim⟩ := gen.exists_basis pos (tendsto_ceil (τ := τ) pos) 1
  have N (i) : (0 : ℝ) < τ.N i := mod_cast (τ.base_pos i).trans_le (τ.base_le i)
  have n (i) : 0 < ⌈s * τ.N i⌉₊ := Nat.ceil_pos.2 (mul_pos pos (N i))
  choose! μ lead int small using fun i a d (l : Finsupp.weight x.weight d < ν * x.order a * τ.N i) => h _ (n i) a d
    (weight_lt (a := ν * τ.N i) (by linarith) (by positivity) (by grw [ν1, ← Nat.le_ceil]))
  choose M row ker using fun a i => exists_square ((fun d v => μ i a d (b.sec i v (x.site a))) '' {d | Finsupp.weight x.weight d < ν * x.order a * τ.N i})
  have rows (i a u) : ∃ μ, (∀ P : QPlace, p₀ < P.p → x.IsIntegralAt P ⌈s * τ.N i⌉₊ a μ) ∧ (∀ f, x.Vanishes (ν * x.order a * τ.N i) f → μ f = 0) ∧
      ∀ v, M a i u v = μ (b.sec i v (x.site a)) := by
    obtain e | ⟨d, l, e⟩ := row a i u
    · exact ⟨0, by simp [IsIntegralAt, e]⟩
    obtain ⟨k, -, h⟩ := lead i a d l
    exact ⟨_, int i a d l, fun f v => by rw [h f fun j k => v j (k.trans l), vanishes_iff.1 v d l, mul_zero], congrFun e.symm⟩
  refine ⟨b, dim, gen.eventually_good.mono fun K h => .of_forall fun i P u => h P _ (n i) _ (mem i u), K, M, fun a => ?_, fun a => .of_forall fun i => ?_, .of_forall rows⟩
  · filter_upwards [((tendsto_const_nhds (x := C).div_atTop (tendsto_natCast_atTop_iff.2 τ.tendsto_N)).add
      ((tendsto_ceil pos).const_mul c)).eventually_le_const (u := H) (by simpa)] with i le u v
    obtain e | ⟨d, l, e⟩ := row a i u
    · simp [e, Real.exp_nonneg]
    rw [← e]; refine (small i a d l _ (mem i v)).imp_right fun h e => (h e).trans ?_
    grw [← le, add_mul, Real.exp_add, mul_assoc, div_mul_cancel₀ _ (N i).ne', div_mul_cancel₀ _ (N i).ne', ← Real.add_one_le_exp C]; gcongr; simp
  ext z
  rw [mem_ker]
  refine ⟨fun e => vanishes_iff.2 ?_, fun v => funext fun u => ?_⟩
  swap; · obtain ⟨μ, -, h, e⟩ := rows i a u; simpa [mulVec, dotProduct, e, mul_comm] using h _ v
  by_contra no
  obtain ⟨d, ⟨l, z0⟩, min⟩ := Set.exists_min_image {d | Finsupp.weight x.weight d < ν * x.order a * τ.N i ∧
    coeff d ((Germ.ofMatrix x.frame).pull (∑ u, z u • b.sec i u (x.site a))) ≠ 0} (Finsupp.weight x.weight)
    ((Heights.finite_weight x.weight_pos _).subset fun _ h => h.1.le) (by simpa only [Heights.Deep, not_forall, exists_prop] using! no)
  obtain ⟨k, k0, h⟩ := lead i a d l
  refine mul_ne_zero k0 z0 ((h _ (vanishes_iff.2 fun j lt => by_contra fun z => (min j ⟨lt.trans l, z⟩).not_gt lt)).symm.trans ?_)
  simpa [dotProduct, mul_comm] using ker a i z e _ ⟨d, l, rfl⟩

theorem exists_matrix (onto : Function.Surjective σ) (val : ∀ z, P.v (σ z) = P.v z) {K : Finset Qbar} (normal : ∀ z ∈ K, σ z ∈ K) {n n' m m' r l N : ℕ} {C : ℝ}
    (le : l + C ≤ N) (le' : C ≤ N) {b : I → _} (hb : ∀ u, b u ∈ good P x K n) {b' : I' → _} (hb' : ∀ u, b' u ∈ integralSections₂ P y n')
    (coords : ∀ F ∈ good P y K n', ∃ z : _ → Qbar, ∑ u, z u • b' u = (P.p : Qbar) ^ l • F ∧ ∀ u, z u ∈ fld K ∧ P.v (z u) ≤ 1)
    {g : (Fin m → x.Θ n) →ₛₗ[σ] Fin m' → y.Θ n'} {ρ : (Fin m → x.Θ n) →ₛₗ[σ] Fin r → Qbar} {S : Set (Fin m → x.Θ n)} (top : span Qbar S = ⊤)
    (rat : ∀ F ∈ S, (∀ k, IsOver K (F k).1) ∧ (∀ k, IsOver K (g F k).1) ∧ ∀ j, ρ F j ∈ fld K)
    (int : ∀ F : Fin m → x.Θ n, (∀ k, IsDivisible P x.Λ 0 (F k).1) → (∀ k, IsDivisible P y.Λ 0 (g F k).1) ∧ ∀ j, P.v (ρ F j) ≤ 1) :
    ∃ T : Matrix (I' × Fin m' ⊕ Fin r) (I × Fin m) Qbar, (∀ u v, T u v ∈ fld K ∧ P.v (T u v) ≤ 1) ∧ ∀ z (w : I' × Fin m' → Qbar), (∀ v, P.v (z v) ≤ 1) →
      (∀ u : _ ⊕ Fin r, P.v ((T *ᵥ z) u - Sum.elim w 0 u) ≤ P.v P.p ^ N) → ∃ F : Fin m → x.Θ n, (∀ k, IsDivisible P x.Λ 0 (F k).1) ∧ (∀ j, P.v (ρ F j) ≤ P.v P.p ^ C) ∧
        (∀ k, IsDivisible P y.Λ C ((g F k).1 - ((P.p : Qbar) ^ l)⁻¹ • ∑ u, w (u, k) • b' u)) ∧
        ∀ k a (μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar), σ (μ ((F k).1 a)) = ∑ u, σ (μ (b u a)) * z (u, k) := by
  obtain ⟨e, he⟩ : ∃ e : I × Fin m → Fin m → x.Θ n, ∀ v k, (e v k).1 = if k = v.2 then b v.1 else 0 :=
    ⟨fun v k => ⟨if k = v.2 then b v.1 else 0, by split; exacts [(hb v.1).1.1, zero_mem _]⟩, fun _ _ => rfl⟩
  have ge (v k) : (e v k).1 ∈ good P x K n := by rw [he]; split; exacts [hb _, zero_mem _]
  have int (v) := int (e v) fun k => by simpa [IsDivisible, Congr.Val] using (ge v k).1.2
  have rat (v) : (∀ k, IsOver K (g (e v) k).1) ∧ ∀ j, ρ (e v) j ∈ fld K := by
    have mem := mem_span_subfield (E := Fin m → x.Θ n) (fld K) (fun j : Fin m × (ι →₀ ℕ) => coeff j.2 ∘ₗ .proj 0 ∘ₗ (x.Θ n).subtype ∘ₗ .proj j.1)
      (fun F h => funext fun k => Subtype.ext (Torus.eq_zero_of_jet (F k).2 (a := 0) (MvPowerSeries.ext fun d => h (k, d)))) (x := e v) (top.ge trivial)
      (fun F f j => (rat F f).1 j.1 j.2) fun j => (ge v j.1).2 j.2
    generalize e v = F at mem
    induction mem using span_induction with
    | mem F f => exact (rat F f).2
    | zero => simp [IsOver]
    | add _ _ _ _ a b => rw [map_add, map_add]; exact ⟨fun k d => add_mem (a.1 k d) (b.1 k d), fun j => add_mem (a.2 j) (b.2 j)⟩
    | smul c F _ a =>
      have : σ c ∈ fld K := (Subfield.closure_le (t := (fld K).comap σ)).2 (fun z m => Subfield.subset_closure (normal z m)) c.2
      rw [Subfield.smul_def, g.map_smulₛₗ, ρ.map_smulₛₗ]; exact ⟨fun k d => mul_mem this (a.1 k d), fun j => mul_mem this (a.2 j)⟩
  choose Z eq entry using fun v k => coords (g (e v) k) ⟨⟨(g (e v) k).2, by simpa [IsDivisible, Congr.Val] using (int v).1 k⟩, (rat v).1 k⟩
  refine ⟨fromRows (of fun u v => Z v u.2 u.1) (of fun j v => ρ (e v) j), Sum.forall.2 ⟨fun _ _ => entry .., fun j v => ⟨(rat v).2 j, (int v).2 j⟩⟩, fun z w one near => ?_⟩
  obtain ⟨z, rfl⟩ := onto.comp_left z
  have p0 : (P.p : Qbar) ≠ 0 := mod_cast P.prime.ne_zero
  have anti {a : ℝ} (h : a ≤ N) : P.v P.p ^ N ≤ P.v P.p ^ a := by simpa using NNReal.rpow_le_rpow_of_exponent_ge (P.v.pos_iff.2 p0) P.v_lt.le h
  refine ⟨∑ v, z v • e v, fun k => ?_, fun j => le_trans ?_ ((near (.inr j)).trans (anti le')), fun k => ?_, fun k a μ => ?_⟩
  · simpa [IsDivisible, Congr.Val] using Congr.val_sum (l := z) (fun v => (ge v k).1.2) (by simpa [val] using one)
  · simp [mulVec, dotProduct, mul_comm]
  · convert! Congr.val_sum (c := P.v P.p ^ C) (l := fun u => ((P.p : Qbar) ^ l)⁻¹ * (∑ v, σ (z v) * Z v k u - w (u, k))) (hb' · |>.2) fun u => ?_ using 1
    · simp only [mul_smul, sub_smul, Finset.sum_smul, ← Finset.smul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]; simp only [← Finset.smul_sum, eq, smul_comm (σ _) (_ ^ l : Qbar)]; simp [smul_sub, p0]
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (P.v.pos_iff.2 (pow_ne_zero _ p0)), map_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_add (P.v.ne_zero_iff.2 p0)]
    simpa [mulVec, dotProduct, mul_comm] using (near (.inl (u, k))).trans (anti le)
  simp only [Finset.sum_apply k, Pi.smul_apply, coe_sum, coe_smul, he, Fintype.sum_prod_type, smul_ite, smul_zero, Fintype.sum_ite_eq]; simp [mul_comm]

variable {L : Lin} [World L] (W : AllFields τ L)

def config (x : Problem V ι α) (γ : Qbar →+* Qbar) (s ν : ℝ) : Config L α := (x.polarised.family W γ s).comap fun a => (x.site a, ν * x.order a)

variable [HasAdic W]

theorem exists_full (b : x.polarised.Basis τ s) (pos : 0 < s) : ∃ R : Chart fun i => Fin (b.dim i), IsFull W R := by
  refine (exists_isFull W ⟨Fintype.card ι + 1, ?_⟩ ?_ Set.countable_empty).imp fun _ h => h.2
  · filter_upwards [b.tendsto_dim.eventually_le_const (lt_add_one _), τ.tendsto_N.eventually_gt_atTop 0, (tendsto_natCast_atTop_iff.2 τ.tendsto_N).eventually_ge_atTop
      (s ^ Fintype.card ι * x.A.vol x.polarised.Λ x.polarised.pol + 1)] with i a p b
    rw [Fintype.card_fin, pow_succ']; exact_mod_cast (div_le_iff₀ (by positivity)).1 (a.trans b)
  filter_upwards [b.tendsto_dim.eventually_ne (mul_pos (pow_pos pos _) (Torus.vol_pos x.polarised.posDef)).ne'] with i h
  exact ⟨0, Nat.pos_of_ne_zero fun z => by simp [z] at h⟩

variable [Finite α]

theorem Specialises.exists_matrices [Nonempty κ] (h : Specialises P σ y x Δ δ c) (I : x.Rows τ p₀ s ((1 - δ) * s) H) (large : p₀ < P.p)
    (onto : Function.Surjective σ) (val : ∀ z, P.v (σ z) = P.v z) (s0 : 0 < s) (c0 : 0 < c) (Δ0 : 0 < Δ) (δ0 : 0 < δ) (δ1 : δ < 1) :
    ∃ t, |t - c * s| ≤ δ * (c * s) ∧ ∃ m > 0, ∀ R : Chart fun i => Fin (I.basis.dim i) × Fin m, IsFull W R → ∃ J : α → ∀ i, Matrix _ _ Qbar,
      (∀ a, (∃ K c, Whole K c (J a)) ∧ ∀ᶠ i in τ.𝒰, ∀ u v, P.v (J a i u v - ((I.mat a i).map σ ⊗ₖ (1 : Matrix (Fin m) _ _)) u v) ≤ P.v P.p ^ ⌊Δ * s * τ.N i⌋₊) ∧
      ∀ γ, (y.config W γ t ((1 + 2 * δ) * (c * s))).Below (.ofSubspaces W γ R fun a i => LinearMap.ker (J a i).mulVecLin) (2 * δ) := by
  obtain ⟨K₀, m, m', C, m0, h⟩ := h
  have ceil := tendsto_ceil (τ := τ) s0
  obtain ⟨n, h⟩ := Filter.skolem.1 ((tendsto_degree s0 ceil).eventually h)
  have N (i) : (0 : ℝ) < τ.N i := mod_cast (τ.base_pos i).trans_le (τ.base_le i)
  have near : ∀ᶠ i in τ.𝒰, |n i / τ.N i - c * (⌈s * τ.N i⌉₊ / τ.N i)| ≤ δ * (c * (⌈s * τ.N i⌉₊ / τ.N i)) := h.mono fun i h => by
    simp only [mul_div_assoc', ← sub_div, abs_div, Nat.abs_cast]; gcongr; exact h.1
  have upper : ∀ᶠ i in τ.𝒰, n i / τ.N i ≤ (1 + 2 * δ) * (c * s) := by
    filter_upwards [near, ((ceil.const_mul c).const_mul (1 + δ)).eventually_le_const (u := (1 + 2 * δ) * (c * s)) (by gcongr; linarith)] with i a b
    linarith [(_root_.abs_le.1 a).2]
  obtain ⟨t, -, lim⟩ := exists_limit (a := 0) (upper.mono fun _ h => ⟨by positivity, h⟩)
  have close := le_of_tendsto_of_tendsto (lim.sub (ceil.const_mul c)).abs ((ceil.const_mul c).const_mul δ) near
  have t0 : 0 < t := by nlinarith [(_root_.abs_le.1 close).1, mul_pos c0 s0]
  refine ⟨t, close, m, m0, fun R full => ?_⟩
  obtain ⟨_, _, gen⟩ := y.exists_generators
  obtain ⟨b, l, coords⟩ := gen.exists_coords t0 lim P
  obtain ⟨K, normal, le, good, coords⟩ := ((frequently_atTop.2 QPlace.exists_normal).and_eventually ((eventually_ge_atTop K₀).and (I.good.and coords))).exists
  obtain ⟨k, lt⟩ := exists_nat_gt (l * t + C * s)
  have deep : ∀ᶠ i in τ.𝒰, (l * n i : ℕ) + C * ⌈s * τ.N i⌉₊ ≤ (k * τ.N i : ℕ) := (((lim.const_mul (l : ℝ)).add (ceil.const_mul C)).eventually_le_const lt).mono fun i h => by
    push_cast; rw [← div_le_iff₀ (N i)]; convert h using 1; ring
  have ne : ∀ᶠ _ : τ in τ.𝒰, m' ≠ 0 := by
    filter_upwards [h] with i h
    have : 0 < m * x.dim ⌈s * τ.N i⌉₊ := by have := N i; have := Torus.vol_pos (A := x.A) (Λ := x.Λ) x.ample.posDef; unfold dim; positivity
    have l := (_root_.abs_le.1 h.2.1).1
    intro z; simp only [z, Nat.cast_zero] at l; nlinarith
  obtain ⟨A, fa⟩ := exists_full W b t0
  obtain ⟨B, d, fb⟩ := exists_isFull W (ι := fun _ => Fin m') (.const _) (ne.mono fun _ h => ⟨0, by omega⟩) A.sites.countable_toSet
  have f := isFull_tens fa fb (Finset.disjoint_coe.1 d)
  let a (j : α) := (y.site j, (1 + 2 * δ) * (c * s) * y.order j)
  let U (j i) := ⨅ k : Fin m', (b.ker (a j) i).comap (LinearMap.funLeft Qbar Qbar (·, k))
  have low (j) : Low (U j) := by
    obtain ⟨K, c, M, w, e⟩ := exists_whole (b.low (a j))
    exact ⟨_, w.copies.adm, e.mono fun i e => by ext; simp [U, e, funext_iff, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]; exact forall_comm⟩
  suffices ∀ᶠ i in τ.𝒰, ∃ (r : ℕ) (g : Matrix (Fin (b.dim i) × Fin m' ⊕ Fin r) (Fin (I.basis.dim i) × Fin m) Qbar),
      |(b.dim i * m' - I.basis.dim i * m : ℝ)| ≤ δ * (I.basis.dim i * m) ∧ r ≤ δ * (I.basis.dim i * m) ∧ (∀ u v, g u v ∈ fld K ∧ P.v (g u v) ≤ 1) ∧
      ∀ a z, (∀ v, P.v (z v) ≤ 1) → ∀ y ∈ U a i, (∀ u, P.v ((g *ᵥ z) u - Sum.elim y 0 u) ≤ P.v P.p ^ (k * τ.N i)) →
        ∀ u, P.v ((((I.mat a i).map σ ⊗ₖ 1) *ᵥ z) u) ≤ P.v P.p ^ ⌊Δ * s * τ.N i⌋₊ by
    obtain ⟨r, h⟩ := Filter.skolem.1 this
    obtain ⟨g, h⟩ := Filter.skolem.1 h
    obtain ⟨J, near, below⟩ := exists_below P full f low (fun a => ((I.whole a).map σ).copies) (mul_pos Δ0 s0) δ1 (g := g)
      (h.mono fun i h => ⟨by simpa using h.1, by simpa using h.2.1, h.2.2⟩)
    exact ⟨J, near, fun γ Y => (((fa.equiv_copies f b.low).trans (b.equiv γ t0 fa)) a Y).ge.trans (below γ Y)⟩
  filter_upwards [h, coords, good, deep, I.dim, I.rows, upper] with i ⟨_, dims, g, r, ρ, few, ⟨S, top, rat⟩, h⟩ ⟨dim', int, coords⟩ good deep dim rows upper
  obtain ⟨T, entry, key⟩ := exists_matrix onto val (normal σ) deep (le_of_add_le_of_nonneg_right deep (Nat.cast_nonneg _)) (good P) int coords top
    (fun F f => let ⟨a, b, c⟩ := rat F f; ⟨fun k d => fld_mono le (a k d), fun k d => fld_mono le (b k d), fun j => fld_mono le (c j)⟩)
    fun F f => ⟨(h F f).1, (h F f).2.1⟩
  refine ⟨r, T, by simpa only [dim, dim', mul_comm] using dims, by simpa only [dim, mul_comm] using few, entry, fun j z one w mem near ⟨u, k⟩ => ?_⟩
  obtain ⟨F, f, small, div, e⟩ := key z w one near
  obtain ⟨μ, integral, kills, row⟩ := rows j u
  have := (h F f).2.2 j small (fun k => ⟨_, smul_mem _ _ (sum_mem fun u _ => smul_mem _ _ (int u).1), mem_ideal.1 (smul_mem _ _ (mem_ideal.2 (by
    refine .of_mul_le ?_ (Nat.cast_nonneg _) ((div_le_iff₀ (N i)).1 upper)
    convert mem_ker.1 (mem_comap.1 ((mem_iInf _).1 mem k)) using 1 <;> simp [a]; ring))), div k⟩) k μ (integral P large) fun f v => kills f (by
      convert v.of_mul_le (mul_pos s0 (N i)).le (Nat.le_ceil _) using 1; ring)
  rw [← val, e] at this
  refine le_trans (by simpa [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, row] using this) ((NNReal.rpow_le_rpow_of_exponent_ge
    (P.v.pos_iff.2 (Nat.cast_ne_zero.2 P.prime.ne_zero)) P.v_lt.le (show _ ≤ Δ * ⌈s * τ.N i⌉₊ from ?_)).trans_eq (NNReal.rpow_natCast ..))
  grw [Nat.floor_le (by positivity), ← Nat.le_ceil, mul_assoc]

theorem HeightLe.exists_model [Nonempty ι] (h : x.HeightLe p₀ c) (γ : GalQ) (s0 : 0 < s) (δ0 : 0 < δ) (δ1 : δ < 1) (H0 : 0 ≤ H) (l : c * s < H) :
    ∃ I : Model L α, I.config.Equiv (x.config W γ s ((1 - δ) * s)) ∧ I.HeightLe H ∧ ∀ (y : Problem V ι α) (γ' : GalQ) (P : Prime) Q Δ c, (γ'⁻¹ • P).Has Q →
      p₀ < Q.p → (∀ z, Q.v ((γ'⁻¹ * γ) z) = Q.v z) → 0 < Δ → 0 < c → Specialises Q (γ'⁻¹ * γ : GalQ) y x Δ δ c →
        ∃ t, |t - c * s| ≤ δ * (c * s) ∧ Legs.Specialises W P (Δ * s * Real.log P.p) (y.config W γ' t ((1 + 2 * δ) * (c * s))) I (2 * δ) := by
  obtain ⟨I⟩ := h.nonempty_rows τ (ν := (1 - δ) * s) s0 (by nlinarith) (by nlinarith) l
  obtain ⟨R, full⟩ := exists_full W I.basis s0
  choose f act ker using fun a => exists_acts full γ (I.whole a).adm
  refine ⟨⟨R.sites, R.sites.countable_toSet, fun a => (f a).graph, fun a => (act a).on⟩, .trans (Config.equiv_of_ker (funext fun a => (ker a).trans ?_))
    ((I.basis.equiv γ s0 full).comap _), fun a => (act a).ht_le ((I.whole a).map _) H0, fun y γ' P Q Δ c has large val Δ0 c0 h => ?_⟩
  · exact (admissibleCommonKer_mono ((I.ker a).mono fun _ h => h.le)).antisymm (admissibleCommonKer_mono ((I.ker a).mono fun _ h => h.ge))
  obtain ⟨t, close, m, m0, h⟩ := h.exists_matrices W I large (γ'⁻¹ * γ).surjective val s0 c0 Δ0 δ0 δ1
  obtain ⟨B, d, fb⟩ := exists_isFull W (ι := fun _ => Fin m) (.const _) (.of_forall fun _ => ⟨0, m0⟩) R.sites.countable_toSet
  rw [Finset.disjoint_coe] at d
  obtain ⟨J, near, below⟩ := h _ (isFull_tens full fb d)
  choose K b whole using fun a => (near a).1
  choose g act' ker' using fun a => exists_acts (isFull_tens full fb d) γ' (whole a).adm
  refine ⟨t, close, ⟨_, Finset.countable_toSet _, fun a => (g a).graph, fun a => (act' a).on⟩, ?_, fun a => ?_⟩
  · convert below γ'; exact Config.ext rfl (funext ker')
  refine (act' a).congruent (smul_inv_smul γ' P ▸ has.smul γ') ((act a).copies fb d) ((whole a).map _) ((I.whole a).map _).copies (mul_pos Δ0 s0)
    ((near a).2.mono fun i h ⟨u, j⟩ ⟨v, k⟩ => ?_)
  by_cases e : j = k <;> simpa [e] using h (u, j) (v, k)

end SteinbergForms.Legs.Problem
