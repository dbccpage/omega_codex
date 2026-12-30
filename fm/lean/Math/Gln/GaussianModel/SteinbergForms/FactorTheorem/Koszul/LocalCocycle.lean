import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.CommutingForms
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.PowerOfIdealSum

namespace SteinbergForms.Factor.Koszul

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter Finset
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P]

theorem span_pow_le_sup {𝕜 Y} {b : P → ℝ≥0} {s : Set (P → Cl)} (h : ∀ g ∈ s, g ∈ Sec 𝕜 Y 1 ∨ g ∈ Sec 𝕜 Y b) (p q : ℕ) :
    Submodule.span 𝕜.int s ^ p ≤ Sec 𝕜 Y ((1 ⊔ b) ^ q) ⊔ Sec 𝕜 Y ((1 ⊔ b) ^ p * b ^ q) := by
  classical
  rw [Submodule.span_pow, Submodule.span_le]
  intro f m
  obtain ⟨g, rfl⟩ := Set.mem_pow.1 m
  obtain ⟨n, l, k⟩ : ∃ n ≤ p, ∏ i, (g i).1 ∈ Sec 𝕜 Y (b ^ n) := by
    refine ⟨#{i | (g i).1 ∈ Sec 𝕜 Y b}, (card_le_univ _).trans (by simp),
      mem_Fn.1 (prod_mem fun i _ => mem_Fn.2 ((h _ (g i).2).elim (·.1) (·.1))), fun z y => ?_⟩
    rw [Finset.prod_apply, nnnorm_prod, Pi.pow_apply, ← prod_const, prod_filter]
    gcongr with i; split_ifs with e
    exacts [e.2 z y, ((h _ (g i).2).resolve_right e).2 z y]
  rw [List.prod_ofFn]
  rcases le_total n q with r | r
  · exact Submodule.mem_sup_left ⟨k.1, fun z y => (k.2 z y).trans (pow_le_pow le_sup_right le_sup_left r)⟩
  · refine Submodule.mem_sup_right ⟨k.1, fun z y => (k.2 z y).trans ?_⟩
    rw [← pow_sub_mul_pow b r]; exact mul_le_mul_left (pow_le_pow le_sup_right le_sup_left (by omega)) _

variable [TopologicalSpace H] [MeasureSpace H] {μ ν ρ τ : σ → H → P → ℝ≥0} {u : ℤ} {R : ℕ}

theorem le_hasSum [OpensMeasurableSpace H] {L : Cuts K P H} {α : Type*} {f : α → L.Fun} {s} (h : HasSum f s) (n : IsNef ρ) (l : ∀ a, L.Le (f a) ρ) :
    L.Le s ρ := by
  obtain ⟨𝕜, k⟩ := L.exists_field n
  exact h.tsum_eq ▸ Cuts.le_tsum (𝕜 := 𝕜) (fun a => (l a).1) fun a => by simpa using k (f a) 0 (by simpa using l a)

theorem exists_poly [OpensMeasurableSpace H] {L : Cuts K P H} {s} (n : IsNef ρ) (h : s ∈ L.vanish ρ) (R) (u : ℤ) : ∃ φ μ τ, Poly μ ∧ IsWeight τ ∧
    L.Le φ (μ * ρ) ∧ L.Le (s - φ) (τ * ρ) ∧ ∀ i g, ∀ z ∈ region P R, τ i g z ≤ size u i := by
  classical
  obtain ⟨τ, w, h⟩ := h
  obtain ⟨M, a⟩ := ((tendsto_atTop_add_const_left _ (u : ℝ) tendsto_natCast_atTop_atTop).eventually (w.eventually_le (R + 2) L.bounded)).exists
  obtain ⟨b, N, e⟩ : ∃ b : P → ℝ≥0, Nef ⊥ b ∧ ∀ z, b z = height z / ℓ ^ (R + 1) :=
    ⟨_, (Nef.ell (-(R + 1 : ℕ))).mul (Lam.nef_height ⊥), fun z => by rw [Pi.mul_apply, zpow_neg, zpow_natCast, inv_mul_eq_div]⟩
  have one := one_lt_ell
  let μ (i : σ) (_ : H) (z : P) := size (u + M) i * (1 ⊔ b z) ^ ((M + 1) * σ.N i)
  have p : Poly μ := (Poly.size _).mul (.power (by ordinary) 1 fun z => by
    rw [pow_one, e]; exact sup_le (one_le_ell_height z) ((div_le_self (by simp) (one_le_pow₀ one.le)).trans (by simpa using one.le)))
  have v := isWeight_ite (isNef_sz u).1 (w.sup p.1) (region P R)
  obtain ⟨x, l, k⟩ := h.split (κ' := Bool) (B := fun _ _ f => f)
      (τ := fun k => (bif k then μ else fun i g z => if z ∈ region P R then sz u i g z else τ i g z ⊔ μ i g z) * ρ) (w.mul n.1)
      (Bool.forall_bool.2 ⟨v.mul n.1, p.1.mul n.1⟩) (by ordinary) <| by
    filter_upwards [((isNef_sz (u + M)).mul n).eventually_seq] with 𝕜 S R' t ε pos
    refine ⟨R', fun g m => ?_⟩
    obtain ⟨𝓡, c, S⟩ := (S R' g).out
    obtain ⟨F, f, E⟩ := N.mono (bot_le (a := 𝕜)) R'
    obtain ⟨D, d⟩ := ((tendsto_atTop_add_const_left _ (u + M : ℝ) tendsto_natCast_atTop_atTop).eventually (w.eventually_le R' L.bounded)).exists
    have G := (domain_region 𝕜 R').generate (τ := 1) (s := insert 1 F) (ω := 1 ⊔ b) c (by simpa using ⟨isFn_one, f⟩)
      (fun z r => by simp [← E r, maxNorm]) ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩
    filter_upwards [S, a, d, σ.tendsto_N.eventually G] with i ⟨η, o, S⟩ a d G x X
    replace S (z) (r : z ∈ region P R') : η z = size (u + M) i * ρ i g z := by simp [← S r, sz]
    have G := G η o (D * σ.N i) (size (-M) i) (by simp) (x := x) ⟨X.1, fun z r => (X.2 z r).trans <| by
      simp only [one_mul, Pi.mul_apply, S z r, Pi.pow_apply, mul_right_comm _ (ρ ..)]; gcongr
      by_cases y : z ∈ region P (R + 2)
      · exact le_mul_of_le_of_one_le (a g (subset_closure m) z y) (one_le_pow₀ le_sup_left)
      rw [mem_region_iff_height, not_le] at y
      grw [d g (subset_closure m) z r, size_add _ D, size_natCast]; gcongr _ * ?_
      exact pow_le_pow (le_sup_of_le_right (by rw [e, le_div_iff₀ (by positivity), ← pow_succ']; exact y.le)) le_sup_left (by simp)⟩
    grw [span_pow_le_sup (Y := region P R') (b := b) (s := ↑(insert 1 F)) (fun y m => (mem_insert.1 m).imp (fun e : y = 1 => ⟨e ▸ isFn_one, by simp [e]⟩)
      fun m => ⟨f y m, fun z r => E r ▸ le_sup (f := (‖· z‖₊)) m⟩) _ (M * σ.N i), Submodule.sup_mul,
      Submodule.mul_le.2 fun _ a _ b => mul_mem_Sec a b, Submodule.mul_le.2 fun _ a _ b => mul_mem_Sec a b] at G
    simp only [Submodule.mem_sup] at G
    obtain ⟨_, ⟨y, Y, y', Y', rfl⟩, y'', Y'', q⟩ := G
    have B (z) (r : z ∈ region P R') : ‖y z‖₊ ≤ μ i g z * ρ i g z := (Y.2 z r).trans_eq (by simp [S z r, μ]; ring)
    refine ⟨(bif · then y else x - y), Bool.forall_bool.2 ⟨⟨X.1.sub Y.1, fun z r => le_mul_of_one_le_of_le (by simp [pos.le]) ?_⟩,
      Y.1, fun z r => le_mul_of_one_le_of_le (by simp [pos.le]) (B z r)⟩, by simp⟩
    simp only [Bool.cond_false, Pi.mul_apply]; split_ifs with k
    · have l : b z ≤ (ℓ : ℝ≥0)⁻¹ := by grw [e, mem_region_iff_height.1 k, pow_succ, div_mul_cancel_left₀ (by positivity)]
      have t : size (-M) i * η z = size u i * ρ i g z := by rw [S z r, ← mul_assoc, ← size_add]; simp
      have o := l.trans ell_inv_le_one
      rw [← q, add_assoc, add_sub_cancel_left, sz, ← t]
      refine nnnorm_add_le_of ((Y'.2 z r).trans ?_) (by simpa [o] using Y''.2 z r)
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.sup_apply, Pi.one_apply, sup_eq_left.2 o, one_pow, one_mul]
      grw [l, size_neg, size_natCast, inv_pow, mul_one]
    · exact nnnorm_sub_le_of ((X.2 z r).trans (mul_le_mul_left le_sup_left _)) ((B z r).trans (mul_le_mul_left le_sup_right _))
  exact ⟨x true, μ, _, p, v, l true, by simpa [← k] using l false, by simp +contextual [sz]⟩

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H} {j : Cocycle σ P Γ} {B W : Set H}

variable (L) in
def locals (B : Set H) (R : ℕ) (j : Cocycle σ P Γ) : L.Sub :=
  ⨅ (γ : Γ) (_ : ∃ z ∈ region P R, γ⁻¹ • z ∈ region P R), LinearMap.ker (L.only (B ∩ γ • B) * (L.act j γ - 1))

theorem mem_locals {s} : s ∈ locals L B R j ↔ ∀ γ : Γ, (∃ z ∈ region P R, γ⁻¹ • z ∈ region P R) → L.only (B ∩ γ • B) (L.act j γ s - s) = 0 := by
  simp only [locals, Submodule.mem_iInf]; rfl

variable [IsLamination P Γ H] {p : Polarisation P Γ} {C : Colouring p W} {a b : Fin C.m} {φ s : L.Fun}

theorem le_act (h : L.Le φ (μ * ρ)) (m : IsWeight μ) (w : IsWeight ρ) (q : j.Keeps ρ) (γ : Γ) :
    L.Le (L.act j γ φ - φ) ((fun i g z => μ i (γ⁻¹ • g) (γ⁻¹ • z) ⊔ μ i g z) * ρ) :=
  .sub (Label.le_act h (m.mul w) fun _ => (q γ).mono fun i q g _ _ z _ => by
    rw [Cocycle.translate]; simp only [Pi.mul_apply]; rw [mul_left_comm, q]; gcongr; simp) (h.trans fun _ _ _ => mul_le_mul_left le_sup_right _)

theorem cocycle {r : ℝ≥0} (lt : r < 1) (reg : ∀ a, {z | r < rel C a z} ⊆ region P R) (o : W ⊆ L.window) (mB : MeasurableSet B) (ha : C.Z a ⊆ B)
    (hb : C.Z b ⊆ B) (n : IsNef ρ) (q : j.Keeps ρ) (h : s ∈ locals L B R j) (m : Poly μ) (w : IsWeight τ) (x : L.Le φ (μ * ρ))
    (y : L.Le (s - φ) (τ * ρ)) (t : ∀ i g, ∀ z ∈ region P R, τ i g z ≤ size u i) : ∀ᶠ k : ℕ in atTop,
      L.Le (scalar C a L k (lift C b L k j φ) - scalar C b L k (lift C a L k j φ)) (sz u * ρ * p.weight (k + 1) * p.weight (k + 1)) := by
  lamination_instances P Γ H
  wlog e : IsMetric μ ∧ IsMetric τ generalizing μ τ
  · exact this (m.sup (.size 0)) (w.sup (isNef_sz u).1) (x.trans (mul_le_mul_left le_sup_left _))
      (y.trans fun _ _ _ => mul_le_mul_left le_sup_left _) (by simpa [sz]) ⟨(IsMetric.size 0).sup_left m.1, (IsMetric.size _).sup_left w⟩
  filter_upwards [lifts C a L m, lifts C b L m, absorb C a m lt u, absorb C b m lt u] with k A A' S S'
  replace A := A n.1 q x; replace A' := A' n.1 q x
  have N := (((isNef_sz u).mul n).mul (p.isNef (k + 1))).mul (p.isNef (k + 1))
  rw [← HasSum.tsum_eq ((lifts_scalar (s := lift C b L k j φ) o (Label.series_mem _)).sub (A.map (isForm_scalar C b L k)))]
  refine Label.le_series ?_ N.1 (((q.mul_left (.const _)).mul (p.keeps_weight _)).mul (p.keeps_weight _))
  have I := C.net.isScalar (σ := σ) (w := k + 1) (by positivity) b
  refine le_hasSum ((HasSum.sub A' (I.hasSum φ)).map (term C a L k) ((Cuts.continuous_only _).comp (Jets.continuous_mul (isMult_peakPow ..)))) N
    fun γ : Γ => ?_
  have M := mB.inter (mB.const_smul γ)
  obtain ⟨ν, v, l, c⟩ : ∃ ν, IsWeight ν ∧ L.Le (L.only (B ∩ γ • B) (L.act j γ φ - φ)) (ν * ρ) ∧ ∀ i g z,
      ν i g z ≤ μ i (γ⁻¹ • g) (γ⁻¹ • z) ⊔ μ i g z ∧ (z ∈ region P R → γ⁻¹ • z ∈ region P R → ν i g z ≤ size u i) := by
    have X := (le_act x m.1 n.1 q γ).only M fun _ => .of_forall fun _ _ _ _ _ => le_rfl
    have v := (e.1.smul γ⁻¹).sup_right m.1
    by_cases c : ∃ z ∈ region P R, γ⁻¹ • z ∈ region P R
    · have v' := (e.2.smul γ⁻¹).sup_right w
      refine ⟨_, (v.inf v').1, n.isSchwarz.le_inf v v' X ?_, fun i g z => ⟨inf_le_left, fun a b => inf_le_of_right_le (sup_le (t _ _ _ b) (t _ _ _ a))⟩⟩
      convert ((le_act y w n.1 q γ).only M fun _ => .of_forall fun _ _ _ _ _ => le_rfl).neg using 1
      rw [eq_neg_iff_add_eq_zero, ← mem_locals.1 h γ c, ← map_add, map_sub (L.act ..)]; congr 1; abel
    · exact ⟨_, v.1, X, fun i g z => ⟨le_rfl, fun a b => (c ⟨z, a, b⟩).elim⟩⟩
  have T := (((l.mul (v.mul n.1) (I.isMult γ)).mul ((I.isMult γ).isWeight.mul (v.mul n.1)) (isMult_peakPow C a k)).only
    ((C.measurable a).inter (I.measurable γ)) fun _ => .of_forall fun _ _ _ _ _ => le_rfl)
  convert le_congr T ((S.and S').mono fun i ⟨S, S'⟩ g z => ?_) using 1
  · have : C.Z a ∩ C.net.Z b γ ∩ (B ∩ γ • B) = C.Z a ∩ C.net.Z b γ := Set.inter_eq_left.2 (Set.inter_subset_inter ha (Set.smul_set_mono hb))
    rw [Function.comp_apply, act_term, ← map_sub, ← map_sub]
    simp only [term, Module.End.mul_apply, Cuts.only_mul _ (I.isMult γ), Cuts.only_mul _ (isMult_peakPow ..),
      Cuts.only_only (C.measurable a) (I.measurable γ), Cuts.only_only ((C.measurable a).inter (I.measurable γ)) M, this]
  have E : ‖C.net.θ b γ z‖₊ = rel C b (γ⁻¹ • z) * p.ω z := by rw [← p.keeps γ z]; simp [rel, mul_left_comm _ ‖p.factor γ z‖₊]
  have : (rel C a z * rel C b (γ⁻¹ • z)) ^ expo (k + 1) i * ν i g z ≤ size u i := by
    have f := mul_le_of_le_one_right' (a := rel C a z) (rel_le_one C b (γ⁻¹ • z))
    have f' := mul_le_of_le_one_left' (a := rel C b (γ⁻¹ • z)) (rel_le_one C a z)
    obtain d | d := le_or_gt (rel C a z * rel C b (γ⁻¹ • z)) r
    · grw [(c i g z).1, mul_max]; exact sup_le (S' _ _ _ f' d) (S _ _ _ f d)
    · grw [f, rel_le_one, (c i g z).2 (reg a (d.trans_le f)) (reg b (d.trans_le f'))]; simp
  simp only [Pi.mul_apply, sz]
  grw [← this, nnnorm_peakPow C a k i g, nnnorm_pow, E, Polarisation.weight]; exact le_of_eq (by ring)

end

end SteinbergForms.Factor.Koszul
