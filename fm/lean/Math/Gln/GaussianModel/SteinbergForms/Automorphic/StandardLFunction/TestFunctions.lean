import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.EulerProducts
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.AdelesNearOne
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Gaussians
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Topology
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid coe_psi_add)
open scoped Classical SchwartzMap

variable [Datum] (f : Frame)

theorem exists_smul_mem {ι : Type} [Finite ι] (x : ι → AlgebraAdeles) : ∃ N : ℕ, N ≠ 0 ∧ ∀ i, (N : Adele F) • x i ∈ order f := by
  obtain ⟨N, z, h⟩ := exists_small_subset (K := F) (eventually_all.2 fun i =>
    ((isOpen_order f).preimage (continuous_id.smul (continuous_const (y := x i)))).mem_nhds (by simp))
  refine ⟨N, z, fun i => ?_⟩
  have : withArch 0 (N : Adele F) • x i ∈ order f := h (a := withArch 0 N) ⟨by simp, fun v => by simp⟩ i
  simpa only [mem_order, mat_smul, ev_withArch] using this

theorem exists_denominator : ∃ N : ℕ, N ≠ 0 ∧ ∀ v h x, mat (f.ι v h) x ∈ whole n v → ∀ i, ‖ev v (N * Alg.coords x i)‖ ≤ 1 := by
  choose c e using Alg.exists_repr_eq (B := D)
  refine (exists_smul_mem f fun i => Alg.of _ (c i)).imp fun N k => ⟨k.1, fun v h x m i => ?_⟩
  have := norm_trace_le (mul_mem m (mem_order.1 (k.2 i) v h))
  rwa [← map_mul, trace_mat, mul_smul_comm, map_smul, ← e] at this

theorem exists_multiple : ∃ N : ℕ, N ≠ 0 ∧ ∀ v h x, (∀ i, ‖ev v (Alg.coords x i)‖ ≤ ‖(N : v.adicCompletion F)‖) → mat (f.ι v h) x ∈ whole n v := by
  refine (exists_smul_mem f (Alg.basis D _)).imp fun N k => ⟨k.1, fun v h x l => ?_⟩
  rw [← (Alg.basis D _).sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  have := smul_mem_whole ((norm_div _ _).trans_le (div_le_one_of_le₀ (l i) (norm_nonneg _))) (mem_order.1 (k.2 i) v h)
  rwa [mat_smul, smul_smul, map_natCast, div_mul_cancel₀ _ (by simp [k.1]), ← mat_smul] at this

def lattice (N : ℕ) : AddSubgroup AlgebraAdeles where
  carrier := {x | x ∈ order f ∧ ∀ v ∈ f.S, ∀ i, ‖ev v (Alg.coords x i)‖ ≤ ‖(N : v.adicCompletion F)‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun v h i => by
    rw [map_add, Pi.add_apply, map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.2 v h i) (b.2 v h i))⟩

abbrev Inf := Fin (n ^ 2) → mixedEmbedding.mixedSpace F

def base (N : ℕ) (γ : Inf → ℝ) (x : AlgebraAdeles) : ℂ := if x ∈ lattice f N then γ (comp arch x) else 0

def test (N : ℕ) (a : F) (γ : Inf → ℝ) (x : AlgebraAdeles) : ℂ := base f N γ (x - 1) * psi (-(trd (x - 1) * withArch 0 (algebraMap F _ a)))

variable {f} {N : ℕ} {a : F} {γ : Inf → ℝ} {Φ : AlgebraAdeles → ℂ} {x y ξ : AlgebraAdeles}

theorem mem_of_test (h : test f N a γ x ≠ 0) : x - 1 ∈ lattice f N := (ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1

theorem base_add (h : y ∈ lattice f N) (z : comp arch y = 0) (x) : base f N γ (x + y) = base f N γ x := by
  simp only [base, add_mem_cancel_right h, map_add, z, add_zero]

theorem isBruhat_base (z : N ≠ 0) (s : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (base f N γ) := by
  obtain ⟨A, a, p⟩ := exists_denominator f
  obtain ⟨B, b, q⟩ := exists_multiple f
  obtain ⟨g, e⟩ := s
  have k {u : Fin (n ^ 2) → Adele F} (h : ∀ i, u i ∈ multiples F (A * (B * N))) : Alg.coords.symm u ∈ lattice f N := by
    refine ⟨mem_order.2 fun v s => q v s _ fun i => ?_, fun v _ i => ?_⟩ <;> rw [ContinuousLinearEquiv.apply_symm_apply] <;>
      exact multiples_le (.mul_left (by simp) _) (h i) v
  refine Automorphic.Tate.Bruhat.of_slices (N := A * (B * N)) (by positivity) (fun y h i => Automorphic.Tate.integral_of_dvd (fun v => ?_) (dvd_mul_right ..))
    (fun y u h => ?_) fun y => ⟨if Alg.coords.symm y ∈ lattice f N then g else 0, fun u => ?_⟩
  · have h := (ite_ne_right_iff.1 h).1
    rw [← (Alg.coords (B := D)).apply_symm_apply y]
    by_cases s : v ∈ f.S
    · grw [map_mul, norm_mul, h.2 v s, map_natCast, norm_nat_le, one_mul, norm_nat_le]
    · exact p v s _ (mem_order.1 h.1 v s) i
  · rw [map_add, base_add (k fun i => (h i).2) (funext fun i => by simpa [comp_apply] using norm_le_zero_iff.1 (h i).1)]
  · have := add_mem_cancel_left (y := Alg.coords.symm y) (k (u := (fun i => withArch (u i) (y i)) - y) fun i v => by simp; positivity)
    rw [← map_add, sub_add_cancel] at this
    simp only [base, this, e]; split
    exacts [congrArg g (funext fun i => by simp [comp_apply]), rfl]

theorem transform_test : transform (test f N a γ) ξ = transform (base f N γ) (ξ - withArch 0 (algebraMap F (Adele F) a) • 1) * psi (trd ξ) := by
  rw [transform, transform, ← integral_add_right_eq_self _ 1, ← integral_mul_const]
  congr 1; ext x
  simp only [test, add_sub_cancel_right, mul_assoc, ← coe_psi_add, add_one_mul, mul_sub, mul_smul_one, map_add, map_sub, map_smul, smul_eq_mul]
  congr 3; ring

theorem IsRapid.shift (r : IsRapid Φ) (y) {u : AlgebraAdeles → Adele F} (c : Continuous u) : IsRapid fun x => Φ (x - y) * psi (u x) :=
  have := r.continuous
  (Rapid.translate r (-Alg.coords y)).of_le (by fun_prop) zero_le_one fun _ => by simp [sub_eq_add_neg]

theorem isBruhat_test (z : N ≠ 0) (s : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (test f N a γ) := by
  have b := isBruhat_iff.1 (isBruhat_base (f := f) z s)
  rw [isBruhat_iff, funext (f := transform (test f N a γ)) fun _ => transform_test]
  exact ⟨b.1.shift 1 (u := fun x => -(trd (x - 1) * withArch 0 (algebraMap F _ a))) ((continuous_reducedTrace₂.comp (continuous_sub_right 1)).mul_const _).neg,
    b.2.shift _ continuous_reducedTrace₂⟩

theorem isUsual_test (l : ∀ v ∉ f.S, ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1) : IsUsual f (test f N a γ) where
  support h := by simpa using add_mem (mem_of_test h).1 (one_mem _)
  period {v h b} x o := by
    have : emb (f.ι v h) b ∈ lattice f N := ⟨mem_order.2 fun w _ => by
      obtain rfl | ne := eq_or_ne w v
      · rwa [mat_emb]
      · rw [mat_emb_ne _ _ ne]; exact zero_mem _, fun w s i => by simp [coords_emb, ev_adeleAt_ne (ne_of_mem_of_not_mem s h)]⟩
    rw [test, test, add_sub_right_comm, base_add this (comp_emb _ (arch_adeleAt _) ..), map_add, add_mul, reducedTrace_emb, adeleAt_mul, AddChar.map_neg_eq_inv,
      AddChar.map_add_eq_mul, show psi (adeleAt v _) = 1 from Automorphic.Tate.psi_adeleAt ?_, mul_one, AddChar.map_neg_eq_inv]
    grw [norm_mul, norm_trace_le o, ev_withArch, ev_algebraMap, l v h, one_mul]

theorem psi_period (p : ∀ x, Φ (x + y) = Φ x) (z : transform Φ ξ ≠ 0) : psi (trd (y * ξ)) = 1 := by
  refine Circle.ext ((mul_eq_left₀ z).1 ?_)
  conv_rhs => rw [transform, ← integral_add_right_eq_self _ y]
  simp only [transform, p, add_mul, map_add, coe_psi_add, ← mul_assoc, integral_mul_const]

protected theorem IsUsual.transform (u : IsUsual f Φ) (d : ∀ v ∉ f.S, ‖ev v (Automorphic.Tate.different F).1‖ = 1) : IsUsual f (transform Φ) where
  support {ξ} z := mem_order.2 fun v h => mem_whole.2 fun i j => by
    rw [← one_mul ‖_‖]; nth_rw 1 [← d v h]
    rw [← norm_mul, ← Automorphic.Tate.psi_local_iff]
    intro r l
    have := psi_period (fun x => u.period (h := h) (a := .single j i r) x (mem_whole.2 fun a b => by
      rw [Matrix.single_apply]; split <;> simp only [l, norm_zero, zero_le_one])) z
    rwa [emb_mul, reducedTrace_emb, Matrix.trace_single_mul] at this
  period {v h b} ξ o := integral_congr_ae <| .of_forall fun x => mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun z => by
    rw [mul_add, map_add, mul_emb, reducedTrace_emb, AddChar.map_add_eq_mul,
      show psi (adeleAt v _) = 1 from Automorphic.Tate.psi_adeleAt (norm_trace_le (mul_mem (mem_order.1 (u.support z) v h) o)), mul_one]

theorem IsForm.exists_ne {α φ} (h : IsForm f α φ) {x} (z : φ x ≠ 0) (s) : ∃ δ > 0, ∀ (N : ℕ) a γ φ' c, (∀ v ∈ f.S, ‖(N : v.adicCompletion F)‖ ≤ δ) →
    (∀ u, 0 ≤ γ u) → γ 0 = 1 → c ≠ 0 → Converges (test f N a γ) φ' → IntegrableOn (term (test f N a γ) φ' s) (core f) →
      (∀ g ∈ core f, g.1 - 1 ∈ lattice f N → φ' g = psi (trd (g.1 - 1) * withArch 0 (algebraMap F _ a)) * (c * φ (x * g))) →
        ∃ t > 0, ∫ g in core f, term (test f N a fun u => gauss t u * γ u) φ' s g ≠ 0 := by
  let w (g) := φ (x * g) * (size g : ℂ) ^ (s + m / 2) / φ x
  have one : w 1 = 1 := by simp [w, z]
  have : Continuous fun g => (w g).re := Complex.continuous_re.comp <| .div_const ((h.continuous.comp (continuous_const_mul x)).mul <|
    (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)) _
  obtain ⟨δ, p, k⟩ := exists_narrow (f := f) ((this.tendsto 1).eventually_const_le (u := 0) (by simp [one])) fun v o g k c => by
    have := (h.satake v o (x * g)).right 1 k c
    simp only [one_mul, map_one, mul_one] at this
    simp only [w, ← mul_assoc, this, map_mul size, size_gl _ c, mul_one, imp_self]
  refine ⟨δ, p, fun N a γ φ' c l q o ne C i e => ?_⟩
  have e (g) (l : g ∈ core f) : term (test f N a γ) φ' s g / (c * φ x) = base f N γ (g - 1) * w g := by
    simp only [term, test, base]; split_ifs with b
    · rw [e g l b, AddChar.map_neg_eq_inv, Circle.coe_inv]; simp only [w]; field_simp [Circle.coe_ne_zero]
    · simp
  obtain ⟨B, r, b⟩ := (toEuclidean (E := Inf)).symm.toContinuousLinearMap.bound
  refine (exists_integral_ne (isOpen_core f) ((C.continuous_term s).div_const (c * φ x)) (Q := fun g => ‖toEuclidean (comp arch (g.1 - 1))‖ ^ 2) (by fun_prop)
    (i.div_const _) (fun _ => sq_nonneg _) (one_mem (core f)) (by simp) (by rw [e 1 (one_mem _)]; simp [base, one, o]) (δ := (δ / B) ^ 2) (by positivity)
      fun g c d => ?_).imp fun t => And.imp_right <| mt fun z => ?_
  · rw [e g c, base]; split_ifs with j
    swap; · simp
    refine (mul_nonneg (q _) (k g c ?_ fun v s => (pi_norm_le_iff_of_nonneg p.le).2 fun i => (j.2 v s i).trans (l v s))).trans (Complex.re_ofReal_mul ..).ge
    simpa using (b _).trans ((le_div_iff₀' r).1 (le_of_sq_le_sq d.le (by positivity)))
  · simp only [← mul_div_assoc, integral_div]
    refine div_eq_zero_iff.2 (.inl (.trans (congrArg _ (funext fun g => ?_)) z))
    simp only [term, test, base, gauss, Complex.ofReal_mul]; split <;> ring

end SteinbergForms.Analysis.Standard
