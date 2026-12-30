import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Order
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Topology
open RamanujanBound.Statement (maximalCompact)
open scoped Classical

variable [Datum] {R : Type} [NormedCommRing R] (ρ : Adele F →+* R) {v : Place F} {f : Frame}

def comp : AlgebraAdeles →+ Fin (n ^ 2) → R := .mk' (fun x i => ρ (Alg.coords x i)) fun _ _ => by ext; simp

theorem comp_apply (x i) : comp ρ x i = ρ (Alg.coords x i) := rfl
theorem comp_smul (r : Adele F) (x) : comp ρ (r • x) = ρ r • comp ρ x := by ext; simp [comp_apply]

@[fun_prop] theorem continuous_comp : Continuous (comp (arch (K := F))) :=
  continuous_pi fun i => continuous_arch.comp ((continuous_apply i).comp (Alg.coords (B := D) (R := Adele F)).continuous)

theorem comp_emb (z : ρ (adeleAt v 1) = 0) (ι : Statement.Splitting n v D) (a) : comp ρ (emb ι a) = 0 := by
  rw [← mat_emb ι a, emb_mat, comp_smul, z, zero_smul]

theorem norm_comp_sum (y : Fin (n ^ 2) → Adele F) (x : Fin (n ^ 2) → AlgebraAdeles) : ‖comp ρ (∑ i, y i • x i)‖ ≤ ‖fun i => ρ (y i)‖ * ∑ i, ‖comp ρ (x i)‖ := by
  rw [map_sum, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => by grw [comp_smul, norm_smul_le, norm_le_pi_norm (fun i => ρ (y i)) i]

theorem norm_comp_mul : ∃ C ≥ 0, ∀ x y, ‖comp ρ (x * y)‖ ≤ ‖comp ρ x‖ * (‖comp ρ y‖ * C) := by
  refine ⟨∑ i, ∑ j, ‖comp ρ (Alg.basis D _ i * Alg.basis D _ j)‖, by positivity, fun x y => ?_⟩
  conv_lhs => rw [← (Alg.basis D _).sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc]
  refine (norm_comp_sum ..).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => ?_).trans (Finset.mul_sum ..).ge) (norm_nonneg _))
  conv_lhs => rw [← (Alg.basis D _).sum_repr y, Finset.mul_sum]
  simp only [mul_smul_comm]; exact norm_comp_sum ..

def Near (ε : ℝ) (g : AlgebraAdelesˣ) : Prop := ‖comp ρ (g - 1)‖ ≤ ε ∧ ‖comp ρ (g⁻¹.1 - 1)‖ ≤ ε

theorem eventually_near {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ g : AlgebraAdelesˣ, ‖comp ρ (g - 1)‖ ≤ δ → Near ρ ε g := by
  obtain ⟨C, c, h⟩ := norm_comp_mul ρ
  filter_upwards [eventually_lt_nhds (half_pos p), ((continuous_mul_const C).tendsto' 0 0 (zero_mul _)).eventually_lt_const one_half_pos] with δ a b g l
  have := norm_add_le_of_le (h (g - 1) (g⁻¹.1 - 1)) l
  rw [← map_add, show (g.1 - 1) * (g⁻¹.1 - 1) + (g - 1) = -(g⁻¹.1 - 1) by rw [mul_sub_one, sub_add_cancel, sub_one_mul, Units.mul_inv, neg_sub], map_neg, norm_neg] at this
  grw [mul_left_comm, l, b.le] at this
  exact ⟨by linarith, by linarith⟩

theorem near_mul_gl (z : ρ (adeleAt v 1) = 0) (ι : Statement.Splitting n v D) (ε g a) : Near ρ ε (g * gl ι a) ↔ Near ρ ε g := by
  simp only [Near, mul_inv_rev, ← map_inv, Units.val_mul, mul_gl, gl_mul, map_sub (comp ρ), map_add, comp_emb ρ z, add_zero]

theorem exists_narrow {P : AlgebraAdelesˣ → Prop} (h : ∀ᶠ g in 𝓝 1, P g) (step : ∀ v h g, ∀ k ∈ maximalCompact n v, P g → P (g * gl (f.ι v h) k)) :
    ∃ δ > 0, ∀ g ∈ core f, ‖comp arch (g - 1)‖ ≤ δ → (∀ v ∈ f.S, ‖comp (ev v) (g - 1)‖ ≤ δ) → P g := by
  obtain ⟨N, z, h⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ g, Near arch (N : ℝ)⁻¹ g → (∀ v, Near (ev v) ‖(N : v.adicCompletion F)‖ g) → P g := by
    rw [Units.isEmbedding_embedProduct.nhds_eq_comap, eventually_comap, map_one] at h
    obtain ⟨A, a, B, b, h⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨W, w, k⟩ := Alg.exists_nhds_coords ((continuous_add_const (1 : AlgebraAdeles)).tendsto' 0 1 (zero_add _) (inter_mem a (MulOpposite.continuous_op.tendsto 1 b)))
    refine (exists_small_subset w).imp fun N s => ⟨s.1, fun g p q => ?_⟩
    have k {x : AlgebraAdeles} (p : ‖comp arch (x - 1)‖ ≤ (N : ℝ)⁻¹) (q : ∀ v, ‖comp (ev v) (x - 1)‖ ≤ ‖(N : v.adicCompletion F)‖) :=
      k (x - 1) fun i => s.2 ⟨(norm_le_pi_norm _ i).trans p, fun v => (norm_le_pi_norm _ i).trans (q v)⟩
    simp only [Set.mem_preimage, sub_add_cancel] at k
    exact @h (Units.embedProduct _ g) ⟨(k p.1 fun v => (q v).1).1, (k p.2 fun v => (q v).2).2⟩ g rfl
  have all (T : Finset (Place F)) : ∀ g ∈ core f, Near arch (N : ℝ)⁻¹ g → (∀ v, (v ∈ T → v ∈ f.S) → Near (ev v) ‖(N : v.adicCompletion F)‖ g) → P g := by
    induction T using Finset.induction with
    | empty => exact fun g _ a b => h g a fun v => b v (by simp)
    | insert v T _ ih =>
      intro g c a b
      by_cases s : v ∈ f.S
      · exact ih g c a fun w k => b w (by grind)
      have k := mem_core.1 c v s
      suffices P (g * gl (f.ι v s) (glAt (f.ι v s) g)⁻¹) by simpa using step v s _ _ k this
      refine ih _ (mul_mem c (mem_core.2 fun w _ => ?_)) ((near_mul_gl _ (arch_adeleAt _) ..).2 a) fun w t => ?_ <;> obtain rfl | ne := eq_or_ne w v
      · rw [glAt_gl]; exact inv_mem k
      · rw [glAt_gl_ne _ _ ne]; exact one_mem _
      · have e {g} (e : glAt (f.ι w s) g = 1) : comp (ev w) (g - 1) = 0 := funext fun i => by
          rw [comp_apply, ← coords_part, map_sub, (equiv (f.ι w s)).symm.injective ((congrArg Units.val e).trans (map_one (mat _)).symm)]; simp
        rw [Near, e (by simp), e (by simp)]; simp
      · exact (near_mul_gl _ (ev_adeleAt_ne ne _) ..).2 (b w (by grind))
  obtain ⟨δ, p, a, b⟩ := ((eventually_near arch (ε := (N : ℝ)⁻¹) (by positivity)).and
    (f.S.eventually_all.2 fun v _ => eventually_near (ev v) (ε := ‖(N : v.adicCompletion F)‖) (by simpa))).exists_gt
  refine ⟨δ, p, fun g c p q => all (eventually_cofinite.1 ((eventually_whole f).and (eventually_norm_nat F z))).toFinset g c (a g p) fun v t => ?_⟩
  by_cases s : v ∈ f.S
  · exact b v s g (q v s)
  obtain ⟨w, e⟩ := not_not.1 fun k => s (t ((Set.Finite.mem_toFinset _).2 k))
  have k {x} (o : x ∈ order f) : ‖comp (ev v) (x - 1)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 ((w s _).1 (mem_order.1 (sub_mem o (one_mem _)) v s))
  exact e ▸ ⟨k c.1, k c.2⟩

theorem size_gl (ι : Statement.Splitting n v D) {k} (h : k ∈ maximalCompact n v) : size (gl ι k) = 1 := by
  rw [size, MonoidHom.comp_apply, det_gl, inorm_atFin, norm_eq_zpow (n := 0) (valued_det h), zpow_zero]

def Divides (N : ℕ) (x : AlgebraAdeles) : Prop := ∀ i, Alg.coords x i ∈ multiples F N

theorem reducedNorm_one_sub_smul (r : Adele F) (y : AlgebraAdeles) : reducedNorm₂ (1 - r • y) = 1 - r * trd y + r ^ 2 * ∑ k ∈ .range m, y.newton (k + 2) * r ^ k := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices D (Adele F)
  have := (arch (K := F)).domain_nontrivial
  have := i.nontrivial
  refine i ?_
  have e : (ρ (1 - r • y)).det = (ρ y).charpolyRev.eval (φ r) := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det, map_sub, map_sub, map_one, map_one, Alg.hom_smul ρ φ h]
    congr 2; ext; simp [mul_comm (φ r), -Polynomial.X_mul_C]
  rw [← det_eq_reducedNorm₂ ρ φ h, e, Polynomial.eval_eq_sum_range' (n := m + 2) (by grw [← Matrix.reverse_charpoly, Polynomial.reverse_natDegree_le]; simp),
    Finset.sum_range_succ', Finset.sum_range_succ', zero_add, Matrix.coeff_charpolyRev_eq_neg_trace, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  simp only [coeff_charpolyRev_eq ρ φ h, trace_eq_reducedTrace₂ ρ φ h, map_add, map_sub, map_one, map_mul, map_sum, map_pow, Finset.mul_sum]
  rw [add_assoc, add_comm]; congr! 1; exacts [by ring, Finset.sum_congr rfl fun _ _ => by ring]

theorem exists_taylor : ∃ c : ℕ, c ≠ 0 ∧ ∀ M ≠ 0, ∀ x, Divides (c * M) (x - 1) → reducedNorm₂ x - 1 ∈ multiples F M ∧ reducedNorm₂ x - 1 - trd (x - 1) ∈ multiples F (M ^ 2) := by
  have k := (isCompact_univ_pi fun _ => isCompact_cube (K := F) (r := 0)).image (Alg.coords (B := D) (R := Adele F)).symm.continuous
  obtain ⟨c, z, h⟩ := Automorphic.Tate.exists_denominator_compact ((k.image continuous_reducedTrace₂).union
    ((k.prod (isCompact_cube (K := F) (r := 0))).image (f := fun p => ∑ k ∈ .range m, p.1.newton (k + 2) * p.2 ^ k) (by fun_prop)))
  refine ⟨c, z, fun M ne x d => ?_⟩
  let r : Adele F := withArch 0 (c * M : ℕ)
  let y : AlgebraAdeles := withArch 0 (algebraMap F (Adele F) (-(c * M : ℕ) : F)⁻¹) • (x - 1)
  have o : y ∈ (Alg.coords (B := D) (R := Adele F)).symm '' Set.univ.pi fun _ => cube F 0 := ⟨Alg.coords y, fun i _ => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    refine ⟨by rw [map_mul, arch_withArch, zero_mul, norm_zero], fun v => ?_⟩
    rw [map_mul, ev_withArch, ev_algebraMap, map_inv₀, map_neg, map_natCast, norm_mul, norm_inv, norm_neg]
    exact inv_mul_le_one_of_le₀ (d i v) (norm_nonneg _), by simp⟩
  have a := h _ (.inl ⟨y, o, rfl⟩)
  have b := h _ (.inr ⟨(y, r), ⟨o, by simp [r], fun v => by rw [ev_withArch, map_natCast]; exact norm_nat_le ..⟩, rfl⟩)
  have t := reducedNorm_one_sub_smul r y
  dsimp only at b
  generalize ∑ k ∈ .range m, y.newton (k + 2) * r ^ k = u at b t
  have e (v) : part v x = part v (1 - r • y) := by
    rw [map_sub, smul_smul, Algebra.smul_def, map_mul (part v), part_algebraMap, map_mul (ev v), ev_withArch, ev_withArch, ev_algebraMap, map_inv₀, map_neg, map_natCast, map_natCast,
      ← div_eq_mul_inv, div_neg_self (by simp [z, ne])]
    simp
  have p (v) : ev v (reducedNorm₂ x) = ev v (reducedNorm₂ (1 - r • y)) := by simpa only [part, reducedNorm_map₃] using! congrArg reducedNorm₂ (e v)
  have q (v) : ev v (trd x) = ev v (trd (1 - r • y)) := by simpa only [part, reducedTrace_map₂] using! congrArg trd (e v)
  have : reducedNorm₂ x - 1 - trd (x - 1) ∈ multiples F (M ^ 2) := fun v => le_trans (by
    rw [← norm_mul]; refine (congrArg norm ?_).le
    simp only [map_sub, p, q, t, map_add, map_smul, smul_eq_mul, map_mul, map_pow, r, ev_withArch, map_natCast]; push_cast; ring) 
      (mul_le_of_le_one_right (norm_nonneg _) (mul_mem (natCast_mem _ c) b v))
  refine ⟨sub_add_cancel (reducedNorm₂ x - 1) _ ▸ add_mem (multiples_le (dvd_pow_self M two_ne_zero) this) fun v => ?_, this⟩
  refine le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (a v))
  rw [← norm_mul, ← norm_neg]; refine (congrArg norm ?_).le
  simp only [map_sub, q, map_smul, smul_eq_mul, map_mul, r, ev_withArch, map_natCast]; push_cast; ring

end SteinbergForms.Analysis.Standard
