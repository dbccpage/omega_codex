import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.UnramifiedTestFunction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.AdeleComponents

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles Filter Topology
open Statement (Eigenform)
open scoped Classical

variable [Datum] (f : Eigenform E D) {k : AdelicAlgebraˣ}

theorem exists_smul_mem {ι : Type} [Finite ι] (x : ι → AdelicAlgebra) : ∃ N : ℕ, N ≠ 0 ∧ ∀ i, (N : Adele E) • x i ∈ order f := by
  obtain ⟨N, z, h⟩ := exists_small_subset (K := E) (eventually_all.2 fun i =>
    ((isOpen_order f).preimage (continuous_id.smul (continuous_const (y := x i)))).mem_nhds (by simp))
  refine ⟨N, z, fun i => ?_⟩
  have : withArch 0 (N : Adele E) • x i ∈ order f := h (a := withArch 0 N) ⟨by simp, fun v => by simp⟩ i
  simpa only [mem_order, mat_smul, ev_withArch] using this

theorem exists_denominator : ∃ N : ℕ, N ≠ 0 ∧ ∀ v h x, mat (f.ι v h) x ∈ whole _ → ∀ i, ‖ev v (N * Alg.coords x i)‖ ≤ 1 := by
  choose c e using Alg.exists_repr_eq
  refine (exists_smul_mem f fun i => Alg.of _ (c i)).imp fun N k => ⟨k.1, fun v h x m i => ?_⟩
  have := norm_trace_le (mul_mem m (mem_order.1 (k.2 i) v h))
  rwa [← map_mul, trace_mat, mul_smul_comm, map_smul, ← e] at this

theorem exists_multiple : ∃ N : ℕ, N ≠ 0 ∧ ∀ v h x, (∀ i, ‖ev v (Alg.coords x i)‖ ≤ ‖(N : v.adicCompletion E)‖) → mat (f.ι v h) x ∈ whole _ := by
  refine (exists_smul_mem f (Alg.basis _)).imp fun N k => ⟨k.1, fun v h x l => ?_⟩
  rw [← (Alg.basis _).sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  have := smul_mem_whole ((norm_div _ _).trans_le (div_le_one_of_le₀ (l i) (norm_nonneg _))) (mem_order.1 (k.2 i) v h)
  rwa [mat_smul, smul_smul, map_natCast, div_mul_cancel₀ _ (by simp [k.1]), ← mat_smul] at this

def far : Subgroup AdelicAlgebraˣ := core f ⊓ (Whole.pieces (placesWithInfinite f.S)).ker

variable {f} in
theorem mem_far : k ∈ far f ↔ k ∈ core f ∧ ∀ p ∈ placesWithInfinite f.S, Whole.part p k = 1 := by simp [far, funext_iff, Units.ext_iff]

theorem gl_mem_far {v} (h) {m} (c : m ∈ compact _) : gl (f.ι v h) m ∈ far f := by
  have o {m} (c : m ∈ compact _) : (gl (f.ι v h) m).1 ∈ order f := mem_order.2 fun w _ => by
    obtain rfl | n := eq_or_ne w v
    · rw [mat_gl]; exact c.1
    · rw [mat_gl_ne _ _ n]; exact one_mem _
  refine mem_far.2 ⟨(Submonoid.mem_units_iff ..).2 ⟨o c, map_inv (gl _) m ▸ o (inv_mem c)⟩, fun p s => ?_⟩
  have : Whole.val p (adeleAt v 1) = 0 := Whole.val_single_ne (q := .inl v) (by rintro rfl; simp [placesWithInfinite, h] at s) 1
  rw [val_gl, ← mat_emb (f.ι v h) (m.1 - 1), emb_mat, map_add, Whole.part_smul, this]; simp

variable {f} in
theorem coords_sub {l} (a : k ∈ far f) (b : l ∈ far f) (i) :
    arch (Alg.coords (k.1 - l.1) i) = 0 ∧ ∀ v ∈ f.S, ev v (Alg.coords (k.1 - l.1) i) = 0 := by
  have z (p) (s : p ∈ placesWithInfinite f.S) : Whole.val p (Alg.coords (k.1 - l.1) i) = 0 := by
    rw [← Whole.coords_part, map_sub, (mem_far.1 a).2 p s, (mem_far.1 b).2 p s]; simp
  exact ⟨Prod.ext (funext fun w => z (.inr w) (by simp [placesWithInfinite])) (Subsingleton.elim ..), fun v h => z (.inl v) (by simp [placesWithInfinite, h])⟩

theorem isCompact_far : IsCompact (far f : Set AdelicAlgebraˣ) := by
  obtain ⟨N, z, h⟩ := exists_denominator f
  have c := (isCompact_univ_pi fun _ : Fin 9 => isCompact_cube (K := E) (r := 0)).image
    (f := fun y => (1 + algebraMap E (Adele E) (N : E)⁻¹ • Alg.coords.symm y : AdelicAlgebra)) (by fun_prop)
  have m {k} (a : k ∈ far f) : k.1 ∈ (fun y => (1 + algebraMap E (Adele E) (N : E)⁻¹ • Alg.coords.symm y : AdelicAlgebra)) '' Set.univ.pi fun _ => cube E 0 := by
    refine ⟨(N : Adele E) • Alg.coords (k.1 - 1), fun i _ => ?_, ?_⟩
    · obtain ⟨p, q⟩ := coords_sub a (one_mem _) i
      rw [Units.val_one] at p q
      refine ⟨by rw [Pi.smul_apply, smul_eq_mul, map_mul, p]; simp, fun v => ?_⟩
      by_cases s : v ∈ f.S
      · rw [Pi.smul_apply, smul_eq_mul, map_mul, q v s]; simp
      · exact h v s _ (mem_order.1 (sub_mem a.1.1 (one_mem _)) v s) i
    · simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul]
      rw [← map_natCast (algebraMap E (Adele E)), ← map_mul, inv_mul_cancel₀ (by simpa)]; simp
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (c.image MulOpposite.continuous_op))).of_isClosed_subset
    (((core f).isClosed_of_isOpen (isOpen_core f)).inter (isClosed_eq Whole.continuous_pieces continuous_const))
    fun k a => ⟨m a, _, m (inv_mem a), rfl⟩

variable {f} in
theorem far_induction {P : AdelicAlgebraˣ → Prop} (closed : IsClosed {k | P k}) (one : P 1)
    (step : ∀ k ∈ far f, P k → ∀ v h, ∀ m ∈ compact _, P (k * gl (f.ι v h) m)) (a : k ∈ far f) : P k := by
  have ex (T : Finset (Place E)) : ∃ l ∈ far f, P l ∧ ∀ v ∈ T, ∀ h, mat (f.ι v h) l = mat (f.ι v h) k := by
    induction T using Finset.induction with
    | empty => exact ⟨1, one_mem _, one, by simp⟩
    | insert v T n ih =>
      obtain ⟨l, b, p, e⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases h : v ∈ f.S
      · exact ⟨l, b, p, fun n => (n h).elim, e⟩
      have d := (mul_mem (inv_mem b) a).1
      have c : Units.map (mat (f.ι v h)).toMonoidHom (l⁻¹ * k) ∈ compact _ := ⟨mem_order.1 d.1 v h, mem_order.1 d.2 v h⟩
      refine ⟨_, mul_mem b (gl_mem_far f h c), step l b p v h _ c, fun _ => ?_, fun w m _ => ?_⟩
      · rw [Units.val_mul, map_mul (mat _), mat_gl]; exact (map_mul (mat _) ..).symm.trans (by simp)
      · rw [Units.val_mul, map_mul (mat _), mat_gl_ne _ _ (ne_of_mem_of_not_mem m n), mul_one, e w m]
  have lim {k} {l : Finset (Place E) → AdelicAlgebraˣ} (a : k ∈ far f) (b : ∀ T, l T ∈ far f) (e : ∀ T, ∀ v ∈ T, ∀ h, mat (f.ι v h) (l T) = mat (f.ι v h) k) :
      Tendsto (fun T => (l T).1) atTop (𝓝 k.1) := by
    rw [← tendsto_sub_nhds_zero_iff, Alg.coords.toHomeomorph.isEmbedding.tendsto_nhds_iff, ContinuousLinearEquiv.coe_toHomeomorph, map_zero]
    refine tendsto_pi_nhds.2 fun i => hasBasis_small.tendsto_right_iff.2 fun N z => ?_
    filter_upwards [eventually_ge_atTop (eventually_cofinite.1 ((eventually_whole f).and (eventually_norm_nat E z))).toFinset] with T s
    obtain ⟨p, q⟩ := coords_sub (b T) a i
    refine ⟨by rw [Function.comp_apply, p]; simp, fun v => ?_⟩
    rw [Function.comp_apply]
    by_cases h : v ∈ f.S
    · rw [q v h]; simp
    by_cases m : v ∈ T
    · rw [← coords_part, map_sub, (equiv (f.ι v h)).symm.injective (e T v m h)]; simp
    obtain ⟨w, n⟩ := not_not.1 fun n => m (s ((Set.Finite.mem_toFinset _).2 n))
    exact n ▸ (w h _).1 (mem_order.1 (sub_mem (b T).1.1 a.1.1) v h) i
  choose l b p e using ex
  refine closed.mem_of_tendsto (b := atTop) (f := l) (Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ?_) (.of_forall p)
  exact (lim a b e).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (lim (inv_mem a) (fun T => inv_mem (b T)) fun T v m h =>
    Units.inv_unique (u₁ := Units.map (mat (f.ι v h)).toMonoidHom (l T)) (u₂ := Units.map (mat (f.ι v h)).toMonoidHom k) (e T v m h)))

variable {f}

theorem form_far (a : k ∈ far f) (g : AdelicAlgebraˣ) : f.φ (g * k : AdelicAlgebraˣ) = f.φ g :=
  far_induction (P := fun k => f.φ (g * k : AdelicAlgebraˣ) = f.φ g) (isClosed_eq (f.continuous.comp (continuous_const_mul g)) continuous_const)
    (congrArg f.φ (mul_one g))
    (fun k _ e v h m c => (congrArg f.φ (mul_assoc g k _).symm).trans ((f.unramified v h (g * k : AdelicAlgebraˣ) m (maximal_eq v ▸ c)).trans e)) a

theorem outside_far (χ) (a : k ∈ far f) : outside f χ k = χ (det k : Idele E) := by
  refine far_induction (P := fun k => outside f χ k = χ (det k : Idele E))
    (isClosed_eq (by fun_prop) (continuous_subtype_val.comp (χ.continuous.comp (QuotientGroup.continuous_mk.comp continuous_det))))
    (by simp) (fun k b e v h m c => ?_) a
  have o := (gl_mem_far f h c).1
  rw [Units.val_mul, outside_mul_core o, e, map_mul, QuotientGroup.mk_mul, map_mul, Circle.coe_mul, outside_eq (x := (gl _ m).1) o.1, ← val_det, det_gl,
    Finset.prod_eq_single v, ev_atFin, dirichlet_unit (u := m.det) (mem_compact.1 c).2, comp_eq]
  exacts [fun w _ n => by rw [ev_atFin_ne n, dirichlet_one], fun n => ite_eq_left (by simpa [mem_ramified, h] using n)]

theorem size_far (a : k ∈ far f) : size k = 1 :=
  far_induction (P := fun k => size k = 1) (isClosed_eq continuous_size continuous_const) (map_one _) (fun k _ e v h m c => by
    rw [map_mul, e, one_mul, size, MonoidHom.comp_apply, det_gl, inorm_atFin]; exact (mem_compact.1 c).2) a

end SteinbergRankThree.Analysis.Standard.Euler
