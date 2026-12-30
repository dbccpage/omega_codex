import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Embeddings
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.ExactRoofExistence

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open scoped RealInnerProductSpace

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {V : Variety Ω} {V' : Variety Ω'} {X Z : Sys Ω} {a ξ : V.Cl}

theorem exists_dual : ∃ d : (V.Cl →L[ℝ] ℝ) →L[ℝ] V.Cl, ∀ f a, d f ⬝ a = f a := by
  let r : V.Cl →L[ℝ] V.Cl := (2 : ℝ) • (innerSL ℝ (axis : V.Cl)).smulRight axis - .id ℝ _
  have (b a : V.Cl) : r b ⬝ a = ⟪b, a⟫ := by simp [r, axis_dot, dot_eq b, mul_assoc]
  exact ⟨r.comp (InnerProductSpace.toDual ℝ V.Cl).symm.toContinuousLinearEquiv.toContinuousLinearMap,
    fun f a => (this ..).trans InnerProductSpace.toDual_symm_apply⟩

theorem nef_of_forall_nonneg (h : ∀ a ≥ 0, 0 ≤ ξ ⬝ a) : Nef ξ := by
  by_contra n
  obtain ⟨f, u, l, g⟩ := geometric_hahn_banach_point_closed (fun _ a _ b _ _ s t _ => (Nef.smul a s).add (Nef.smul b t)) isClosed_nef n
  obtain ⟨d, e⟩ := V.exists_dual
  have z : u < 0 := by simpa using g 0 nef_zero
  refine (l.trans z).not_ge ((h (d f) fun X => ?_).trans_eq (by rw [dot_comm, e]))
  rw [e, zero_dot]
  by_contra! p
  simpa [p.ne] using g _ ((nef_cls X).smul (div_pos_of_neg_of_neg z p).le)

theorem dense_cls_sub : Dense {a : V.Cl | ∃ X Z, V.Finite X ∧ V.Finite Z ∧ ∃ t > (0 : ℝ), t • (V.cls Z - V.cls X) = a} := by
  refine dense_closure.1 (dense_cls.mono fun a m => ?_)
  suffices ∃ X Z : ℕ → Sys Ω, (∀ n, V.Finite (X n) ∧ V.Finite (Z n)) ∧ Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (V.cls (Z n) - V.cls (X n))) atTop (𝓝 a) from
    have ⟨X, Z, f, t⟩ := this
    mem_closure_of_tendsto t ((eventually_gt_atTop 0).mono fun n p => ⟨_, _, (f n).1, (f n).2, _, by positivity, rfl⟩)
  induction m using Submodule.closure_induction with
  | zero => exact ⟨1, 1, fun _ => ⟨.one, .one⟩, by simp⟩
  | add a b _ _ h k =>
    obtain ⟨X, Z, f, s⟩ := h
    obtain ⟨X', Z', g, t⟩ := k
    refine ⟨X * X', Z * Z', fun n => ⟨(f n).1.mul (g n).1, (f n).2.mul (g n).2⟩, (s.add t).congr fun n => ?_⟩
    simp only [Pi.mul_apply, cls_mul (f n).1 (g n).1, cls_mul (f n).2 (g n).2]; module
  | smul_mem r a m =>
    obtain ⟨X, rfl⟩ := m
    by_cases x : V.Finite X
    swap
    · exact ⟨1, 1, fun _ => ⟨.one, .one⟩, by simp [cls_of_not x]⟩
    have t {r : ℝ} (p : 0 ≤ r) := (tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop
    have t := ((t (posPart_nonneg r)).sub (t (negPart_nonneg r))).smul_const (V.cls X)
    rw [posPart_sub_negPart] at t
    exact ⟨fun n => X ^ ⌊r⁻ * n⌋₊, fun n => X ^ ⌊r⁺ * n⌋₊, fun _ => ⟨x.pow _, x.pow _⟩, t.congr fun n => by simp only [cls_pow x, Function.comp]; module⟩

omit [Complete Ω] [Complete Ω'] in
private theorem incl_map {k F : SubField Ω} {k' : SubField Ω'} {ε} (h : Sys.Incl k ε X Z) (σ : PartialFieldEmb F Ω') (le : k ≤ F)
    (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (x : X.Over k F) (y : Z.Over k F) : Sys.Incl k' ε (X.map σ.toPPoint) (Z.map σ.toPPoint) := by
  obtain ⟨Q, N, A, M, B, q, z, e, rfl, l, d, s⟩ := h
  have o : (sys Q ⊥).Over k F := Sys.over_const q z
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (e ▸ x.mul o); obtain ⟨m, b, -⟩ := Sys.over_sys.1 y
  have n := le n; have m := le m
  refine ⟨σ Q, σ N, σ A, σ M, σ B, into _ q, by rwa [Ne, ← rk_eq_zero, σ.rk_eq (le q), rk_eq_zero], ?_, (Sys.map_sys σ.toPPoint m b).symm, σ.mono n m l, ?_⟩
  · simpa [Sys.map_mul _ le x o, Sys.map_sys, n, a, le q] using congrArg (Sys.map σ.toPPoint) e
  rw [Sys.rank_map σ le y, ← σ.map_inf n a, ← σ.map_inf n b, ← σ.map_sup n b, σ.dist_eq (F.inf n a) (F.inf n b), σ.exc_apply_apply m (F.sup n b)]
  exact ⟨d, s⟩

namespace Hom

variable (φ : Hom V V')

theorem cl_cls_le (x : V.Finite X) (z : V.Finite Z) (l : V.cls X ≤ V.cls Z) : φ.cl (V.cls X) ≤ φ.cl (V.cls Z) := by
  refine (isClosed_le continuous_const φ.cl.continuous).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨H, _, h, big, -⟩ := V.exists_timelike
  replace h := Polarised.Finite.of_width h
  obtain ⟨C, c, norm⟩ := ((nef_cls H).timelike big).exists_norm_le
  obtain ⟨δ, d, small⟩ := (((by fun_prop : Continuous fun δ : ℝ => C * (2 * δ ^ 2 + V.cls H ⬝ V.cls H * δ)).tendsto 0).eventually_lt_const
    (u := ε ^ 2) (by simp [e])).exists_gt
  obtain ⟨m, p, R, r, deg⟩ := exists_isRoof_pow_riemann x z l (h.mul z) (by
    simp only [cls_mul h z, add_dot, dot_add]; linarith [V.cls_dot_nonneg H Z, V.cls_dot_nonneg Z H, V.cls_dot_nonneg Z Z]) d
  replace p : (0 : ℝ) < m := by positivity
  refine ⟨(m : ℝ)⁻¹ • V.cls R, ?_, ?_⟩
  · rw [Set.mem_ofPred, map_smul, le_inv_smul_iff_of_pos p, ← map_smul, ← cls_pow x, φ.cl_cls (x.pow m), φ.cl_cls r.finite]
    exact cls_le_of_incl (incl_map r.left φ.emb V.le (fun _ => φ.const) (x.pow m).over r.finite.over) (φ.finite (x.pow m))
      (φ.finite r.finite)
  have le := cls_le_of_incl r.right (z.pow m) r.finite
  rw [cls_pow z, ← le_inv_smul_iff_of_pos p] at le
  rw [← inv_mul_le_iff₀ p, ← dot_smul, cls_mul h z] at deg
  have n := ((nef_cls R).smul (inv_pos.2 p).le).dot_le le
  generalize (m : ℝ)⁻¹ • V.cls R = a at le deg n
  simp only [add_dot] at deg
  have u := le H
  have v := le Z
  rw [dist_eq_norm']
  refine lt_of_pow_lt_pow_left₀ 2 e.le ((norm _).trans_lt (lt_of_le_of_lt ?_ small))
  rw [sub_eq_add_neg (2 * _), ← mul_neg]
  gcongr <;> simp only [dot_sub, sub_dot] <;> linarith [dot_comm a (V.cls H), dot_comm a (V.cls Z), dot_comm (V.cls Z) (V.cls H)]

theorem cl_nonneg (p : 0 ≤ a) : 0 ≤ φ.cl a := by
  have closed : IsClosed {a | 0 ≤ φ.cl a} := isClosed_le continuous_const φ.cl.continuous
  refine closed.mem_of_tendsto (((by fun_prop : Continuous fun δ : ℝ => a + δ • axis).tendsto' 0 a (by simp)).mono_left
    (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => closed.closure_subset ?_)
  have t := ((continuous_sub_right a).tendsto' (a + δ • axis) _ (add_sub_cancel_left ..)).eventually
    ((nef_axis.smul d.le).timelike (by simp [d])).eventually
  refine (((mem_closure_iff_frequently.1 (dense_cls_sub _)).and_eventually t).mono ?_).mem_closure
  rintro _ ⟨⟨X, Z, x, z, s, q, rfl⟩, t⟩
  have l := φ.cl_cls_le x z (sub_nonneg.1 (nonneg_of_smul_nonneg_of_pos_left (p.trans (sub_nonneg.1 t.nonneg)) q))
  simpa using smul_nonneg q.le (sub_nonneg.2 l)

theorem exists_adjoint : ∃ p : V'.Cl →L[ℝ] V.Cl, ∀ y a, p y ⬝ a = y ⬝ φ.cl a :=
  have ⟨d, e⟩ := V.exists_dual
  ⟨d.comp (form.flip.comp φ.cl).flip, fun _ _ => e ..⟩

theorem nef_of_adjoint {η : V'.Cl} (n : Nef η) (h : ∀ a, ξ ⬝ a = η ⬝ φ.cl a) : Nef ξ :=
  nef_of_forall_nonneg fun a p => by simpa [h] using n.dot_le (φ.cl_nonneg p)

end Hom
end SteinbergRankThree.Hodge.Variety
