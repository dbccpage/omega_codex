import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.ChevalleyReplicas

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix ComplexConjugate Filter Topology
open scoped ComplexOrder
variable {n : ℕ} {G H K : Submonoid (Mat n)} {g : Mat n} {E : ℂ → Mat n}

structure Polar (g : Mat n) (E : ℂ → Mat n) : Prop where
  zero : E 0 = 1
  one : E 1 = star g * g
  mul (z z') : E z * E z' = E (z + z')
  adjoint (z) : star (E z) = E (conj z)
  continuous : Continuous E
  entire (L : Dual ℂ (Mat n)) : Differentiable ℂ fun z => L (E z)
  mem (z) : E z ∈ zariski (range fun j : ℕ => (star g * g) ^ j)

theorem exists_polar (u : IsUnit g) : ∃ E, Polar g E := by
  have p : (star g * g).PosDef := .conjTranspose_mul_self g (mulVec_injective_of_isUnit u)
  have z (i) : (p.1.eigenvalues i : ℂ) ≠ 0 := mod_cast (p.eigenvalues_pos i).ne'
  obtain ⟨Φ, e, s⟩ : ∃ Φ : (Fin n → ℂ) →ₐ[ℂ] Mat n, star g * g = Φ (p.1.eigenvalues ·) ∧ ∀ x, star (Φ x) = Φ (star x) :=
    let c := Unitary.conjStarAlgAut ℂ _ p.1.eigenvectorUnitary
    ⟨c.toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℂ), p.1.spectral_theorem, fun x => (map_star c _).symm.trans congr(c $(diagonal_conjTranspose x))⟩
  have d : Differentiable ℂ fun (z : ℂ) i => (p.1.eigenvalues i : ℂ) ^ z := differentiable_pi.2 fun i => differentiable_id.const_cpow (.inl (z i))
  refine ⟨fun z => Φ fun i => p.1.eigenvalues i ^ z, by simp [← Pi.one_def], by simpa using e.symm, fun _ _ => ?_, fun _ => ?_,
    Φ.toLinearMap.continuous_of_finiteDimensional.comp d.continuous, fun L => (L ∘ₗ Φ.toLinearMap).toContinuousLinearMap.differentiable.comp d, fun t => ?_⟩
  · simp [← map_mul, Complex.cpow_add, z, Pi.mul_def]
  · rw [s]; congr 1; ext i
    simp [Complex.cpow_def_of_ne_zero (z i), ← Complex.ofReal_log (p.eigenvalues_pos i).le, ← Complex.exp_conj]
  have := (IsChevalleyReplica.pi (fun a => (‖a‖ : ℂ) ^ t) (p.1.eigenvalues ·)).mem_zariski (by simp) (by simp [Complex.mul_cpow_ofReal_nonneg])
  simp only [Function.comp_def, Complex.norm_of_nonneg (p.eigenvalues_pos _).le] at this
  exact zariski.map this Φ (forall_mem_range.2 fun j => subset_zariski ⟨j, by rw [map_pow, ← e]⟩) (.linear Φ.toLinearMap)

theorem Polar.unitary (p : Polar g E) {z : ℂ} (r : z.re = -1 / 2) : g * E z ∈ unitary (Mat n) := mem_unitaryGroup_iff'.2 <| by
  rw [star_mul, mul_assoc, ← mul_assoc _ g, ← p.one, p.adjoint, p.mul, p.mul, ← p.zero]
  congr 1; norm_num [Complex.ext_iff, r]

structure Algebraic (G : Submonoid (Mat n)) : Prop where
  closed : envelope G ≤ G
  det {g : Mat n} : g ∈ G → g.det ^ 2 = 1

structure IsForm (G H : Submonoid (Mat n)) : Prop where
  le : H ≤ G
  inv {h} : h ∈ H → ∃ h' ∈ H, h' * h = 1
  compact : IsCompact (H : Set (Mat n))
  dense : G ≤ envelope H
  absorbs {K : Submonoid (Mat n)} : K ≤ G → IsCompact (K : Set (Mat n)) → ∃ g ∈ G, ∀ k ∈ K, ∃ h ∈ H, g * k = h * g
  conjugate {g h h' : Mat n} : g ∈ G → h ∈ H → h' ∈ H → g * h = h' * g → ∃ u ∈ H, u * h = h' * u
  joined {g : Mat n} : g ∈ G → ∃ h ∈ H, JoinedIn G g h
  real (L : Dual ℂ (Mat n)) : ∃ f, IsPoly f ∧ ∀ h ∈ H, conj (L h) = f h

namespace Algebraic
variable (a : Algebraic G)
include a

theorem isUnit (m : g ∈ G) : IsUnit g := (isUnit_iff_isUnit_det g).2 (.of_pow_eq_one (a.det m) two_ne_zero)

theorem inv_mem {g : GL (Fin n) ℂ} (m : g.1 ∈ G) : g⁻¹.1 ∈ G := a.closed (envelope.inv_mem (subset_zariski m))

theorem isClosed : IsClosed (G : Set (Mat n)) := by
  rw [← le_antisymm a.closed fun _ => subset_zariski]; exact isClosed_zariski

variable (s : ∀ g ∈ G, star g ∈ G)
include s

theorem polar (m : g ∈ G) : ∃ E, Polar g E ∧ ∀ z, E z ∈ G :=
  (exists_polar (a.isUnit m)).imp fun _ p => ⟨p, fun z => a.closed (envelope.of_powers (subset_zariski (mul_mem (s g m) m)) (p.mem z))⟩

theorem absorbs (l : K ≤ G) (c : IsCompact (K : Set (Mat n))) : ∃ g ∈ G, ∀ k ∈ K, ∃ h ∈ G ⊓ unitary _, g * k = h * g := by
  let N (x : Mat n) := (star x * x).trace.re
  have le (x : Mat n) (i j) : ‖x i j‖ ^ 2 ≤ N x := by
    have : N x = ∑ p : Fin n × Fin n, ‖x p.2 p.1‖ ^ 2 := by simp [N, trace, mul_apply, Fintype.sum_prod_type, Complex.sq_norm, Complex.normSq_apply]
    exact this ▸ Finset.single_le_sum (f := fun p : Fin n × Fin n => ‖x p.2 p.1‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ (j, i))
  obtain ⟨F, f, top⟩ : ∃ F : Mat n → ℝ, Continuous F ∧ ∀ g, ∃ k ∈ K, F g = N (g * k) ∧ ∀ k' ∈ K, N (g * k') ≤ N (g * k) :=
    ⟨_, c.continuous_sSup (f := fun g k => N (g * k)) (by fun_prop), fun g => c.exists_sSup_image_eq_and_ge ⟨1, K.one_mem⟩ (by fun_prop)⟩
  have ge (g) {k} (m : k ∈ K) : N (g * k) ≤ F g := have ⟨_, _, e, h⟩ := top g; e ▸ h k m
  obtain ⟨g, m, min⟩ := f.continuousOn.exists_isMinOn' a.isClosed G.one_mem <| mem_inf_of_left <| mem_cocompact'.2
    ⟨_, (isCompact_closedBall (0 : ℂ) √(F 1)).matrix, fun x (h : ¬F 1 ≤ F x) i j =>
      mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le (by linarith [le x i j, mul_one x ▸ ge x K.one_mem]))⟩
  refine ⟨g, m, fun k i => ?_⟩
  obtain ⟨h, j, e⟩ : ∃ h ∈ G, g * k = h * g := by
    obtain ⟨g, rfl⟩ := a.isUnit m
    exact ⟨_, mul_mem (mul_mem m (l i)) (a.inv_mem m), (Units.inv_mul_cancel_right ..).symm⟩
  obtain ⟨E, p, mem⟩ := a.polar s j
  obtain ⟨k', i', t, -⟩ := top (E (1 / 4) * g)
  have sq : E (1 / 2) * E (1 / 2) = star h * h := by norm_num [p.mul, p.one]
  have mid (x) : N (E (1 / 2) * x - x) + N (E (1 / 4) * x) + N (E (1 / 4) * x) = N x + N (h * x) := by
    simp only [N, ← Complex.add_re, ← trace_add, star_sub, star_mul, p.adjoint, map_div₀, map_one, map_ofNat]
    have : E (1 / 4) * E (1 / 4) = E (1 / 2) := by norm_num [p.mul]
    rw [mul_assoc _ (star h), ← mul_assoc _ h, ← sq, ← this]
    congr 2; noncomm_ring
  have : E (1 / 2) * (g * k') = g * k' := by
    ext u v
    have := ge g (mul_mem i i')
    rw [← mul_assoc, e, mul_assoc] at this
    rw [mul_assoc] at t
    simpa [sub_eq_zero] using (le (E (1 / 2) * (g * k') - g * k') u v).trans (c := 0)
      (by linarith [mid (g * k'), ge g i', isMinOn_iff.1 min _ (mul_mem (mem (1 / 4)) m)])
  exact ⟨h, ⟨j, mem_unitaryGroup_iff'.2 (by rw [← sq, (a.isUnit (mul_mem m (l i'))).mul_eq_right.1 this, mul_one])⟩, e⟩

theorem isForm : IsForm G (G ⊓ unitary _) where
  le := inf_le_left
  inv m := ⟨_, ⟨s _ m.1, Unitary.star_mem m.2⟩, m.2.1⟩
  compact := (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset (a.isClosed.inter isClosed_unitary)
    fun _ m i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m.2 i j)
  dense g m f q z := by
    obtain ⟨E, p, mem⟩ := a.polar s m
    have d : Differentiable ℂ fun z => f (g * E z) := polynomials.induction (motive := fun f _ => Differentiable ℂ fun z => f (g * E z))
      (fun L => p.entire (L ∘ₗ .mulLeft ℂ g)) differentiable_const (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) q
    have t : Tendsto (fun t : ℝ => -1 / 2 + t * Complex.I) (𝓝[≠] 0) (𝓝[≠] (-1 / 2)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf (by simp)
    simpa [p.zero] using (d.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
      (t.frequently (.of_forall fun t => z _ ⟨mul_mem m (mem _), p.unitary (by simp)⟩)) (mem_univ 0)
  absorbs := a.absorbs s
  conjugate {g h h'} m i i' e := by
    obtain ⟨E, p, mem⟩ := a.polar s m
    have : star g * g * h = h * (star g * g) := calc
      _ = h * (star (g * h) * (g * h)) := by simp only [star_mul, ← mul_assoc, i.2.2, one_mul]
      _ = _ := by rw [e, star_mul, mul_assoc, ← mul_assoc _ h', i'.2.1, one_mul]
    refine ⟨g * E (-1 / 2), ⟨mul_mem m (mem _), p.unitary (by simp)⟩, ?_⟩
    rw [mul_assoc, zariski.eq (p.mem _) (· * h) (h * ·) (forall_mem_range.2 (Commute.pow_left this)), ← mul_assoc, e, mul_assoc]
  joined {g} m := by
    obtain ⟨E, p, mem⟩ := a.polar s m
    have := p.continuous
    exact ⟨g * E (-1 / 2), ⟨mul_mem m (mem _), p.unitary (by simp)⟩, .ofLine (f := fun t => g * E (-t / 2)) (by fun_prop) (by simp [p.zero]) rfl
      (image_subset_iff.2 fun _ _ => mul_mem m (mem _))⟩
  real L := by
    let M : Dual ℂ (Mat n) := ⟨⟨fun x => conj (L (star x)), by simp⟩, by simp⟩
    refine ⟨fun h => M (h.det • h.adjugate), (IsPoly.linear M).comp (by fun_prop), fun h m => ?_⟩
    have : star h = h.det • h.adjugate := left_inv_eq_right_inv m.2.1 (by simp [mul_adjugate, smul_smul, ← sq, a.det m.1])
    simp [← this, M]

end Algebraic

theorem IsForm.map (f : IsForm G H) (e : Mat n ≃ₐ[ℂ] Mat n) : IsForm (G.map e) (H.map e) where
  le := Submonoid.monotone_map f.le
  inv := by rintro _ ⟨h, m, rfl⟩; simpa [← map_mul] using f.inv m
  compact := f.compact.image e.toLinearMap.continuous_of_finiteDimensional
  dense := Submonoid.map_le_iff_le_comap.2 fun g m =>
    zariski.map (f.dense m) e (fun _ m => subset_zariski (mem_image_of_mem e m)) (.linear e.toLinearMap)
  absorbs {K} l c := by
    obtain ⟨g, m, h⟩ := f.absorbs (K := K.map e.symm) (by rintro _ ⟨k, m, rfl⟩; obtain ⟨g, m, rfl⟩ := l m; simpa)
      (c.image e.symm.toLinearMap.continuous_of_finiteDimensional)
    refine ⟨e g, mem_image_of_mem e m, fun k m => ?_⟩
    obtain ⟨h, m, q⟩ := h _ (mem_image_of_mem e.symm m)
    exact ⟨e h, mem_image_of_mem e m, by simpa using congr(e $q)⟩
  conjugate := by
    rintro _ _ _ ⟨g, m, rfl⟩ ⟨h, i, rfl⟩ ⟨h', j, rfl⟩
    simpa [← map_mul] using f.conjugate m i j
  joined := by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨h, m, j⟩ := f.joined m
    exact ⟨e h, mem_image_of_mem e m, j.map e.toLinearMap.continuous_of_finiteDimensional.continuousOn⟩
  real L := have ⟨p, q, h⟩ := f.real (L ∘ₗ e.toLinearMap); ⟨_, q.comp (.linear e.symm.toLinearMap), by simpa⟩

end GaussianFoundations.SlidingFunctions.SatoTate
