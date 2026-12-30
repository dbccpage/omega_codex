import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Spectrum

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Module ComplexConjugate
open Complex (I exp)
open scoped ComplexInnerProductSpace
variable {K V : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {X Y : V →L[ℂ] V}

variable (K V) in
structure Rep where
  hom : K →* V →L[ℂ] V
  continuous : Continuous hom
  star_eq (k) : star (hom k) = hom k⁻¹

namespace Rep
instance : CoeFun (Rep K V) fun _ => K → V →L[ℂ] V := ⟨fun τ => τ.hom⟩
variable (τ : Rep K V) (k : K) (u v : V)

theorem mem : τ k ∈ unitary _ := by simp [Unitary.mem_iff, star_eq, ← map_mul]
theorem normal : IsStarNormal (τ k) := isStarNormal_of_mem_unitary (τ.mem k)
@[simp] theorem inv_apply : τ k⁻¹ (τ k v) = v := by rw [← mul_apply_eq_comp, ← map_mul]; simp
@[simp] theorem apply_inv : τ k (τ k⁻¹ v) = v := by rw [← mul_apply_eq_comp, ← map_mul]; simp
@[simp] theorem inner_map : ⟪τ k u, τ k v⟫ = ⟪u, v⟫ := ContinuousLinearMap.inner_map_map_of_mem_unitary (τ.mem k) u v
theorem inner_inv : ⟪u, τ k⁻¹ v⟫ = ⟪τ k u, v⟫ := by rw [← τ.inner_map k, apply_inv]
@[simp] theorem apply_eq_zero : τ k v = 0 ↔ v = 0 := map_eq_zero_iff _ (Function.LeftInverse.injective (τ.inv_apply k))

def Lie (X : V →L[ℂ] V) : Prop := IsSelfAdjoint X ∧ ∀ t, ∃ k, τ k = flow X t

def Scalars : Prop := ∀ t : ℝ, ∃ k, τ k = exp (t * I) • 1

def Irreducible : Prop := ∀ W : Submodule ℂ V, (∀ k, ∀ v ∈ W, τ k v ∈ W) → W ≠ ⊥ → W = ⊤

theorem card_joint (S : Finset (ℂ × ℂ)) (h : ∀ p ∈ S, ∃ v, τ k v = p.1 • v ∧ X v = p.2 • v ∧ v ≠ 0) : ∀ᶠ t in 𝓝[≠] 0, #S ≤ #(eig (flow X t * τ k)) := by
  have : ∀ p ∈ S, ∀ q ∈ S, ∀ᶠ t : ℝ in 𝓝[≠] 0, p.1 * exp (t * (I * p.2)) = q.1 * exp (t * (I * q.2)) → p = q := fun p i q _ => by
    have d := ((hasDerivAt_exp_mul_I_zero p.2).const_mul p.1).sub ((hasDerivAt_exp_mul_I_zero q.2).const_mul q.1)
    have z : p.1 ≠ 0 := fun z => (h p i).elim fun v h => h.2.2 (by simpa [z] using h.1)
    by_cases a : p.1 = q.1; swap
    · exact nhdsWithin_le_nhds ((d.continuousAt.eventually_ne (y := 0) (by simpa [sub_eq_zero])).mono fun t n e => (n (sub_eq_zero.2 e)).elim)
    by_cases b : p.2 = q.2
    · exact .of_forall fun _ _ => Prod.ext a b
    exact (d.eventually_ne (c := 0) (by simp [sub_eq_zero, ← a, b, z])).mono fun t n e => (n (sub_eq_zero.2 e)).elim
  simp only [← eventually_all_finset] at this
  exact this.mono fun t k => card_le_card_of_injOn (fun p => p.1 * exp (t * (I * p.2)))
    (fun p i => mem_eig.2 ((h p i).imp fun v ⟨a, b, z⟩ => ⟨by simp [a, flow_apply b, mul_smul], z⟩)) fun p i q j => k p i q j

variable {τ} [CompactSpace K] [Nontrivial V]

theorem norm_pow_sub (a : X ∈ unitary _) (b : Y ∈ unitary _) : ∀ n : ℕ, ‖X ^ n - Y ^ n‖ ≤ n * ‖X - Y‖
  | 0 => by simp
  | n + 1 => by
    grw [show X ^ (n + 1) - Y ^ (n + 1) = (X ^ n - Y ^ n) * X + Y ^ n * (X - Y) by noncomm_ring, norm_add_le, CStarRing.norm_mul_mem_unitary _ a,
      CStarRing.norm_mem_unitary_mul _ (pow_mem b n), norm_pow_sub a b n]
    simp [add_mul]

theorem Lie.of_tendsto {ι : Type} {l : Filter ι} [l.NeBot] {k : ι → K} {t : ι → ℝ} (z : Tendsto t l (𝓝[>] 0))
    (d : Tendsto (fun i => (t i)⁻¹ • (τ (k i) - 1)) l (𝓝 (I • X))) : τ.Lie X := by
  have pos : ∀ᶠ i in l, 0 < t i := z self_mem_nhdsWithin
  have self : IsSelfAdjoint X := by
    have := tendsto_nhds_unique (((z.mono_right nhdsWithin_le_nhds).smul (d.star.mul d)).add (d.star.add d))
      (tendsto_nhds_of_eventually_eq (x := 0) (pos.mono fun i p => by
        simp only [star_smul, star_trivial, star_sub, star_one, smul_mul_smul, sub_mul, mul_sub, (τ.mem _).1, mul_one, one_mul]
        match_scalars <;> field_simp [Complex.ofReal_ne_zero.2 p.ne'] <;> ring))
    simpa [neg_add_eq_zero, IsSelfAdjoint] using this
  suffices h : ∀ T ≥ 0, ∃ k, τ k = flow X T from
    ⟨self, fun T => (le_total 0 T).elim (h T) fun n => (h (-T) (by simpa)).elim fun k e => ⟨k⁻¹, by simp [← star_eq, e, star_flow self]⟩⟩
  intro T p
  have time := (tendsto_nat_floor_mul_div_atTop p).comp z.inv_tendsto_nhdsGT_zero
  have c : Continuous (flow X) := continuous_iff_continuousAt.2 fun s : ℝ => (hasDerivAt_exp_smul_const (I • X) s).continuousAt
  have small := time.mul (d.sub ((hasDerivAt_flow X).tendsto_slope_zero_right.comp z)).norm
  rw [sub_self, norm_zero, mul_zero] at small
  change flow X T ∈ Set.range τ
  refine (isCompact_range τ.continuous).isClosed.mem_of_tendsto (f := fun i => τ (k i ^ ⌊T * (t i)⁻¹⌋₊))
    (((c.tendsto T).comp time).congr_dist (squeeze_zero' (by simp) (pos.mono fun i p => ?_) small)) (.of_forall fun _ => ⟨_, rfl⟩)
  simp only [Function.comp, Pi.inv_apply, div_inv_eq_mul, ← flow_pow, zero_add, flow_zero, ← smul_sub, sub_sub_sub_cancel_right, map_pow]
  grw [dist_eq_norm', norm_pow_sub (τ.mem _) (flow_mem self _), norm_smul_of_nonneg (by positivity), mul_assoc, mul_inv_cancel_left₀ p.ne']

theorem Lie.of_deriv {F : ℝ → V →L[ℂ] V} (d : HasDerivAt F Y 0) (e : Y = I • X) (z : F 0 = 1) (m : ∀ t, ∃ k, τ k = F t) : τ.Lie X := by
  choose k m using m
  exact .of_tendsto (k := k) tendsto_id (by simpa [m, z, e] using d.tendsto_slope_zero_right)

theorem Lie.add (a : τ.Lie X) (b : τ.Lie Y) : τ.Lie (X + Y) := .of_deriv ((hasDerivAt_flow X).mul (hasDerivAt_flow Y)) (by simp) (by simp) fun t =>
  let ⟨k, a⟩ := a.2 t; let ⟨l, b⟩ := b.2 t; ⟨k * l, by simp [a, b]⟩

theorem Lie.smul (a : τ.Lie X) (r : ℝ) : τ.Lie (r • X) := ⟨.smul (.all r) a.1, fun t => by simpa only [flow, mul_smul, smul_comm r I] using a.2 (t * r)⟩

theorem Lie.conjugate (a : τ.Lie X) : τ.Lie (τ k⁻¹ * X * τ k) := .of_deriv (((hasDerivAt_flow X).const_mul (τ k⁻¹)).mul_const (τ k)) (by simp)
  (by simp [← map_mul]) fun t => let ⟨l, a⟩ := a.2 t; ⟨k⁻¹ * l * k, by simp [a]⟩

theorem Scalars.lie (s : τ.Scalars) : τ.Lie 1 := .of_deriv ((hasDerivAt_exp_mul_I_zero 1).smul_const 1) (by simp) (by simp) fun t => by simpa using s t

variable (τ) in
theorem isClosed_lie (a : τ.Lie X) : IsClosed {X | τ.Lie X} :=
  Submodule.closed_of_finiteDimensional (𝕜 := ℝ) ⟨⟨⟨{X | τ.Lie X}, Lie.add⟩, by simpa using a.smul 0⟩, fun r _ h => Lie.smul h r⟩

theorem Scalars.exists_lie (s : τ.Scalars) (h : ∃ᶠ k in 𝓝 1, ∀ c : ℂ, τ k ≠ c • 1) : ∃ X, τ.Lie X ∧ ∀ c : ℂ, X ≠ c • 1 := by
  obtain ⟨v, o⟩ := exists_norm_eq V zero_le_one
  choose k e using fun k => show ∃ l, τ l = exp ((-⟪v, τ k v⟫.arg : ℝ) * I) • τ k from (s (-⟪v, τ k v⟫.arg)).elim fun l e => ⟨l * k, by simp [e]⟩
  have c := τ.continuous
  have near : Tendsto (fun i => ‖τ (k i) - 1‖) (𝓝 1) (𝓝 0) := by
    have : ContinuousAt (fun k => ⟪v, τ k v⟫.arg) 1 := (Complex.continuousAt_arg (by simp [o])).comp (by fun_prop)
    simpa [e, o] using ((((this.tendsto.neg.ofReal.mul_const I).cexp).smul (c.tendsto 1)).sub_const 1).norm
  let A i := ‖τ (k i) - 1‖⁻¹ • (τ (k i) - 1)
  have := frequently_iff_neBot.1 (h.mono (q := fun i => 0 < ‖τ (k i) - 1‖) fun i n => norm_sub_pos_iff.2 fun z =>
    n _ ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((e i).symm.trans z)))
  obtain ⟨U, le⟩ := Ultrafilter.exists_le (𝓝 1 ⊓ 𝓟 {i | 0 < ‖τ (k i) - 1‖})
  have pos : ∀ᶠ i in U, 0 < ‖τ (k i) - 1‖ := le_principal_iff.1 (le.trans inf_le_right)
  obtain ⟨Y, m, t⟩ := (isCompact_sphere (0 : V →L[ℂ] V) 1).ultrafilter_le_nhds' (U.map A)
    (pos.mono fun i p => mem_sphere_zero_iff_norm.2 ((norm_smul_of_nonneg (inv_nonneg.2 p.le) (τ (k i) - 1)).trans (inv_mul_cancel₀ p.ne')))
  obtain ⟨X, rfl⟩ : ∃ X, I • X = Y := ⟨_, smul_inv_smul₀ Complex.I_ne_zero Y⟩
  have lie : τ.Lie X := .of_tendsto (l := U.toFilter) (tendsto_nhdsWithin_iff.2 ⟨near.mono_left (le.trans inf_le_left), pos⟩) t
  have real : I • X ∈ {Y : V →L[ℂ] V | ⟪v, Y v⟫.im = 0} := (isClosed_eq (by fun_prop) continuous_const).mem_of_tendsto (b := U) (f := A) t
    (.of_forall fun i => by
      have : ⟪v, τ (k i) v⟫ = ‖⟪v, τ i v⟫‖ := by simp [e, Complex.exp_neg, inv_mul_eq_div, div_eq_iff]
      simp [A, inner_sub_right, this, o])
  refine ⟨X, lie, ?_⟩
  rintro c rfl
  have im : conj c = c := by simpa using lie.1.star_eq
  obtain rfl : c = 0 := Complex.ext (by simpa [o] using real) (Complex.conj_eq_iff_im.1 im)
  simp at m

end Rep
end SteinbergRankThree.Analysis.Image
