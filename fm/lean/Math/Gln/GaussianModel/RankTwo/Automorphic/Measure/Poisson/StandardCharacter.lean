import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.AdditiveCharacter

noncomputable section
namespace Automorphic.Tate
open NumberField Filter Topology GaussianFoundations.Ideles RankTwoForms.Statement mixedEmbedding
open scoped Classical FourierTransform
variable {F : Type} [Field F] [NumberField F] {z : Adele F}

def tr : mixedSpace F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun y := ∑ w, y.1 w + 2 * ∑ w, (y.2 w).re
    map_add' _ _ := by simp [Finset.sum_add_distrib]; ring
    map_smul' _ _ := by simp [← Finset.mul_sum]; ring }

theorem tr_apply (y : mixedSpace F) : tr y = ∑ w, y.1 w + 2 * ∑ w, (y.2 w).re := rfl

theorem tr_embedding (a : F) : tr (mixedEmbedding F a) = Algebra.trace ℚ F a := by
  have e := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a))
  have k (w : InfinitePlace F) (φ) (m : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) : (φ a).re = (w.embedding a).re := by
    obtain rfl := (Finset.mem_filter.1 m).2
    obtain h | h := InfinitePlace.embedding_mk_eq φ <;> simp [h]
  rw [Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => (φ a).re) _ fun _ => rfl,
    ← Finset.sum_fiberwise _ InfinitePlace.mk] at e
  simp_rw [Finset.sum_congr rfl (k _), Finset.sum_const, InfinitePlace.card_filter_mk_eq, InfinitePlace.sum_eq_sum_add_sum] at e
  refine .trans ?_ (e.symm.trans (by simp))
  simp only [tr_apply, Finset.mul_sum]
  congr 2 with w
  · rw [← InfinitePlace.embedding_of_isReal_apply w.2, Complex.ofReal_re]; simp
  · simp

theorem sum_tr_smul (y : mixedSpace F) :
    ∑ i, tr (mixedEmbedding F (integralBasis F i) * y) • mixedEmbedding F ((integralBasis F).traceDual i) = y := by
  induction (latticeBasis F).mem_span y using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    rw [latticeBasis_apply]
    generalize integralBasis F j = a
    conv_rhs => rw [← (integralBasis F).traceDual.sum_repr a]
    simp only [← map_mul, tr_embedding, map_sum, map_rat_smul, Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm a,
      Rat.cast_smul_eq_qsmul]
  | zero => simp
  | add _ _ _ _ p q => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, p, q]
  | smul _ _ _ p => simp only [mul_smul_comm, map_smul, smul_assoc, ← Finset.smul_sum, p]

theorem fourierChar_eq_one {x : ℝ} : 𝐞 x = 1 ↔ ∃ n : ℤ, x = n := by simp [Real.fourierChar_apply', Circle.exp_eq_one, mul_comm _ x]

variable (F) in
theorem exists_denominator : ∃ D : ℕ, D ≠ 0 ∧ ∀ y, (∀ a : 𝓞 F, 𝐞 (tr (mixedEmbedding F a * y)) = 1) →
    ∃ b, mixedEmbedding F b = y ∧ D * algebraMap F (Adele F) b ∈ integral F := by
  obtain ⟨D, n, l⟩ := exists_nat_mul_le (fun i => algebraMap F (Adele F) ((integralBasis F).traceDual i)) top_ne_bot
  refine ⟨D, n, fun y h => ?_⟩
  choose k e using fun i => fourierChar_eq_one.1 (h (RingOfIntegers.basis F i))
  refine ⟨∑ i, k i • (integralBasis F).traceDual i, .trans ?_ (sum_tr_smul y), ?_⟩
  · simp only [map_sum, map_zsmul, integralBasis_apply, e, Int.cast_smul_eq_zsmul]
  · simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm]
    exact sum_mem fun i _ => zsmul_mem (mem_integral.2 fun v => by simpa using l i v) _

variable (F) in
theorem exists_psi : ∃ ψ : AddChar (Adele F) Circle, ∀ z (a : F), z + algebraMap F _ a ∈ integral F → ψ z = 𝐞 (tr (arch (z + algebraMap F _ a))) := by
  choose c m using exists_add_integral (K := F)
  have key (z) (a : F) (h : z + algebraMap F _ a ∈ integral F) : 𝐞 (tr (arch (z + algebraMap F _ (c z)))) = 𝐞 (tr (arch (z + algebraMap F _ a))) := by
    obtain ⟨b, e⟩ := exists_int_eq (a := c z - a) fun v => by simpa [-ev_algebraMap, ← ev_algebraMap] using sub_mem (m z) h v
    rw [← div_eq_one, ← AddChar.map_sub_eq_div, ← map_sub, ← map_sub, add_sub_add_left_eq_sub, ← map_sub, arch_algebraMap, tr_embedding, ← e,
      ← Algebra.coe_trace_int]
    exact fourierChar_eq_one.2 ⟨_, Rat.cast_intCast _⟩
  refine ⟨⟨fun z => 𝐞 (tr (arch (z + algebraMap F _ (c z)))), (key 0 0 (by simp)).trans (by simp), fun x y => ?_⟩, key⟩
  have e : x + y + algebraMap F _ (c x + c y) = x + algebraMap F _ (c x) + (y + algebraMap F _ (c y)) := by rw [map_add]; ring
  rw [key _ _ (e ▸ add_mem (m x) (m y)), e, map_add, map_add, AddChar.map_add_eq_mul]

def psi : AddChar (Adele F) Circle := (exists_psi F).choose

@[simp] theorem psi_algebraMap (a : F) : psi (algebraMap F (Adele F) a) = 1 := ((exists_psi F).choose_spec _ (-a) (by simp)).trans (by simp)

theorem psi_integral (h : z ∈ integral F) : psi z = 𝐞 (tr (arch z)) := ((exists_psi F).choose_spec z 0 (by simpa)).trans (by simp)

@[simp] theorem psi_withArch (y : mixedSpace F) : psi (withArch y 0) = 𝐞 (tr y) := by rw [psi_integral fun v => by simp, arch_withArch]

theorem psi_finite (a : arch z = 0) (h : z ∈ integral F) : psi z = 1 := by simp [psi_integral h, a]

theorem psi_adeleAt {v : Place F} {x} (h : ‖x‖ ≤ 1) : psi (adeleAt v x) = 1 :=
  psi_finite (by simp) fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]

theorem psi_sum {ι : Type} (S : Finset ι) (z : ι → Adele F) : psi (∑ i ∈ S, z i) = ∏ i ∈ S, psi (z i) := by
  induction S using Finset.cons_induction <;> simp only [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, Finset.sum_empty,
    AddChar.map_zero_eq_one, Finset.prod_empty, *]

theorem psi_eq_prod {S : Finset (Place F)} (h : ∀ v ∉ S, ‖ev v z‖ ≤ 1) : psi z = 𝐞 (tr (arch z)) * ∏ v ∈ S, psi (adeleAt v (ev v z)) := by
  rw [← div_eq_iff_eq_mul, ← psi_sum, ← AddChar.map_sub_eq_div, psi_integral fun v => ?_]
  · simp
  rw [map_sub, map_sum]
  by_cases m : v ∈ S
  · rw [Finset.sum_eq_single_of_mem v m fun w _ n => ev_adeleAt_ne n.symm _]; simp
  · rw [Finset.sum_eq_zero fun w k => ev_adeleAt_ne (by grind) _, sub_zero]; exact h v m

@[fun_prop] theorem continuous_psi : Continuous (psi (F := F)) :=
  continuous_of_continuousAt_zero psi.toAddMonoidHom <| (Real.continuous_fourierChar.comp (tr.continuous.comp continuous_arch)).continuousAt.congr <|
    mem_of_superset (cube_mem_nhds (K := F) one_pos) fun _ m => (psi_integral m.2).symm

@[fun_prop] theorem continuous_coe_psi : Continuous fun z : Adele F => (psi z : ℂ) := continuous_subtype_val.comp continuous_psi

variable (F) in
theorem exists_psi_ne : ∃ z : Adele F, psi z ≠ 1 := by
  obtain ⟨a, e⟩ := Algebra.trace_surjective ℚ F 2⁻¹
  refine ⟨withArch (mixedEmbedding F a) 0, fun h => ?_⟩
  rw [psi_withArch, tr_embedding, e, fourierChar_eq_one] at h
  obtain ⟨n, h⟩ := h
  have : 2 * n = 1 := by rify; norm_num [← h]
  omega

theorem psi_unramified : ∀ᶠ v : Place F in cofinite, Whittaker.Unramified psi v :=
  Whittaker.eventually_unramified continuous_psi psi_algebraMap (exists_psi_ne F)

variable (F) in
theorem exists_conductor : ∃ D : ℕ, D ≠ 0 ∧ ∀ z : Adele F, (∀ u ∈ cube F 0, psi (u * z) = 1) → D * z ∈ integral F := by
  obtain ⟨D, n, H⟩ := exists_denominator F
  refine ⟨D, n, fun z h => ?_⟩
  obtain ⟨c, m⟩ := exists_add_integral z
  obtain ⟨b, e, k⟩ := H (mixedEmbedding F c) fun a => by
    let u := withArch 0 (algebraMap F (Adele F) a)
    have i : u ∈ integral F := algebraMap_mem_integral a
    rw [← psi_withArch, show withArch (mixedEmbedding F a * mixedEmbedding F c) 0 = algebraMap F _ (a * c) - u * (z + algebraMap F _ c) + u * z by
      apply Adele.ext <;> simp [u, mul_add], AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, psi_algebraMap, h u ⟨by simp [u], i⟩,
      psi_finite (by simp [u]) (mul_mem i m), div_one, one_mul]
  obtain rfl := mixedEmbedding_injective F e
  simpa [mul_add] using sub_mem (mul_mem (natCast_mem _ D) m) k

variable (F) in
theorem exists_different : ∃ δ : Idele F, arch δ.1 = 1 ∧ ∀ v x, (∀ u, ‖u‖ ≤ 1 → psi (adeleAt v (u * x)) = 1) ↔ ‖ev v δ.1 * x‖ ≤ 1 := by
  obtain ⟨D, n, H⟩ := exists_conductor F
  let P (v : Place F) (x) := ∀ u, ‖u‖ ≤ 1 → psi (adeleAt v (u * x)) = 1
  have one (v) : P v 1 := fun u l => psi_adeleAt (by rwa [mul_one])
  have le {v x} (p : P v x) : ‖x‖ ≤ 1 / ‖(D : v.adicCompletion F)‖ := by
    rw [le_div_iff₀' (by simpa)]
    simpa using H (adeleAt v x) (fun u m => mul_adeleAt u x ▸ p _ (m.2 v)) v
  have this (v) : ∃ y, P v y ∧ ∀ x, P v x → ‖x‖ ≤ ‖y‖ := by
    obtain ⟨b, l⟩ := pow_unbounded_of_one_lt (1 / ‖(D : v.adicCompletion F)‖) (one_lt_pnorm' v)
    obtain ⟨k, ⟨y, p, e⟩, top⟩ := Int.exists_greatest_of_bdd (P := fun k => ∃ y, P v y ∧ ‖y‖ = (pnorm v : ℝ) ^ k)
      ⟨b, fun k ⟨y, p, e⟩ => (zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)).1 (e ▸ (le p).trans (mod_cast l.le))⟩ ⟨0, 1, one v, by simp⟩
    refine ⟨y, p, fun x q => ?_⟩
    obtain rfl | n := eq_or_ne x 0
    · simp
    obtain ⟨j, h⟩ := exists_norm_eq_zpow n
    exact h ▸ e ▸ zpow_le_zpow_right₀ (one_lt_pnorm' v).le (top j ⟨x, q, h⟩)
  choose y p top using this
  have ge (v) : 1 ≤ ‖y v‖ := by simpa using top v 1 (one v)
  have pos (v) := one_pos.trans_le (ge v)
  obtain ⟨δ, a, e⟩ := exists_idele (fun v => (y v)⁻¹) (by simpa using pos) <| (eventually_norm_nat F n).mono fun v h => by
    rw [norm_inv, inv_eq_one]; exact (ge v).antisymm' (by simpa [h] using le (p v))
  refine ⟨δ, a, fun v x => ⟨fun q => ?_, fun l u m => ?_⟩⟩
  · rw [e, norm_mul, norm_inv, inv_mul_le_one₀ (pos v)]; exact top v x q
  · convert p v (u * (ev v δ.1 * x)) (by grw [norm_mul, m, l, one_mul]) using 3
    rw [e]; field_simp [norm_pos_iff.1 (pos v)]

variable (F) in
def different : Idele F := (exists_different F).choose

@[simp] theorem arch_different : arch (different F).1 = 1 := (exists_different F).choose_spec.1

theorem psi_local_iff {v : Place F} {x} : (∀ u, ‖u‖ ≤ 1 → psi (adeleAt v (u * x)) = 1) ↔ ‖ev v (different F).1 * x‖ ≤ 1 :=
  (exists_different F).choose_spec.2 v x

theorem psi_finite_iff : (∀ u ∈ cube F 0, psi (u * z) = 1) ↔ (different F).1 * z ∈ integral F := by
  simp only [mem_integral, map_mul, ← psi_local_iff]
  refine ⟨fun h v u l => ?_, fun h u m => ?_⟩
  · rw [mul_comm, ← mul_adeleAt, mul_comm]
    exact h _ ⟨by simp, fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]⟩
  · rw [psi_eq_prod (S := (eventually_cofinite.1 (eventually_norm_le (u * z))).toFinset) (by simp)]
    simp [h _ _ (m.2 _), norm_le_zero_iff.1 m.1]

theorem exists_psi_adeleAt_ne (v : Place F) : ∃ x, psi (adeleAt v x) ≠ 1 := by
  by_contra! h
  have := (psi_local_iff (x := ev v ((different F)⁻¹ * (primeIdele v)⁻¹).1)).1 fun _ _ => h _
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel_left, ev_inv, norm_inv, norm_ev_primeIdele, inv_inv] at this
  exact (one_lt_pnorm' v).not_ge this

theorem exists_eq_of_psi (h : ∀ a : F, psi (algebraMap F _ a * z) = 1) : ∃ b : F, algebraMap F _ b = z := by
  have shift (a c : F) : psi (algebraMap F _ a * (z + algebraMap F _ c)) = 1 := by
    rw [mul_add, AddChar.map_add_eq_mul, h, ← map_mul, psi_algebraMap, one_mul]
  obtain ⟨c, m⟩ := exists_add_integral z
  obtain ⟨b, e, -⟩ := (exists_denominator F).choose_spec.2 (arch (z + algebraMap F _ c)) fun a => by
    rw [← arch_algebraMap, ← map_mul, ← psi_integral (mul_mem (algebraMap_mem_integral a) m), shift]
  have zero : arch (z + algebraMap F _ (c - b)) = 0 := by simp [e]
  refine ⟨-(c - b), ?_⟩
  rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
  replace shift := (shift · (c - b))
  generalize z + algebraMap F _ (c - b) = y at shift zero
  obtain ⟨N, n, m⟩ := exists_nat_mul_integral y
  have all (u : Adele F) : psi ((N : Adele F) * y * u) = 1 := by
    obtain ⟨a, k⟩ := exists_add_integral u
    rw [← psi_finite (z := (N : Adele F) * y * (u + algebraMap F _ a)) (by simp [zero]) (mul_mem m k), mul_add, psi.map_add_eq_mul, left_eq_mul]
    simpa only [map_mul (algebraMap F (Adele F)), map_natCast, mul_right_comm _ y] using shift (N * a)
  refine Adele.ext (by simpa) fun v => by_contra fun ne => ?_
  obtain ⟨x, k⟩ := exists_psi_adeleAt_ne v
  have := all (adeleAt v (x / ev v (N * y)))
  rw [mul_adeleAt, mul_div_cancel₀ _ (by simpa [n] using ne)] at this
  exact k this

end Automorphic.Tate
