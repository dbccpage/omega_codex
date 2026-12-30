import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Ideals

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Series DiscSeries MvPowerSeries
open scoped PowerSeries ENNReal

variable {F E B Z σ κ : Type} [VField F] [VField E] [Ring B] [Ring Z] [Fintype κ] {e : Const F →ᵣ 𝒪 E} {T : SeriesSpace F} [VComplete F] [VComplete E]
  {K K' : RIdeal (𝒪 F)⟦X⟧} {n N : ℕ} {i : Fin n} {s : ℝ}

namespace DiscSeries

def combine (C : B →+* Z) (b : κ → Z) : (κ → B) →ₛₗ[C.op] Z :=
  ⟨⟨fun r => ∑ m, b m * C (r m), by simp [mul_add, Finset.sum_add_distrib]⟩, fun a r => by simp [Finset.sum_mul, mul_assoc]⟩

@[simp] theorem combine_apply (C : B →+* Z) (b : κ → Z) (r) : combine C b r = ∑ m, b m * C (r m) := rfl

theorem along_top (G : Gauge Bᵐᵒᵖ) {C : B →+* Z} {b : κ → Z} {J : RIdeal Z} (h : ∀ z, ∃ r : κ → B, z - ∑ m, b m * C (r m) ∈ J) :
    G.along C ⊤ J = G ⊤ (J.comap (combine C b)) := G.comap_apply _ (by simp) (by simpa using h)

theorem mem_powers {J : RIdeal (MvPowerSeries σ B)} (S : Finset σ) (h : ∀ j ∈ S, X j ^ N ∈ J) {z} (k : ∀ m, (∀ j ∈ S, m j < N) → coeff m z = 0) (w) :
    w * z ∈ J := by
  classical
  induction S using Finset.induction generalizing z with
  | empty => simp [show z = 0 from ext (by simpa using k)]
  | insert j S _ ih =>
    obtain ⟨y, e⟩ : ∃ y : MvPowerSeries σ B, ∀ m, coeff m y = if m j < N then coeff m z else 0 := ⟨fun _ => _, fun _ => rfl⟩
    obtain ⟨q, d⟩ : X j ^ N ∣ z - y := X_pow_dvd_iff.2 (by simp +contextual [e])
    rw [eq_add_of_sub_eq d, mul_add, (commute_X_pow w j N).left_comm]
    exact add_mem (RIdeal.mul_mem (h j (by simp)) _) (ih (by grind) (by grind))

theorem len_level_le {Φ : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries (Fin n) (𝒪 E)} (h : IsSubst i Φ) {g : (𝒪 F)⟦X⟧} {p : κ → 𝒪 F} {b} (B : IsBasisMod PowerSeries.C (img g) p b)
    {q : κ → 𝒪 E} (e : ∀ m, Φ (.C (p m)) = C (q m)) {J : RIdeal _} (k : Φ g ∈ J) (d : deep s ≤ J) (x : ∀ j ≠ i, X j ^ N ∈ J) :
    SLen ⊤ J ≤ .ofReal s * N ^ (n - 1) * .ofReal (∑ m, ‖(q m : E)‖) := by
  let S := (Fintype.piFinset fun j => Finset.range (if j = i then 1 else N)).map Finsupp.equivFunOnFinite.symm.toEmbedding
  let u (m : κ × S) := Φ (b m.1) * monomial m.2.1 1
  have one (m) : Len ⊤ (RIdeal.pull C (RIdeal.colon J (u m))) ≤ .ofReal s * .ofReal ‖(q m.1 : E)‖ := by
    have i : (q m.1 * q m.1 : E) = q m.1 := congrArg 𝒪.val (C_injective (σ := Fin n) (a₁ := q m.1 * q m.1) (by rw [map_mul, ← e, ← map_mul, ← map_mul, B.idem]))
    refine (Len.anti_right (Y' := mulϖ s ⊤ ⊔ img (1 - q m.1)) (sup_le (fun c l => d (mul_mem_deep_left (C_mem_deep (by simpa using l)) _)) (img_le.2 ?_))).trans ?_
    · change Φ (b m.1) * _ * C _ ∈ J
      rw [(commute_monomial_one _ _).symm.right_comm, map_sub, ← e, mul_sub, ← map_mul Φ, B.mul]; simp
    obtain o | o := le_total s 0
    · simp [Len_top_mulϖ_sup_img, lenTo_of_nonpos o]
    rw [Len_top_mulϖ_sup_img, lenTo_of_regular (b := 1) (by simp) (by simp [mul_sub, sub_mul, i]) o, ENNReal.ofReal_mul o]; simp [rank_one_sub i]
  rw [SLen, along_top Len (b := u)]
  · grw [Len.anti_right (Y' := .pi univ fun m => RIdeal.pull C (RIdeal.colon J (u m))) fun r l => J.sum_mem fun m _ => l m trivial, ← Submodule.pi_top univ, Gauge.pi,
      Finset.sum_le_sum fun m _ => one m]
    have : S.card = N ^ (n - 1) := by simp [S, Finset.prod_ite, Finset.filter_ne']
    simp [Fintype.sum_prod_type, this, ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum, mul_assoc, mul_left_comm]
  refine fun z => ⟨fun m => coeff m.2.1 (h.rem B m.1 z), ?_⟩
  convert add_mem (img_le.2 k (h.sub_rem B z)) (sum_mem (t := .univ) fun m _ => mem_powers {i}ᶜ (by simpa using x)
    (z := h.rem B m z - ∑ a ∈ S, monomial a (coeff a (h.rem B m z))) (fun a l => ?_) (Φ (b m))) using 1
  · simp [u, mul_sub, Fintype.sum_prod_type, mul_assoc, ← Finset.sum_coe_sort S, Finset.mul_sum, ← monomial_zero_eq_C_apply, -monomial_zero_eq_C, monomial_mul_monomial]
  by_cases o : a i = 0
  · have : a ∈ S := Finset.mem_map_equiv.2 (Fintype.mem_piFinset.2 fun j => by by_cases e : j = i <;> simp [e, o, l])
    simp [coeff_monomial, this]
  · simp [coeff_monomial, h.rem_mem B m z a o]

end DiscSeries

theorem SeriesSpace.IsKernel.len_ideal_le (h : T.IsKernel K) (k : T.IsKernel K') {y : Arg n e} (o : y.IsSubstitutable₂ i) (N : ℕ) (s : ℝ) :
    SLen (T.ideal K i y) (T.ideal K' i y ⊔ deep s ⊔ ⨆ j ≠ i, img (MvPowerSeries.X j ^ N)) ≤ .ofReal s * N ^ (n - 1) * SRk K K' := by
  obtain ⟨f, rfl, -⟩ := h.exists_img
  obtain ⟨g, _, p, b, q, -, D⟩ := (k.colattice.colon f).exists_division
  obtain ⟨π, t, l⟩ := T.exists_lies_frames_zero p
  have B := D.smul (by simp) π
  rw [RIdeal.copy_img] at B
  rw [h.ideal_eq_push, SRk.img_left, ← q, show SRk ⊤ (img g) = _ from rk_basis D.toIsBasisMod, ← h.lies.fixed t, RIdeal.copy_img, RIdeal.push_img, Gauge.img_left]
  refine (len_level_le (N := N) (s := s) (isSubst T o) B (q := fun m => e (T.perm i • π • p m)) (fun m => ?_) ?_ ?_ fun j d => ?_).trans_eq (by simp [rank_const])
  · simpa using T.subst_const (arg_ne_var o) (C_apart₁ (T.apart_others_of_lies (l.apply m)))
  · rw [RIdeal.mem_colon, ← map_mul, ← smul_mul']
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (k.subst_mem ((k.lies.fixed t).le (RIdeal.smul_mem_copy.2 (q.le (self_mem_img g)))) y))
  · exact fun z m => Submodule.mem_sup_left (Submodule.mem_sup_right (mul_mem_deep_left m _))
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem d ((commute_X_pow _ j N).mem_stab _ (self_mem_img _))))

end QuaternionForms
