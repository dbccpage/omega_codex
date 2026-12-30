import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.LieColumnDeterminantTrace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.Central
open Matrix NumberField IsDedekindDomain NumberField.InfinitePlace.Completion
open scoped ComplexConjugate Classical

section scalars
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

theorem eq_scalar (t : Aˣ) (M : GL (Fin n) A) (hM : M.val = diagonal fun a : Fin n => if a.val < n then t.val else 1) : M = GeneralLinearGroup.scalar (Fin n) t :=
  Units.ext (by rw [hM, GeneralLinearGroup.coe_scalar, scalar_apply]; simp)

theorem eq_scalar_of_map (ι : A → B) (h0 : ι 0 = 0) (u : Aˣ) (z : Bˣ) (hz : z.val = 1 + ι (u.val - 1)) (M : GL (Fin n) B)
    (hM : M.val = 1 + ((GeneralLinearGroup.scalar (Fin n) u).val - 1).map ι) : M = GeneralLinearGroup.scalar (Fin n) z := by
  refine Units.ext ?_
  rw [hM]
  ext a b
  by_cases h : a = b
  · subst h; simp [GeneralLinearGroup.coe_scalar, hz]
  · simp [GeneralLinearGroup.coe_scalar, h, h0]

theorem exists_central [TopologicalSpace A] [IsTopologicalRing A] {φ : GL (Fin n) A → ℂ} (hc : Continuous φ) {g₀ : GL (Fin n) A} (hg : φ g₀ ≠ 0)
    (hz : ∀ z : Aˣ, ∃ c : ℂ, ∀ g, φ (GeneralLinearGroup.scalar (Fin n) z * g) = c * φ g) :
    ∃ ω : Aˣ →* ℂ, Continuous ω ∧ ∀ z g, φ (GeneralLinearGroup.scalar (Fin n) z * g) = ω z * φ g := by
  choose c hc' using hz
  have e : c = fun z => φ (GeneralLinearGroup.scalar (Fin n) z * g₀) / φ g₀ := funext fun z => by rw [hc', mul_div_cancel_right₀ _ hg]
  refine ⟨⟨⟨c, mul_right_cancel₀ hg ?_⟩, fun z z' => mul_right_cancel₀ hg ?_⟩, ?_, hc'⟩
  · rw [← hc', map_one, one_mul, one_mul]
  · rw [← hc', map_mul, mul_assoc, hc', hc', mul_assoc]
  · change Continuous c
    rw [e]
    have hs : Continuous (Matrix.scalar (Fin n) : A → Matrix (Fin n) (Fin n) A) := Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)
    exact (hc.comp ((Continuous.units_map _ hs).mul continuous_const)).div_const _

end scalars

theorem finsum_orbit_central {Γ : Type} [Group Γ] (U : Subgroup Γ) (t : Γ) (ht : ∀ x, t * x = x * t) (F : Γ → ℂ) (hF : ∀ k ∈ U, F (t * k) = F t) :
    ∑ᶠ h ∈ MulAction.orbit U (t : Γ ⧸ U), F h.out = F t := by
  have e : MulAction.orbit U (t : Γ ⧸ U) = {(t : Γ ⧸ U)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨k, rfl⟩
    change ((k.val * t : Γ) : Γ ⧸ U) = t
    rw [← ht]
    exact QuotientGroup.mk_mul_of_mem t k.2
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U t
  rw [e, finsum_mem_singleton, hk, hF _ k.2]

theorem esymm_card {a : Multiset ℂ} {n : ℕ} (h : a.card = n) : a.esymm n = a.prod := by
  subst h
  simp [Multiset.esymm]

theorem sum_half {l : Multiset ℂ} {n : ℕ} (hn : l.card = n) (h : ∀ z ∈ l, z = 1 / 2 ∨ z = -1 / 2) : l.sum = (n : ℂ) / 2 - (l.count (-1 / 2) : ℕ) := by
  subst hn
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.sum_cons, ih fun z hz => h z (Multiset.mem_cons_of_mem hz), Multiset.card_cons]
    rcases h a (Multiset.mem_cons_self a l) with rfl | rfl
    · rw [Multiset.count_cons_of_ne (by norm_num)]; push_cast; ring
    · rw [Multiset.count_cons_self]; push_cast; ring

theorem one_parameter (χ : ℝ → ℂ) (h0 : χ 0 = 1) (hχ : ∀ s t, χ (s + t) = χ s * χ t) {x : ℂ} (hx : HasDerivAt χ x 0) (t : ℝ) : χ t = Complex.exp (x * t) := by
  have d (s : ℝ) : HasDerivAt χ (χ s * x) s := by
    have h₁ : HasDerivAt (fun u => χ (u - s)) x s := HasDerivAt.comp_sub_const s s (by rwa [sub_self])
    have e : χ = fun u => χ s * χ (u - s) := funext fun u => by rw [← hχ, add_sub_cancel]
    have h₂ := h₁.const_mul (χ s)
    rwa [← e] at h₂
  have d' (s : ℝ) : HasDerivAt (fun s : ℝ => χ s * Complex.exp (-(x * s))) 0 s := by
    have h₁ : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    convert (d s).mul (h₁.const_mul x).neg.cexp using 1
    simp only [Pi.neg_apply]
    ring
  have := is_const_of_deriv_eq_zero (fun s => (d' s).differentiableAt) (fun s => (d' s).deriv) t 0
  simp only [h0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at this
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 this

def expR (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
def complexExpUnit (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

theorem LocalTrace.real {χ : ℝˣ →* ℂ} {s : ℂ} (h : LocalTrace χ s) (t : ℝ) : χ (expR t) = Complex.exp (s * t) := by
  have e0 : expR 0 = 1 := Units.ext Real.exp_zero
  obtain ⟨x, y, hx, hy, hs⟩ := h expR (fun _ => 1) e0 rfl (by simpa [expR] using Real.hasDerivAt_exp 0) (hasDerivAt_const _ _)
  obtain rfl : y = 0 := hy.unique (hasDerivAt_const _ _)
  obtain rfl : x = s := by simpa using hs
  exact one_parameter (fun t => χ (expR t)) (by simp only [e0, map_one]) (fun a b => by rw [← map_mul]; congr 1; exact Units.ext (Real.exp_add a b)) hx t

theorem LocalTrace.complex {χ χ' : ℂˣ →* ℂ} {s s' : ℂ} (h : LocalTrace χ s) (h' : LocalTrace χ' s') (hc : ∀ z, χ' (complexExpUnit z) = χ (complexExpUnit (conj z))) (z : ℂ) :
    χ (complexExpUnit z) = Complex.exp (s * z + s' * conj z) := by
  have e0 : complexExpUnit 0 = 1 := Units.ext Complex.exp_zero
  have ea (a b : ℂ) : χ (complexExpUnit (a + b)) = χ (complexExpUnit a) * χ (complexExpUnit b) := by rw [← map_mul]; congr 1; exact Units.ext (Complex.exp_add a b)
  have h₁ : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have d₁ : HasDerivAt (fun t : ℝ => (complexExpUnit t).val) 1 0 := by simpa [complexExpUnit] using h₁.cexp
  have d₂ : HasDerivAt (fun t : ℝ => (complexExpUnit (t * Complex.I)).val) RCLike.I 0 := by simpa [complexExpUnit] using (h₁.mul_const Complex.I).cexp
  obtain ⟨x, y, hx, hy, hs⟩ := h (fun t => complexExpUnit t) (fun t => complexExpUnit (t * Complex.I)) (by simpa using e0) (by simpa using e0) d₁ d₂
  obtain ⟨x', y', hx', hy', hs'⟩ := h' (fun t => complexExpUnit t) (fun t => complexExpUnit (t * Complex.I)) (by simpa using e0) (by simpa using e0) d₁ d₂
  simp only [hc, map_mul, Complex.conj_ofReal, Complex.conj_I] at hx' hy'
  obtain rfl : x = x' := hx.unique hx'
  have hn : HasDerivAt (fun t : ℝ => χ (complexExpUnit (((-t : ℝ) : ℂ) * Complex.I))) (-y) 0 := by
    have := HasDerivAt.scomp (0 : ℝ) (g₁ := fun t : ℝ => χ (complexExpUnit (t * Complex.I))) (h := fun t : ℝ => -t) (by rwa [neg_zero]) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  obtain rfl : y' = -y := hy'.unique (by simpa using hn)
  have k₁ := one_parameter (fun t => χ (complexExpUnit t)) (by simp [e0]) (fun a b => by simp only [Complex.ofReal_add, ea]) hx z.re
  have k₂ := one_parameter (fun t => χ (complexExpUnit (t * Complex.I))) (by simp [e0]) (fun a b => by simp only [Complex.ofReal_add, add_mul, ea]) hy z.im
  have hz : conj z = z.re - z.im * Complex.I := Complex.ext (by simp) (by simp)
  rw [hz, ← hs, ← hs']
  conv_lhs => rw [← Complex.re_add_im z, ea, k₁, k₂, ← Complex.exp_add]
  congr 1
  conv_rhs => enter [1, 2]; rw [← Complex.re_add_im z]
  rw [Complex.finrank_real_complex]
  push_cast
  linear_combination (y * z.im) * Complex.I_mul_I

variable {K : Type} [Field K] [NumberField K]

def loc {𝕜 : Type} [Field 𝕜] (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) : 𝕜ˣ →* (AdeleRing (𝓞 K) K)ˣ :=
  (IdeleGroup.ofCompletion (𝓞 K) K w).comp (Units.map e.symm.toMonoidHom)

theorem loc_fst {𝕜 : Type} [Field 𝕜] (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) (u : 𝕜ˣ) :
    (loc w e u).val.1 = Pi.mulSingle (M := fun w : InfinitePlace K => w.Completion) w (e.symm u) := rfl

theorem loc_val {𝕜 : Type} [Field 𝕜] (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) (u : 𝕜ˣ) (x : AdeleRing (𝓞 K) K) (h₁ : x.1 w = e.symm (u.val - 1))
    (h₂ : ∀ w', w' ≠ w → x.1 w' = 0) (h₃ : x.2 = 0) : (loc w e u).val = 1 + x := by
  refine Prod.ext (funext fun w' => ?_) ?_
  · change _ = 1 + x.1 w'
    rw [loc_fst]
    by_cases h : w' = w
    · subst h; rw [h₁, Pi.mulSingle_eq_same]; simp
    · rw [h₂ w' h, Pi.mulSingle_eq_of_ne h, add_zero]
  · change 1 = 1 + x.2
    rw [h₃, add_zero]

theorem finite_val (v : Place K) (z x : AdeleRing (𝓞 K) K) (hz₁ : z.1 = 1) (hz₂ : ∀ w, w ≠ v → z.2 w = 1) (h₁ : x.1 = 0) (h₂ : x.2 v = z.2 v - 1)
    (h₃ : ∀ w, w ≠ v → x.2 w = 0) : z = 1 + x := by
  refine Prod.ext ?_ (FiniteAdeleRing.ext K fun w => ?_)
  · change _ = 1 + x.1
    rw [hz₁, h₁, add_zero]
  · change _ = 1 + x.2 w
    by_cases h : w = v
    · subst h; rw [h₂, add_sub_cancel]
    · rw [hz₂ w h, h₃ w h, add_zero]

theorem eq_prod (z : (AdeleRing (𝓞 K) K)ˣ) (hz : z.val.2 = 1) (y : InfinitePlace K → (AdeleRing (𝓞 K) K)ˣ)
    (h₁ : ∀ w, (y w).val.1 = Pi.mulSingle (M := fun w : InfinitePlace K => w.Completion) w (z.val.1 w)) (h₂ : ∀ w, (y w).val.2 = 1) : z = ∏ w, y w := by
  refine Units.ext ?_
  rw [Units.coe_prod]
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (map_prod (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) (fun w => (y w).val) Finset.univ).symm
    exact (Finset.univ_prod_mulSingle (M := fun w : InfinitePlace K => w.Completion) z.val.1).symm.trans (Finset.prod_congr rfl fun w _ => (h₁ w).symm)
  · refine Eq.trans ?_ (map_prod (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) (fun w => (y w).val) Finset.univ).symm
    exact hz.trans (Finset.prod_eq_one fun w _ => h₂ w).symm

theorem infinite_clause (ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ) (s : (K →+* ℂ) → ℂ)
    (hR : ∀ (τ : K →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), LocalTrace (fun u => ω (loc _ e u)) (s τ))
    (hC : ∀ (τ : K →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℂ), Continuous e → (∀ x : K, e (algebraMap K _ x) = τ x) → LocalTrace (fun u => ω (loc _ e u)) (s τ))
    (z : (AdeleRing (𝓞 K) K)ˣ) (L : InfinitePlace K → ℂ) (hz : z.val.2 = 1) (hL : ∀ w, w.IsReal → (L w).im = 0)
    (hzL : ∀ w, extensionEmbedding w (z.val.1 w) = Complex.exp (L w)) :
    ω z = Complex.exp (∑ w : InfinitePlace K, if w.IsReal then s w.embedding * L w else s w.embedding * L w + s (ComplexEmbedding.conjugate w.embedding) * conj (L w)) := by
  have hR' (w : InfinitePlace K) (τ : K →+* ℂ) (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℝ) : LocalTrace (ω.comp (loc w e)) (s τ) := by
    subst h; exact hR τ e
  have hC' (w : InfinitePlace K) (τ : K →+* ℂ) (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℂ) (hc : Continuous e) (he : ∀ x : K, e (algebraMap K _ x) = τ x) :
      LocalTrace (ω.comp (loc w e)) (s τ) := by
    subst h; exact hC τ e hc he
  have key (w : InfinitePlace K) : ∃ y : (AdeleRing (𝓞 K) K)ˣ, y.val.1 = Pi.mulSingle (M := fun w : InfinitePlace K => w.Completion) w (z.val.1 w) ∧ y.val.2 = 1 ∧
      ω y = Complex.exp (if w.IsReal then s w.embedding * L w else s w.embedding * L w + s (ComplexEmbedding.conjugate w.embedding) * conj (L w)) := by
    by_cases hw : w.IsReal
    · have hl : ((L w).re : ℂ) = L w := Complex.ext rfl (by rw [hL w hw, Complex.ofReal_im])
      refine ⟨loc w (ringEquivRealOfIsReal hw) (expR (L w).re), ?_, rfl, ?_⟩
      · rw [loc_fst]
        congr 1
        rw [RingEquiv.symm_apply_eq]
        apply Complex.ofReal_injective
        rw [ringEquivRealOfIsReal_apply, extensionEmbeddingOfIsReal_apply, hzL, ← hl]
        exact Complex.ofReal_exp _
      · rw [ite_eq_left hw, ← hl]
        exact (hR' w _ w.mk_embedding _).real _
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
      let e := ringEquivComplexOfIsComplex hw'
      have hc : Continuous e := (isometry_extensionEmbedding w).continuous
      have he (x : K) : e (algebraMap K _ x) = w.embedding x := extensionEmbedding_coe w (WithAbs.toAbs w.1 x)
      refine ⟨loc w e (complexExpUnit (L w)), ?_, rfl, ?_⟩
      · rw [loc_fst]
        congr 1
        rw [RingEquiv.symm_apply_eq]
        exact (hzL w).symm
      · rw [ite_eq_right hw]
        refine (hC' w _ w.mk_embedding e hc he).complex (hC' w _ ((InfinitePlace.mk_conjugate_eq _).trans w.mk_embedding) (e.trans Complex.conjAe.toRingEquiv)
          (Complex.continuous_conj.comp hc) fun x => congrArg conj (he x)) (fun a => congrArg ω (congrArg (IdeleGroup.ofCompletion (𝓞 K) K w) (Units.ext ?_))) _
        exact congrArg e.symm (Complex.exp_conj a).symm
  choose y h₁ h₂ h₃ using key
  rw [eq_prod z hz y h₁ h₂, map_prod, Complex.exp_sum]
  exact Finset.prod_congr rfl fun w _ => h₃ w

theorem hecke_character_of (n : ℕ) (a : Place K → ℂ) (l : (K →+* ℂ) → Multiset ℂ) (ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ) (hc : Continuous ω)
    (hp : ∀ x : Kˣ, ω (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = 1)
    (hf : ∀ᶠ v in Filter.cofinite, ∀ z : (AdeleRing (𝓞 K) K)ˣ, z.val.1 = 1 → (∀ w, w ≠ v → z.val.2 w = 1) → Valued.v (z.val.2 v) = WithZero.exp (-1 : ℤ) → ω z = a v)
    (hl : ∀ τ, ∀ z ∈ l τ, z = 1 / 2 ∨ z = -1 / 2)
    (hR : ∀ (τ : K →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (l τ).card = n ∧ LocalTrace (fun u => ω (loc _ e u)) (l τ).sum)
    (hC : ∀ (τ : K →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℂ), Continuous e → (∀ x : K, e (algebraMap K _ x) = τ x) →
      (l τ).card = n ∧ LocalTrace (fun u => ω (loc _ e u)) (l τ).sum) :
    HeckeCharacter ω a fun τ => (n : ℂ) / 2 - (((l τ).count (-1 / 2) : ℕ) : ℂ) := by
  refine ⟨hc, hp, hf, infinite_clause ω (fun τ => (n : ℂ) / 2 - (((l τ).count (-1 / 2) : ℕ) : ℂ)) (fun τ e => ?_) fun τ e he he' => ?_⟩
  · exact (congrArg (LocalTrace _) (sum_half (hR τ e).1 (hl τ))).mp (hR τ e).2
  · exact (congrArg (LocalTrace _) (sum_half (hC τ e he he').1 (hl τ))).mp (hC τ e he he').2

end MainClauses.AbelianCuspForms.Central
