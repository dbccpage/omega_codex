import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.PrincipalUnitRoots

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

namespace CharacterAux

theorem exists_resolvent {H A : Type} [Group H] [CommRing A] [IsDomain A] [MulSemiringAction H A] (c : H →* A)
    (const : ∀ σ τ : H, σ • c τ = c τ) (Z : Finset A) (fin : ∀ z : A, (MulAction.orbit H z).Finite)
    (smooth : ∀ σ : H, (∀ z ∈ Z, σ • z = z) → c σ = 1) : ∃ w : A, w ≠ 0 ∧ ∀ σ : H, σ • w = c σ * w := by
  classical
  let N : Subgroup H := fixingSubgroup H (Z : Set A)
  have memN : ∀ σ : H, σ ∈ N ↔ ∀ z ∈ Z, σ • z = z := fun σ => mem_fixingSubgroup_iff H
  have sep : ∀ a b : H ⧸ N, (∀ z ∈ Z, a.out • z = b.out • z) → a = b := fun a b h => by
    rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 ((memN _).2 fun z hz => ?_)
    rw [mul_smul, ← h z hz, inv_smul_smul]
  have : ∀ z : A, Finite (MulAction.orbit H z) := fun z => (fin z).to_subtype
  have : Finite (H ⧸ N) :=
    Finite.of_injective (β := ∀ z : Z, MulAction.orbit H (z : A)) (fun a z => ⟨a.out • (z : A), MulAction.mem_orbit _ _⟩)
      fun a b h => sep a b fun z hz => congrArg Subtype.val (congrFun h ⟨z, hz⟩)
  let _ : Fintype (H ⧸ N) := Fintype.ofFinite _
  let M : Submonoid A :=
    { carrier := {a | ∀ σ ∈ N, σ • a = a}
      one_mem' := fun σ _ => smul_one σ
      mul_mem' := fun ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ] }
  let φ : H ⧸ N → (M →* A) := fun a => (MulDistribMulAction.toMonoidHom A a.out).comp M.subtype
  have inj : Function.Injective φ := fun a b h =>
    sep a b fun z hz => DFunLike.congr_fun h (⟨z, fun σ hσ => (memN σ).1 hσ z hz⟩ : M)
  have ind := (linearIndependent_monoidHom M A).comp φ inj
  have ex : ∃ x : M, ∑ a : H ⧸ N, c a.out⁻¹ * a.out • (x : A) ≠ 0 := by
    by_contra none
    have zero := Fintype.linearIndependent_iff.1 ind (fun a => c a.out⁻¹) (by
      funext x
      rw [Finset.sum_apply]
      exact not_not.1 fun h => none ⟨x, h⟩) ((1 : H) : H ⧸ N)
    exact ((Group.isUnit _).map c).ne_zero zero
  obtain ⟨x, hx⟩ := ex
  refine ⟨_, hx, fun τ => ?_⟩
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm τ) _ _ fun a => ?_
  have mem : (τ * a.out)⁻¹ * (τ • a).out ∈ N := by
    refine QuotientGroup.eq.1 ?_
    rw [QuotientGroup.out_eq']
    exact MulAction.Quotient.mk_smul_out N τ a
  obtain ⟨n, hn, e⟩ : ∃ n ∈ N, (τ • a).out = τ * a.out * n := ⟨_, mem, by group⟩
  have cn : c n⁻¹ = 1 := smooth _ ((memN _).1 (N.inv_mem hn))
  have cτ : c τ * c τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [MulAction.toPerm_apply, e, smul_mul', const, mul_smul, x.2 n hn, mul_smul, mul_inv_rev, mul_inv_rev, map_mul, map_mul, cn]
  linear_combination (-(c a.out⁻¹ * τ • a.out • (x : A))) * cτ

variable {p : ℕ} [Fact p.Prime]

theorem zeta_pow : zeta p 1 ^ p = 1 := by
  have h := (eps_prim (p := p) 1).pow_eq_one
  rw [pow_one] at h
  rw [zeta, ← map_pow, h, map_one]

theorem zeta_pow_pow (j : ℕ) : (zeta p 1 ^ j) ^ p = 1 := by rw [pow_right_comm, zeta_pow, one_pow]

variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]

omit [IsUltrametricDist A] in
theorem norm_p : ‖(p : A)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℂ_[p] A), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_p]

theorem norm_add_pow_sub {x y : A} {t : ℝ} (one : t ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ t) :
    ‖(x + y) ^ p - (x ^ p + y ^ p)‖ ≤ (p : ℝ)⁻¹ * t := by
  have pw : ∀ {z : A}, ‖z‖ ≤ 1 → ∀ k : ℕ, ‖z ^ k‖ ≤ 1 := fun h k => (norm_pow_le _ k).trans (pow_le_one₀ (norm_nonneg _) h)
  have ml : ∀ {a b : A} {s : ℝ}, ‖a‖ ≤ s → ‖b‖ ≤ 1 → ‖a * b‖ ≤ s := fun ha hb =>
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)
  rw [add_pow_prime_eq (Fact.out : p.Prime), add_sub_cancel_left]
  refine ml ((norm_mul_le _ _).trans (mul_le_mul (ml norm_p.le hx) hy (norm_nonneg _) (by positivity))) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ =>
    ml (ml (pw hx _) (pw (hy.trans one) _)) (IsUltrametricDist.norm_natCast_le_one A _)

theorem norm_sum_pow_sub {a : ℕ → A} {t : ℝ} (zero : 0 ≤ t) (one : t ≤ 1) (h : ∀ i, ‖a i‖ ≤ t) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, a i) ^ p - ∑ i ∈ Finset.range n, a i ^ p‖ ≤ (p : ℝ)⁻¹ * t := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, norm_zero]
    positivity
  | succ n ih =>
    have le : ‖∑ i ∈ Finset.range n, a i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (h i).trans one
    refine le_trans (le_of_eq ?_)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_add_pow_sub one le (h n)) ih))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    congr 1
    ring

variable {G : Type} [IsDomain A] [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

theorem exists_root_near {g : A} (fixed : ∀ σ : 𝒞.H, σ • g = g) {t : ℝ} (pos : 0 < t) (one : t ≤ 1) (le : ‖g‖ ≤ t ^ p) :
    ∃ y : A, (∀ σ : 𝒞.H, σ • y = y) ∧ ‖y‖ ≤ t ∧ ‖g - y ^ p‖ ≤ (p : ℝ)⁻¹ * t := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨n, P, hP, nr⟩ := 𝒞.near g (fun h h1 h2 => fixed ⟨h, h1, h2⟩) ((p : ℝ)⁻¹ * t) (by positivity)
  choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (P.coeff i) hp
  have term : ∀ i, ‖b i • 𝒞.T (n + 1) ^ i‖ ≤ t := fun i => by
    rw [norm_smul, 𝒞.norm_pow, 𝒞.norm_T, one_pow, mul_one]
    refine le_of_pow_le_pow_left₀ hp.ne' pos.le ?_
    rw [← norm_pow, hb]
    exact (hP i).trans le
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), b i • 𝒞.T (n + 1) ^ i, fun σ => ?_,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos.le fun i _ => term i, ?_⟩
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subgroup.smul_def, 𝒞.smul_smul_of_one σ.2.1, smul_pow', σ.2.2]
  · have h := norm_sum_pow_sub (p := p) pos.le one term (P.natDegree + 1)
    rw [norm_sub_rev] at h
    refine le_trans (le_of_eq ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le nr h))
    have e : Polynomial.aeval (𝒞.T n) P = ∑ i ∈ Finset.range (P.natDegree + 1), (b i • 𝒞.T (n + 1) ^ i) ^ p := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.smul_pow, hb, pow_right_comm, 𝒞.T_pow]
    rw [e, sub_add_sub_cancel]

theorem exists_step {v : A} (fixed : ∀ σ : 𝒞.H, σ • v ^ p = v ^ p) {t : ℝ} (pos : 0 < t) (one : t < 1) (le : ‖v ^ p - 1‖ ≤ t ^ p) :
    ∃ r w : A, v = r * w ∧ (∀ σ : 𝒞.H, σ • r = r) ∧ (∀ σ : 𝒞.H, σ • w ^ p = w ^ p) ∧ ‖w ^ p - 1‖ ≤ (p : ℝ)⁻¹ * t := by
  obtain ⟨y, fy, ny, nr⟩ := exists_root_near 𝒞 (g := v ^ p - 1) (fun σ => by rw [smul_sub, fixed, smul_one]) pos one.le le
  have lt : ‖1 + y - 1‖ < 1 := by rw [add_sub_cancel_left]; exact ny.trans_lt one
  obtain ⟨e, inv, ne⟩ := 𝒞.exists_inv lt
  have fr : ∀ σ : 𝒞.H, σ • (1 + y) = 1 + y := fun σ => by rw [smul_add, smul_one, fy]
  have fe : ∀ σ : 𝒞.H, σ • e = e := fun σ => by
    have h : (1 + y) * σ • e = 1 := by rw [← fr σ, ← smul_mul', inv, smul_one]
    linear_combination e * h - σ • e * inv
  have e1 : ‖e‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (e - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (ne.trans_lt lt).le le_rfl)
  refine ⟨1 + y, e * v, by rw [← mul_assoc, inv, one_mul], fr, fun σ => by rw [mul_pow, smul_mul', smul_pow' σ e, fe, fixed], ?_⟩
  have h := norm_add_pow_sub (p := p) one.le (norm_one (α := A)).le ny
  rw [norm_sub_rev] at h
  have eq : (e * v) ^ p - 1 = e ^ p * (v ^ p - 1 - y ^ p + (1 ^ p + y ^ p - (1 + y) ^ p)) := by
    have i : (1 + y) ^ p * e ^ p = 1 := by rw [← mul_pow, inv, one_pow]
    rw [mul_pow, one_pow]
    linear_combination i
  rw [eq]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le nr h)))
  exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) e1)

theorem exists_better_pow {v : A} (fixed : ∀ σ : 𝒞.H, σ • v ^ p = v ^ p) (near : ‖v ^ p - 1‖ < 1) {η : ℝ} (lt : ‖piC p‖ < η) :
    ∃ r w : A, v = r * w ∧ (∀ σ : 𝒞.H, σ • r = r) ∧ ‖w ^ p - 1‖ ≤ η ^ p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have pos : 0 < η := norm_padicPi_pos.trans lt
  obtain ⟨θ, θ0, θ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ (p : ℝ)⁻¹ = θ * η ^ (p - 1) := by
    refine ⟨(p : ℝ)⁻¹ / η ^ (p - 1), by positivity, ?_, (div_mul_cancel₀ _ (by positivity)).symm⟩
    rw [div_lt_one (by positivity), ← norm_padicPi_pow]
    exact pow_lt_pow_left₀ lt (norm_nonneg _) (by omega)
  have all : ∀ k : ℕ, ∃ r w : A, v = r * w ∧ (∀ σ : 𝒞.H, σ • r = r) ∧ (∀ σ : 𝒞.H, σ • w ^ p = w ^ p) ∧ ‖w ^ p - 1‖ < 1 ∧
      (‖w ^ p - 1‖ ≤ η ^ p ∨ ‖w ^ p - 1‖ ≤ θ ^ k) := fun k => by
    induction k with
    | zero => exact ⟨1, v, (one_mul v).symm, fun σ => smul_one σ, fixed, near, .inr (by rw [pow_zero]; exact near.le)⟩
    | succ k ih =>
      obtain ⟨r, w, e, fr, fw, nw, h⟩ := ih
      by_cases done : ‖w ^ p - 1‖ ≤ η ^ p
      · exact ⟨r, w, e, fr, fw, nw, .inl done⟩
      obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ p = ‖w ^ p - 1‖ :=
        ⟨_, Real.rpow_nonneg (norm_nonneg _) _, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)⟩
      have ηt : η < t := lt_of_pow_lt_pow_left₀ p t0 (by rw [ht]; exact not_le.1 done)
      have t1 : t < 1 := lt_of_pow_lt_pow_left₀ p zero_le_one (by rw [ht, one_pow]; exact nw)
      obtain ⟨r', w', e', fr', fw', nw'⟩ := exists_step 𝒞 fw (pos.trans ηt) t1 ht.ge
      have bound : ‖w' ^ p - 1‖ ≤ θ * ‖w ^ p - 1‖ := by
        refine nw'.trans ?_
        rw [← ht, hθ, mul_assoc, ← pow_sub_one_mul (by omega : p ≠ 0) t]
        gcongr
      refine ⟨r * r', w', by rw [e, e', mul_assoc], fun σ => by rw [smul_mul', fr, fr'], fw',
        bound.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) θ1.le).trans_lt nw), .inr (bound.trans ?_)⟩
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (h.resolve_left done) θ0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos pos p) θ1
  obtain ⟨r, w, e, fr, -, -, h⟩ := all k
  exact ⟨r, w, e, fr, h.elim id fun h => h.trans hk.le⟩

omit [NormOneClass A] [IsUltrametricDist A] in
theorem smul_eq_of_mul {σ : G} {r w : A} {c : ℂ_[p]} (ne : r * w ≠ 0) (fixed : σ • r = r) (h : σ • (r * w) = c • (r * w)) :
    σ • w = c • w := by
  rw [smul_mul', fixed, ← mul_smul_comm] at h
  exact mul_left_cancel₀ (left_ne_zero_of_mul ne) h

omit [NormOneClass A] [IsUltrametricDist A] [IsDomain A] in
theorem smul_pow_eq {σ : G} {w : A} {j : ℕ} (h : σ • w = zeta p 1 ^ j • w) : σ • w ^ p = w ^ p := by
  rw [smul_pow', h, _root_.smul_pow, zeta_pow_pow, one_smul]

end CharacterAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

namespace Cover

theorem exists_resolvent (ψ : 𝒞.H →* Multiplicative (ZMod p)) (Z : Finset A) (smooth : ∀ σ : 𝒞.H, (∀ z ∈ Z, σ • z = z) → ψ σ = 1) :
    ∃ w : A, w ≠ 0 ∧ ∀ σ : 𝒞.H, σ • w = zeta p 1 ^ (ψ σ).toAdd.val • w := by
  let c : 𝒞.H →* A :=
    { toFun := fun σ => algebraMap ℂ_[p] A (zeta p 1 ^ (ψ σ).toAdd.val)
      map_one' := by rw [map_one, toAdd_one, ZMod.val_zero, pow_zero, map_one]
      map_mul' := fun σ τ => by
        rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ CharacterAux.zeta_pow, pow_add, map_mul] }
  obtain ⟨w, ne, hw⟩ := CharacterAux.exists_resolvent c
    (fun σ τ => (𝒞.smul_const σ _).trans (by rw [σ.2.1, padicComplexGalois_one]; rfl)) Z
    (fun z => (𝒞.finite z).subset fun _ ⟨σ, e⟩ => ⟨σ, σ.2.1, e⟩)
    (fun σ h => show algebraMap ℂ_[p] A (zeta p 1 ^ (ψ σ).toAdd.val) = 1 by
      rw [smooth σ h, toAdd_one, ZMod.val_zero, pow_zero, map_one])
  exact ⟨w, ne, fun σ => (hw σ).trans (Algebra.smul_def _ _).symm⟩

theorem exists_better {v : A} (fixed : ∀ σ : 𝒞.H, σ • v ^ p = v ^ p) (near : ‖v ^ p - 1‖ < 1) {η : ℝ} (lt : ‖piC p‖ < η) :
    ∃ r w : A, v = r * w ∧ (∀ σ : 𝒞.H, σ • r = r) ∧ ‖w - 1‖ ≤ η := by
  have lt' : ‖piC p‖ < min η 1 := lt_min lt norm_padicPi_lt_one
  obtain ⟨r, w, e, fr, h⟩ := CharacterAux.exists_better_pow 𝒞 fixed near lt'
  exact ⟨r, w, e, fr, (𝒞.norm_sub_one_le lt'.le (min_le_right _ _) h).trans (min_le_left _ _)⟩

theorem exists_eigen (ψ : 𝒞.H →* Multiplicative (ZMod p)) {N : Subgroup 𝒞.H} (level : 𝒞.IsLevel N) (ker : ∀ σ ∈ N, ψ σ = 1)
    {η : ℝ} (lt : ‖piC p‖ < η) : ∃ w : A, ‖w - 1‖ ≤ η ∧ ∀ σ : 𝒞.H, σ • w = zeta p 1 ^ (ψ σ).toAdd.val • w := by
  obtain ⟨Z, hZ⟩ := level.smooth
  obtain ⟨u, ne, hu⟩ := 𝒞.exists_resolvent ψ Z fun σ h => ker σ (hZ σ h)
  obtain ⟨r, v, rfl, fr, near⟩ := 𝒞.principal u ne (fun h h1 h2 => CharacterAux.smul_pow_eq (hu ⟨h, h1, h2⟩))
    fun h x h1 h2 fix => by
      have mem := level.inertia ⟨h, h1, h2⟩ x fun f => (fix f).trans (by rw [h1, padicComplexGalois_one])
      have e := hu ⟨h, h1, h2⟩
      rwa [ker _ mem, toAdd_one, ZMod.val_zero, pow_zero, one_smul] at e
  have hv : ∀ σ : 𝒞.H, σ • v = zeta p 1 ^ (ψ σ).toAdd.val • v := fun σ =>
    CharacterAux.smul_eq_of_mul ne (fr σ σ.2.1 σ.2.2) (hu σ)
  obtain ⟨s, w, rfl, fs, le⟩ := 𝒞.exists_better (fun σ => CharacterAux.smul_pow_eq (hv σ)) near lt
  exact ⟨w, le, fun σ => CharacterAux.smul_eq_of_mul (right_ne_zero_of_mul ne) (fs σ) (hv σ)⟩

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
