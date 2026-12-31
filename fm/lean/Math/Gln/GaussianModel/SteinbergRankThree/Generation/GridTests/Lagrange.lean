import Gln.GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule
open scoped NNReal

variable [Datum] {𝕜 : Coef} {X ι G : Type} {m M : Submodule 𝕜.int (X → Cl)} {f g : X → Cl} {t τ t' τ' : ι → X → Cl}

scoped instance (priority := high) : Algebra 𝕜.int (X → Cl) := inferInstance
scoped instance (priority := high) : IdemCommSemiring (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : IdemSemiring (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : CommSemiring (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : CommMonoid (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : Monoid (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : MulLeftMono (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : MulRightMono (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : IsScalarTower 𝕜.int (X → Cl) (X → Cl) := inferInstance

variable (𝕜) in
def sp (t : ι → X → Cl) : Submodule 𝕜.int (X → Cl) := span _ (Set.range t)

theorem mem_span_family (t : ι → X → Cl) (i) : t i ∈ sp 𝕜 t := subset_span ⟨i, rfl⟩
theorem span_family_le_iff : sp 𝕜 t ≤ M ↔ ∀ i, t i ∈ M := span_le.trans Set.range_subset_iff
theorem mem_of_eq (h : f ∈ M) (e : ∀ a, g a = f a) : g ∈ M := funext e ▸ h
theorem span_singleton_mul_span_family : (𝕜.int ∙ f) * sp 𝕜 t = sp 𝕜 fun i => f * t i := by rw [sp, span_mul_span, Set.singleton_mul, ← Set.range_comp]; rfl
theorem const_mem (c : 𝕜.int) : (fun _ => c.1) ∈ (1 : Submodule 𝕜.int (X → Cl)) := algebraMap_mem c

variable (𝕜 X) in
abbrev ell : Submodule 𝕜.int (X → Cl) := mult _ _ ℓ

theorem ell_le : ell 𝕜 X ≤ 1 := mult_le_one _

theorem ell_pow_mul_span_family_le_iff {n : ℕ} : ell 𝕜 X ^ n * sp 𝕜 t ≤ M ↔ ∀ i, (fun a => ℓ ^ n * t i a) ∈ M := by
  rw [← mult_pow, mult, span_singleton_mul_span_family, span_family_le_iff, Nat.cast_pow]; rfl

def ind (u : X → G) (w : G) : X → Cl := (u ⁻¹' {w}).indicator 1

theorem ind_apply [DecidableEq G] (u : X → G) (w a) : ind u w a = if u a = w then 1 else 0 := by by_cases h : u a = w <;> simp [ind, h]
theorem ind_mem (u : X → G) (w) : ind u w ∈ choices 𝕜 u := mem_span_family (ind u) w

theorem glue_mem [Finite G] (u : X → G) {f : G → X → Cl} (h : ∀ w, f w ∈ M) : (fun a => f (u a) a) ∈ choices 𝕜 u * M := by
  classical
  have := Fintype.ofFinite G
  exact mem_of_eq (sum_mem (t := .univ) fun w _ => mul_mem_mul (ind_mem u w) (h w)) (by simp [ind_apply])

theorem one_le_choices [Finite G] (u : X → G) : 1 ≤ choices 𝕜 u := one_le.2 (mul_one (choices 𝕜 u) ▸ glue_mem u fun _ => const_mem 1)

theorem choices_mul_le (u : X → G) : choices 𝕜 u * choices 𝕜 u ≤ choices 𝕜 u := by
  classical
  refine (span_mul_span ..).trans_le (span_le.2 ?_)
  rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  change ind u v * ind u w ∈ choices 𝕜 u
  obtain rfl | h := eq_or_ne w v
  · exact mem_of_eq (ind_mem u w) (by simp +contextual [ind_apply])
  · exact mem_of_eq (zero_mem _) (by simp +contextual [ind_apply, h])

def quad (m : Submodule 𝕜.int (X → Cl)) (t τ : ι → X → Cl) := (m + sp 𝕜 τ) * (1 + sp 𝕜 t + (m + sp 𝕜 τ))

theorem ell_mul_add {n : ℕ} (h : ∀ i, (fun a => ℓ ^ n * t i a) ∈ m + sp 𝕜 t') : ell 𝕜 X ^ n * (m + sp 𝕜 t) ≤ m + sp 𝕜 t' := by
  rw [mul_add]; exact add_le ((mul_le_of_le_one_left' (pow_le_one' ell_le n)).trans le_self_add) (ell_pow_mul_span_family_le_iff.2 h)

theorem ell_mul_quad (n : ℕ) (h : ∀ i, (fun a => ℓ ^ n * t i a) ∈ 1 + sp 𝕜 t') (k : ∀ i, (fun a => ℓ ^ n * τ i a) ∈ m + sp 𝕜 τ') :
    ell 𝕜 X ^ (2 * n) * quad m t τ ≤ quad m t' τ' :=
  (le_of_eq (by rw [quad]; ring)).trans (mul_le_mul' (ell_mul_add k) (add_le_add (ell_mul_add h) (ell_mul_add k)))

theorem isUnit_int (n : ℕ) (h : ¬ℓ ∣ n) : IsUnit (n : 𝕜.int) := by
  have e : ‖(n : Cl)‖₊ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] Cl), nnnorm_algebraMap']
    exact NNReal.eq (Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))
  exact .of_mul_eq_one ⟨(n : Cl)⁻¹, by simp, by simp [e]⟩ (Subtype.ext (mul_inv_cancel₀ (a := (n : Cl)) fun z => by simp [z] at e))

theorem ell_ne : (ℓ : Cl) ≠ 0 := Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out)

variable {L j N e a : ℕ} {ζ : 𝕜.int} {V : X → Cl} {v η δ : Fin 2 → X → Cl}
  (hV : V ∈ m) (hv : ∀ i, v i ∈ m) (he : e = gridDegree ℓ 4 j (2 * N)) (ha : (L + 1) * e + 2 * (L + j) * N ≤ a)
include hV hv he ha

set_option maxHeartbeats 500000 in
theorem exists_poly (N0 : N ≠ 0) {t τ : Grid j → Fin 2 → X → Cl} (hη : ∀ w i x, η i x = ℓ ^ L * (ζ * w (0, i) + w (1, i) + ℓ ^ j * t w i x))
    (hδ : ∀ w i x, δ i x = v i x + ℓ ^ L * (w (0, i) * V x + ℓ ^ j * τ w i x)) (u : Grid j) :
    ∃ χ, ell 𝕜 X ^ a * (𝕜.int ∙ χ) * quad m (t u) (τ u) ^ N ≤ quad m η δ ^ (e + N) ∧
      ∀ w, (𝕜.int ∙ (χ - if w = u then V ^ e else 0)) * quad m (t u) (τ u) ^ N ≤ ell 𝕜 X * quad m (t w) (τ w) ^ (e + N) := by
  let P (w) (i : Fin 2 × Fin 2) := ![τ w i.2, V * t w i.2 - ζ • τ w i.2] i.1
  have le {t τ : Fin 2 → X → Cl} : m + sp 𝕜 τ ≤ quad m t τ := le_mul_of_one_le_right' (le_self_add.trans le_self_add)
  have hP (w) : ∀ i, P w i ∈ quad m (t w) (τ w) := Prod.forall.2 <| Fin.forall_fin_two.2 ⟨fun i => le (mem_sup_right (mem_span_family _ i)), fun i =>
    sub_mem (mul_mem_mul (mem_sup_left hV) (mem_sup_left (mem_sup_right (mem_span_family _ i)))) (smul_mem _ ζ (le (mem_sup_right (mem_span_family _ i))))⟩
  have ht (w i x) := mul_left_cancel₀ (pow_ne_zero L ell_ne) ((hη u i x).symm.trans (hη w i x))
  have hτ (w i x) := mul_left_cancel₀ (pow_ne_zero L ell_ne) (add_left_cancel ((hδ u i x).symm.trans (hδ w i x)))
  have ut (i) : (fun x => ℓ ^ (L + j) * t u i x) ∈ 1 + sp 𝕜 η :=
    mem_of_eq (add_mem_sup (const_mem (𝕜 := 𝕜) (-ℓ ^ L * (ζ * u (0, i) + u (1, i)))) (mem_span_family η i)) fun x => by simp [hη u]; ring
  have uτ (i) : (fun x => ℓ ^ (L + j) * τ u i x) ∈ m + sp 𝕜 δ :=
    mem_of_eq (add_mem_sup (neg_mem (add_mem (hv i) (natCast_mul_mem (ℓ ^ L * u (0, i)) hV))) (mem_span_family δ i)) fun x => by simp [hδ u]; ring
  obtain ⟨χ, h₁, h₂⟩ := exists_lagrange (R := 𝕜.int) (B := X → Cl) isUnit_int (Pi.isUnit_iff.2 fun _ => ell_ne.isUnit) j (2 * N) V
    fun i => ℓ ^ j * P u i
  rw [show gridDegree ℓ (Fintype.card (Fin 2 × Fin 2)) j (2 * N) = e from he.symm] at h₁ h₂
  refine ⟨χ, ?_, fun w => ?_⟩
  · let H := (quad m η δ).comap (LinearMap.mulLeft 𝕜.int ((ℓ ^ L : ℕ) : X → Cl))
    have hH : ell 𝕜 X ^ L * H ≤ quad m η δ := by rw [← mult_pow]; intro f h; obtain ⟨g, k, rfl⟩ := mem_mult_mul.1 h; exact k
    have : ell 𝕜 X ^ e * (𝕜.int ∙ χ) ≤ H ^ e := by
      rw [← mult_pow, mult, span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem, Nat.cast_pow]
      refine h₁ H (natCast_mul_mem (𝔫 := quad m η δ) _ (le (mem_sup_left hV))) (Prod.forall.2 <| Fin.forall_fin_two.2 ⟨fun i => ?_, fun i => ?_⟩)
      · exact mem_of_eq (M := quad m η δ) (le (uτ i)) fun x => by simp [P]; ring
      · exact mem_of_eq (M := quad m η δ) (sub_mem (mul_mem_mul (mem_sup_left hV) (mem_sup_left (ut i))) (smul_mem _ ζ (le (uτ i))))
          fun x => by simp [P, Subring.smul_def]; ring
    grw [pow_le_pow_right_of_le_one' ell_le ha]
    calc _ = ell 𝕜 X ^ (L * e) * (ell 𝕜 X ^ e * (𝕜.int ∙ χ)) * (ell 𝕜 X ^ (2 * (L + j)) * quad m (t u) (τ u)) ^ N := by ring
      _ ≤ _ := by grw [this, ell_mul_quad _ ut uτ, pow_mul, ← mul_pow, hH, pow_add]
  obtain ⟨k, kj, d, h⟩ := h₂ _ (fun i => w i - u i) (le (mem_sup_left hV)) fun i => mem_mult_mul.2 ⟨_, hP w i, by
    ext x; obtain ⟨b, i⟩ := i; fin_cases b <;> simp [P, Subring.smul_def]
    · linear_combination -hτ w i x
    · linear_combination ζ * hτ w i x - V x * ht w i x⟩
  have eq : (∀ i, (ℓ : ℤ) ^ j ∣ w i - u i) ↔ w = u := ⟨fun h => funext fun i => Fin.ext <|
    (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_of_dvd (mod_cast h i)) (u i).2 (w i).2).symm, by rintro rfl; simp⟩
  simp only [eq] at h
  choose g hg using d
  replace hg i : (w i : Cl) = u i + ℓ ^ (j - k) * g i := by rw [← sub_eq_iff_eq_add']; exact mod_cast hg i
  have pw : (ℓ : Cl) ^ j = ℓ ^ (j - k) * ℓ ^ k := (pow_sub_mul_pow _ kj).symm
  have q : ell 𝕜 X ^ (2 * k) * quad m (t u) (τ u) ≤ quad m (t w) (τ w) := by
    refine ell_mul_quad k (fun i => mem_of_eq (add_mem_sup (const_mem (𝕜 := 𝕜) (ζ * (g (0, i) : 𝕜.int) + (g (1, i) : 𝕜.int))) (natCast_mul_mem (ℓ ^ k) (mem_span_family _ i))) fun x => ?_)
      fun i => mem_of_eq (add_mem_sup (intCast_mul_mem (g (0, i)) hV) (natCast_mul_mem (ℓ ^ k) (mem_span_family _ i))) fun x => ?_
    all_goals apply mul_left_cancel₀ (pow_ne_zero (j - k) ell_ne); specialize ht w i x; specialize hτ w i x; simp only [hg, pw] at ht hτ
    · simp [-mul_eq_mul_left_iff]; linear_combination ht
    · simp [-mul_eq_mul_left_iff]; linear_combination hτ
  grw [(span_singleton_le_iff_mem ..).2 h, mult_pow, pow_le_pow_right_of_le_one' ell_le (show 2 * k * N + 1 ≤ _ by grind), pow_add (quad ..), ← pow_le_pow_left' q N]
  exact le_of_eq (by ring)

theorem lagrange_le (N0 : N ≠ 0) (u : X → Grid j) {t τ : Fin 2 → X → Cl} (hη : ∀ i x, η i x = ℓ ^ L * (ζ * u x (0, i) + u x (1, i) + ℓ ^ j * t i x))
    (hδ : ∀ i x, δ i x = v i x + ℓ ^ L * (u x (0, i) * V x + ℓ ^ j * τ i x)) :
    ell 𝕜 X ^ a * (𝕜.int ∙ V) ^ e * choices 𝕜 u * quad m t τ ^ N ≤
      quad m η δ ^ (e + N) + ell 𝕜 X ^ (a + 1) * choices 𝕜 u * quad m t τ ^ (e + N) := by
  have l0 := ell_ne
  let t' (w : Grid j) (i x) := t i x + (ζ * (u x (0, i) - w (0, i)) + (u x (1, i) - w (1, i))) / ℓ ^ j
  let τ' (w : Grid j) (i x) := τ i x + (u x (0, i) - w (0, i)) * V x / ℓ ^ j
  have loc (w) (n : ℕ) : (𝕜.int ∙ ind u w) * quad m (t' w) (τ' w) ^ n = (𝕜.int ∙ ind u w) * quad m t τ ^ n := by
    let c : RingCon (Submodule 𝕜.int (X → Cl)) :=
      { toSetoid := .ker ((𝕜.int ∙ ind u w) * ·)
        add' := fun {a b c d} (h : _ * _ = _ * _) (k : _ * _ = _ * _) => show _ * _ = _ * _ by rw [mul_add, mul_add, h, k]
        mul' := fun {a b c d} (h : _ * _ = _ * _) (k : _ * _ = _ * _) => show _ * _ = _ * _ by rw [← mul_assoc, h, mul_right_comm _ b c, k]; ring }
    have k {f g : Fin 2 → X → Cl} (h : ∀ i x, u x = w → f i x = g i x) : c (sp 𝕜 f) (sp 𝕜 g) :=
      show _ * _ = _ * _ by rw [span_singleton_mul_span_family, span_singleton_mul_span_family]; congr; ext i x; simp +contextual [ind_apply, h]
    have n' := c.add (c.refl m) (@k (τ' w) τ (by simp +contextual [τ']))
    exact c.toCon.pow n (c.mul n' (c.add (c.add (c.refl 1) (@k (t' w) t (by simp +contextual [t']))) n'))
  conv_lhs => rw [show choices 𝕜 u = _ from span_range_eq_iSup (v := ind u), mul_iSup, iSup_mul]
  refine iSup_le fun w => ?_
  obtain ⟨χ, h₁, h₂⟩ := exists_poly (t := t') (τ := τ') (η := η) (δ := δ) (ζ := ζ) hV hv he ha N0 (fun w i x => by simp only [hη, t']; field_simp; ring)
    (fun w i x => by simp only [hδ, τ']; field_simp; ring) w
  have : (𝕜.int ∙ V) ^ e * (𝕜.int ∙ ind u w) ≤ (𝕜.int ∙ χ) + ⨆ w', (𝕜.int ∙ ind u w') * (𝕜.int ∙ (χ - if w' = w then V ^ e else 0)) := by
    rw [span_pow, Set.singleton_pow, span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem]
    refine mem_of_eq (sub_mem_sup (mem_span_singleton_self _) (sum_mem_iSup fun _ => mul_mem_mul (mem_span_singleton_self _) (mem_span_singleton_self _))) fun x => ?_
    simp [ind_apply, ite_apply]
  rw [mul_assoc, ← loc, ← mul_assoc, mul_assoc (ell 𝕜 X ^ a)]
  grw [this, mul_add, add_mul, h₁, mul_iSup, iSup_mul]
  refine add_le_add le_rfl (iSup_le fun w' => ?_)
  grw [mul_assoc, mul_assoc, h₂ w', mul_left_comm _ (ell 𝕜 X), loc, (span_singleton_le_iff_mem ..).2 (ind_mem u w')]
  exact le_of_eq (by ring)

end SteinbergRankThree.CoordinateGeneration.Patch
