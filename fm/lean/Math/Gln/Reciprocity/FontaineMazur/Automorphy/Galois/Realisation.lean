import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.LocalTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.CommonGroup

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {Ω F : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Field F] [NumberField F] [Algebra F Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {σ : PadicAlgCl ℓ →+* ℂ} {w w' : ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z Z' : System F} {α : ℕ → Multiset ℂ}

theorem isGoodFrobenius_of_over {bad : Finset ℕ} {v : HeightOneSpectrum (𝓞 F)} {ψ : Gal(Ω/ℚ)} (h : IsFrobeniusOver v ψ)
    (good : v.residueChar ∉ bad) : IsGoodFrobenius bad v.residueChar ψ :=
  ⟨v.residueChar_prime, good, h.imp fun _ k => ⟨k.1, residueChar_mem k.2.1, k.2.2⟩⟩

variable (F) in
theorem eventually_not_dvd_discr : ∀ᶠ p : ℕ in cofinite, ¬(p : ℤ) ∣ discr F :=
  (discr F).natAbs.divisors.eventually_cofinite_notMem.mono fun p h => by simpa [Int.natCast_dvd, discr_ne_zero F] using h

def twistedDual (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (g : Gal(Ω/ℚ)) : PadicAlgCl ℓ := inverseCyclotomic Ω ℓ g ^ w * τ g⁻¹

theorem twistedDual_eq {bad H p φ} (h : IsPureTrace bad H w τ) (hφ : IsGoodFrobenius bad p φ) (i : ℕ) :
    σ (twistedDual w τ (φ ^ i)) / (√p : ℝ) ^ (i * w) = conj (σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w)) := by
  have := (isTate_inverseCyclotomic Ω ℓ).apply ⟨hφ.1, fun e => hφ.2 (Finset.mem_singleton.1 e ▸ h.ell_mem), hφ.3⟩
  simp [twistedDual, h.conj_eq σ hφ, this, pow_mul]

theorem exists_unitary_eigenvalues {bad H p φ} (h : IsPureTrace bad H w τ) (hφ : IsGoodFrobenius bad p φ) {f : ℕ} (mem : φ ^ f ∈ H) :
    ∃ Y : Multiset ℂ, (∀ z ∈ Y, ‖z‖ = 1) ∧ ∀ i : ℕ, σ (τ (φ ^ (f * i))) / (√p : ℝ) ^ (f * i * w) = (Y.map (· ^ i)).sum := by
  have := hφ.1.pos
  refine ⟨(eigenvalues τ (φ ^ f)).map (σ · / (√p : ℝ) ^ (f * w)), Multiset.forall_mem_map_iff.2 fun x hx => ?_, fun i => ?_⟩
  · rw [norm_div, (h.pure hφ f mem x hx).norm_eq_pow σ, norm_pow, Complex.norm_of_nonneg (by positivity), div_self (by positivity)]
  · rw [pow_mul φ, h.isTrace.apply_pow mem]
    simp [map_multiset_sum, div_pow, Multiset.sum_map_div, ← pow_mul, mul_right_comm]

namespace Matches

theorem congr (h : Matches σ w τ Z) (eq : Z =ᶠ[cofinite] Z') : Matches σ w τ Z' := ⟨h.1, (h.2.and eq).mono fun _ k => k.2 ▸ k.1⟩

protected theorem product (h : Matches σ w τ Z) (h' : Matches σ w' τ' Z') : Matches σ (w + w') (τ * τ') (product Z Z') :=
  ⟨⟨_, (h.1.choose_spec.mono Finset.subset_union_left).mul (h'.1.choose_spec.mono Finset.subset_union_right)⟩,
    (h.2.and h'.2).mono fun v k ψ hψ i => by rw [powerSum_product, ← k.1 ψ hψ, ← k.2 ψ hψ, Pi.mul_apply, map_mul]; ring⟩

protected theorem conjugate (h : Matches σ w τ Z) : Matches σ w (twistedDual w τ) (conjugate Z) := by
  obtain ⟨bad, ar⟩ := h.1
  refine ⟨⟨bad, ar.dual (isTate_inverseCyclotomic Ω ℓ)⟩, ?_⟩
  filter_upwards [h.2, tendsto_residueChar.eventually bad.eventually_cofinite_notMem] with v eq good ψ hψ i
  rw [powerSum_conjugate, ← eq ψ hψ, twistedDual_eq ar.1 (isGoodFrobenius_of_over hψ good)]

theorem eventually_unitary (h : Matches σ w τ Z) : ∀ᶠ v in cofinite, σ (τ 1) = (Z v).card ∧ ∀ z ∈ Z v, ‖z‖ = 1 := by
  obtain ⟨bad, ar⟩ := h.1
  filter_upwards [h.2, tendsto_residueChar.eventually (bad.eventually_cofinite_notMem.and (eventually_not_dvd_discr F))] with v eq good
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Gal(Ω/ℚ), IsFrobeniusOver v ψ := exists_isFrobeniusOver ..
  obtain ⟨Y, unit, hY⟩ := exists_unitary_eigenvalues (σ := σ) ar.1 (isGoodFrobenius_of_over hψ good.1) ((hψ.pow_mem_iff good.2 _).2 dvd_rfl)
  obtain rfl : Y = Z v := Linear.eq_of_powerSums fun i => by rw [← hY, eq ψ hψ, powerSum_mul (residueDegree_pos v)]
  exact ⟨by simpa using hY 0, unit⟩

theorem exists_isBounded (h : Matches σ w τ Z) : ∃ R Z', IsBounded R Z' ∧ Z' =ᶠ[cofinite] Z := by
  classical
  refine ⟨⌈‖σ (τ 1)‖⌉₊, fun v => if σ (τ 1) = (Z v).card ∧ ∀ z ∈ Z v, ‖z‖ = 1 then Z v else 0, ?_, h.eventually_unitary.mono fun _ k => if_pos k⟩
  constructor <;> intro v <;> split_ifs with k
  exacts [by simp [k.1], by simp, fun z hz => (k.2 z hz).le, by simp]

theorem ind_eq (h : Matches σ w τ Z) : ∀ᶠ p : ℕ in cofinite, p.Prime → ∀ φ, Primes.IsFrobenius p φ → ∀ i : ℕ,
    σ (ind (inclusion Ω F).range τ (φ ^ i)) / (√p : ℝ) ^ (i * w) = fieldSums Z p i := by
  obtain ⟨bad, ar⟩ := h.1
  have := ar.finiteIndex
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ (inclusion Ω F).range)
  filter_upwards [eventually_above h.2, eventually_not_dvd_discr F] with p eq good hp φ hφ i
  rw [fieldSums, ← ind_pow_eq_sum (τ := fun g => σ (τ g) / (√p : ℝ) ^ (i * w)) (fun γ hγ g => by simp only [ar.isTrace.conj γ hγ]) hp good hφ
    fun v ψ e hψ => e ▸ eq v e ψ hψ i]
  simp only [ind, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div]

end Matches

variable (F) in
theorem IsRational.matches (h : IsRational σ w τ α) : Matches σ w (res (inclusion Ω F).range τ) (baseChange F α) := by
  obtain ⟨bad, ar⟩ := h.1
  have isOpen : IsOpen ((inclusion Ω F).range : Set Gal(Ω/ℚ)) := (isOpenEmbedding_inclusion Ω F).isOpen_range
  obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  refine ⟨⟨bad', (ar.mono sub).restrict le_top isOpen inertia⟩, ?_⟩
  filter_upwards [tendsto_residueChar.eventually (h.2.and (eventually_not_dvd_discr F))] with v k ψ hψ i
  rw [powerSum_baseChange]
  split_ifs with dvd
  · rw [res_of_mem ((hψ.pow_mem_iff k.2 i).2 dvd), k.1 v.residueChar_prime ψ (isGoodFrobenius_of_over hψ (Finset.notMem_empty _)).3]
  · simp [res_of_notMem (mt (hψ.pow_mem_iff k.2 i).1 dvd)]

variable (Ω σ) in
theorem isRational_one : IsRational (Ω := Ω) σ 0 1 fun _ => {1} := by
  refine ⟨⟨{ℓ}, ⟨by simp, isOpen_univ, le_top, isTrace_monoidHom 1, continuous_const, fun _ _ _ => rfl, fun _ i _ x hx => ?_⟩,
    ⊥, inferInstance, fun _ _ => one_mem _⟩, by simp [sums]⟩
  rw [eigenvalues_eq (Z := {1}) (by simp), Multiset.mem_singleton] at hx
  simpa [hx] using isPure_natCast (ℓ := ℓ) 1

variable {K : Type} [Group K] [SheetGroup K]

variable (F) in
structure Model (law : Cover.FrobeniusLaw K) where
  d : ℕ
  pos : 0 < d
  Has : (Fin d → K → ℂ) → System F → Prop
  congr : ∀ {g Z Z'}, Has g Z → Z =ᶠ[cofinite] Z' → Has g Z'
  mul : ∀ {g g' Z Z'}, Has g Z → Has g' Z' → Has (g * g') (product Z Z')
  conjugate : ∀ {g Z}, Has g Z → Has (star g) (conjugate Z)
  continuous : ∀ {g Z}, Has g Z → ∀ i, Continuous (g i)
  one : ∀ {g Z}, Has g Z → ∀ᶠ v in cofinite, ∀ i, g i 1 = (Z v).card
  bounded : ∀ {g Z}, Has g Z → ∃ R Z', IsBounded R Z' ∧ Z' =ᶠ[cofinite] Z
  shows : ∀ {g Z}, Has g Z → Shows law (fun k => ∑ i, g i k) (fieldSums Z)

section

variable {Q : Type} [Group Q] [Finite Q] {q : Gal(Ω/ℚ) →* Q} {bad : Finset ℕ} (R : Realisation K bad q) {f : K → ℂ}

private theorem shows_of_realises {b : ℕ → ℕ → ℂ} (hf : R.Realises σ w τ f) (tr : IsTrace ⊤ f)
    (eq : ∀ᶠ p : ℕ in cofinite, p.Prime → ∀ φ, Primes.IsFrobenius p φ → ∀ i : ℕ, σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w) = b p i) :
    Shows R.law f b :=
  ⟨⟨hf.1, tr⟩, eq.mono fun p e => (R.ae_over p).mono fun _ ⟨φ, ov⟩ j => (hf.eq ov j).trans (e (R.good ov).1 φ (R.good ov).3 j)⟩

private theorem model_aux {S : Subgroup Q} (e : S.comap q = (inclusion Ω F).range) : ∃ M : Model F R.law, ∀ {w τ Z f}, Matches σ w τ Z →
    IsArithmetic bad (inclusion Ω F).range w τ → R.Realises σ w τ f → IsTrace (S.comap R.π) f →
    ∃ g, M.Has g Z ∧ ((∃ r, IsBlock volume (S.comap R.π) r f) → ∑ i, ∫ k, ‖g i k‖ ^ 2 = 1) := by
  have := finiteIndex_comap_finite q S
  obtain ⟨d, x, hx⟩ := exists_isTransversal (le_top (a := S.comap q))
  obtain ⟨κ, above, hκ⟩ := R.exists_isTransversal (S := ⊤) hx
  refine ⟨⟨d, (hx.3 1 trivial).choose.pos, fun g Z => ∃ w τ f, Matches σ w τ Z ∧ IsArithmetic bad (inclusion Ω F).range w τ ∧
    R.Realises σ w τ f ∧ IsTrace (S.comap R.π) f ∧ g = fun i k => f ((κ i)⁻¹ * k * κ i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun {w τ Z f} h ar hf tr => ⟨_, ⟨w, τ, f, h, ar, hf, tr, rfl⟩, fun ⟨r, block⟩ => ?_⟩⟩
  · exact fun ⟨w, τ, f, h, rest⟩ eq => ⟨w, τ, f, h.congr eq, rest⟩
  · rintro _ _ Z Z' ⟨w, τ, f, h, ar, hf, tr, rfl⟩ ⟨w', τ', f', h', ar', hf', tr', rfl⟩
    exact ⟨_, _, _, h.product h', ar.mul ar', hf.mul hf', tr.mul tr', rfl⟩
  · rintro _ Z ⟨w, τ, f, h, ar, hf, ⟨zero, n, ρ, eq⟩, rfl⟩
    refine ⟨_, _, star f, h.conjugate, ar.dual (isTate_inverseCyclotomic Ω ℓ), ⟨hf.1.star, fun ov i => ?_⟩,
      ⟨by simpa using zero, n, (starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ, fun k => by simp [eq, Matrix.trace]⟩, rfl⟩
    rw [twistedDual_eq ar.1 (R.good ov), ← hf.eq ov]; rfl
  · rintro _ Z ⟨w, τ, f, -, -, hf, -, rfl⟩ i
    exact (hf.conj (above i)).1
  · rintro _ Z ⟨w, τ, f, h, -, hf, -, rfl⟩
    exact h.eventually_unitary.mono fun v k i => by simp [hf.one, k.1]
  · exact fun ⟨_, _, _, h, _⟩ => h.exists_isBounded
  · rintro _ Z ⟨w, τ, f, h, ar, hf, tr, rfl⟩
    rw [e] at hx
    exact shows_of_realises R (.sum fun i => hf.conj (above i)) (tr.sum_conj hκ) (by simpa only [hx.ind_eq ar.isTrace.conj] using h.ind_eq)
  · have same (i) : ∫ k, ‖f ((κ i)⁻¹ * k * κ i)‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 :=
      (integral_mul_left_eq_self (fun k => ‖f (k * κ i)‖ ^ 2) _).trans (integral_mul_right_eq_self (‖f ·‖ ^ 2) _)
    simpa [same, ← hκ.card] using block.norm_eq

end

theorem exists_models {J ι : Type} [Finite J] [Finite ι] [Nonempty ι] {F : J → Type} [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    [∀ j, Algebra (F j) Ω] (h : IsRational σ w τ α) {W : J → ι → ℕ} {T : J → ι → Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z : ∀ j, ι → System (F j)}
    (hZ : ∀ j i, Matches σ (W j i) (T j i) (Z j i)) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (law : Cover.FrobeniusLaw K) (χ : K → ℂ), HasCurve law ∧ Shows law χ (sums α) ∧
      ∀ j, ∃ M : Model (F j) law, ∀ i, ∃ g, M.Has g (Z j i) ∧
        (IsIrreducibleTrace (inclusion Ω (F j)).range (T j i) → ∑ r, ∫ k, ‖g r k‖ ^ 2 = 1) := by
  obtain ⟨Q, K, _, _, _, _, q, bad, R, all⟩ := exists_characters (ι := Option (J × ι))
    (H := fun x => x.elim ⊤ fun x => (inclusion Ω (F x.1)).range) (w := fun x => x.elim w W.uncurry) (τ := fun x => x.elim τ T.uncurry)
    (fun | none => h.1 | some x => (hZ x.1 x.2).1) σ
  obtain ⟨χ, hχ, tr, -⟩ := (all none).2.2 ⊤ rfl
  refine ⟨K, _, _, R.law, χ, R.hasCurve, shows_of_realises R hχ tr h.2, fun j => ?_⟩
  have e := Subgroup.comap_map_eq_self (H := (inclusion Ω (F j)).range) (all (some (j, Classical.arbitrary ι))).1
  obtain ⟨M, hM⟩ := model_aux (σ := σ) R e
  refine ⟨M, fun i => ?_⟩
  obtain ⟨f, hf, tr, block⟩ := (all (some (j, i))).2.2 _ e
  exact (hM (hZ j i) (all (some (j, i))).2.1 hf tr).imp fun g k => ⟨k.1, k.2 ∘ block⟩

theorem exists_model (h : IsRational σ w τ α) (hZ : IsGaloisSystem Ω σ Z) (hZ' : IsGaloisSystem Ω σ Z') :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (law : Cover.FrobeniusLaw K) (M : Model F law) (χ : K → ℂ) (a g g' : Fin M.d → K → ℂ),
      HasCurve law ∧ Shows law χ (sums α) ∧ M.Has a (baseChange F α) ∧ M.Has g Z ∧ M.Has g' Z' ∧
        (IsIrreducibleTrace (inclusion Ω F).range (res (inclusion Ω F).range τ) → ∑ r, ∫ k, ‖a r k‖ ^ 2 = 1) := by
  obtain ⟨w₁, τ₁, h₁⟩ := hZ
  obtain ⟨w₂, τ₂, h₂⟩ := hZ'
  obtain ⟨K, _, _, law, χ, curve, hχ, all⟩ := exists_models (F := fun _ : Unit => F) (W := fun _ => ![w, w₁, w₂])
    (T := fun _ => ![res (inclusion Ω F).range τ, τ₁, τ₂]) (Z := fun _ => ![baseChange F α, Z, Z']) h
    fun _ => fun | 0 => h.matches F | 1 => h₁ | 2 => h₂
  obtain ⟨M, hM⟩ := all ()
  choose g has norm using hM
  exact ⟨K, _, _, law, M, χ, g 0, g 1, g 2, curve, hχ, has 0, has 1, has 2, norm 0⟩

end FontaineMazurTheory.Automorphy.Completion
