import Gln.Reciprocity.FontaineMazur.Heights.Profiles

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily LatticeBox

variable {α β γ : κ → DigitProfile} {φ ψ : Δ → κ → ℤ} {c : ℝ≥0}

omit [NumberField F] [Fintype κ] [Finite Δ] [Nonempty Δ] in
theorem isLocal_intVector (φ : Δ → κ → ℤ) {D : SampleSpace → Δ} (hD : Uniform D) :
    IsLocal fun o k => (φ (D o) k : 𝓞 F) := hD.isLocal.comp fun d k => (φ d k : 𝓞 F)

theorem zeta_smul (t : ℝ≥0) (α : κ → DigitProfile) (φ : Δ → κ → ℤ) : zeta X (t • α) φ = t • zeta X α φ :=
  CenteredFamily.ext fun D hD => by
    rw [nnreal_smul_apply, zeta_apply _ _ hD, zeta_apply _ _ hD, digitPoint_smul]

@[simp] theorem zeta_zero (φ : Δ → κ → ℤ) : zeta X 0 φ = 0 := by
  simpa [EuclideanCone.zero_smul] using zeta_smul (X := X) 0 0 φ

theorem zeta_embedding (e : ι ↪ κ) (zero : ∀ k ∉ Set.range e, α k = 0) :
    zeta X (α ∘ e) (φ · ∘ e) = zeta X α φ := CenteredFamily.ext fun D hD => by
  rw [zeta_apply _ _ hD, zeta_apply _ _ hD]
  exact X.digitPoint_comp e (isLocal_intVector φ hD) zero

theorem zeta_equiv (e : ι ≃ κ) : zeta X (α ∘ e) (φ · ∘ e) = zeta X α φ :=
  zeta_embedding e.toEmbedding fun k h => (h (e.surjective k)).elim

theorem zeta_mulVec [DecidableEq κ] {T : Matrix κ κ ℤ} (det : T.det ≠ 0)
    (graded : ∀ i j, T i j ≠ 0 → α i ≤ α j) : zeta X α (fun d => T *ᵥ φ d) = zeta X α φ :=
  CenteredFamily.ext fun D hD => by
    rw [zeta_apply _ _ hD, zeta_apply _ _ hD, ← X.digitPoint_linearMap (a := α) (isLocal_intVector φ hD)
      (T := (T.map (Int.cast : ℤ → 𝓞 F)).toLin')
      (by rwa [LinearMap.det_toLin', ← Int.cast_det, Int.cast_ne_zero]) (by simpa using graded)]
    congr 1
    funext o k
    simp [Matrix.mulVec, dotProduct]

theorem zeta_neg : zeta X α (-φ) = zeta X α φ := CenteredFamily.ext fun D hD => by
  rw [zeta_apply _ _ hD, zeta_apply _ _ hD,
    ← digitPoint_smul_right (isLocal_intVector φ hD) (r := -1) (by simp)]
  congr 1
  funext o k
  simp

theorem norm_zeta_sq_le (h : ∀ k, (α k).IsCompactlySupported) : ‖zeta X α φ‖ ^ 2 ≤ profileInner α α := by
  classical
  rw [← norm_apply _ (uniformVariable Δ), zeta_apply _ _ (uniform_uniformVariable Δ)]
  exact X.norm_digitPoint_sq_le.trans (X.norm_limitDigitFiltration_sq_le h)

theorem dist_zeta_sq_le (le : α ≤ c • 1) (q : κ → ℤ) (b : ℝ)
    (h : ∀ d k, ∃ t : ℤ, |(t : ℝ)| ≤ b ∧ φ d k = ψ d k + t * q k) :
    dist (zeta X α φ) (zeta X α ψ) ^ 2 ≤ 16 * c ^ 2 * (Fintype.card κ * (2 + b)) := by
  choose t small eq using h
  have := Fintype.ofFinite Δ
  have hD := uniform_uniformVariable Δ
  have loc := (isLocal_intVector (F := F) φ hD).sub (isLocal_intVector ψ hD)
  have ent : entropy (t ∘ uniformVariable Δ) ≤ Fintype.card κ * (2 + b) := by
    refine (hD.entropy_le_of_expect_abs_le one_pos fun k =>
      expect_le univ_nonempty fun d _ => small d k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / 1 by norm_num)]
  rw [← dist_apply _ _ (uniformVariable Δ), zeta_apply _ _ hD, zeta_apply _ _ hD]
  refine (pow_le_pow_left₀ dist_nonneg (X.dist_digitPoint_le_mul_sqrt_entropy (isLocal_intVector φ hD)
    (isLocal_intVector ψ hD) le) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (entropy_nonneg loc), show (4 * c : ℝ) ^ 2 = 16 * c ^ 2 by ring]
  refine mul_le_mul_of_nonneg_left ((entropy_le_of_factorsThrough (hD.isLocal.comp t) ?_).trans ent)
    (by positivity)
  intro o o' (e : t _ = t _)
  funext k
  simp [eq, e]

theorem full_of_le_norm (compact : ∀ k, (α k).IsCompactlySupported)
    (long : profileInner α α ≤ ‖zeta X α φ‖ ^ 2) : Full X α φ := fun D hD => by
  classical
  rw [← norm_apply _ D, zeta_apply _ _ hD] at long
  exact (hasFullNorm_and_reduce_eq compact (isLocal_intVector φ hD) long).1

theorem full_and_eq_of_le_inner (compact : ∀ k, (α k).IsCompactlySupported) {y : CenteredFamily X Δ}
    (norm : ‖y‖ ^ 2 = profileInner α α) (le : profileInner α α ≤ ⟪zeta X α φ, y⟫) :
    Full X α φ ∧ zeta X α φ = y := by
  have e : zeta X α φ = y := eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by linarith [norm_zeta_sq_le (X := X) (φ := φ) compact])
  exact ⟨full_of_le_norm compact (e ▸ norm.ge), e⟩

namespace Full

theorem isCompactlySupported (h : Full X α φ) (k) : (α k).IsCompactlySupported :=
  (h _ (uniform_uniformVariable Δ)).isCompactlySupported k

omit [Finite Δ] [Nonempty Δ] in
theorem of_le_smul (h : Full X α φ) (le : β ≤ c • α) : Full X β φ := by
  classical exact fun D hD => (h D hD).of_le_smul le

omit [Finite Δ] [Nonempty Δ] in
theorem of_le (h : Full X α φ) (le : β ≤ α) : Full X β φ := h.of_le_smul (c := 1) (by simpa using le)

omit [Finite Δ] [Nonempty Δ] in
theorem smul (h : Full X α φ) (c : ℝ≥0) : Full X (c • α) φ := h.of_le_smul le_rfl

omit [Finite Δ] [Nonempty Δ] [Finite Γ] [Nonempty Γ] in
theorem comap (h : Full X α φ) {f : Γ → Δ} (hf : IsBalanced f) : Full X α (φ ∘ f) :=
  fun _ hD => h _ (hD.comp hf)

omit [Finite Δ] [Nonempty Δ] in
theorem restrict (h : Full X α φ) {e : ι → κ} (he : e.Injective) : Full X (α ∘ e) (φ · ∘ e) := by
  classical exact fun D hD => (h D hD).comp_of_injective he

theorem inner_zeta (h : Full X γ φ) (le : α ≤ γ) (le' : β ≤ γ) :
    ⟪zeta X α φ, zeta X β φ⟫ = profileInner α β := by
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), zeta_apply _ _ hD, zeta_apply _ _ hD]
  exact (h _ hD).inner_digitPoint_of_le le le'

theorem norm_sq (h : Full X α φ) : ‖zeta X α φ‖ ^ 2 = profileInner α α := by
  rw [← EuclideanCone.inner_self, h.inner_zeta le_rfl le_rfl]

theorem dist_sq (h : Full X γ φ) (le : α ≤ γ) (le' : β ≤ γ) :
    dist (zeta X α φ) (zeta X β φ) ^ 2 = profileInner α α + profileInner β β - 2 * profileInner α β := by
  rw [EuclideanCone.dist_sq_eq, (h.of_le le).norm_sq, (h.of_le le').norm_sq, h.inner_zeta le le']

theorem inner_one (h : Full X α φ) : ⟪zeta X α φ, 1⟫ = profileMass α := by
  classical
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), zeta_apply _ _ hD, CenteredFamily.one_apply hD]
  exact (h _ hD).inner_digitPoint_info hD fun o o' e => by simp only [e]

theorem inner_nonneg (h : Full X α φ) (y : CenteredFamily X Δ) : 0 ≤ ⟪y, zeta X α φ⟫ := by
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), zeta_apply _ _ hD]
  exact (h _ hD).inner_digitPoint_nonneg (y.isFinitelySupported hD)

theorem zeta_add (h : Full X (α + β) φ) : zeta X (α + β) φ = zeta X α φ ∔ zeta X β φ :=
  CenteredFamily.ext fun D hD => by
    simp only [CenteredFamily.add_apply, zeta_apply _ _ hD, (h D hD).digitPoint_add]

theorem zeta_sum {s : Finset ι} {α : ι → κ → DigitProfile} (h : Full X (∑ i ∈ s, α i) φ) :
    zeta X (∑ i ∈ s, α i) φ = coneSum s fun i => zeta X (α i) φ := CenteredFamily.ext fun D hD => by
  simp only [coneSum_apply, zeta_apply _ _ hD, (h D hD).digitPoint_sum]

theorem of_eq (h : Full X α φ) (e : zeta X α ψ = zeta X α φ) : Full X α ψ :=
  full_of_le_norm h.isCompactlySupported (e ▸ h.norm_sq.ge)

theorem mulVec [DecidableEq κ] (h : Full X α φ) {T : Matrix κ κ ℤ} (det : T.det ≠ 0)
    (graded : ∀ i j, T i j ≠ 0 → α i ≤ α j) : Full X α fun d => T *ᵥ φ d := h.of_eq (zeta_mulVec det graded)

omit [Finite Δ] [Nonempty Δ] [Finite Γ] [Nonempty Γ] in
theorem add_fresh (h : Full X α φ) (ψ : Γ → κ → ℤ) : Full X α fun p : Δ × Γ => φ p.1 + ψ p.2 := by
  intro D (hD : Uniform (pair (Prod.fst ∘ D) (Prod.snd ∘ D)))
  convert (h _ hD.fst).add_of_independent
    (hD.independent.comp (fun d k => (φ d k : 𝓞 F)) fun d k => (ψ d k : 𝓞 F)) using 1
  funext o k
  simp

theorem zeta_add_fresh (h : Full X α φ) (ψ : Γ → κ → ℤ) (le : α ≤ c • 1) :
    zeta X α (fun p : Δ × Γ => φ p.1 + ψ p.2) ∔ c • .comap 1 Prod.snd isBalanced_snd =
      (zeta X α φ).prod (c • 1) := by
  obtain ⟨D, E, hP⟩ := exists_uniform_pair Δ Γ
  refine eq_of_apply_eq (pair D E) ?_
  have := (h D hP.fst).digitPoint_add_coneAdd_info (V' := fun o k => (ψ (E o) k : 𝓞 F))
    (hP.independent.comp_left fun d k => (φ d k : 𝓞 F)) (fun o o' e => by simp only [e]) le
  rw [prod_pair hP, zeta_apply _ _ hP.fst, nnreal_smul_apply, CenteredFamily.one_apply hP.snd, ← this,
    CenteredFamily.add_apply, zeta_apply _ _ hP, nnreal_smul_apply, comap_apply _ _ _ hP,
    CenteredFamily.one_apply (hP.comp isBalanced_snd)]
  congr 2
  funext o k
  simp

theorem le_inner_restrict {e : ι → κ} (h : Full X (α ∘ e) (φ · ∘ e)) (compact : ∀ k, (α k).IsCompactlySupported) :
    profileInner (α ∘ e) (α ∘ e) ≤ ⟪zeta X α φ, zeta X (α ∘ e) (φ · ∘ e)⟫ := by
  classical
  have hD := uniform_uniformVariable Δ
  rw [← CenteredFamily.inner_apply _ _ (uniformVariable Δ), zeta_apply _ _ hD, zeta_apply _ _ hD]
  exact profileInner_le_inner_digitPoint compact (isLocal_intVector φ hD) e rfl rfl (h _ hD).norm_sq_eq.ge

theorem pi {α : ι → κ → DigitProfile} {φ : ι → Δ → κ → ℤ} (h : ∀ i, Full X (α i) (φ i)) :
    Full X (fun p : ι × κ => α p.1 p.2) (fun (d : ι → Δ) p => φ p.1 (d p.1) p.2) ∧
    zeta X (fun p : ι × κ => α p.1 p.2) (fun (d : ι → Δ) p => φ p.1 (d p.1) p.2) =
      .pi fun i => zeta X (α i) (φ i) := by
  have compact (p : ι × κ) := (h p.1).isCompactlySupported p.2
  have sum : profileInner (fun p : ι × κ => α p.1 p.2) (fun p => α p.1 p.2) =
      ∑ i, profileInner (α i) (α i) := Fintype.sum_prod_type _
  refine full_and_eq_of_le_inner compact ?_ ?_
  · rw [← EuclideanCone.inner_self, inner_pi, sum]
    exact sum_congr rfl fun i _ => (h i).inner_zeta le_rfl le_rfl
  · refine sum.trans_le (.trans (sum_le_sum fun i _ => ?_) (sum_inner_le_inner_coneSum ..))
    rw [zeta_comap]
    exact le_inner_restrict (α := fun p : ι × κ => α p.1 p.2) (φ := fun (d : ι → Δ) p => φ p.1 (d p.1) p.2)
      (e := Prod.mk i) ((h i).comap (isBalanced_eval (α := fun _ => Δ) i)) compact

theorem prod {α : ι ⊕ κ → DigitProfile} {φ : Γ → ι → ℤ} (h : Full X (α ∘ .inl) φ) (h' : Full X (α ∘ .inr) ψ) :
    Full X α (fun p : Γ × Δ => Sum.elim (φ p.1) (ψ p.2)) ∧
    zeta X α (fun p : Γ × Δ => Sum.elim (φ p.1) (ψ p.2)) = (zeta X (α ∘ .inl) φ).prod (zeta X (α ∘ .inr) ψ) := by
  have compact : ∀ k, (α k).IsCompactlySupported := Sum.rec h.isCompactlySupported h'.isCompactlySupported
  have sum : profileInner α α = profileInner (α ∘ .inl) (α ∘ .inl) + profileInner (α ∘ .inr) (α ∘ .inr) :=
    Fintype.sum_sum_type _
  refine full_and_eq_of_le_inner compact (by rw [norm_prod_sq, h.norm_sq, h'.norm_sq, sum]) ?_
  refine sum.trans_le (.trans (add_le_add ?_ ?_) (inner_add_inner_le ..)) <;> rw [zeta_comap]
  · exact le_inner_restrict (φ := fun p : Γ × Δ => Sum.elim (φ p.1) (ψ p.2)) (h.comap isBalanced_fst) compact
  · exact le_inner_restrict (φ := fun p : Γ × Δ => Sum.elim (φ p.1) (ψ p.2)) (h'.comap isBalanced_snd) compact

end Full

omit [Finite Δ] [Nonempty Δ] in
theorem uniformMod_of_isBalanced {q : ℕ} (h : IsBalanced fun d k => (φ d k : ZMod q)) {D : SampleSpace → Δ}
    (hD : Uniform D) : UniformMod (Pi.basisFun ℤ κ) q (φ ∘ D) := by
  refine ⟨hD.isLocal.comp φ, ?_, ((hD.isLocal.comp φ).comp _).independent_unit⟩
  convert hD.comp h using 1
  funext o k
  simp [coordMod]

omit [Finite Δ] [Nonempty Δ] in
theorem full_of_stacks {p : ℕ} (hp : p.Prime) {n : κ → ℕ} {g : κ → ℝ → ℕ} (stack : ∀ k, IsIndicatorSum p (n k) (g k))
    (h : IsBalanced fun d k => (φ d k : ZMod (p ^ n k))) : Full X (fun k => digits (g k)) φ := by
  classical
  intro D hD
  obtain ⟨Q, rfl⟩ := ResiduePoint.exists_p_eq F hp
  simp only [fun k => digits_eq (stack k).measurable]
  let E (k : κ) (o : SampleSpace) : ZMod (Q.p ^ n k) := φ (D o) k
  have uniform : Uniform (tuple E) := hD.comp h
  set a := fun k => DigitProfile.ofCount _ (stack k).measurable
  have compact (k) : (a k).IsCompactlySupported := (stack k).isCompactlySupported_ofCount
  let x := X.digitPoint a fun o k => φ (D o) k
  have sees (k) : profileInner (fun _ : Unit => a k) (fun _ => a k) ≤ ⟪Q.red x, Q.red (info X (E k))⟫ := by
    let y := X.digitPoint (fun _ : Unit => a k) fun o _ => φ (D o) k
    have one := uniformMod_of_isBalanced (φ := fun d (_ : Unit) => φ d k)
      ((isBalanced_restrict (i := fun _ : Unit => k) (Function.injective_of_subsingleton _)).comp h) hD
    have window := IsWindowSum.mk hp (stack k)
    have reads : Q.red y = Q.red (info X (E k)) := by
      refine (window.reducedDigitPoint_digitPoint (X := X)
        (Φ := ⟨.intCoordinates F Unit, Q, Pi.basisFun ℤ Unit⟩) one).trans (congrArg Q.red (info_congr ?_ ?_)) <;>
        intro o o' <;> simp [coordMod, E, funext_iff]
    have long := (window.hasWindowModulus.hasFullNorm_intCast (X := X) one).norm_sq_eq
    calc _ ≤ ⟪x, y⟫ :=
          profileInner_le_inner_digitPoint compact (isLocal_intVector φ hD) (fun _ => k) rfl rfl long.ge
      _ ≤ _ := by grw [Q.inner_le_inner_red, reads]
  let z := Q.red (info X (tuple E))
  have all : profileInner a a ≤ ⟪Q.red x, z⟫ := by
    grw [show z = _ from Q.red_info_tuple uniform, ← sum_inner_le_inner_coneSum, ← sees]
    simp [profileInner]
  have norm : ‖z‖ ^ 2 = profileInner a a := by
    rw [Q.norm_red, norm_info_sq uniform.isLocal, ← entropy_eq_profileInner hp stack uniform]
  refine (hasFullNorm_and_reduce_eq compact (isLocal_intVector φ hD) ?_).1
  rw [← Q.norm_red]
  linarith [EuclideanCone.dist_sq_eq (Q.red x) z, sq_nonneg (dist (Q.red x) z)]

omit [Finite Δ] [Nonempty Δ] in
theorem full_of_isBalanced {n : κ → ℕ} (fits : ∀ k, Fits (n k) (α k))
    (h : IsBalanced fun d k => (φ d k : ZMod (2 ^ n k))) : Full X α φ := by
  choose g stack under using fun k => (fits k).exists_le
  obtain ⟨c, le⟩ := exists_le_smul_one α
  exact (full_of_stacks Nat.prime_two stack h).of_le_smul (c := c) fun k => under k c (le k)

end FontaineMazurTheory.Heights
