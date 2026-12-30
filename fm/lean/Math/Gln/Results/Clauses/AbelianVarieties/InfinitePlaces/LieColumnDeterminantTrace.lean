import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.ColumnDeterminant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.Central
open Matrix
open scoped ContDiff

section general
variable {Γ H E : Type} [Monoid Γ] [Monoid H] [NormedAddCommGroup E] [NormedSpace ℝ E] (j : Γ →* H) (c : Γ → E) (U : Set E)

def smooth : Submodule ℂ (H → ℂ) where
  carrier := {φ | ∀ g, ∃ Φ : E → ℂ, ContDiffOn ℝ ∞ Φ U ∧ ∀ h, φ (g * j h) = Φ (c h)}
  add_mem' := fun {φ ψ} h₁ h₂ g => by
    obtain ⟨Φ, hΦ, e⟩ := h₁ g
    obtain ⟨Ψ, hΨ, e'⟩ := h₂ g
    exact ⟨fun x => Φ x + Ψ x, hΦ.add hΨ, fun h => by rw [Pi.add_apply, e, e']⟩
  zero_mem' := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  smul_mem' := fun a φ h₁ g => by
    obtain ⟨Φ, hΦ, e⟩ := h₁ g
    exact ⟨fun x => a * Φ x, contDiffOn_const.mul hΦ, fun h => by rw [Pi.smul_apply, e, smul_eq_mul]⟩

def curveDerivative (γ : ℝ → Γ) (φ : H → ℂ) (g : H) : ℂ := deriv (fun t => φ (g * j (γ t))) 0

variable {j c U}

theorem hasDerivAt_along (hU : IsOpen U) (hc : ∀ h, c h ∈ U) {γ : ℝ → Γ} (h0 : γ 0 = 1) {φ : H → ℂ} {g : H} {Φ : E → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (e : ∀ h, φ (g * j h) = Φ (c h)) (h : Γ) {v : E} (hv : HasDerivAt (fun t => c (h * γ t)) v 0) :
    HasDerivAt (fun t => φ (g * j h * j (γ t))) (fderiv ℝ Φ (c h) v) 0 := by
  have h₁ : HasFDerivAt Φ (fderiv ℝ Φ (c h)) (c (h * γ 0)) := by
    rw [h0, mul_one]
    exact ((hΦ.contDiffAt (hU.mem_nhds (hc h))).differentiableAt (by simp)).hasFDerivAt
  have h₂ := h₁.comp_hasDerivAt (0 : ℝ) hv
  have e' : (fun t => φ (g * j h * j (γ t))) = Φ ∘ fun t => c (h * γ t) := funext fun t => by rw [mul_assoc, ← map_mul, e]; rfl
  rwa [e']

theorem isOp_der (hU : IsOpen U) (hc : ∀ h, c h ∈ U) {γ : ℝ → Γ} (h0 : γ 0 = 1) {V : E → E} (hV : ContDiff ℝ ∞ V)
    (hv : ∀ h, HasDerivAt (fun t => c (h * γ t)) (V (c h)) 0) : RestrictsToLinearEnd (smooth j c U) (curveDerivative j γ) := by
  have hd (φ : smooth j c U) (g : H) : DifferentiableAt ℝ (fun t => φ.1 (g * j (γ t))) 0 := by
    obtain ⟨Φ, hΦ, e⟩ := φ.2 g
    simpa using (hasDerivAt_along hU hc h0 hΦ e 1 (hv 1)).differentiableAt
  refine ⟨⟨⟨fun φ => ⟨curveDerivative j γ φ, fun g => ?_⟩, fun φ ψ => Subtype.ext (funext fun g => ?_)⟩, fun a φ => Subtype.ext (funext fun g => ?_)⟩, fun _ => rfl⟩
  · obtain ⟨Φ, hΦ, e⟩ := φ.2 g
    exact ⟨fun x => fderiv ℝ Φ x (V x), (hΦ.fderiv_of_isOpen hU (by simp)).clm_apply hV.contDiffOn, fun h => (hasDerivAt_along hU hc h0 hΦ e h (hv h)).deriv⟩
  · exact deriv_fun_add (hd φ g) (hd ψ g)
  · exact deriv_const_mul a (hd φ g)

end general

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def Tangent (γ : ℝ → GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) : Prop := γ 0 = 1 ∧ ∀ a b, HasDerivAt (fun t => (γ t).val a b) (X a b) 0

set_option backward.isDefEq.respectTransparency false in
theorem tangent_exp (X : Matrix (Fin n) (Fin n) 𝕜) (γ : ℝ → GL (Fin n) 𝕜) (hγ : ∀ t, (γ t).val = NormedSpace.exp ((t : 𝕜) • X)) : Tangent γ X := by
  refine ⟨Units.ext (by rw [hγ]; simp), fun a b => ?_⟩
  have e (t : ℝ) : (t : 𝕜) • X = t • X := (RCLike.real_smul_eq_coe_smul t X).symm
  simp only [hγ, e]
  open scoped Matrix.Norms.Operator in
  have h₁ := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have h₂ := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁
  simpa [Function.comp_def] using h₂

theorem tangent_scalar {u : ℝ → 𝕜ˣ} (h0 : u 0 = 1) {c : 𝕜} (hu : HasDerivAt (fun t => (u t).val) c 0) :
    Tangent (fun t => GeneralLinearGroup.scalar (Fin n) (u t)) (diagonal fun _ => c) := by
  refine ⟨by simp only [h0, map_one], fun a b => ?_⟩
  by_cases h : a = b
  · subst h; simpa [GeneralLinearGroup.coe_scalar] using hu
  · simpa [GeneralLinearGroup.coe_scalar, h] using hasDerivAt_const (0 : ℝ) (0 : 𝕜)

def coord (h : GL (Fin n) 𝕜) : Fin n → Fin n → 𝕜 := h.val
def regular (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Fin n → Fin n → 𝕜) := {x | (Matrix.of x).det ≠ 0}

theorem isOpen_regular : IsOpen (regular n 𝕜) :=
  isOpen_ne_fun (Continuous.matrix_det (A := fun x : Fin n → Fin n → 𝕜 => Matrix.of x) continuous_id) continuous_const

theorem coord_mem (h : GL (Fin n) 𝕜) : coord h ∈ regular n 𝕜 := (GeneralLinearGroup.det h).ne_zero

theorem Tangent.mul {γ : ℝ → GL (Fin n) 𝕜} {X : Matrix (Fin n) (Fin n) 𝕜} (hγ : Tangent γ X) (h : GL (Fin n) 𝕜) :
    HasDerivAt (fun t => coord (h * γ t)) (fun a b => ∑ k, coord h a k * X k b) 0 :=
  hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hγ.2 k b).const_mul (coord h a k)
    exact this

variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)

theorem Tangent.isOp {γ : ℝ → GL (Fin n) 𝕜} {X : Matrix (Fin n) (Fin n) 𝕜} (hγ : Tangent γ X) : RestrictsToLinearEnd (smooth j coord (regular n 𝕜)) (curveDerivative j γ) :=
  isOp_der isOpen_regular coord_mem hγ.1 (V := fun x a b => ∑ k, x a k * X k b) (by fun_prop) hγ.mul

theorem hasDerivAt_scalar {φ : H → ℂ} (hφ : φ ∈ smooth j coord (regular n 𝕜)) (g : H) {c : 𝕜} {γ : Fin n → ℝ → GL (Fin n) 𝕜} (hγ : ∀ b, Tangent (γ b) (single b b c))
    {δ : ℝ → GL (Fin n) 𝕜} (hδ : Tangent δ (diagonal fun _ => c)) : HasDerivAt (fun t => φ (g * j (δ t))) (∑ b, curveDerivative j (γ b) φ g) 0 := by
  obtain ⟨Φ, hΦ, e⟩ := hφ g
  have h (γ X) (hγ : Tangent γ X) : HasDerivAt (fun t => φ (g * j (γ t))) (fderiv ℝ Φ (coord 1) fun a b => X a b) 0 := by
    have := hasDerivAt_along isOpen_regular coord_mem hγ.1 hΦ e 1 (hγ.mul 1)
    simpa [coord, Matrix.one_apply] using this
  have e' : ∑ b, curveDerivative j (γ b) φ g = fderiv ℝ Φ (coord 1) fun a b => (diagonal fun _ => c : Matrix (Fin n) (Fin n) 𝕜) a b := by
    refine (Finset.sum_congr rfl fun b _ => (h _ _ (hγ b)).deriv).trans ?_
    rw [← map_sum]
    congr 1
    funext a b
    simp only [Finset.sum_apply, single_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right hab]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hab (hk.1.symm.trans hk.2)
  rw [e']
  exact h _ _ hδ

def LocalTrace (χ : 𝕜ˣ → ℂ) (s : ℂ) : Prop := ∀ u₁ u₂ : ℝ → 𝕜ˣ, u₁ 0 = 1 → u₂ 0 = 1 → HasDerivAt (fun t => (u₁ t).val) 1 0 → HasDerivAt (fun t => (u₂ t).val) RCLike.I 0 →
  ∃ x y, HasDerivAt (fun t => χ (u₁ t)) x 0 ∧ HasDerivAt (fun t => χ (u₂ t)) y 0 ∧ (x - Complex.I * y) / Module.finrank ℝ 𝕜 = s

theorem local_trace (Γ : Matrix (Fin n) (Fin n) 𝕜 → ℝ → GL (Fin n) 𝕜) (hΓ : ∀ X, Tangent (Γ X) X) (E : Fin n → Fin n → (H → ℂ) → H → ℂ)
    (hE : ∀ a b, E a b = fun f x => (curveDerivative j (Γ (single a b 1)) f x - Complex.I * curveDerivative j (Γ (single a b RCLike.I)) f x) / Module.finrank ℝ 𝕜)
    {φ : H → ℂ} (hφ : φ ∈ smooth j coord (regular n 𝕜)) {g : H} (hg : φ g ≠ 0) {l : Multiset ℂ} (hl : l.card = n)
    (h : ∀ u : ℂ, ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) *
      (List.finRange n).foldr (fun b f x => E (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ g = (l.map (u + ·)).prod * φ g)
    {χ : 𝕜ˣ → ℂ} (hχ : ∀ u, φ (g * j (GeneralLinearGroup.scalar (Fin n) u)) = χ u * φ g) : LocalTrace χ l.sum := by
  intro u₁ u₂ h₁ h₂ d₁ d₂
  have hop (a b) : RestrictsToLinearEnd (smooth j coord (regular n 𝕜)) (E a b) := by
    rw [hE]
    exact ((hΓ _).isOp j).comb ((hΓ _).isOp j) _ _
  have t := trace_of_column hop (fun u b => u + ((n : ℂ) - 1) / 2 - b.val) (fun b => ((n : ℂ) - 1) / 2 - b.val) (fun u b => by ring) (sum_rho n) hφ g hl h
  have k {c : 𝕜} {u : ℝ → 𝕜ˣ} (h0 : u 0 = 1) (d : HasDerivAt (fun t => (u t).val) c 0) :
      HasDerivAt (fun t => χ (u t)) ((∑ b, curveDerivative j (Γ (single b b c)) φ g) / φ g) 0 := by
    have := (hasDerivAt_scalar j hφ g (fun b => hΓ (single b b c)) (tangent_scalar h0 d)).div_const (φ g)
    simpa only [hχ, mul_div_cancel_right₀ _ hg] using this
  refine ⟨_, _, k h₁ d₁, k h₂ d₂, ?_⟩
  simp only [hE, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum] at t
  rw [← mul_div_assoc, ← sub_div, div_right_comm, t, mul_div_cancel_right₀ _ hg]

end MainClauses.AbelianCuspForms.Central
