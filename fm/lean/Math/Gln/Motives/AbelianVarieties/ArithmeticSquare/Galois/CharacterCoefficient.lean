import Mathlib

noncomputable section
namespace Motives.Galois
open Module

section ev
variable {R Γ : Type} [CommRing R] [Group Γ]

def ev (f : Γ → R) : MonoidAlgebra R Γ →ₗ[R] R := (MonoidAlgebra.basis Γ R).constr R f

theorem ev_of (f : Γ → R) (g : Γ) : ev f (MonoidAlgebra.of R Γ g) = f g :=
  (MonoidAlgebra.basis Γ R).constr_basis R f g

@[elab_as_elim] theorem ring_induction {P : MonoidAlgebra R Γ → Prop} (x : MonoidAlgebra R Γ)
    (of : ∀ g, P (MonoidAlgebra.of R Γ g)) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : R) x, P x → P (r • x)) : P x := MonoidAlgebra.induction_on x of add smul

theorem ev_comp {A : Type} [Ring A] [Algebra R A] (ρ : Γ →* A) (f : A →ₗ[R] R) (x) :
    ev (fun g => f (ρ g)) x = f (MonoidAlgebra.lift R A Γ ρ x) := by
  induction x using ring_induction with
  | of g => rw [ev_of, MonoidAlgebra.lift_of]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

theorem ev_hom (χ : Γ →* R) (x) : ev χ x = MonoidAlgebra.lift R R Γ χ x := ev_comp χ .id x

theorem ev_mul (χ : Γ →* R) (x y) : ev χ (x * y) = ev χ x * ev χ y := by simp only [ev_hom, map_mul]

theorem ev_one (χ : Γ →* R) : ev χ 1 = 1 := by simp only [ev_hom, map_one]

theorem ev_comm {f : Γ → R} (h : ∀ σ τ, f (σ * τ) = f (τ * σ)) (x y) : ev f (x * y) = ev f (y * x) := by
  induction x using ring_induction with
  | of g =>
    induction y using ring_induction with
    | of k => rw [← map_mul, ← map_mul, ev_of, ev_of, h]
    | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
    | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hx]
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
  | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hx]

def Coeff (χ : Γ →* R) (f : Γ → R) (γ : R) : Prop :=
  ∃ μ, ev χ μ = 1 ∧ ∀ x, ev f (x * μ) = γ * ev χ x

theorem Coeff.add {χ : Γ →* R} {f g : Γ → R} {a b : R} (hf : Coeff χ f a) (hg : Coeff χ g b)
    (h : ∀ σ τ, f (σ * τ) = f (τ * σ)) : Coeff χ (f + g) (a + b) := by
  obtain ⟨μ, h1, hμ⟩ := hf
  obtain ⟨ν, h2, hν⟩ := hg
  refine ⟨μ * ν, by rw [ev_mul, h1, h2, mul_one], fun x => ?_⟩
  rw [show ev (f + g) = ev f + ev g from map_add _ _ _, LinearMap.add_apply, ← mul_assoc, hν,
    ev_comm h, ← mul_assoc, hμ, ev_mul, ev_mul, h1, h2]
  ring

end ev

variable {K Γ V : Type} [Field K] [Group Γ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (χ : Γ →* K) (ρ : Representation K Γ V)

def part : Submodule K V := ⨅ σ, Module.End.eigenspace (ρ σ) (χ σ)

omit [FiniteDimensional K V] in
theorem mem_part {v : V} : v ∈ part χ ρ ↔ ∀ x, ρ.asAlgebraHom x v = ev χ x • v := by
  simp only [part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  refine ⟨fun h x => ?_, fun h σ => by rw [← ev_of χ, ← h, ρ.asAlgebraHom_of]⟩
  induction x using ring_induction with
  | of g => rw [ev_of, ρ.asAlgebraHom_of, h]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_assoc]

omit [FiniteDimensional K V] in
theorem exists_into_part (h : ρ.IsSemisimpleRepresentation) (v : V) :
    ∃ μ, ev χ μ = 1 ∧ ρ.asAlgebraHom μ v ∈ part χ ρ := by
  let U : Subrepresentation ρ :=
    { toSubmodule := (LinearMap.ker (ev χ)).map (LinearMap.applyₗ v ∘ₗ ρ.asAlgebraHom.toLinearMap)
      apply_mem_toSubmodule := by
        rintro g _ ⟨x, hx, rfl⟩
        refine ⟨MonoidAlgebra.of K Γ g * x, ?_, by simp⟩
        change ev χ _ = 0
        rw [ev_mul, show ev χ x = 0 from hx, mul_zero] }
  obtain ⟨U', hU⟩ := exists_isCompl U
  have h1 : U.toSubmodule ⊔ U'.toSubmodule = ⊤ := congr($(hU.sup_eq_top).toSubmodule)
  have h2 : U.toSubmodule ⊓ U'.toSubmodule = ⊥ := congr($(hU.inf_eq_bot).toSubmodule)
  obtain ⟨_, ⟨x, hx, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 (h1 ▸ Submodule.mem_top (x := v))
  have e1 : ev χ (1 - x) = 1 := by rw [map_sub, ev_one, show ev χ x = 0 from hx, sub_zero]
  have e2 : ρ.asAlgebraHom (1 - x) v = w := by
    rw [map_sub, map_one, LinearMap.sub_apply, sub_eq_iff_eq_add']
    exact e.symm
  refine ⟨1 - x, e1, ?_⟩
  generalize 1 - x = μ at e1 e2
  simp only [part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, e2]
  intro σ
  rw [← sub_eq_zero, ← Submodule.mem_bot K, ← h2]
  refine ⟨⟨MonoidAlgebra.of K Γ σ * μ - χ σ • μ, ?_, by simp [e2]⟩,
    U'.toSubmodule.sub_mem (U'.apply_mem_toSubmodule σ hw) (U'.toSubmodule.smul_mem _ hw)⟩
  change ev χ _ = 0
  rw [map_sub, ev_mul, ev_of, map_smul, smul_eq_mul, sub_self]

theorem exists_isProj (h : ρ.IsSemisimpleRepresentation) :
    ∃ μ, ev χ μ = 1 ∧ LinearMap.IsProj (part χ ρ) (ρ.asAlgebraHom μ) := by
  classical
  have key (s : Finset V) : ∃ μ, ev χ μ = 1 ∧ ∀ v ∈ s, ρ.asAlgebraHom μ v ∈ part χ ρ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, ev_one χ, by simp⟩
    | insert v s _ ih =>
      obtain ⟨μ, h1, hμ⟩ := ih
      obtain ⟨ν, h2, hν⟩ := exists_into_part χ ρ h (ρ.asAlgebraHom μ v)
      refine ⟨ν * μ, by rw [ev_mul, h1, h2, mul_one], ?_⟩
      simp only [Finset.forall_mem_insert, map_mul, Module.End.mul_apply]
      exact ⟨hν, fun w hw => by rw [(mem_part χ ρ).1 (hμ w hw), h2, one_smul]; exact hμ w hw⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := V)
  obtain ⟨μ, h1, hμ⟩ := key s
  have : ⊤ ≤ (part χ ρ).comap (ρ.asAlgebraHom μ) := hs ▸ Submodule.span_le.2 hμ
  exact ⟨μ, h1, fun v => this Submodule.mem_top, fun v hv => by rw [(mem_part χ ρ).1 hv, h1, one_smul]⟩

omit [FiniteDimensional K V] in
theorem coeff_of_isProj {μ} (h1 : ev χ μ = 1) (hμ : LinearMap.IsProj (part χ ρ) (ρ.asAlgebraHom μ))
    (f : End K V →ₗ[K] K) : Coeff χ (fun σ => f (ρ σ)) (f (ρ.asAlgebraHom μ)) := by
  refine ⟨μ, h1, fun x => ?_⟩
  have : ρ.asAlgebraHom (x * μ) = ev χ x • ρ.asAlgebraHom μ := by
    ext v
    rw [map_mul]
    exact (mem_part χ ρ).1 (hμ.map_mem v) x
  rw [ev_comp ρ f, ← ρ.asAlgebraHom_def, this, map_smul, smul_eq_mul, mul_comm]

theorem coeff_semisimple (h : ρ.IsSemisimpleRepresentation) (f : End K V →ₗ[K] K) {e : End K V}
    (he : LinearMap.IsProj (part χ ρ) e) (hc : ∀ σ, e * ρ σ = ρ σ * e) :
    Coeff χ (fun σ => f (ρ σ)) (f e) := by
  obtain ⟨μ, h1, hμ⟩ := exists_isProj χ ρ h
  have hx (x) : Commute e (ρ.asAlgebraHom x) := by
    induction x using ring_induction with
    | of g => rw [ρ.asAlgebraHom_of]; exact hc g
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | smul r x hx => rw [map_smul]; exact hx.smul_right r
  have : e = ρ.asAlgebraHom μ := by
    ext v
    rw [← hμ.map_id _ (he.map_mem v), ← he.map_id _ (hμ.map_mem v)]
    exact congr($((hx μ).eq.symm) v)
  exact this ▸ coeff_of_isProj χ ρ h1 hμ f

theorem coeff_trace_semisimple (h : ρ.IsSemisimpleRepresentation) :
    Coeff χ (fun σ => LinearMap.trace K V (ρ σ)) (finrank K (part χ ρ)) := by
  obtain ⟨μ, h1, hμ⟩ := exists_isProj χ ρ h
  exact hμ.trace ▸ coeff_of_isProj χ ρ h1 hμ _

theorem trace_eq_add (U : Submodule K V) (f : End K V) (h : U ≤ U.comap f) :
    LinearMap.trace K V f = LinearMap.trace K U (f.restrict h) + LinearMap.trace K _ (U.mapQ U f h) := by
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hπ' (u : U) : π u = u := congr($hπ u)
  let s : V ⧸ U →ₗ[K] V := U.liftQ (.id - U.subtype ∘ₗ π) fun u hu => by simp [hπ' ⟨u, hu⟩]
  have : f = (f ∘ₗ U.subtype) ∘ₗ π + (f ∘ₗ s) ∘ₗ U.mkQ := by ext v; simp [s]
  conv_lhs => rw [this]
  rw [map_add, LinearMap.trace_comp_comm' π, LinearMap.trace_comp_comm' U.mkQ]
  congr 2
  · ext1 u
    exact hπ' ⟨f u, h u.2⟩
  · ext v
    have : f (π v) ∈ U := h (π v).2
    simpa [s] using this

theorem coeff_trace : ∃ m : ℕ, Coeff χ (fun σ => LinearMap.trace K V (ρ σ)) m ∧
    (ρ.IsSemisimpleRepresentation → m = finrank K (part χ ρ)) := by
  induction hn : finrank K V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  by_cases h : ρ.IsSemisimpleRepresentation
  · exact ⟨_, coeff_trace_semisimple χ ρ h, fun _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Subrepresentation ρ, ∀ U', ¬ IsCompl U U' := by
    by_contra! c
    exact h ⟨c⟩
  have h0 : U.toSubmodule ≠ ⊥ := fun e =>
    hU ⊤ ((Subrepresentation.toSubmodule_injective e : U = ⊥) ▸ isCompl_bot_top)
  have h1 : U.toSubmodule ≠ ⊤ := fun e =>
    hU ⊥ ((Subrepresentation.toSubmodule_injective e : U = ⊤) ▸ isCompl_top_bot)
  have inv (g) : U.toSubmodule ≤ U.toSubmodule.comap (ρ g) := U.apply_mem_toSubmodule g
  obtain ⟨a, ha, -⟩ := ih _ (hn ▸ Submodule.finrank_lt h1) (ρ.subrepresentation _ inv) rfl
  obtain ⟨b, hb, -⟩ := ih (finrank K (V ⧸ U.toSubmodule)) (by
    have := U.toSubmodule.finrank_quotient_add_finrank
    have := Submodule.finrank_eq_zero.not.2 h0
    omega) (ρ.quotient _ inv) rfl
  refine ⟨a + b, ?_, fun c => (h c).elim⟩
  convert ha.add hb (fun σ τ => by simp only [map_mul]; exact LinearMap.trace_mul_comm ..) using 1
  · ext σ
    exact trace_eq_add _ _ (inv σ)
  · exact Nat.cast_add a b

end Motives.Galois
