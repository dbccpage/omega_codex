import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Semistable

noncomputable section

open PeriodRingTheory Filter Topology Matrix FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ j : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {g : GalK ℚ_[ℓ]} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

variable (ℓ Ω) in
structure DeRhamRep where
  n : Type
  [fintype : Fintype n]
  [decEq : DecidableEq n]
  ρ : Gal(Ω/ℚ) →* Matrix n n 𝕜
  admissible : IsAdmissible ρ

attribute [instance] DeRhamRep.fintype DeRhamRep.decEq

def DeRhamRep.character (R : DeRhamRep ℓ Ω) (γ : Gal(Ω/ℚ)) : 𝕜 := (R.ρ γ).trace

variable (ℓ Ω) in
def characters : Submodule 𝕜 (Gal(Ω/ℚ) → 𝕜) := .span 𝕜 (Set.range (DeRhamRep.character (ℓ := ℓ) (Ω := Ω)))

theorem IsAdmissible.mem {n : Type} [Fintype n] [DecidableEq n] {ρ : Gal(Ω/ℚ) →* Matrix n n 𝕜} (h : IsAdmissible ρ) :
    (fun γ => (ρ γ).trace) ∈ characters ℓ Ω := Submodule.subset_span ⟨⟨n, ρ, h⟩, rfl⟩

theorem exists_matrices {k Γ : Type} [Field k] [Group Γ] {τ : Γ → k} (irr : IsIrreducibleTrace ⊤ τ) :
    ∃ (r : ℕ) (ρ : Γ →* Matrix (Fin r) (Fin r) k), Submodule.span k (Set.range ρ) = ⊤ ∧ (fun γ => (ρ γ).trace) = τ := by
  obtain ⟨r, -, ρ, span, eq⟩ := irr.exists_rep
  refine ⟨r, ρ.comp (Subgroup.topEquiv (G := Γ)).symm.toMonoidHom, top_unique (span.ge.trans (Submodule.span_mono ?_)),
    funext fun γ => (eq ⟨γ, trivial⟩).symm⟩
  rintro _ ⟨γ, rfl⟩
  exact ⟨γ.1, rfl⟩

theorem exists_isAdmissible (mem : τ ∈ characters ℓ Ω) (sum : IsSummand ⊤ τ' τ) (irr : IsIrreducibleTrace ⊤ τ') :
    ∃ (r : ℕ) (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) 𝕜), IsAdmissible ρ ∧ Submodule.span 𝕜 (Set.range ρ) = ⊤ ∧ (fun γ => (ρ γ).trace) = τ' := by
  let S γ := (functions ℓ Ω).toSubmodule.comap (LinearMap.funLeft 𝕜 𝕜 fun x : Gal(Ω/ℚ) => γ * x)
  have iff γ f : f ∈ S γ ↔ (fun x => f (γ * x)) ∈ functions ℓ Ω := .rfl
  have all γ : τ ∈ S γ := Submodule.span_le.2 (Set.range_subset_iff.2 fun R => (iff ..).2 (by
    simpa [DeRhamRep.character] using R.admissible.form (traceLinearMap _ 𝕜 𝕜 ∘ₗ .mulLeft _ (R.ρ γ)))) mem
  have all' γ : τ' ∈ S γ := Submodule.span_le.2 (Set.range_subset_iff.2 fun δ => (iff ..).2 (by
    simpa only [iff, mul_assoc] using all (δ * γ))) sum.mem_translates
  obtain ⟨r, ρ, span, rfl⟩ : ∃ (r : ℕ) (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) 𝕜),
      Submodule.span 𝕜 (Set.range ρ) = ⊤ ∧ (fun γ => (ρ γ).trace) = τ' :=
    exists_matrices irr
  have key X : (fun γ => (X * ρ γ).trace) ∈ functions ℓ Ω :=
    (Submodule.span_le (p := (functions ℓ Ω).toSubmodule.comap (.pi fun γ => traceLinearMap _ 𝕜 𝕜 ∘ₗ .mulRight _ (ρ γ)))).2
      (Set.range_subset_iff.2 fun δ => show (fun γ => (ρ δ * ρ γ).trace) ∈ functions ℓ Ω by simpa only [iff, map_mul] using all' δ)
      (span.ge (Submodule.mem_top (x := X)))
  exact ⟨r, ρ, fun a b => by simpa [trace_single_mul] using key (single b a 1), span, rfl⟩

theorem mem_of_isSummand (mem : τ ∈ characters ℓ Ω) (sum : IsSummand ⊤ τ' τ) : τ' ∈ characters ℓ Ω := by
  obtain ⟨d, χ, h, eq⟩ := sum.left.exists_eq_sum
  exact eq ▸ sum_mem fun i _ => have ⟨_, _, a, _, e⟩ := exists_isAdmissible mem ((h i).2.trans sum) (h i).1; e ▸ a.mem

variable [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl ℓ)

def DeRhamRep.frame (R : DeRhamRep ℓ Ω) : Frame (R.ρ.comp (Periods.restrict e)) := (R.admissible.nonempty_frame e).some

theorem exists_combination {S : Type} [Ring S] [Algebra 𝕜 S] [FiniteDimensional 𝕜 S] (s : Gal(Ω/ℚ) →* S)
    (mem : ∀ l : S →ₗ[𝕜] 𝕜, (fun γ => l (s γ)) ∈ functions ℓ Ω) (w : IsWeil j g) :
    ∃ (d : ℕ) (b : Fin d → S) (β : Fin d → 𝔹), ∀ (R : DeRhamRep ℓ Ω) (π : S →ₐ[𝕜] Matrix R.n R.n 𝕜), (∀ γ, π (s γ) = R.ρ γ) →
      (R.frame e).trace j g = ∑ x, (π (b x)).trace • β x := by
  let b := Module.finBasis 𝕜 S
  obtain ⟨F⟩ := IsAdmissible.nonempty_frame (ρ := (Algebra.leftMulMatrix b).toMonoidHom.comp s) e fun x y =>
    mem (entryLinearMap 𝕜 𝕜 x y ∘ₗ (Algebra.leftMulMatrix b).toLinearMap)
  let o : Matrix _ Unit 𝕜 := .of fun x _ => b.repr 1 x
  refine ⟨_, fun x => s (Periods.restrict e g) * b x, fun x => (F.theta j g * up o) x (), fun R π hπ => ?_⟩
  have expand z a c : ∑ x, π (b x) a c * b.repr z x = π z a c := by
    conv_rhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have key : (R.frame e).theta j g = ∑ x, (F.theta j g * up o) x () • up (π (b x)) := Matrix.ext fun a c => by
    let P : Matrix R.n _ 𝕜 := .of fun a x => π (b x) a c
    have := congrArg (· * up o) <| F.natural (R.frame e) w (p := P) fun h => Matrix.ext fun a y => by
      change ∑ x, π (b x) a c * Algebra.leftMulMatrix b (s _) x y = _
      simp only [Algebra.leftMulMatrix_eq_repr_mul, expand]
      rw [map_mul, hπ]; rfl
    have one : P * o = .of fun a _ => (1 : Matrix R.n R.n 𝕜) a c := Matrix.ext fun a _ => (expand 1 a c).trans (by rw [map_one]; rfl)
    simp only [Matrix.mul_assoc, ← up_mul, one] at this
    generalize F.theta j g * up o = β at this
    simpa [mul_apply, up_apply, one_apply, P, Matrix.sum_apply, mul_comm] using congrFun₂ this a ()
  rw [Frame.trace, key, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [Matrix.mul_smul, trace_smul, ← up_mul, map_mul π, hπ, Algebra.smul_def (R := 𝕜), mul_comm (algebraMap _ _ _), AddMonoidHom.map_trace]; rfl

theorem sum_trace_eq_zero {ι : Type} [Fintype ι] (R : ι → DeRhamRep ℓ Ω) (c : ι → 𝕜) (h : ∑ i, c i • (R i).character = 0) (w : IsWeil j g) :
    ∑ i, c i • ((R i).frame e).trace j g = 0 := by
  classical
  let A := ∀ i, Matrix (R i).n (R i).n 𝕜
  let ρ : Gal(Ω/ℚ) →* A := Pi.monoidHom fun i => (R i).ρ
  let S := Algebra.adjoin 𝕜 (MonoidHom.mrange ρ : Set A)
  obtain ⟨d, b, β, eq⟩ := exists_combination (S := S) e (ρ.codRestrict S fun γ => Algebra.subset_adjoin ⟨γ, rfl⟩) (fun l => by
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := S.toSubmodule) (V' := 𝕜) l
    have each i := (R i).admissible.form (L ∘ₗ LinearMap.single 𝕜 (fun i => Matrix (R i).n (R i).n 𝕜) i)
    convert (functions ℓ Ω).sum_mem (t := .univ) fun i _ => each i with γ
    simp only [Finset.sum_apply, LinearMap.comp_apply, ← map_sum]
    exact (LinearMap.congr_fun hL _).symm.trans (congrArg L (Finset.univ_sum_single (ρ γ)).symm)) w
  have zero : S.toSubmodule ≤ LinearMap.ker (∑ i, c i • traceLinearMap _ 𝕜 𝕜 ∘ₗ .proj i : A →ₗ[𝕜] 𝕜) := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    have := congrFun h γ
    rw [Finset.sum_apply] at this
    exact (LinearMap.sum_apply ..).trans this
  simp only [fun i => eq (R i) ((Pi.evalAlgHom 𝕜 _ i).comp S.val) fun _ => rfl, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have := zero (b x).2
  rw [LinearMap.mem_ker, LinearMap.sum_apply] at this
  rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _

theorem exists_localTrace (j : ℕ) (g : GalK ℚ_[ℓ]) : ∃ θ : (Gal(Ω/ℚ) → 𝕜) →ₗ[𝕜] 𝕜, IsWeil j g →
    ∀ R : DeRhamRep ℓ Ω, θ R.character = value ℓ ((R.frame e).trace j g) := by
  by_cases w : IsWeil j g
  swap; · exact ⟨0, (w · |>.elim)⟩
  obtain ⟨θ, eq⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (Finsupp.linearCombination 𝕜 (DeRhamRep.character (ℓ := ℓ) (Ω := Ω)))).ge <|
    (Submodule.mem_dualAnnihilator (value ℓ ∘ₗ Finsupp.linearCombination 𝕜 fun R : DeRhamRep ℓ Ω => (R.frame e).trace j g)).2 fun c zero => by
      rw [LinearMap.mem_ker] at zero
      rw [LinearMap.comp_apply]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort, ← c.support.equivFin.symm.sum_comp] at zero ⊢
      rw [sum_trace_eq_zero e _ _ zero w, map_zero]
  exact ⟨θ, fun _ R => by simpa using LinearMap.congr_fun eq (Finsupp.single R 1)⟩

def localTrace (j : ℕ) (g : GalK ℚ_[ℓ]) : (Gal(Ω/ℚ) → 𝕜) →ₗ[𝕜] 𝕜 := (exists_localTrace e j g).choose

variable {e} in
theorem IsAdmissible.localTrace_eq {n : Type} [Fintype n] [DecidableEq n] {ρ : Gal(Ω/ℚ) →* Matrix n n 𝕜} (h : IsAdmissible ρ)
    (F : Frame (ρ.comp (Periods.restrict e))) (w : IsWeil j g) : localTrace e j g (fun γ => (ρ γ).trace) = value ℓ (F.trace j g) :=
  ((exists_localTrace e j g).choose_spec w ⟨n, ρ, h⟩).trans <| congrArg
    (fun X : Matrix n n 𝔹 => value ℓ (up (ρ (Periods.restrict e g)) * X).trace) (F.theta_eq (DeRhamRep.frame e ⟨n, ρ, h⟩) w)

theorem localTrace_mul (a : τ ∈ characters ℓ Ω) (b : τ' ∈ characters ℓ Ω) :
    τ * τ' ∈ characters ℓ Ω ∧ ∀ j g, IsWeil j g → localTrace e j g (τ * τ') = localTrace e j g τ * localTrace e j g τ' := by
  induction a, b using Submodule.span_induction₂ with
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ a b | add_right _ _ _ _ _ _ a b =>
    simp only [add_mul, mul_add, map_add]; exact ⟨add_mem a.1 b.1, fun j g w => by rw [a.2 j g w, b.2 j g w]⟩
  | smul_left _ _ _ _ _ a | smul_right _ _ _ _ _ a =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul]; exact ⟨Submodule.smul_mem _ _ a.1, fun j g w => by rw [a.2 j g w]⟩
  | mem_mem _ _ a b =>
    obtain ⟨R, rfl⟩ := a
    obtain ⟨S, rfl⟩ := b
    have h := R.admissible.kron S.admissible
    obtain ⟨F⟩ := h.nonempty_frame e
    rw [show R.character * S.character = fun γ => (kron R.ρ S.ρ γ).trace from funext fun _ => (trace_kronecker ..).symm]
    refine ⟨h.mem, fun j g w => ?_⟩
    unfold DeRhamRep.character
    rw [h.localTrace_eq F w, R.admissible.localTrace_eq (R.frame e) w, S.admissible.localTrace_eq (S.frame e) w,
      ← value_mul (Frame.trace_mem ..) (Frame.trace_mem ..)]
    exact congrArg _ ((R.frame e).trace_tensor (S.frame e) F w)

end FontaineMazurTheory.Local.Parameters.AtEll
