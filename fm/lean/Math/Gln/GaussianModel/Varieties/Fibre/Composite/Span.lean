import Gln.GaussianModel.Varieties.Fibre.Composite.CubicSquare

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter RamanujanBound Contract GaussianCohomology GaussianFoundations.Laurent Weil CategoryTheory MonoidalCategory

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Module.Flat A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  [IsHard (lin R)] [AlgClosed R] (Z : Variety A) [Embedded Z E.S] [Jets.Base Z] (γ : Germs F R) (X X' : Obj)

variable {X X'} in
theorem compose_span {T : Theory ℂ Obj} (b) (ℓ : Module.Dual ℂ (T.A (X ⊗ X'))) {s t u v} (m : u ∈ Submodule.span ℂ s) (n : v ∈ Submodule.span ℂ t)
    (h : ∀ u ∈ s, ∀ v ∈ t, ℓ (compose T (E := E) b u v) = 0) : ℓ (compose T b u v) = 0 := by
  induction m, n using Submodule.span_induction₂ <;> simp_all [compose, mul_add, add_mul]

variable {X X'} in
theorem real_compose (b u v) : (scaledCurve γ).real (compose (scaled γ) (X := X) (X' := X') (E := E) b u v) =
    compose (super γ).toTheory ((scaledCurve γ).real b) ((scaledCurve γ).real u) ((scaledCurve γ).real v) := by simp [compose, Theory.Curve.real_int]

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] [X.Moving] [X'.Moving] [Nonempty X.S.ι]

structure Link where
  {tw : ℕ → ℤ}
  {c : ℕ}
  B : Chain Z 1 tw c
  {α β : Type}
  [left : Fintype α]
  [right : Fintype β]
  ψ : Problem (X ⊗ E).S F α
  φ : Problem (E ⊗ X').S F β
  countable : ψ.Countable ∧ φ.Countable
  cycle : γ.IsCycle ψ ∧ γ.IsCycle φ

attribute [instance] Link.left Link.right

section
variable {Z γ X X'} (L : Link Z γ X X') (d : ℕ)

abbrev Link.comp (ψ : Problem (X ⊗ E).S F L.α) := L.B.comp (S := X.S) (S' := X'.S) d d (ψ.map Marked.evens) (L.φ.map Marked.odds)

variable (γ) in
def constant (x : ClassSpace (E ⊗ E).var R) : Λ (E ⊗ E).var γ := γ.limCl fun _ => x

omit [IsHard (lin F)] [AlgClosed F] [γ.HasModels] in
theorem lim_constant (x) : γ.LimCl (fun _ => x) (constant γ x) :=
  have l := Λ.lim_const (X := (E ⊗ E).var) γ (by rintro (_ | _) <;> rfl) x; (congrArg _ l.limCl_eq).mpr l

def Link.kernel : Λ (E ⊗ E).var γ := twist γ d (constant γ (chainClass R E.var L.B))

theorem Link.eventually_cl : ∀ᶠ d in atTop, γ.IsCycle (L.comp d L.ψ) ∧
    γ.cl (X ⊗ X').var (L.comp d L.ψ) = compose (scaled γ) (X := X) (X' := X') (E := E) (L.kernel d) (γ.cl (X ⊗ E).var L.ψ) (γ.cl (E ⊗ X').var L.φ) :=
  have ⟨a, h⟩ := L.cycle.1.exists_nat
  (eventually_cl_comp γ (X := X) L.B (lim_constant _) L.cycle.2 a).mono fun _ k => k (a₀ := fun _ => a) fun b l => h b (Sum.rec (l <| .inl ·) (l <| .inr ·))

end

theorem exists_links : ∃ (J : Type) (_ : Fintype J) (L : J → Link Z γ X X'), ∀ᶠ d in atTop, Submodule.span ℝ (.range fun j => γ.cl (X ⊗ X').var ((L j).comp d (L j).ψ)) = ⊤ := by
  choose _ _ B shows using fun p : Fin 2 => exists_shows (A := A) Z γ p p.is_le
  obtain ⟨⟨s, a, _, _, ψ, c, x, p⟩, t, b, _, _, φ, c', y, q⟩ := And.intro (exists_cycles γ (X ⊗ E).var) (exists_cycles γ (E ⊗ X').var)
  let L (j : Fin 2 × s × t) : Link Z γ X X' := ⟨B j.1, ψ j.2.1, φ j.2.2, ⟨c _, c' _⟩, x _, y _⟩
  refine ⟨_, inferInstance, L, (eventually_all.2 fun j => (L j).eventually_cl).mono fun d h => Submodule.dualAnnihilator_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun ℓ z => ?_)⟩
  let k (p) := twist γ d (constant γ (chainClass R E.var (B p)))
  have sees (p : Fin 2) : Sees (toA γ (E ⊗ E) (k p)) p := by
    obtain ⟨_, m, h⟩ := (shows p).twist ((E ⊗ E).e.degree fun _ => d)
    have n := (γ.limCl_line (E ⊗ E).var (Sum.elim (fun _ => (d : ℝ)) fun _ => d)).mul (lim_constant (γ := γ) (chainClass R E.var (B p)))
    refine (congrArg (fun x => Sees (toA γ (E ⊗ E) x) p) (m.unique n fun i => ?_)).mp h
    rw [← ClassSpace.twist_eq_mul]
    exact congrArg (ClassSpace.twist · _) (congrArg _ (funext (by rintro (k | k) <;> exact (show (d : ℤ) = ⌈(d : ℝ) * (1 : ℕ)⌉ by simp))))
  have zero (i) : ∀ u v, ℓ (compose (scaled γ) (X := X) (X' := X') (E := E) (k i) u v) = 0 := by
    obtain ⟨f, eq⟩ : ∃ f : Λ (X ⊗ E).var γ →ₗ[ℝ] Λ (E ⊗ X').var γ →ₗ[ℝ] Λ (X ⊗ X').var γ, ∀ u v, compose (scaled γ) (X := X) (X' := X') (E := E) (k i) u v = f u v :=
      (show ∀ (T : Theory ℝ Obj) b, ∃ f : T.A (X ⊗ E) →ₗ[ℝ] T.A (E ⊗ X') →ₗ[ℝ] _, ∀ u v, compose T b u v = f u v from fun T b =>
        ⟨((LinearMap.mul ℝ _).compl₁₂ (.mulLeft ℝ _ ∘ₗ (T.pull _).toLinearMap) (T.pull _).toLinearMap).compr₂ T.int, fun _ _ => rfl⟩) (scaled γ) _
    have : f.compr₂ ℓ = 0 := LinearMap.ext_on a fun u m => LinearMap.ext_on b fun v n => (Submodule.mem_dualAnnihilator _).1 z _
      (Submodule.subset_span ⟨(i, ⟨u, m⟩, ⟨v, n⟩), (h _).2.trans ((eq ..).trans congr(f $(p ⟨u, m⟩) $(q ⟨v, n⟩)))⟩)
    exact fun u v => (congrArg ℓ (eq u v)).trans congr($this u v)
  have one {W : Obj} (x : (scaled γ).A W) : (scaledCurve γ).real x = (1 : ℂ) ⊗ₜ[ℝ] x := by simp [Theory.Curve.real, Theory.parts]; rfl
  let M : Module.Dual ℂ ((super γ).A (X ⊗ X')) := ℓ.baseChange ℂ
  have real (x : (scaled γ).A (X ⊗ X')) : M ((scaledCurve γ).real x) = ℓ x := (congrArg M (one x)).trans ((Module.Dual.baseChange_apply_tmul ℂ ℓ 1 x).trans (by simp))
  have all {W : Obj} (x : (super γ).A W) : x ∈ Submodule.span ℂ (.range (scaledCurve γ).real) := TensorProduct.inductionOn x
    (fun c x => Set.mem_of_eq_of_mem (TensorProduct.tmul_eq_smul_one_tmul c x) (Submodule.smul_mem _ c (Submodule.subset_span ⟨x, one x⟩))) fun _ _ => Submodule.add_mem _
  refine LinearMap.ext fun x => Complex.ofReal_injective ((real x).symm.trans (eq_zero_of_sees (b := fun p => (scaledCurve γ).real (X := E ⊗ E) (k (.ofNat 2 p)))
    (fun | 0, _ => sees 0 | 1, _ => sees 1) M (fun p _ u v => compose_span _ M (all u) (all v) ?_) _))
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact (congrArg M (real_compose ..)).symm.trans ((real _).trans (congrArg _ (zero _ u v)))

end GaussianVarieties.Fibre.Generic
