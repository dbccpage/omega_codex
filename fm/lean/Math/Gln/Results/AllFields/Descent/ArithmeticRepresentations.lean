import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisRepresentations

set_option autoImplicit false

open NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open AutomorphicRepresentationsGL (plE)
open Field.Galois (absNorm_plE mem_plE)
open Model (IsTransport comp_symm)
open GeneralLinearForms.MainStatements₂ (GaloisRep HasPolynomial)

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {σ : K ≃+* F}

theorem forall_frobenius {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra F Ω'] {θ : Gal(Ω/K) ≃* Gal(Ω'/F)} (t : Field.Galois.Along σ θ)
    (A : Gal(Ω'/F) → Prop) (v : HeightOneSpectrum (𝓞 F)) :
    (∀ 𝔓 : Ideal (𝓞 Ω'), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(Ω'/F), (∀ x, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → A g⁻¹) ↔
    ∀ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal → 𝔔.LiesOver (plE σ v).asIdeal → ∀ g : Gal(Ω/K), (∀ y, g • y - y ^ Ideal.absNorm (plE σ v).asIdeal ∈ 𝔔) → A (θ g⁻¹) :=
  t.forall_primes v fun _ _ p => θ.surjective.forall.trans (forall_congr' fun g => by rw [absNorm_plE, map_inv, p g])

variable {θ : Gal(AlgebraicClosure K/K) ≃* Gal(AlgebraicClosure F/F)} {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Galois F (PadicAlgCl ℓ) r}

omit [NumberField K] [NumberField F] in
variable (θ) in
theorem exists_comp (τ : Galois K (PadicAlgCl ℓ) r) : ∃ ρ : Galois F (PadicAlgCl ℓ) r, ρ.comp θ.toMonoidHom = τ := ⟨_, comp_symm (θ := θ.symm)⟩

variable (t : IsTransport σ θ)
include t

omit [NumberField K] [NumberField F] in
theorem isDeRham_comp (h : FontaineMazurTheory.IsDeRham ρ) : FontaineMazurTheory.IsDeRham (ρ.comp θ.toMonoidHom) := fun e => by
  obtain ⟨J, -, c⟩ := t
  refine top_unique ((h (e.comp J.symm.toRingHom)).ge.trans (Submodule.span_mono fun d hd g s φ a b => hd g (θ s) φ (fun x => ?_) b))
  obtain ⟨x, rfl⟩ := J.surjective x
  show e (J.symm _) = g (e (J.symm _))
  rw [c, J.symm_apply_apply, J.symm_apply_apply, a]

theorem IsArithmetic.of_comp {w} : IsArithmetic (ρ.comp θ.toMonoidHom) w → IsArithmetic ρ w := fun ⟨E, _, _, j, S, P, a, b, c⟩ => by
  have out {v} (h : v ∉ S.map (plE σ).symm.toEmbedding) : plE σ v ∉ S := mt Finset.mem_map_equiv.2 h
  refine ⟨E, _, ‹_›, j, _, fun v => P (plE σ v), fun v h 𝔓 m o => ⟨?_, ?_⟩, fun v h => b _ (out h), fun v h => absNorm_plE σ v ▸ c _ (out h)⟩
  · exact (Field.Galois.Along.forall_primes t v fun _ _ p => p.forall_inertia (· = 1)).2 (fun 𝔔 x y => (a _ (out h) 𝔔 x y).1) 𝔓 m o
  · exact (forall_frobenius t (fun g => (ρ g).val.charpoly = _) v).2 (fun 𝔔 x y => (a _ (out h) 𝔔 x y).2) 𝔓 m o

theorem IsArithmetic.comp {w} (h : IsArithmetic ρ w) : IsArithmetic (ρ.comp θ.toMonoidHom) w := .of_comp t.symm (by rwa [comp_symm])

theorem HasArithmeticTwist.comp {w m} : HasArithmeticTwist ρ w m → HasArithmeticTwist (ρ.comp θ.toMonoidHom) w m := fun ⟨u, _, s, e, a⟩ =>
  ⟨u, _, s, fun g => (e (θ g)).trans (congrArg (fun x : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) x ^ (-(m : ℤ)) • (ρ (θ g)).val)
    (Field.Galois.Along.cyclotomic t g)), a.comp t⟩

theorem hasArithmeticTwist_iff {w m} : HasArithmeticTwist ρ w m ↔ HasArithmeticTwist (ρ.comp θ.toMonoidHom) w m :=
  ⟨.comp t, fun h => comp_symm (θ := θ) (ρ := ρ) ▸ h.comp t.symm⟩

theorem exists_prime {v : HeightOneSpectrum (𝓞 F)} {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} (_ : 𝔓.IsPrime) (o : 𝔓.LiesOver v.asIdeal) :
    ∃ 𝔔 : Ideal (𝓞 (AlgebraicClosure K)), 𝔔.IsPrime ∧ 𝔔.LiesOver (plE σ v).asIdeal ∧ Field.Galois.Paired θ 𝔓 𝔔 :=
  have := v.isMaximal
  (Field.Galois.Along.prime t (mem_plE σ v) (.of_liesOver_isMaximal 𝔓 v.asIdeal) o).imp fun _ h => ⟨h.1.isPrime, h.2⟩

theorem unramified_of_comp {E : Type} [Field E] {n : ℕ} {V : _ → GL (Fin n) E} {V'} (e : ∀ g, V (θ g) = V' g)
    (h : ∀ᶠ v in cofinite, ∃ f, HasPolynomial (K := K) V' v f) : ∀ᶠ v in cofinite, ∃ f, HasPolynomial (K := F) V v f :=
  ((plE σ).injective.tendsto_cofinite.eventually h).mono fun v ⟨f, a⟩ => ⟨f, fun 𝔓 m o => θ.surjective.forall.2 fun g => by
    obtain ⟨𝔔, m', o', p⟩ := exists_prime t m o
    rw [e, p g, ← absNorm_plE σ]
    exact ⟨fun i => (a 𝔔 m' o' g).1 ((p.inertia g).1 i), (a 𝔔 m' o' g).2⟩⟩

theorem arithmetic_of_comp {τ : GaloisRep F (PadicAlgCl ℓ) r} {τ' : GaloisRep K (PadicAlgCl ℓ) r} (e : ∀ g, τ (θ g) = τ' g) :
    GeneralLinearForms.MainStatements₂.Arithmetic τ' → GeneralLinearForms.MainStatements₂.Arithmetic τ := fun ⟨u, m, n, V, ⟨a, b, c⟩, d, s, sum⟩ => by
  refine ⟨unramified_of_comp t e u, m, n, V.comp ⟨θ.symm.toMonoidHom, t.symm.continuous⟩,
    ⟨unramified_of_comp t (fun g => congrArg V (θ.symm_apply_apply g)) a, b, ((plE σ).injective.tendsto_cofinite.eventually c).mono fun v h g ⟨𝔓, x, y, f⟩ => ?_⟩,
    d, s.comp θ.symm.toMonoidHom, fun g => (sum (θ.symm g)).trans (by rw [← e, θ.apply_symm_apply]; rfl)⟩
  obtain ⟨𝔔, x', y', p⟩ := exists_prime t x y
  rw [← absNorm_plE σ] at f ⊢
  exact h (θ.symm g) ⟨𝔔, x', y', (p _ _).1 (by rwa [θ.apply_symm_apply])⟩

theorem arithmetic_iff (c : Continuous ρ) :
    GeneralLinearForms.MainStatements₂.Arithmetic (K := F) ⟨ρ, c⟩ ↔ GeneralLinearForms.MainStatements₂.Arithmetic (K := K) ⟨ρ.comp θ.toMonoidHom, c.comp t.continuous⟩ :=
  ⟨arithmetic_of_comp t.symm fun g => congrArg ρ (θ.apply_symm_apply g), arithmetic_of_comp t fun _ => rfl⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
