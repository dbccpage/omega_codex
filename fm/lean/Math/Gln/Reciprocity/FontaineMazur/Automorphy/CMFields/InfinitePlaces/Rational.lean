import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.Infinity
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Rational
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Parameter

open NumberField Filter FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters.Belongs

open Automorphy

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {𝔔 : ∀ p, PrimeAbove Ω p}
  {𝒮 : Set (Parameter 𝔔)} {P Q : Parameter 𝔔} {σ : PadicAlgCl ℓ →+* ℂ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  (h : Belongs σ 𝒮 w τ P) (sys : IsComplete σ 𝒮)

include h sys

theorem same_gamma (k : Belongs σ 𝒮 w τ Q) : P.gamma = Q.gamma := by
  have hP := sys.isBounded h.mem
  have hQ := sys.isBounded k.mem
  have same : P.SameFactors Q := Parameter.sameFactors_of_trace hP hQ <| by
    filter_upwards [h.traces, k.traces] with p a b j φ deg
    rw [a j φ deg, b j φ deg]
  exact same.gamma_eq (sys.exists_equation h.mem).choose_spec (sys.exists_equation k.mem).choose_spec hP hQ fun μ m =>
    (Multiset.mem_add.1 m).elim (Arch.lt_re_of_mem hP.shift_real) (Arch.lt_re_of_mem hQ.shift_real)

variable [Inputs.EllipticCurves] (ar : IsArithmetic bad ⊤ w τ)

include ar

theorem real_shift_eq_zero {a} (mem : a ∈ P.real) : a.2 = 0 := by
  obtain ⟨_, _, gaussian⟩ := Arch.exists_isGaussian Ω ℓ
  obtain ⟨Q, k, half⟩ := Sharp.exists_belongs_gamma sys ar
  obtain ⟨μ, hμ, real⟩ : ∃ μ ∈ a.1.gamma, μ.im = 0 := by rcases a.1 with (_ | _) | _ <;> simp [RealType.gamma]
  obtain ⟨n, -, eq⟩ := half (μ + a.2) (h.same_gamma sys k ▸ Multiset.mem_bind.2 ⟨a, mem, Multiset.mem_map_of_mem _ hμ⟩)
  exact Complex.ext (sys.tempered gaussian ar h a mem) (by simpa [real] using congrArg Complex.im eq.symm)

theorem exists_angle_eq {k : ℤ} (mem : k ∈ P.angles) : ∃ a ≤ w, k = w - 2 * a := by
  obtain ⟨e, c, hc⟩ := Serre.exists_isConj Ω
  obtain ⟨Q, _, _, _, belongs, hodge, -⟩ := Serre.exists_belongs_isHodge sys ar hc
  rw [Serre.Tate.angles_eq sys ar h belongs, Parameter.angles, hodge.angles] at mem
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 mem
  have := hodge.le a ha
  exact ⟨w - a, by omega, by omega⟩

theorem trace_conjugation {e : Ω →+* ℂ} {c : Gal(Ω/ℚ)} (hc : ComplexEmbedding.IsConj e c) :
    σ (τ c) = Complex.I ^ w * (P.real.map (·.1.sign)).sum := by
  obtain ⟨_, _, gaussian⟩ := Arch.exists_isGaussian Ω ℓ
  obtain ⟨Q, _, _, _, k, hodge, eq, -⟩ := Serre.exists_belongs_isHodge sys ar hc
  have sum (R : Arch.Rep) : (R.map (·.1.sign)).sum = (Arch.classOf R 0).2 := by simp [Arch.classOf, Arch.typeClass, Multiset.snd_sum]
  rw [eq, ← hodge.sign, sum, sum, (sys.tempered gaussian ar h).classOf_eq (sys.tempered gaussian ar k) (h.same_gamma sys k)]

end FontaineMazurTheory.Local.Parameters.Belongs
