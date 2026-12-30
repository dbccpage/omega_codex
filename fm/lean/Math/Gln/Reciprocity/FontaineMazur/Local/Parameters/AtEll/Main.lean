import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Examples
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodSpace
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Purity
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Transport
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.TraceHypotheses

noncomputable section

open Matrix FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

open AtEll

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {p : Nat.Primes}
  {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}

local notation "𝕜" => PadicAlgCl ℓ

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem AtEll.isAdmissible_of_coefficientsIn (cont : Continuous ρ) (h : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ) :
    IsAdmissible ((Units.coeHom _).comp ρ) := fun i j => by
  replace cont : Continuous fun g => (ρ g).val := Units.continuous_val.comp cont
  obtain ⟨E, _, mem⟩ : ∃ E : Submodule ℚ_[ℓ] 𝕜, FiniteDimensional ℚ_[ℓ] E ∧ ∀ g, (ρ g).val i j ∈ E :=
    have ⟨E, fin, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ cont
    ⟨E.toSubalgebra.toSubmodule, fin, fun g => mem g i j⟩
  let b := Module.finBasis ℚ_[ℓ] E
  refine mem_functions_iff.2 ⟨_, fun x => b x, fun x g => b.coord x ⟨_, mem g⟩, fun x =>
    ⟨(b.coord x).continuous_of_finiteDimensional.comp ((cont.matrix_elem i j).subtype_mk _), DeRham.Kummer.mem_deRham.2 fun e => ?_⟩,
    fun g => (congrArg E.subtype (b.sum_repr ⟨_, mem g⟩)).symm.trans (map_sum ..)⟩
  obtain ⟨l, hl⟩ := (b.coord x).exists_extend
  obtain ⟨F, m, eq⟩ := h e (l ∘ₗ .proj i) (Pi.single j 1)
  rw [DeRham.Kummer.mem_admissibleAlong]
  convert m with g
  rw [← eq g _ (DeRham.Kummer.decomposition_apply e g), mulVec_single_one]
  exact congrArg _ (LinearMap.congr_fun hl ⟨_, mem _⟩).symm

variable [IsAlgClosed Ω] [Inputs.EllipticCurves]

def AtEll.Embedding.functor {𝔓 : PrimeAbove Ω p} (E : Embedding ℓ 𝔓) (σ : 𝕜 →+* ℂ) : LocalFunctor σ 𝔓 where
  domain := characters ℓ Ω
  trace τ j φ := localTrace E.e j (E.lift φ) τ
  add a b m := ⟨mem_of_isSummand m ⟨a, by rwa [add_sub_cancel_left]⟩, fun _ _ _ _ => map_add ..⟩
  mul a b := (localTrace_mul E.e a b).imp_right fun h _ _ _ deg => h _ _ (E.isWeil deg)
  permutation H isOpen := (localTrace_fixedCount E.e isOpen).imp_right fun h _ _ _ deg => by rw [h _ _ (E.isWeil deg), E.restrict_lift]
  tate := by
    obtain ⟨ρ, c, curve, kummer, form⟩ := Periods.exists_split_tateCurve ℓ E.e
    rw [E.eq]
    exact ⟨ρ, curve, (localTrace_kummer E.e curve.continuous kummer form).imp_right fun h _ _ _ deg => h _ _ (E.isWeil deg)⟩
  transport ar irr m := by
    obtain ⟨r, ρ, a, span, rfl⟩ := exists_isAdmissible m ar.isTrace.isSummand irr
    obtain ⟨F⟩ := a.nonempty_frame E.e
    obtain ⟨B⟩ := F.nonempty_basis
    exact ⟨r, B.weilDeligne E, B.isTransported E σ a span ar,
      fun _ _ _ deg => (a.localTrace_eq F (E.isWeil deg)).trans (B.trace_mat F (E.isWeil deg)).symm⟩

theorem IsComplete.matchesAtEll {𝔔 : ∀ p, PrimeAbove Ω p} {σ : 𝕜 →+* ℂ} {𝒮 : Set (Parameter 𝔔)} {P bad} (h : IsComplete σ 𝒮)
    (a : IsAdmissible ((Units.coeHom _).comp ρ)) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).val.trace)
    (belongs : Belongs σ 𝒮 w (fun g => (ρ g).val.trace) P) (eq : (p : ℕ) = ℓ) : P.MatchesAtEll σ ρ w p := by
  obtain ⟨E⟩ := nonempty_embedding (𝔔 p) eq
  obtain ⟨F⟩ := a.nonempty_frame E.e
  obtain ⟨B⟩ := F.nonempty_basis
  obtain ⟨tempered, traces⟩ := (E.functor σ).traceOn_eq h ar a.mem belongs (B.weilDeligne E) (by simp)
    (fun _ _ _ deg => (a.localTrace_eq F (E.isWeil deg)).trans (B.trace_mat F (E.isWeil deg)).symm)
    fun j φ pos deg => by rw [eq]; exact B.exists_hasBounds a ar pos (E.isWeil deg)
  refine ⟨tempered, E.e, B.H, value ℓ, E.mem_iff, B.finrank_eq.trans (Fintype.card_fin r), fun k j φ pos deg => ⟨_, E.restrict_lift φ, ?_⟩⟩
  obtain ⟨keeps, trace⟩ := traces k j φ pos deg
  obtain ⟨keeps', same⟩ := exists_trace_map B.combine_injective (A := (B.mat j (E.lift φ)).mulVecLin)
    (fun v => B.weilAction_combine v (E.isWeil deg)) keeps (B.map_ker k)
  exact ⟨keeps', trace.trans (congrArg (σ · / _) same.symm)⟩

theorem matchAtEll : MatchAtEll := by
  have : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ DivisionRing.toRatAlgebra :=
    (fun (F : Type) [Field F] [CharZero F] => (inferInstance : IsGalois F (AlgebraicClosure F))) ℚ
  intro 𝔔 𝒮 ℓ _ σ system all r w ρ h dR P mem traces
  obtain ⟨bad, ar⟩ := h.isArithmetic
  exact (system.isComplete all).matchesAtEll (isAdmissible_of_coefficientsIn h.continuous dR.coefficientsIn) ar
    ⟨AddSubmonoid.subset_closure mem, traces⟩ rfl

end FontaineMazurTheory.Local.Parameters
