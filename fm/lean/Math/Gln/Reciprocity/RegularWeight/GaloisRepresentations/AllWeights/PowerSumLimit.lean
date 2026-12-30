import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LimitPowerSums
open WeightedShifting

def PowerIdentityLimitInfiniteOrder : Prop := ∀ (a W : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (χ : G →* ℤ_[p]ˣ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) [(ultrafilterNullIdeal p U).IsPrime] (E : Cf p) (k : ℕ → ℕ)
  (J : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J n j)) (Xf : ∀ n j, J n j → GPt p ι E₀ (2 * a) (S n))
  (B : Subring (∀ n, MvPolynomial (IxG a (S n)) (OE E))) (y : B →+* UltraproductAlgebraicClosure p U),
  0 < a → a ≤ W → UnitarySimilitudeShimura.Base F E₀ → IsCyc F χ → (∀ n, OkS p (S n)) → (U : Filter ℕ) ≤ Filter.cofinite →
  SeqPt U (fun n v => SpV E₀ v ∧ (v.2.1 : ℕ) ≠ 0) (fun n => (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * (W : ℤ) + 1),
    (galoisPointVanishingIdeal p ι (Xf n j)).map (siegelSatake p a (S n) j)) ⊔ Ideal.span {(p : HeckeRingGLAwayS p a (S n)) ^ k n}) B y →
  ∀ g ∈ Gal F, (∀ e : ℕ, 0 < e → χ g ^ e ≠ 1) → ∃ (Mp : ℕ → Fld) (u v : Multiset (UltraproductAlgebraicClosure p U)), (∀ n, FiniteDimensional ℚ (Mp n)) ∧ u.card = a ∧
    v.card = a ∧ 0 ∉ u ∧ 0 ∉ v ∧ ∀ (m : ℕ) (w : ℕ → Pl F) (P : ℕ → Ideal Zb) (φ : ℕ → G) (fp fm : B), 0 < m →
      (∀ n, w n ∉ S n ∧ cP (w n) ≠ w n ∧ UnitarySimilitudeShimura.SplitE E₀ (w n) ∧ UnitarySimilitudeShimura.SplitE E₀ (cP (w n)) ∧ TameTaylorWilesSystems.Ov (w n) (P n) ∧
        IsFrob F (P n) (φ n) ∧ φ n * g ^ m ∈ Gal (Mp n)) →
      (∀ n, (fp.1 n).map (integersInclusion E) = tv p a (S n) (w n) 1 true) →
      (∀ n, (fm.1 n).map (integersInclusion E) = tv p a (S n) (cP (w n)) 1 false) →
      y fp = (u.map (· ^ m)).sum ∧ y fm = (v.map (· ^ m)).sum

end LimitPowerSums
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TruncationTraceMap
variable {p : ℕ} [Fact p.Prime] (E' : Cf p)

theorem truncationReduction_apply_mk₂ {K' K : ℕ} (h : K' ≤ K) (o : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K o) = NormFunctor.mkT E' K' o := by
  simp [truncationReduction₂, NormFunctor.mkT]

theorem truncationReduction_truncationReduction₄ {K'' K' K : ℕ} (h1 : K'' ≤ K') (h2 : K' ≤ K) (x : FramedDeformation.Trc E' K) :
    truncationReduction₂ E' h1 (truncationReduction₂ E' h2 x) = truncationReduction₂ E' (h1.trans h2) x := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (truncationReduction_apply_mk₂ E' h2 o).symm ▸ (truncationReduction_apply_mk₂ E' h1 o).trans (truncationReduction_apply_mk₂ E' (h1.trans h2) o).symm

theorem p_ne : (p : OE E') ≠ 0 := by
  intro h
  have h' := congrArg (fun z : OE E' => (z : Ql p)) h
  simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at h'
  exact (Fact.out : p.Prime).ne_zero h'

theorem kill {N K' K j : ℕ} (hN : N ≤ K) (hj : j + K' ≤ N) (d : FramedDeformation.Trc E' K)
    (hd : truncationReduction₂ E' hN ((p : FramedDeformation.Trc E' K) ^ j * d) = 0) : truncationReduction₂ E' (hj.trans' (Nat.le_add_left K' j) |>.trans hN) d = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, N = j + K' + e := ⟨N - (j + K'), by omega⟩
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective d
  have hm : (p : FramedDeformation.Trc E' K) ^ j * Ideal.Quotient.mk _ o = NormFunctor.mkT E' K ((p : OE E') ^ j * o) := by
    simp [NormFunctor.mkT, map_mul, map_pow, map_natCast]
  rw [hm, truncationReduction_apply_mk₂] at hd
  have h2 : Ideal.Quotient.mk (Ideal.span {(p : OE E') ^ K}) o = NormFunctor.mkT E' K o := rfl
  rw [h2, truncationReduction_apply_mk₂]
  simp only [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hd ⊢
  obtain ⟨c, hc⟩ := hd
  refine ⟨(p : OE E') ^ e * c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero j (p_ne E'))
  rw [hc]
  ring

theorem hom_pow {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) {g : G} (hg : g ∈ H) :
    ∀ k : ℕ, r (g ^ (k + 1)) = r g ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ g (k + 1), hr _ (H.pow_mem hg _) _ hg, hom_pow hr hg k, ← pow_succ]

theorem trace_map {m K' K : ℕ} (s : FramedDeformation.Trc E' K →+* FramedDeformation.Trc E' K') (M : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) :
    (M.map s).trace = s M.trace := by
  simp [Matrix.trace, map_sum]

theorem map_pow' {m K' K : ℕ} (s : FramedDeformation.Trc E' K →+* FramedDeformation.Trc E' K') (M : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (k : ℕ) :
    (M.map s) ^ k = (M ^ k).map s :=
  (map_pow s.mapMatrix M k).symm

end TruncationTraceMap
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TraceReductionStep
open TruncationTraceMap
variable {p : ℕ} [Fact p.Prime] (E' : Cf p)

theorem red_tr {m a₀ K K' : ℕ} (F : Fld) (ρ ρθ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (θ : G → (FramedDeformation.Trc E' K)ˣ) (h : K' ≤ K) (ha : a₀ ≤ K - K')
    (htr : ∀ g ∈ Gal F, truncationReduction₂ E' (Nat.sub_le K a₀) (ρθ g).trace = truncationReduction₂ E' (Nat.sub_le K a₀) ((θ g : FramedDeformation.Trc E' K) * (ρ g).trace)) :
    ∀ z ∈ Gal F, truncationReduction₂ E' h (ρθ z).trace = truncationReduction₂ E' h ((θ z : FramedDeformation.Trc E' K) * (ρ z).trace) := by
  intro z hz
  have hK : K' ≤ K - a₀ := by omega
  have e := congrArg (truncationReduction₂ E' hK) (htr z hz)
  rwa [truncationReduction_truncationReduction₄, truncationReduction_truncationReduction₄] at e

theorem trace_step {m K K' : ℕ} (F : Fld) (ρ ρθ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (θ : G → (FramedDeformation.Trc E' K)ˣ) (h : K' ≤ K) (hρθ : IsHom (Gal F) ρθ) (hθ : IsHom (Gal F) θ)
    (red : ∀ z ∈ Gal F, truncationReduction₂ E' h (ρθ z).trace = truncationReduction₂ E' h ((θ z : FramedDeformation.Trc E' K) * (ρ z).trace))
    (g : G) (hg : g ∈ Gal F)
    (hsc : (ρθ g).map (truncationReduction₂ E' h) = (Matrix.scalar (Fin m) (θ g : FramedDeformation.Trc E' K)).map (truncationReduction₂ E' h)) :
    ∀ y ∈ Gal F, ((ρ (g * y)).map (truncationReduction₂ E' h)).trace = ((ρ y).map (truncationReduction₂ E' h)).trace := by
  intro y hy
  have e1 := red _ (mul_mem hg hy)
  rw [hθ g hg y hy, Units.val_mul, map_mul, map_mul] at e1
  have e2 : truncationReduction₂ E' h (ρθ (g * y)).trace = truncationReduction₂ E' h (θ g : FramedDeformation.Trc E' K) * truncationReduction₂ E' h (ρθ y).trace := by
    rw [hρθ g hg y hy, ← trace_map, Matrix.map_mul, hsc, ← Matrix.map_mul, trace_map, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul, map_mul]
  rw [e2, red y hy, map_mul, ← mul_assoc] at e1
  rw [trace_map, trace_map]
  have hu : IsUnit (truncationReduction₂ E' h (θ g : FramedDeformation.Trc E' K) * truncationReduction₂ E' h (θ y : FramedDeformation.Trc E' K)) :=
    ((θ g).isUnit.map (truncationReduction₂ E' h)).mul ((θ y).isUnit.map (truncationReduction₂ E' h))
  exact (hu.mul_left_cancel e1).symm

theorem hom_red {m K K' : ℕ} (F : Fld) (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (h : K' ≤ K)
    (hρ : IsHom (Gal F) ρ) : IsHom (Gal F) (fun z => (ρ z).map (truncationReduction₂ E' h)) := by
  intro a ha b hb
  simp only
  rw [hρ a ha b hb, Matrix.map_mul]

theorem near_red {m K K' : ℕ} (F : Fld) (M : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (R' : Rep m (Ol p))
    (h : K' ≤ K) (hn : RepCongruentModPrimePow F M ρ R') : RepCongruentModPrimePow F M (fun z => (ρ z).map (truncationReduction₂ E' h)) R' := by
  intro g hg i i'
  obtain ⟨o, ho, hc⟩ := hn g hg i i'
  refine ⟨o, ?_, hc⟩
  show NormFunctor.mkT E' K' o = truncationReduction₂ E' h (ρ g i i')
  rw [← ho, truncationReduction_apply_mk₂]

end TraceReductionStep
end WeightedShifting
end
end
