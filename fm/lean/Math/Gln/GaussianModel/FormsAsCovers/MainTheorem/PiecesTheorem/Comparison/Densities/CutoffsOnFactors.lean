import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CutoffWeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.FibreIndependence

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Global FormsAsCovers.Period Filter NumberField Real
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph IsGauss)
open GaussianFoundations.Ideles (Place)
variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {P ι : Type} [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes (Fld n) Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {pr : P → Pair n} {𝔭 : Place (Fld n)}
  {ρ : ℝ → ℝ} {s : ℝ}
variable (tame : Cusp.IsTame N φ)
include tame
variable [IsGauss (Fld n)] [Countable 𝒯] (good : 𝔭 ∉ S) (cut : IsCutoff s ρ)
include good cut

theorem isNear_list {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) : IsLocal (D.special 𝔭) d (weightTestProduct N φ l (D.special 𝔭) ρ) ∧
    ∀ᶠ T in theories P d, ∃ E, ∀ (x ε : ℚ) (ψ : 𝒯), (0 : ℝ) < ε → Window (1 / 16) s ψ.1 → (∀ y ∈ tsupport ψ.1, |ρ (Y.pos y) - ρ x| ≤ ε) →
      IsNear T (D.special 𝔭) (D.band ψ) (ρ x ^ l.length) (E * ε) (weightTestProduct N φ l (D.special 𝔭) ρ) (factorTestProduct N φ l (D.special 𝔭) s) := by
  obtain ⟨C, le⟩ := cut.1.continuous.bounded_above_of_compact_support cut.compact
  induction l with
  | nil => exact ⟨isLocal_id, .of_forall fun T => ⟨0, fun _ _ _ _ _ _ _ _ t => ⟨_, (t.smul 0).of_le (by simp), by simp [factorTestProduct, weightTestProduct]⟩⟩⟩
  | cons pr l i =>
    obtain ⟨h, k⟩ := List.forall_mem_cons.1 h
    have loc := (h.isSpecial good).isLocal (d := d) (isShort_weightAt (tame_smul tame pr.2) 1 s)
    refine ⟨((h.isSpecial good).isLocal (cut.isShort (tame_smul tame pr.2))).comp (i k).1 (D.special_div 𝔭), ?_⟩
    filter_upwards [h.isNear (tame_smul tame pr.2) good cut, (i k).2, (i k).1.bound, loc.bound, (show IsLocal _ d (factorTestProduct N φ l (D.special 𝔭) s) by apply Finer.isLocal_tests_of_isFactor <;> assumption).bound, loc.linear,
      eventually_countable_forall.2 fun ψ : 𝒯 => loc.congr (D.band_mem_div ψ.2)] with T ⟨E, one⟩ ⟨E', two⟩ ⟨A, a⟩ ⟨A', a'⟩ ⟨_, all⟩ linear congr
    refine ⟨C * A' * E' + E * A, fun x ε ψ p w k b χ t => ?_⟩
    obtain ⟨⟨e, u, eq⟩, e', v, eq'⟩ := And.intro (one x ε ψ p w k (a t)) (two x ε ψ p w k t)
    refine ⟨_, (((a' v).smul (ρ x)).add u).of_le (by linarith [mul_le_mul_of_nonneg_right (show |ρ x| ≤ C from le x) (a' v).2]), fun M m on => (eq M m on).trans ?_⟩
    have := (congr ψ (a t) (((all t).smul (ρ x ^ l.length)).add (v.smul 1)) (by simpa using eq') M m on).trans (linear (all t) v _ _ M m)
    dsimp only at this ⊢
    rw [this]; simp [factorTestProduct]; ring

end FormsAsCovers.Summit.Fibres
