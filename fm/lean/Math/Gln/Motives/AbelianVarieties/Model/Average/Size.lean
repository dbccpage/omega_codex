import Gln.Motives.AbelianVarieties.Model.Average.Depth
import Gln.Motives.AbelianVarieties.Model.Average.ReductionDistance
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m m' : PrimePlace L → GaussianFoundations.Flag (L.Sub Unit)}
  {b c : PrimePlace L → ℝ} {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)}

theorem Site.grD1_red_eq_sum {S : Sites D} (ω : Site S) {Δ : ℝ} (p : 0 < Δ) (n : ℕ) (C : ℕ → L.Sub Unit) (y z : GaussianFoundations.Flag (L.Sub Unit)) :
    gradedFlagDist n (fun k => ω.red Δ (C k)) (GaussianFoundations.Flag.map y (ω.red Δ)) (GaussianFoundations.Flag.map z (ω.red Δ)) =
      ∑ k ∈ .range n, Size.err ω.v (Δ * ω.ord) (C k) (C (k + 1)) y z := by
  obtain ⟨e, i, r⟩ := ω.exists_toLoc p
  have d (X Y : ω.Red Δ) : dist X Y = dist (e X) (e Y) := by rw [GaussianFoundations.dist_eq_excess_add_excess, GaussianFoundations.dist_eq_excess_add_excess, i.excess_map₃, i.excess_map₃]
  refine Eq.trans (congrArg (integral volume) (funext fun t => Finset.sum_congr rfl fun k _ => ?_))
    (GaussianFoundations.Flag.Integrates.sum (.range n) fun _ => Size.integrates_err).eq
  rw [Size.piece, ite_eq_left (mul_pos p ω.ord_pos), d, GaussianFoundations.Flag.map_apply, GaussianFoundations.Flag.map_apply]
  simp only [i.sup, i.inf, r]
  all_goals rfl

theorem size_average_bound (S : Sites D) {n : ℕ} {P : ℕ → L.Sub Unit} (h : Marks D m) (h' : Marks D m') (k : Marks D b)
    (cap : ∀ ω, (m ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) (cap' : ∀ ω, (m' ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω))))
    (z : ∀ k < n, extendedHeight (P k) = 0) (top : (Finset.range n).sup P = ⊤) (one : ∑ k ∈ .range n, GaussianFoundations.rk (P k) = 1)
    (split : ∀ ω t (X : L.Sub Unit), X = (m' ω) t → extendedHeight X = 0 ∧ ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X) :
    ‖av D m‖ ^ 2 ≤ ‖av D m'‖ ^ 2 + 1000 * (∫ ω, b ω ∂allPlaces D) * √((∫ ω, b ω ∂allPlaces D) * ∫ ω : Site S,
      gradedFlagDist n (fun k => ω.red (2 * b ω.x) ((Finset.range k).sup P)) (GaussianFoundations.Flag.map (m ω.x) (ω.red (2 * b ω.x)))
        (GaussianFoundations.Flag.map (m' ω.x) (ω.red (2 * b ω.x)))) := by
  obtain ⟨T, o⟩ := ((h.map₂ h' Prod.mk rfl).map₂ k Prod.mk rfl).supp
  have o₁ ω c : m ω = 0 := congrArg (·.1.1) (o ω c)
  have o₂ ω c : m' ω = 0 := congrArg (·.1.2) (o ω c)
  have o₃ ω c : b ω = 0 := congrArg (·.2) (o ω c)
  have all {f : PrimePlace L → ℝ} (c : ∀ ω : PrimePlace L, ω.1 ∉ T → f ω = 0) :
      ∫ ω, f ω ∂allPlaces D = ∫ ω, f ω ∂GaussianFoundations.Motives.loads D (unitLoads T) := by
    rw [loads_unitLoads, setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω : PrimePlace L | ω.1 ∈ T}) c]
  have c := inCap_iff_val.1 (av_mem_Icc₂ h k (.of_forall cap))
  have c' := inCap_iff_val.1 (av_mem_Icc₂ h' k (.of_forall cap'))
  replace cap ω := inCap_iff_val.1 (cap ω)
  replace cap' ω := inCap_iff_val.1 (cap' ω)
  rw [av_eq_average₂ h o₁] at c ⊢
  rw [av_eq_average₂ h' o₂] at c' ⊢
  refine Size.norm_average_le (h.avg T) (h'.avg T) k.marks (fun p w => ?_) cap cap' (fun j l => GaussianFoundations.Flag.eheight_eq_zero.1 (z j l)) top one
    (fun ω t => GaussianFoundations.Flag.eheight_eq_zero.1 (split ω t _ rfl).1) (fun ω t => (split ω t _ rfl).2) (all o₃) ?_ c c'
  · by_cases x : p ∈ T
    · exact Finsupp.indicator_of_mem x _
    · exact absurd (Finsupp.indicator_of_notMem x _) w.ne'
  · rw [← all fun ω x => by simp only [o₁ ω x, o₂ ω x, Size.err_self, Finset.sum_const_zero], ← Site.integral_x (S := S)]
    refine congrArg _ (funext fun ω => ?_)
    obtain p | p := lt_or_ge 0 (b ω.x)
    · exact ω.grD1_red_eq_sum (mul_pos two_pos p) n (fun k => (Finset.range k).sup P) ..
    · have q : m ω.x = m' ω.x := (Size.eq_of_lawSupportedIn (cap _) (cap' _) p)
      simp only [q, Size.err_self, gradedFlagDist, grDist, _root_.dist_self, Finset.sum_const_zero, integral_zero]

end ShtukaTheory.ModelOverPrimes
