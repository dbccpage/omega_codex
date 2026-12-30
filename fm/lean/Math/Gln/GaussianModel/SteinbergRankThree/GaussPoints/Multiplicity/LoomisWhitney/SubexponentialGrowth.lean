import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.SubexponentialGrowth.Limit
import Gln.GaussianModel.SteinbergRankThree.Surface.Flatness

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def Spare := {p : v.frames × Profile G // S.nhd ∈ 𝓝ˢ (tsupport p.2) ∧ S.bound * p.2.peak < p.1.1.width ∧ p.2 ≠ 0}

variable [IsRich Ω]

theorem field_le_spare : v.field ≤ v.const.adjoin fun a : v.Spare => a.1.1.1.K v.pt a.1.2 := by
  refine v.field_le_of_fits (SubField.le_adjoin ..) (interior_mem_nhds.2 S.nhd_mem) fun T m ψ f s => ?_
  refine ((v.const.adjoin fun a : v.Spare => a.1.1.1.K v.pt a.1.2).closed Unit).mem_of_tendsto ((T.tendsto_K_lower v.pt ψ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => ?_)
  by_cases z : ψ.lower δ = 0
  · rw [z, T.K_zero]; exact SubField.adjoin_const (v.const_space m)
  have lt : (ψ.lower δ).peak < ψ.peak := lt_of_le_of_lt (b := max (ψ.peak - δ) 0)
    (Divisor.peak_le.2 fun g => by grw [Divisor.lower_apply, ψ.le_peak g, max_eq_left d.le])
    (max_lt (sub_lt_self _ d) ((Divisor.peak_pos.2 z).trans_le (Divisor.peak_mono (ψ.lower_le_self δ))))
  exact v.const.adjoin_self (fun a : v.Spare => a.1.1.1.K v.pt a.1.2) ⟨(⟨T, m⟩, ψ.lower δ),
    subset_interior_iff_mem_nhdsSet.1 ((Divisor.tsupport_subset (ψ.lower_le_self δ)).trans s), (mul_lt_mul_of_pos_left lt S.bound_pos).trans_le f.wide, z⟩

theorem slow {X : Sys Ω} (o : X.Over v.const v.field) : Gauss.Slow v.const X := by
  rw [← X.sys_source]
  refine Gauss.slow_of_near o.source o.pos fun ε e => ?_
  obtain ⟨n, g, a, R, c, d⟩ := SubField.exists_expr_pi (v.field_le_spare o.kernel) e
  let Y i := v.pad (a i).1.1.1 (a i).1.2
  have y i : (Y i).Over v.const ⊤ := (v.over_pad (a i).1.1.2 ⟨v.subset (a i).1.1.2, subset_of_mem_nhdsSet (a i).2.1, (a i).2.2.1.le⟩ (a i).2.2.2).top
  refine ⟨_, d, fun p => (Gauss.DominatesHullIncrease.of_relImage v.rich (Z := ∏ i, Y i) (N := fun i => perm (g i) (a i).1.1.1.space) (fun i => ?_)
    (fun i => ?_) c rfl o.source p).scant v.rich (.prod fun i _ => y i) fun q =>
      (v.hasSubexponentialMultiplicity_pad (fun i => (a i).1.1.2) (a · |>.2.1) (a · |>.2.2.1) (a · |>.2.2.2)).prod_pow⟩
  · rw [sys_perm, ← mul_prod_erase _ _ (mem_univ i)]
    exact .factor v.rich (y i) (.prod fun i _ => y i)
  · simpa using Frame.K_le ..

end SteinbergRankThree.Surface.Var
