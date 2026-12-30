import Gln.GaussianModel.Ramanujan.HodgeSign.ProjectiveSpaceLoop

namespace RamanujanBound.Sign

open Variety Covering Test MeasureTheory

variable {k : Type} [Field k] [IsGround k] {p : ℕ} [CharP k p] [Fact p.Prime]

theorem countable_ground : Countable k := Set.countable_univ_iff.1 <|
  ((Set.countable_iUnion fun n : ℕ => (Polynomial.nthRootsFinset n (1 : k)).countable_toSet).insert 0).mono fun a _ =>
    or_iff_not_imp_left.2 fun ne =>
      have ⟨n, pos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (IsGround.finOrder ne)
      Set.mem_iUnion.2 ⟨n, (Polynomial.mem_nthRootsFinset pos _).2 e⟩

variable {X : Variety k} [X.Projective] [X.Integral] {Γ Ω ι : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {C : X.Covering Γ} [Fintype ι]
  {z : ι → X.Point} (hz : ∀ i, z i ∈ C.Z) (smooth : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥) {h : X.G} (ample : X.Ample h) {μ : ℝ}
include hz smooth ample

section

variable {𝒞 : Colours Ω} [𝒞.Invariant Γ] [hC : C.Smooth] [C.IsLamination 𝒞] {f : ι → 𝒞.Coeff} (ne : ∃ i g, 𝒞.mean (f i * g) ≠ 0) {j a : ℕ}
include ne

theorem Eigen.sign_of_isDomain [IsDomain X.A] (dim : ∀ i, (z i).dim = j + a) (total : X.dim = j + a + j) (e : Eigen C (𝒞.rep Γ) z h a μ f) :
    0 ≤ (-1) ^ j * μ := by
  have : Countable k := countable_ground
  obtain ⟨c, pos, H⟩ := exists_number C 𝒞 hz smooth dim total ample
  obtain ⟨x, tune⟩ := exists_interval k p
  refine not_lt.1 fun neg => ?_
  have neg' : (-1) ^ j * μ - c < 0 := by linarith
  refine (div_pos_of_neg_of_neg neg neg').not_ge ((H μ _ f e (by rintro rfl; simp at neg) ?_ ne).nonpos tune)
  rw [div_mul_eq_mul_div, div_eq_iff neg'.ne]
  obtain e | e := neg_one_pow_eq_or ℝ j <;> rw [e] <;> ring

theorem Eigen.sign (dim : ∀ i, (z i).dim = j + a) (total : X.dim = j + a + j) (e : Eigen C (𝒞.rep Γ) z h a μ f) : 0 ≤ (-1) ^ j * μ := by
  obtain ⟨Y, _, _, _, D, π, o, ker⟩ : ∃ (Y : Variety k) (_ : Y.Projective) (_ : Y.Integral) (_ : IsDomain Y.A) (D : Y.Covering Γ) (π : D.Hom C)
      (_ : π.Onto), RingHom.ker π.ring = X.generic.ideal :=
    ⟨_, inferInstance, inferInstance, inferInstance, _, C.hom (X.cutMap X.generic.ideal), inferInstanceAs (X.cutMap _).Onto, Ideal.mk_ker⟩
  have onto : π.pt.Surjective := fun x => Map.Onto.exists_pt _ (ker.trans_le (generic_le x))
  obtain ⟨y, rfl⟩ := onto.comp_left z
  have same : Y.dim = X.dim := by rw [← dim_generic, ← Map.Onto.dim_pt π.toMap, π.pt_generic onto, dim_generic]
  have : D.Smooth := ⟨fun y m => (Map.Onto.smoothAt_iff π.toMap y).2 <| (isSmoothAt_iff_lifts.1 (hC.out _ (π.mem_Z.1 m))).saturate bot_le fun t m => by
    obtain ⟨s, irr, ne⟩ := (π.pt y).exists_form
    obtain ⟨n, e⟩ := (ker.trans X.generic_ideal).le m _ irr
    exact ⟨s.val ^ n, mt ((π.pt y).isPrime.mem_of_pow_mem n) ne, e⟩⟩
  have := IsLamination.of_hom 𝒞 π onto
  have sum (n : ℕ) : (chern (π.deg h) ^ n : Module.End ℂ _) (∑ i, D.cyc (𝒞.rep Γ) (y i) (f i)) =
      π.pull ((chern h ^ n : Module.End ℂ _) (∑ i, C.cyc (𝒞.rep Γ) ((π.pt ∘ y) i) (f i))) := by
    rw [map_pow_apply _ fun t => π.pull_chern t h, map_sum π.pull]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (π.pull_cyc rfl (Map.Onto.map_pt _ _).symm (by simp [same]) _).symm)
  refine Eigen.sign_of_isDomain (p := p) (fun i => π.mem_Z.2 (hz i)) (fun i w _ => ?_) (ample.comap π.toMap o.deg_bijective.2) ne (by simpa using dim)
    (same.trans total) ⟨by rw [sum, e.primitive, map_zero], fun i => ?_⟩
  · obtain ⟨x, hx⟩ := (X.range_pt_cut (π.pt (y i)).ideal).ge (π.pt_mono ((Y.range_pt_cut _).le ⟨w, rfl⟩))
    rw [Map.Onto.smoothAt_iff (π.toMap.comp (Y.cutMap _)), Map.pt_comp, ← hx, Map.comp_ring, ← RingHom.comap_ker]
    convert (Map.Onto.smoothAt_iff (X.cutMap _) x).1 (smooth i x (by simp))
    exact (congrArg _ Ideal.mk_ker).trans ((Map.Onto.ideal_pt _ _).symm.trans Ideal.mk_ker.symm)
  · rw [sum, π.against_pull (Map.Onto.immersion _).embeds (π.mem_Z.2 (hz i))]; exact e.against i

theorem sign {m : ℕ} (dim : ∀ i, (z i).dim = m) (total : X.dim = 2 * m) (primitive : chern h (∑ i, C.cyc (𝒞.rep Γ) (z i) (f i)) = 0)
    (eigen : ∀ j, C.against (𝒞.rep Γ) (z j) (∑ i, C.cyc (𝒞.rep Γ) (z i) (f i)) = (μ : ℂ) • f j) : 0 ≤ (-1) ^ m * μ :=
  Eigen.sign (p := p) hz smooth ample ne (a := 0) dim (by omega) ⟨by simpa using primitive, eigen⟩

end

theorem sign_adelic [C.IsCarrier] [Countable Γ] [IsAdelic Γ Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] [SMulInvariantMeasure Γ Ω ν]
    {f : ι → (borel ν).Coeff} (ne : ∃ i, (borel ν).mean (f i * star (f i)) ≠ 0) {m : ℕ} (dim : ∀ i, (z i).dim = m) (total : X.dim = 2 * m)
    (primitive : chern h (∑ i, C.cyc ((borel ν).rep Γ) (z i) (f i)) = 0)
    (eigen : ∀ j, C.against ((borel ν).rep Γ) (z j) (∑ i, C.cyc ((borel ν).rep Γ) (z i) (f i)) = (μ : ℂ) • f j) : 0 ≤ (-1) ^ m * μ :=
  have := locallyFinite k p
  have : C.Smooth := ⟨IsCarrier.smooth⟩
  have := isLamination_of_adelic p C (borel ν) fun _ => id
  sign hz smooth ample (ne.imp fun _ n => ⟨_, n⟩) dim total primitive eigen

end RamanujanBound.Sign
