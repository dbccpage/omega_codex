import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Basic
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.FiniteMap
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound.Formal.Space.Premodel
open TopologicalSpace Filter Topology Variety
variable {k : Type} [Field k] {p : ℕ} {𝔛 : Space k p} (M : 𝔛.Premodel)

theorem aeval_mem {X : Variety k} {ι : Type} {g : X.G} {τ : ι → X.A} (h : ∀ i, τ i ∈ X.deg g) {q : MvPolynomial ι k} {n : ℕ}
    (hq : q.IsHomogeneous n) : q.aeval τ ∈ X.deg (n • g) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α m => ?_
  rw [← Algebra.smul_def, hq.degree_eq_sum_deg_support m, Finset.sum_smul]
  exact Submodule.smul_mem _ _ (SetLike.prod_pow_mem_graded _ _ _ _ fun i _ => h i)

theorem exists_vanishing {J : Ideal M.X.A} [M.X.Homog J] {n : ℕ} (pos : 0 < n) {b : 𝔛.Z → k} (hb : 𝔛.Regular n b)
    (miss : ∀ z, b z = 0 → M.pt z ∉ M.X.zeros J) {y : M.X.Point} (hy : y ∈ M.X.zeros J) :
    ∃ s : M.X.Form, s.val ∉ y.ideal ∧ ∀ z, b z = 0 → M.value z s.val = 0 := by
  obtain ⟨h, hw⟩ := M.exists_pos
  have A := (M.polarises hw).ample.nsmul pos.ne'
  obtain ⟨N, hN, gen, cut⟩ := ((eventually_gt_atTop 0).and (A.generated.and (A.eventually_cut (IsNoetherian.noetherian J) 0))).exists
  rw [zero_add] at cut
  lift M.weight h to ℕ using hw.le with w ew
  have ew : M.weight (N • n • h) = (N * w * n : ℕ) := by simp [← ew]; ring
  obtain ⟨m, τ, hτ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 ((M.X.fg_deg (N • n • h)).of_le (inf_le_left (b := J.restrictScalars k)))
  have mem (i) : τ i ∈ M.X.deg _ ∧ τ i ∈ J := hτ.le (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, na⟩ := gen y
  obtain ⟨l, c, hc, E⟩ := 𝔛.exists_equation (b := fun i : Option (Fin m) => i.elim (b ^ (N * w)) fun i z => M.value z (τ i))
    (Nat.mul_pos (Nat.mul_pos hN (by omega)) pos) (Option.forall.2 ⟨fun z =>
      let ⟨U, u, f, hf, e⟩ := hb z
      ⟨U, u, f ^ (N * w), by simpa using SetLike.pow_mem_graded (N * w) hf, by simp [e]⟩, fun i => M.regular (mem i).1 ew⟩)
    (fun z => by
      by_contra! H
      obtain ⟨t, ht, tJ, nt⟩ := cut _ (miss z (eq_zero_of_pow_eq_zero (H none)))
      exact nt <| (M.mem_pt_iff ht).2 <|
        (Submodule.span_le (p := (M.value z).toLinearMap.ker)).2 (Set.range_subset_iff.2 fun i => H (some i)) (hτ.ge ⟨ht, tJ⟩))
    (M.regular ha ew)
  let t (i : Option (Fin m)) := i.elim 0 τ
  have ht : ∀ i, t i ∈ M.X.deg (N • n • h) ∧ t i ∈ J := Option.forall.2 ⟨⟨zero_mem _, zero_mem _⟩, mem⟩
  refine ⟨⟨l • N • n • h, a ^ l + ∑ j, (c j).aeval t * a ^ j.1, add_mem (M.X.pow_mem ha _) <| sum_mem fun j _ =>
    M.X.mul_mem (aeval_mem (ht · |>.1) (hc j)) (M.X.pow_mem ha _) (by rw [← add_smul, Nat.sub_add_cancel j.2.le])⟩, fun H => ?_, fun z e => ?_⟩
  · refine na (y.isPrime.mem_of_pow_mem l ((add_mem_cancel_right (sum_mem fun j _ => Ideal.mul_mem_right _ _ (hy ?_))).1 H))
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun α m => Ideal.mul_mem_left _ _ ?_
    obtain ⟨i, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc j).degree_eq_sum_deg_support m ▸ Nat.sub_ne_zero_of_lt j.2)
    exact Ideal.prod_mem _ a (J.pow_mem_of_mem (ht i).2 _ (Nat.pos_of_ne_zero b))
  · simp only [← E z, map_add, map_sum, map_mul, map_pow, MvPolynomial.comp_aeval_apply]
    congr! 6 with j _ i
    cases i
    · simp [t, e, zero_pow (Nat.mul_pos hN (by omega : 0 < w)).ne']
    · rfl

theorem isEmbedding_of_injective (i : M.pt.Injective) : IsEmbedding M.pt := by
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (M.continuous_pt.tendsto x).le_comap fun S h => ?_, i⟩
  obtain ⟨n, pos, b, hb, V, l, -, v, e⟩ := 𝔛.ample (U := .interior S) (mem_interior_iff_mem_nhds.2 h)
  obtain ⟨s, hs, z⟩ := M.exists_vanishing (J := (M.pt x).ideal) pos hb (fun z h m => (e x).1 v (i ((M.isMax_pt x).eq_of_le m) ▸ h))
    (y := M.pt x) (M.X.mem_zeros.2 le_rfl)
  exact ⟨_, s.isOpen_chart.mem_nhds hs, fun y m => interior_subset (l ((e y).2 fun h => m ((M.mem_pt s y).2 (z y h))))⟩

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

noncomputable abbrev vanishing : Ideal M.X.A := M.X.core (⨅ x, (𝔛.idealAt x).comap (M.taylor x))

theorem mem_vanishing (s : M.X.Form) : s.val ∈ M.vanishing ↔ ∀ x, M.taylor x s.val ∈ 𝔛.idealAt x := (mem_core s.mem).trans Ideal.mem_iInf

theorem map_vanishing_le (x : 𝔛.Z) : M.vanishing.map (M.taylor x) ≤ 𝔛.idealAt x := Ideal.map_le_iff_le_comap.2 (core_le.trans (iInf_le _ x))

theorem _root_.RamanujanBound.Formal.Space.idealAt_le_ker (x : 𝔛.Z) : 𝔛.idealAt x ≤ RingHom.ker MvPowerSeries.constantCoeff :=
  Ideal.span_le.2 <| Set.range_subset_iff.2 fun j =>
    (𝔛.constantCoeff_series ..).trans (𝔛.ev_eq_zero (𝔛.isChart_chart x) _ (Ideal.subset_span ⟨j, rfl⟩))

theorem range_eq : Set.range M.pt = {x ∈ M.X.zeros M.vanishing | IsMax x} := by
  refine subset_antisymm (Set.range_subset_iff.2 fun x => ⟨le_of_forms fun s m => ?_, M.isMax_pt x⟩) fun y ⟨z, m⟩ => by_contra fun n => ?_
  · simpa [M.mem_pt] using idealAt_le_ker x ((M.mem_vanishing s).1 m x)
  obtain ⟨s, hs, e⟩ := M.exists_vanishing (J := y.ideal) one_pos (b := 0) (fun _ => ⟨⊤, trivial, 0, zero_mem _, by simp⟩)
    (fun z _ l => n ⟨z, m.eq_of_ge l⟩) (y := y) (M.X.mem_zeros.2 le_rfl)
  obtain ⟨N, H⟩ := (𝔛.eventually_taylor_pow_mem (M.ring_mem s.mem) fun z => e z rfl).exists
  exact hs (y.isPrime.mem_of_pow_mem N (z ((M.mem_vanishing (s ^ N)).2 (by simpa using H))))

end RamanujanBound.Formal.Space.Premodel
