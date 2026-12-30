import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.EquationalFlatness
import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety.Mod
open Bundles Pointwise
variable {k : Type} [CommRing k] {X : Variety k} (M : X.Mod) {ι κ : Type} [Fintype ι] {x : X.Point}

theorem proj_trivialRel {a : κ → ι → X.A} {d : ι → X.G} {l : κ → X.G} (ha : ∀ r i, a r i ∈ X.deg (l r - d i)) {v : ι → M}
    (h : v ∈ trivialRel M a) (g : X.G) : (fun i => M.proj (g + d i) (v i)) ∈ trivialRel M a := by
  refine trivialRel_induction h (fun b y h => ?_) fun _ _ p q => by simpa [Pi.add_def] using add_mem p q
  induction y using M.induction with
  | add _ _ p q => simpa [Pi.add_def] using add_mem p q
  | mem e y hy =>
    simp only [M.proj_smul_right hy]
    refine smul_mem_trivialRel (fun r => ?_) y
    rw [← map_zero (X.O.proj (l r + g - e)), ← h r, map_sum]
    refine Finset.sum_congr rfl fun i _ => ((X.O.proj_add_smul (ha r i) _ (b i)).symm.trans ?_)
    congr 2; abel

theorem exists_form_trivialRel (h : FlatAt M x.ideal.primeCompl) {a : ι → X.A} {m : ι → M} (e : ∑ i, a i • m i = 0) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ trivialRel M fun _ : Unit => a := by
  have fin (M : X.Mod) (m : ι → M) : ∃ D : Finset X.G, ∀ E, D ⊆ E → ∀ i, ∑ g ∈ E, M.proj g (m i) = m i :=
    ⟨Finset.univ.biUnion fun i => M.degrees (m i), fun E l i =>
      (Finset.sum_subset (Finset.biUnion_subset.1 l i (by simp)) (by simp)).symm.trans (M.sum_proj _)⟩
  obtain ⟨D, hD⟩ := fin M m
  obtain ⟨E, hE⟩ := fin X.O a
  replace hD (i) : ∑ g : D, M.proj g (m i) = m i := (D.sum_coe_sort _).trans (hD D le_rfl i)
  replace hE (g : D) (i) : ∑ l : ↥(E + D), X.O.proj (l - g) (a i) = a i := by
    rw [(E + D).sum_coe_sort fun l => X.O.proj (l - g) (a i)]
    simpa using hE ((E + D).map (Equiv.subRight g.1)) (fun l hl => by simpa using Finset.add_mem_add hl g.2) i
  obtain ⟨t, ht, p⟩ := h.rel (a := fun (l : ↥(E + D)) (j : ι × D) => X.O.proj (l - j.2) (a j.1)) (m := fun j => M.proj j.2 (m j.1)) fun l => by
    simp only [← M.proj_smul_right (M.proj_mem _ _), ← map_sum, Fintype.sum_prod_type, ← Finset.smul_sum, hD, e, map_zero]
  obtain ⟨g, hg⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) ht)
  refine ⟨⟨g, _, X.O.proj_mem g t⟩, hg, ?_⟩
  have q := M.proj_trivialRel (fun _ _ => X.O.proj_mem _ _) p g
  have := trivialRel_induction (C := fun v => (fun i => ∑ g, v (i, g)) ∈ trivialRel M fun _ : Unit => a) q (fun b y h => by
    simp only [← Finset.sum_smul]
    refine smul_mem_trivialRel (fun _ => ?_) y
    rw [← Fintype.sum_eq_zero _ h, Finset.sum_comm]
    simp only [← Finset.sum_mul, hE, Fintype.sum_prod_type, Finset.mul_sum])
    fun _ _ p q => by simpa only [Pi.add_def, Finset.sum_add_distrib] using add_mem p q
  simpa only [Pi.smul_def, M.proj_smul_right (M.proj_mem _ _), add_sub_cancel_right, ← Finset.smul_sum, hD] using this

end RamanujanBound.Variety.Mod
