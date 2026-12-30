import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.SpecialTestLocus
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.VanishingDiagonals
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Subquotients

namespace SteinbergRankThree.Orbit
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Surface Var
open scoped Pointwise

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Surface Ω G P} {v : S.Var}
  {j : PartialFieldEmb v.const L} {z : Ω.Sub Unit → L.Sub Unit}

theorem excess_pow_inf_eq_mul {R : Set Site} {A A' : L.Sub Unit} {Y Y' : L.Sub ι} (a : On R A) (a' : On R A') (y : On Rᶜ Y) (y' : On Rᶜ Y') :
    exc (A.pow ι ⊓ Y) (A'.pow ι ⊔ Y') = exc A A' * exc Y Y' := by
  simpa [inf_comm, sup_comm, mul_comm] using CoordinateGeneration.Modules.excess_product₄ isProduct_inf_pow (On.indep_compl a y).symm (On.indep_compl a' y).symm
    (On.indep_compl a y').symm (On.indep_compl a' y').symm

theorem excess_inf_sup_eq_mul {R : Set Site} {A A' Y Y' : L.Sub Unit} (a : On R A) (a' : On R A') (y : On Rᶜ Y) (y' : On Rᶜ Y') :
    exc (A ⊓ Y) (A' ⊔ Y') = exc A A' * exc Y Y' := by simpa using excess_pow_inf_eq_mul a a' y y'

variable (h : Extends j z) {x : P} (r : v.Rational x)
include h r

theorem misses_layer {T : Frame Ω G P} {φ χ A B C : Profile G} (m : T ∈ v.frames) (f : S.Fits T χ) (i : φ.Inside χ) (l : Margin χ (C - A) B)
    (n : ¬j (T.K x B) ≤ z (T.K v.pt φ)) : ∀ᶠ c in v.cells, j (c.1.K x A) ≤ j (c.1.K x C) ⊔ z (c.1.K v.pt c.2) := by
  obtain ⟨s, cover⟩ := C.hasCompactSupport.elim_nhds_subcover (· • S.nhd) fun g _ => by simpa using smul_mem_nhds_smul g S.nhd_mem
  filter_upwards [v.isCell (S.bound * (s.card * C.peak)) T.countable, v.isCell (S.bound * χ.peak) T.countable, v.cells_thin i.inGraphs]
    with ⟨T₀, α⟩ a b gr
  have f₀ := b.fits_of f.small le_rfl
  have d := a.off.symm
  have c := v.const_D a.mem m d f₀ f
  have k := regular_K m (f.mono i.le)
  have r₀ := r T₀ a.mem
  have e := j.mono (v.const.inf (r₀ A) (r T m B)) (v.const.sup c (r₀ C)) <|
    (S.le_D_sup_of_cover f₀ f d s (cover.2.trans (Set.iUnion_smul_set (s : Set G) S.nhd).le) a.wide x l).trans (sup_le_sup_left inf_le_left _)
  rw [j.map_inf (r₀ A) (r T m B), j.map_sup c (r₀ C)] at e
  replace e := e.trans (sup_le_sup_right ((h.const c).ge.trans (h.D_le c a.regular k d gr)) _)
  rw [sup_right_comm, sup_comm (z _), ← excess_eq_zero₂, excess_inf_sup_eq_mul (j.on (r₀ A) (T₀.on_K ..))
    ((On _).sup (j.on (r₀ C) (T₀.on_K ..)) (h.on a.regular (T₀.on_K ..))) (j.on (r T m B) (On.compl (T.on_K ..) d))
    (h.on k (On.compl (T.on_K ..) d)), mul_eq_zero, excess_eq_zero₂, excess_eq_zero₂] at e
  exact e.resolve_right n

theorem misses_cell {T : ι → Frame Ω G P} {φ ψ : ι → Profile G} {E : Profile G} (m : ∀ i, T i ∈ v.frames) (f : ∀ i, S.Fits (T i) (ψ i))
    (inside : ∀ i, (φ i).Inside (ψ i)) (n : ∀ u ∈ S.nhd⁻¹ * tsupport E, ∃ i, ¬j ((T i).K (u • x) (ψ i)) ≤ z ((T i).K v.pt (φ i))) :
    ∀ᶠ c in v.cells, j (c.1.K x 0) ≤ j (c.1.K x E) ⊔ z (c.1.K v.pt c.2) := by
  choose δ p k using fun i => (inside i).exists_between
  refine thin_layer_induction (A := 0) (p := fun E => ∀ᶠ c in v.cells, j (c.1.K x 0) ≤ j (c.1.K x E) ⊔ z (c.1.K v.pt c.2)) (by simp) (by simp) ?_
  filter_upwards [thin_ne_zero, thin_support S.nhd_mem, eventually_all.2 fun i => ((ψ i).inside_lower (p i)).margin_right] with α ne s mg B u _ l b
  obtain ⟨a, q⟩ := DFunLike.ne_iff.1 ne
  have : α a ≤ E (a * u) := by simpa using le_add_self.trans l (a * u)
  obtain ⟨i, n⟩ := n u ⟨a⁻¹, by simpa using s (subset_tsupport _ q), a * u, subset_tsupport _ ((apply_pos.2 q).trans_le this).ne', by simp⟩
  filter_upwards [b, misses_layer h r (m i) ((f i).lower _) (k i) (margin_mono (margin_about (mg i) u) le_rfl (add_tsub_le_left (a := B)) le_rfl)
    ((T i).K_smul .. ▸ n)] with c a b
  exact a.trans (sup_le b le_sup_right)

end SteinbergRankThree.Orbit
