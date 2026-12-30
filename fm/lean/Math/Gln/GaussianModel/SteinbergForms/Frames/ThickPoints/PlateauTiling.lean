import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {n : ℕ} {E : Cell G} {ψ : Fin n → Cell G} {g : Fin n → G} {ε : ℝ} {t : Width} {Y A : Ω.Sub Unit}

structure IsTiling (E : Cell G) (ψ : Fin n → Cell G) (g : Fin n → G) : Prop where
  disjoint : Pairwise fun i j => Disjoint ((ψ i).about (g i)) ((ψ j).about (g j))
  le (i) : (ψ i).about (g i) ≤ E

theorem exists_tiling (f : Profile G) (q : t.Pos) {p : Cell G → Prop} (h : ∀ t : Width, t.Pos → ∀ᶠ ψ in G.plateau t, p ψ) (e : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → Cell G) (g : Fin n → G), IsTiling (t • cube f) ψ g ∧ (∀ i, p (ψ i)) ∧ (t • cube f).area ≤ ∑ i, (ψ i).area + ε := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (G.vol t * (G.m * (f.peak ^ 2) ^ (G.m - 1)))
  obtain ⟨n, ψ, g, k, a, b⟩ := SteinbergRankThree.exists_tiling f (p := fun _ ψ => p (t • cube ψ)) (fun _ c z => by
    filter_upwards [(SteinbergRankThree.tendsto_smul_plateau (t := c) (inv_pos.2 z)).eventually (inv_mul_cancel₀ z.ne' ▸ eventually_plateau.1 (h _ (q.smul z)))] with ψ h
    rwa [← smul_cube (inv_pos.2 z), real_smul, scale_scale (q.smul z), show c • t * (fun _ => c⁻¹) = t by ext; simp [field]] at h) d
  have T : IsTiling (t • cube f) (fun i => t • cube (ψ i)) g := by
    constructor <;> simp only [← scale_about, ← cube_about]
    · exact fun i j n => disjoint_iff.2 (by rw [← scale_inf, ← cube_inf, (k.disjoint n).eq_bot]; exact (congrArg _ cube_zero).trans (scale_zero t))
    · exact fun i => by grw [k.about_le]
  refine ⟨n, _, g, T, a, ?_⟩
  have s : (cube (∑ i, (ψ i).about (g i))).area ≤ ∑ i, (cube (ψ i)).area := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons i s m ih =>
      grw [Finset.sum_cons, Finset.sum_cons, ← ih, ← area_about (g i) (cube (ψ i)), ← cube_about, ← area_sup_le, ← cube_sup]
      refine area_mono (cube_mono (Divisor.le_def.2 fun u => ?_))
      rw [Divisor.add_apply, Divisor.sup_apply, Divisor.sum_apply]
      obtain z | z := eq_or_ne ((ψ i).about (g i) u) 0
      · rw [z, zero_add]; exact le_sup_right
      · rw [Finset.sum_eq_zero fun j x => (Divisor.disjoint_def.1 (k.disjoint (ne_of_mem_of_not_mem x m)) u).resolve_right z, add_zero]; exact le_sup_left
  have r := area_cube_sub_le k.le
  grw [k.area_sum, b, add_sub_cancel_left] at r
  simp only [area_scale q, ← Finset.mul_sum]
  have := G.vol_pos q
  linear_combination l + G.vol t * (r + s)

namespace IsTiling

variable (h : IsTiling E ψ g)
include h

theorem area_sup : (Finset.univ.sup fun i => (ψ i).about (g i)).area = ∑ i, (ψ i).area := by simp [area_finsetSup (h.disjoint.set_pairwise _)]

theorem sum_le : ∑ i, (ψ i).area ≤ E.area := h.area_sup ▸ area_mono (Finset.sup_le fun i _ => h.le i)

theorem app (τ : Scaling G) : IsTiling (τ.app E) (fun i => τ.app (ψ i)) fun i => τ.aut (g i) := by
  constructor <;> simp only [← τ.app_about, τ.app_le_app]
  exacts [fun i j n => disjoint_iff.2 (by simp [← τ.app_inf, (h.disjoint n).eq_bot]), h.le]

theorem abs_acts (e : S.IsCell E) (c : ∀ i, S.IsCell (ψ i)) (y : v.field Y) (a : v.field A) :
    |E.area * v.acts E Y A - ∑ i, (ψ i).area * v.acts (ψ i) (v.act (g i)⁻¹ Y) A| ≤ (E.area - ∑ i, (ψ i).area) * exc ⊤ A := by
  have s (i) := (supp_subset (h.le i)).trans e.small
  have r (i) : v.acts ((ψ i).about (g i)) Y A = v.acts (ψ i) (v.act (g i)⁻¹ Y) A := by
    rw [← v.acts_act (c i) a (s i) (v.act.mem _ y), v.act.apply_inv_apply _ y]
  have le := Finset.sup_le (s := .univ) fun i _ => h.le i
  have k := v.area_mul_acts_sum (s := .univ) (fun i _ => s i) (h.disjoint.set_pairwise _) a Y
  have u := v.area_mul_acts_le e a le (Class.top _) (le_top (a := Y))
  have l := v.area_mul_acts_mono e a le Y
  simp only [r, area_about] at k
  rw [k] at u l
  rw [h.area_sup] at u
  rw [abs_of_nonneg (sub_nonneg.2 l)]; linarith

end IsTiling

end SteinbergForms
