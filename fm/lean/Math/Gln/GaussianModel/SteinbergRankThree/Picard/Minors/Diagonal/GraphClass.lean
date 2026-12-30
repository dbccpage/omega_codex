import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.LogarithmicMetric
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.NefRatios
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.ProjectiveBundle
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Norms.Main

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Function Filter
open Bundles (logGap rpow_logb)
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {e : Edge ι} {o : Germ ι} {δ : Dˣ} {τ : (ι → Hs) → ℝ≥0}

theorem trop_firstRoot : Trop firstRoot := (trop_len_vec 0 1).sub (trop_len _ (by simp) 1)

theorem trop_secondRoot : Trop secondRoot := ((trop_len_vec 0 1).add (trop_len _ (by simp) 1)).sub (trop_canon 1)

namespace Germ

variable (o e δ) in
def Meets : Prop := ∀ᶠ g in o.𝒰, shift (g e.a) (g e.b) δ ∈ e.U ∧ ∀ z ∈ o.v.star, Bundles.Flat.Nearest (proj e.a) (proj e.b) e.U g z δ

theorem Meets.exists_has (h : o.Meets e δ) (r : ∀ R, Ratio R τ) (u : ∀ R, Dom R τ fun z => gap (unitMat δ • z e.a) (z e.b))
    (l : ∀ z, gap (unitMat δ • z e.a) (z e.b) ≤ τ z) : ∃ c, o.Has ⟨_, graph_mem e⟩ τ c := by
  refine Germ.exists_has fun R => h.mono fun g ⟨m, n⟩ => ?_
  let S := shift (g e.a) (g e.b) ⁻¹' e.U \ {δ}
  let w (z : ι → Hs) := ∏ᶠ ε ∈ S, gap (unitMat ε • z e.a) (z e.b)
  have t : Relations.SemiOn R ((Line.twist e).ω g) := (Line.twist e).nef g R
  have p (z) : 0 < (Line.twist e).ω g z := by simp [Line.twist]
  have a : Nef ⊥ ((Line.twist e).ω g * w) := by
    have := (nef_graphs.choose_spec.choose_spec ⊥ (unitMat '' S) (Set.Pairwise.image (((e.sparse.shift _ _).mono Set.sdiff_subset).imp
      fun _ _ h z => le_sup_left.trans (h z)))).comp (φ := fun z : ι → Hs => (z e.a, z e.b)) (by is_fn)
    simp only [finprod_mem_image (show Injective unitMat from Units.map_injective matL.injective).injOn] at this
    simp only [Pi.mul_def, Line.twist, Line.nsmul_ω]; exact this
  have b : (Line.graph e).ω g = (Line.twist e).ω g * ((fun z => gap (unitMat δ • z e.a) (z e.b)) * w) := funext fun z => congrArg (_ * ·) <| by
    refine .trans ?_ (finprod_mem_insert' (fun ε => gap (unitMat ε • z e.a) (z e.b)) (s := S) (a := δ) (by simp [S])
      ((e.sparse.subsingleton _ _ (z e.a) (z e.b)).finite.subset fun _ m => ⟨m.1.1, m.2⟩))
    rw [Set.insert_sdiff_self_of_mem (by exact m)]; rfl
  refine ⟨τ * w, fun z s => ?_, (r R).mul ⟨_, t, p, mul_comm _ w ▸ (a R).semiOn⟩, ?_, ?_⟩
  · rw [Pi.mul_apply, show w z = 1 from finprod_mem_eq_one_of_forall_eq_one fun ε m => Bundles.Flat.gap_of_far (n z s ε m.2 m.1), mul_one]
  · simpa [b] using (one_dom t p).mul ((u R).mul (.of_le fun z => le_refl (w z)))
  · simpa [b] using (dom_one t).mul ((Dom.of_le l).mul (.of_le fun z => le_refl (w z)))

theorem Meets.roots (h : o.Meets e δ) {c} (k : o.Has ⟨_, graph_mem e⟩ (fun z => logGap (unitMat δ • z e.a) (z e.b)) c) :
    (o.cl fun z => firstRoot (![unitMat δ, 1] • (z ∘ ![e.a, e.b]))) * (o.cl fun z => secondRoot (![unitMat δ, 1] • (z ∘ ![e.a, e.b]))) =
      -(c * (c - o.line ⟨_, canon_mem e.b⟩)) := by
  let ξ (z : ι → Hs) := (unitMat δ • z e.a).vec - (z e.b).vec
  let Λ (z : ι → Hs) := len (z e.b) (ξ z)
  have fn (i) : IsFn ⊥ (ξ · i) := by simp only [ξ, Pi.sub_apply]; is_fn
  have v (z) : ![ξ z 0, ξ z 1, 0] = ξ z := by ext i; fin_cases i <;> simp [ξ]
  have tm : Trop fun z : ι → Hs => Real.logb ℓ (len (z e.b) (unitMat δ • z e.a).vec) := by
    simpa using (trop_len_vec (0 : Fin 2) 1).comp ![unitMat δ, 1] ![e.a, e.b]
  have ta := trop_len (ι := ι) ![1, 0, 0] (by simp) e.b
  have pm (z : ι → Hs) : 0 < len (z e.b) (unitMat δ • z e.a).vec := by simp [len_vec]
  have M := has_logb (o := o) tm pm
  have prod (z : ι → Hs) : logGap (unitMat δ • z e.a) (z e.b) * len (z e.b) (unitMat δ • z e.a).vec = Λ z := by
    rw [logGap_eq, len_vec, min_mul_max, one_mul]
  have up (R) : Dom R Λ fun z => gap (unitMat δ • z e.a) (z e.b) := by
    simpa only [Pi.mul_def, rpow_logb (pm _), prod, Pi.one_apply, mul_one] using
      Dom.mul (R := R) ⟨_, fun z _ => Bundles.logGap_le_gap (unitMat δ • z e.a) (z e.b)⟩ (tm.ratio R).dom
  have nef (R) : NefOn ⊥ (region _ R) Λ := by
    obtain ⟨S, n, s⟩ := exists_forms R
    refine (NefOn.finsetSup (s := S) (ρ := fun a z => ‖(∑ i, a i • ξ z i) * ((z e.b).form a)⁻¹‖₊) fun a m => IsFn.nefOn ?_).congr fun z m => ?_
    · have : a ≠ 0 := fun e => n (e ▸ m)
      simp only [Algebra.smul_def]; is_fn
    · simp [Λ, s _ (mem_region_pi.1 m _), Finset.sup_apply, div_eq_mul_inv]
  have B := bundle (o := o) (E := ⟨_, graph_mem e⟩) e.b (fn 0) (fn 1) ((k.mul M).congr fun z _ => by simp only [v, prod, Λ]) fun n t => by
    simp only [v]
    refine h.exists_has (fun R => (Ratio.of_nef (nef R)).sup ((Ratio.of_nef (fn 1).nefOn).mul (t.ratio R))) (fun R => (up R).sup ?_)
      fun z => by grw [Bundles.gap_le_logGap, logGap_eq, inf_le_right]; exact le_sup_left
    refine (Dom.of_le fun z => ?_).trans (mul_one (M := (ι → Hs) → ℝ≥0) _ ▸ (up R).mul (((t.add ta).sub (trop_canon e.b)).ratio R).dom)
    have := mul_canon_le (z e.b) (ξ z) (by simp [ξ])
    simp only [Pi.mul_apply, NNReal.rpow_sub ell_pos.ne', NNReal.rpow_add ell_pos.ne', rpow_logb (len_pos_of_ne (ξ := ![1, 0, 0]) (by simp) _),
      rpow_logb (canon_pos _), ← mul_div_assoc, le_div_iff₀ (canon_pos _)]
    grw [mul_right_comm, this]; exact le_of_eq (by ring)
  have Z := (M.unit_one .one .rfl (A := fun z => Λ z ≤ 1) fun z => by simp [len_vec, Λ, ξ]).mul_eq_zero
    (Has.one.unit_one k (.trans (ν := ⟨_, twist_mem e⟩) (.of_below (.of_le rfl fun _ _ => mul_le_of_le_one_right' (graphGap_le_one ..)))
      (.of_positive (fun _ _ => by simp [Line.twist]) .zero)) (A := fun z => 1 ≤ Λ z) fun z => by simp [logGap_eq, Λ, ξ]) fun _ => le_total ..
  have K : (o.cl fun z => Real.logb ℓ (canon (z e.b))) = o.line ⟨_, canon_mem e.b⟩ :=
    o.cl_eq (has_positive (fun _ _ => canon_pos _) (.of_forall fun _ _ _ => (rpow_logb (canon_pos _)).symm))
  simp only [firstRoot, secondRoot, Pi.smul_apply', comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
  rw [o.cl_sub tm ta, o.cl_sub (tm.add ta) (trop_canon _), o.cl_add tm ta, ← K]
  linear_combination B + 2 * Z

end Germ

end SteinbergRankThree.Picard.Minors
