import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.DependentPencils
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMonomial

noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory Filter Leading

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tate] {D : TwistData₂ K (Fin 2) Unit}

theorem TwistData₂.IsStandard.leading (h : D.IsStandard) : D.toTwist.Leading := by
  refine ⟨fun {L} Y e => ?_⟩
  let p := toriPolar (Fin 2 × Fin 2)
  let E := D.copies Y.copy Y.apart ()
  let y (b : Fin 2 × Fin 2) := Y.y b.1 b.2
  let T (a : LatticeDegree σ _ _ _) := L.lat (p.cocycle 1 * a.cocycle) (p.weight 1 * a.weight)
  let d (b) := theta (σ := σ) (H := Fin 2 × Fin 2 → Odometer) (y b)
  have fits (y) : E.Fits L y T (theta <| y ·) := TwistData₂.fits y (setup_avoid Y) (p.isGood one_pos)
  have base : IsKept (H := Fin 2 × Fin 2 → Odometer) (p.cocycle (σ := σ) 1) (p.weight 1) := ⟨p.isMetric _, p.keeps_weight _⟩
  let S : AddSubmonoid ((LatticeDegree σ (Fin 2 × Fin 2 → Clˣ) (Fin 2 × Fin 2 → Period) (Fin 2 × Fin 2 → Odometer) × (Fin 2 →₀ ℕ)) × _) :=
    ⟨⟨{x | IsKept x.1.1.cocycle x.1.1.weight ∧ (Additive.ofMul x.1.1.cocycle, x.1.2) = x.2},
    fun a b => ⟨a.1.mul b.1, congrArg₂ (· + ·) a.2 b.2⟩⟩, .one, rfl⟩
  have same := mixed_congr S (d := count E y T d) (e := Y.count (p.cocycle 1)) fun x ⟨a, b⟩ => by rw [← b, ← Y.count_eq (base.mul a), setup_lat]; rfl
  let θ (u) : S := ⟨((theta u, 0), u.degree), u.isKept 1, rfl⟩
  let z (i) : S := ⟨((0, .single i 1), 0, .single i 1), .one, rfl⟩
  let l : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  have std (k) : (E.pencil k).a = (k, 0) ∧ (E.pencil k).b = (k, 1) ∧ (E.pencil k).n = 1 :=
    ⟨congr((k, ($h.pencil).a)), congr((k, ($h.pencil).b)), congrArg (α := Pencil (Fin 2)) (·.n) h.pencil⟩
  have plain : mixed (l.map d) (fun a => (latticeDim (T (a + E.margin d))).toReal) = realModuleDim₂ (L.sections (p.cocycle 1)) := by
    obtain ⟨c, -, r⟩ := L.exists_realModuleDim_sections_eq p
    refine tendsto_nhds_unique (IsAffine.tendsto (List.forall_mem_map.2 fun b _ => affine_net (((fits y).net b).shift _) fun _ => (fits y).finite _)) ?_
    rw [r 1 one_pos, ← add_zero (1 : ℝ)]
    refine ((((tendsto_const_div_atTop_nhds_zero_nat 7).const_add 1).pow _).const_mul c).congr' ((eventually_gt_atTop 0).mono fun k _ => ?_)
    have s : k • (l.map d).sum + E.margin d = ∑ _ : Fin (k + 6), ∑ b, d b := by
      simp only [l, TwistData₂.margin, std, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_const, List.map, List.sum_cons, List.sum_nil]; module
    have t : (∑ _ : Fin (k + 6), ∑ b, d b).cocycle = p.cocycle 1 ^ (k + 6) := by simp [d, y, e, Character.prod_eval, p]
    have m := base.mul (show IsKept (∑ _ : Fin (k + 6), ∑ b, d b).cocycle (∑ _ : Fin (k + 6), ∑ b, d b).weight by
      simp only [LatticeDegree.cocycle_sum, LatticeDegree.weight_sum]; exact .prod fun _ => .prod fun _ => Character.isKept ..)
    dsimp only
    rw [s, latticeDim, Label.span_lat, L.T_eq_sections m.1 m.2, t, ← pow_succ', ← L.sections_congr (p.cocycle_nat_mul _ 1), ← realModuleDim₂, r _ (by positivity),
      show Fintype.card (Var (Fin 2 × Fin 2 → Clˣ)) = 4 by simp, show (l.map d).length = 4 from rfl]
    push_cast; field_simp; ring
  have four := plain.symm.trans (mixed_plain (fits y) (l := l) (by decide) (by decide))
  have det := determinant_count (fits y) (fun u => (fits fun _ => u).net 0) (h.areCopies _ _) (fun a => ⟨_, _, (p.isGood one_pos).isNefApproximable_of_isGood.mul a.isFair_twist, le_rfl⟩)
    (b := .refl _) (i := id) std (by simp) (fun _ => rfl) theta_mul_div
  rw [show l.length = 4 from rfl] at four
  refine ⟨(same (l.map (θ <| y ·))).symm.trans ?_, (congrArg _ (funext₂ fun u v => (same [z 0, θ u, θ v, z 1]).symm)).trans (det.trans ?_)⟩
  · exact eq_div_of_mul_eq (by simp) (.trans (by rw [mul_comm]; exact congrArg (· * _) (by norm_num)) four.symm)
  · change -4 * mixed (l.map (d ·, 0)) _ = _; linarith

end SteinbergRankThree.Isogeny
