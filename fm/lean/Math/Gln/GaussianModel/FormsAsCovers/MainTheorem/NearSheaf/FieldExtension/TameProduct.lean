import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.MatrixModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.NearlyExactLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Copy.Rows

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology Grand Grand.Limit
open Grand.Lift (Carrier)

variable {P K R : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [OpField K] [Ring R] [BigLength R]
  (E : Rows K (Y.all.deg H)) (γ c : Deg H) (χ : PolyFun (Deg H))

structure IsTame : Prop where
  splits {g : Deg H} : IsConvex (g + c).1 → E.Splits (Y.all.axes H) (g + #· • (Y.all.axes H).h)
  rank {g : Deg H} : IsConvex (g + c).1 → Mx.rk (E.one g) = χ g
  thick {g : Deg H} : IsConvex (g + c - (Y.all.axes H).h).1 → Tendsto (fun δ : ℝ => Mx.rk (E.act g (g + δ • γ) ((Y.all.cox H).form (δ • γ)).x)) (𝓝[>] 0) (𝓝 (χ g))

variable {E γ c χ} {g : Deg H} (M : Carrier K R)

theorem coef_mem (g : Deg H) (T U : Finset (Fin (d + 1))) :
    (Koszul.coef (Y.all.axes H).cen T U).1 ∈ Y.all.deg H (g + #T • (Y.all.axes H).h - (g + #U • (Y.all.axes H).h)) := by
  rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]
  refine sum_mem fun i m => ?_
  split_ifs with e
  · rw [← e, ← card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact zsmul_mem ((Y.all.axes H).mem i) _
  · exact zero_mem _

theorem Splits.exact (h : E.Splits (Y.all.axes H) (g + #· • (Y.all.axes H).h)) : Model.IsExactAt (Y.all.axes H) (E.wild M) g := by
  have val (v T) : (Model.koszul (Y.all.axes H) (E.wild M) (g + #· • (Y.all.axes H).h) v T).1 = ∑ U, mat M.φ (E.act _ _ (Koszul.coef (Y.all.axes H).cen T U).1) (v U).1 := by
    rw [Model.block_apply, Submodule.coe_sum]; exact sum_congr rfl fun U _ => val_act (coef_mem g T U) _
  obtain ⟨h, k, e⟩ := h
  refine fun v => ⟨fun z => ⟨fun W => ⟨_, ∑ U, mat M.φ (h W U) (v U).1, rfl⟩, funext fun T => Subtype.ext ?_⟩, fun ⟨w, e⟩ => e ▸ Model.koszul_koszul w⟩
  have := sum_congr (s₁ := univ) rfl fun U _ => congrArg (mat M.φ · (v U).1) (e T U)
  simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, ← mat_mat] at this
  rw [sum_comm] at this
  simp only [sum_add_distrib, ← map_sum, ← val, z, Pi.zero_apply, Submodule.coe_zero, map_zero, sum_const_zero, add_zero] at this
  simp only [val, mat_mat _ _ (E.one _), E.act_one (coef_mem ..)]
  exact this.trans ((Fintype.sum_eq_single T fun U n => by simp [n.symm]).trans (by simp))

namespace IsTame

variable (h : E.IsTame γ c χ)
include h

theorem good (m : IsConvex (g + c).1) : (Y.all.axes H).Good (E.wild M) g := by
  simpa using (Model.good_iff_exact (g := g)).2 (fun n => (h.splits (by rw [add_right_comm]; exact Divisors.add_mem m (nsmul_mem H.2 n))).exact M) 0

theorem length_wild_obj (m : IsConvex (g + c).1) : elen ((E.wild M).obj g) = moduleLength R M.V * .ofReal (χ g) := h.rank m ▸ mlen_range_mat M _

theorem toReal_elen_wild (m : IsConvex (g + c).1) : (elen ((E.wild M).obj g)).toReal = (moduleLength R M.V).toReal * χ g := by
  rw [h.length_wild_obj M m, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.rank m ▸ Mx.rk_nonneg _)]

omit h

variable (h : E.IsTame γ (Y.all.axes H).h χ)
include h

abbrev cx : (Y.all.axes H).Mod R := ⟨((Y.all.axes H).of R).obj (E.wild M), GradedComplexes.fin_of_good (g := 0) fun n =>
  have m : IsConvex (0 + n • (Y.all.axes H).h + (Y.all.axes H).h).1 := by rw [zero_add]; exact Divisors.add_mem (nsmul_mem H.2 n) H.2
  ⟨h.good M m, (h.length_wild_obj M m).trans_ne (ENNReal.mul_ne_top M.fin ENNReal.ofReal_ne_top)⟩⟩

theorem hilbert [NeZero d] : GradedComplexes.hilbert (h.cx M) = (moduleLength R M.V).toReal • χ :=
  Model.polyFun_ext fun _ m => (GradedComplexes.chi_of_good (h.good M (Divisors.add_mem m H.2))).trans (h.toReal_elen_wild M (Divisors.add_mem m H.2))

open Tests.Mods Language.Thick Large in
theorem thickOn [NeZero d] : FormsAsCovers.Near.ThickOn (Y.all.cox H) γ (h.cx M) := by
  have ray (n : ℕ) : IsConvex (n • (Y.all.axes H).h).1 := nsmul_mem H.2 n
  have norm {N : (Y.all.axes H).Mod R} {g} (m : IsConvex (g + (Y.all.axes H).h).1) (e : ∀ a j, N.obj.hl a j = (h.cx M).obj.hl (a + g) j) :
      ‖N‖ = ∑ n ∈ range (d + 1), (h.cx M).obj.chi (n • (Y.all.axes H).h + g) := by
    have k (n : ℕ) : IsConvex (n • (Y.all.axes H).h + g + (Y.all.axes H).h).1 := by rw [add_assoc]; exact Divisors.add_mem (ray n) m
    rw [FinPart.norm_def, N.obj.esize_eq 0 fun j l n _ => by rw [e, cohomologyLength_of_good₂ (h.good M (k n)), ite_eq_right (abs_pos.1 l)]]
    simp only [e, fun n => cohomologyLength_of_good₂ (h.good M (k n)), tsum_ite_eq, fun n => GradedComplexes.chi_of_good (h.good M (k n))]
    exact ENNReal.toReal_sum fun n _ => (h.length_wild_obj M (k n)).trans_ne (ENNReal.mul_ne_top M.fin ENNReal.ofReal_ne_top)
  have cont (a) : Tendsto (fun δ : ℝ => (h.cx M).obj.chi (a + δ • γ)) (𝓝[>] 0) (𝓝 ((h.cx M).obj.chi a)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    let ⟨_, z, k⟩ := Model.exists_chi_near (Y.all.cox H).toAmple (h.cx M) a p; (Model.eventually_slight γ z).mono fun _ s => k _ s.1 s.2
  have lim := tendsto_finsetSum (range (d + 1)) fun n _ => ((cont (n • (Y.all.axes H).h)).const_add ((h.cx M).obj.chi (n • (Y.all.axes H).h))).sub
    (((h.thick (g := n • (Y.all.axes H).h) (by rw [add_sub_cancel_right]; exact ray n)).const_mul (moduleLength R M.V).toReal).const_mul 2)
  rw [sum_eq_zero fun n _ => by rw [GradedComplexes.chi_of_good (h.good M (Divisors.add_mem (ray n) H.2)), h.toReal_elen_wild M (Divisors.add_mem (ray n) H.2)]; ring] at lim
  refine squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) ((Model.eventually_slight γ one_pos).mono fun δ s => ?_) lim
  replace s : IsConvex (δ • γ + (Y.all.axes H).h).1 := by have := s.1; rwa [one_smul, add_comm] at this
  beta_reduce
  generalize e : (Y.all.cox H).form (δ • γ) = y
  replace e : y.g = δ • γ := e ▸ rfl
  have := norm_cone_le (E := h.cx M) (X := (tw y.g).obj (h.cx M)) (Y := res y (h.cx M)) (u := ObjectProperty.homMk ((h.cx M).obj.times y.cen y.g))
    (f := ObjectProperty.homMk (Descent.toCone _)) (FinPart.isTri_iff.2 (Descent.tri_cone _))
  rw [norm (N := h.cx M) (g := 0) (by rw [zero_add]; exact H.2) (by simp), norm (N := (tw y.g).obj _) s fun a j => e ▸ cohomologyLength_twist₂ .., ← le_sub_iff_add_le, lowRank,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib] at this
  refine this.trans_eq (sum_congr rfl fun n _ => ?_)
  rw [add_zero]; congr 2
  have i : (h.cx M).obj ≅ ((Y.all.axes H).Q R).obj (((Y.all.axes H).cech R).obj _) := (h.cx M).obj.complexIso ≪≫ asIso (((Y.all.axes H).Q R).map (((Y.all.axes H).toCech R).app _))
  have sat := (Y.all.axes H).saturated_cech (h.cx M).obj.cx
  have m : y.x ∈ Y.all.deg H (n • (Y.all.axes H).h + y.g - n • (Y.all.axes H).h) := by simpa using y.mem
  rw [← e] at s ⊢
  refine (congrArg _ (hrank_times sat i y.cen ..)).trans ((rank_model i (sat _) (sat _) ..).symm.trans ?_)
  rw [rank_model (X := h.cx M) (.refl _) (h.good M (Divisors.add_mem (ray n) H.2)) (h.good M (by rw [add_assoc]; exact Divisors.add_mem (ray n) s)),
    erank_act (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (E.wild M))]
  exact (congrArg _ (erank_eq _ (val_act m) (E.act_one m))).trans (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Mx.rk_nonneg _)])

end IsTame

end FormsAsCovers.Summit.Near.Copy.Rows
