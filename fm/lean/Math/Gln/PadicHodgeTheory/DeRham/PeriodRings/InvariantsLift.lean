import Gln.PadicHodgeTheory.DeRham.Invariants.AxSenTate

noncomputable section

namespace DeRhamLocal.ControlsAux

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
theorem q_pos : 0 < 𝐪 := inv_pos.2 (two_pos.trans_le two_le_p)
theorem q_le : 𝐪 ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos two_le_p

theorem sum_out_mul {H M : Type} [Group H] [AddCommMonoid M] {J : Subgroup H} [Fintype (H ⧸ J)]
    (G : H → M) (inv : ∀ g, ∀ u ∈ J, G (g * u) = G g) (h : H) :
    ∑ q : H ⧸ J, G (h * q.out) = ∑ q : H ⧸ J, G q.out := by
  refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun q => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J (h * q.out)
  have e : (MulAction.toPerm h q : H ⧸ J) = QuotientGroup.mk (h * q.out) := by
    rw [MulAction.toPerm_apply]
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [e, hu, inv _ _ u.2]

theorem smul_toInterval_teichmuller (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) :
    g • ainfToRobbaInterval p (WittVector.teichmuller p x) = ainfToRobbaInterval p (WittVector.teichmuller p (g • x)) := by
  rw [smul_eq_robbaIntervalMap, robbaIntervalMap_toInterval, WittVector.map_teichmuller]
  rfl

theorem norm_smul_robbaInterval (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : ‖g • b‖ = ‖b‖ := norm_robbaIntervalMap _ b

theorem smul_comm_robbaInterval (g : PadicAbsoluteGaloisGroup₃ p) (c : ℚ_[p]) (b : ExtendedRobbaInterval p) : g • c • b = c • g • b := map_smul (robbaIntervalMap (.gal g)) c b

theorem galoisPadicComplex_algebraMap (g : PadicAbsoluteGaloisGroup₃ p) (c : ℚ_[p]) : galoisPadicComplex g (algebraMap ℚ_[p] ℂ_[p] c) = algebraMap ℚ_[p] ℂ_[p] c := by
  rw [← (thetaI p).commutes, ← thetaI_smul, smul_eq_robbaIntervalMap, AlgHom.commutes]

theorem continuous_thetaI : Continuous (thetaI p) :=
  AddMonoidHomClass.continuous_of_bound (thetaI p) 1 fun b => by simpa using norm_thetaI_le b

theorem exists_trace_one {U : Set (PadicAbsoluteGaloisGroup₃ p)} (hU : U ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p)) {c : ℝ} (lt : 1 < c) :
    ∃ (J : Subgroup (chi p).ker) (_ : J.FiniteIndex) (β : ExtendedRobbaInterval p), (∀ u ∈ J, (u : PadicAbsoluteGaloisGroup₃ p) ∈ U) ∧ ‖β‖ ≤ c ∧
      (∀ u ∈ J, (u : PadicAbsoluteGaloisGroup₃ p) • β = β) ∧ ∑ᶠ h : (chi p).ker ⧸ J, (h.out : PadicAbsoluteGaloisGroup₃ p) • β = 1 := by
  obtain ⟨l, hl, -⟩ := exists_level hU ∅ (by simp)
  obtain ⟨a, v, fix, nv, hv⟩ := l.exists_trace_one lt
  have := l.finiteIndex
  let : Fintype ((chi p).ker ⧸ l.J) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hv
  have vfix : ∀ h : (chi p).ker, (h : PadicAbsoluteGaloisGroup₃ p) • v = v := by
    intro h
    have e := congrArg ((h : PadicAbsoluteGaloisGroup₃ p) • ·) hv
    have s := sum_out_mul (J := l.J) (fun g => ainfToRobbaInterval p (WittVector.teichmuller p (g • a)))
      (fun g u hu => by rw [mul_smul, fix u hu]) h
    simp only [smul_mul', smul_one, Finset.smul_sum, smul_toInterval_teichmuller] at e
    simp only [mul_smul] at s
    exact left_inv_eq_right_inv ((mul_comm _ _).trans (s ▸ e)) hv
  have bs : ∀ h : (chi p).ker, (h : PadicAbsoluteGaloisGroup₃ p) • (ainfToRobbaInterval p (WittVector.teichmuller p a) * v) =
      ainfToRobbaInterval p (WittVector.teichmuller p (h • a)) * v := fun h => by
    rw [smul_mul', smul_toInterval_teichmuller, vfix]
    rfl
  refine ⟨l.J, l.finiteIndex, ainfToRobbaInterval p (WittVector.teichmuller p a) * v, hl, (norm_mul_le _ _).trans ?_,
    fun u hu => ?_, ?_⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_toInterval_le_one _)).trans nv
  · rw [bs, fix u hu]
  · simp only [finsum_eq_sum_of_fintype, bs]
    rw [← Finset.sum_mul, hv]

def pairs (c : ℂ_[p]) : Submodule (ExtendedRobbaInterval p) (ExtendedRobbaInterval p × ExtendedRobbaInterval p) where
  carrier := {x | thetaI p x.2 = thetaI p x.1 * c}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add, map_add] at hx hy ⊢
    rw [hx, hy, add_mul]
  smul_mem' b x hx := by
    simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, map_mul] at hx ⊢
    rw [hx, mul_assoc]

theorem mem_pairs {c : ℂ_[p]} {x : ExtendedRobbaInterval p × ExtendedRobbaInterval p} : x ∈ pairs c ↔ thetaI p x.2 = thetaI p x.1 * c := Iff.rfl

theorem isClosed_pairs (c : ℂ_[p]) : IsClosed (pairs c : Set (ExtendedRobbaInterval p × ExtendedRobbaInterval p)) :=
  isClosed_eq (continuous_thetaI.comp continuous_snd) ((continuous_thetaI.comp continuous_fst).mul continuous_const)

theorem ultra_prod : IsUltrametricDist (ExtendedRobbaInterval p × ExtendedRobbaInterval p) := ⟨fun x y z => by
  simp only [Prod.dist_eq]
  refine max_le ((IsUltrametricDist.dist_triangle_max _ y.1 _).trans ?_)
    ((IsUltrametricDist.dist_triangle_max _ y.2 _).trans ?_)
  · exact max_le_max (le_max_left _ _) (le_max_left _ _)
  · exact max_le_max (le_max_right _ _) (le_max_right _ _)⟩

@[reducible] def pairsAction {c : ℂ_[p]} (fix : ∀ g ∈ (chi p).ker, galoisPadicComplex g c = c) :
    DistribMulAction (chi p).ker (pairs c) where
  smul h x := ⟨(h : PadicAbsoluteGaloisGroup₃ p) • x.1, by
    rw [mem_pairs, Prod.smul_fst, Prod.smul_snd, thetaI_smul, thetaI_smul, mem_pairs.1 x.2, map_mul, fix h h.2]⟩
  one_smul x := Subtype.ext (one_smul (PadicAbsoluteGaloisGroup₃ p) x.1)
  mul_smul g h x := Subtype.ext (mul_smul (g : PadicAbsoluteGaloisGroup₃ p) (h : PadicAbsoluteGaloisGroup₃ p) x.1)
  smul_zero h := Subtype.ext (smul_zero (h : PadicAbsoluteGaloisGroup₃ p))
  smul_add h x y := Subtype.ext (smul_add (h : PadicAbsoluteGaloisGroup₃ p) x.1 y.1)

theorem smul_smul_prod (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) (x : ExtendedRobbaInterval p × ExtendedRobbaInterval p) : g • b • x = (g • b) • g • x :=
  Prod.ext (smul_mul' g b x.1) (smul_mul' g b x.2)

theorem exists_lift_of_small {b : ExtendedRobbaInterval p} (small : ‖b‖ ≤ 1 / 2)
    (fix : ∀ g ∈ (chi p).ker, galoisPadicComplex g (thetaI p b) = thetaI p b) : ∃ a ∈ LamInf p, thetaI p a = thetaI p b := by
  have := ultra_prod (p := p)
  have : CompleteSpace (pairs (thetaI p b)) := (isClosed_pairs _).completeSpace_coe
  let := pairsAction fix
  have coe : ∀ (h : (chi p).ker) (x : pairs (thetaI p b)), (h • x).1 = (h : PadicAbsoluteGaloisGroup₃ p) • x.1 := fun _ _ => rfl
  obtain ⟨w, wfix, near⟩ := exists_fixed_near (H := (chi p).ker) (W := pairs (thetaI p b))
    (fun h w => by
      rw [Submodule.coe_norm, Submodule.coe_norm, coe, Prod.norm_def, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
        norm_smul_robbaInterval, norm_smul_robbaInterval])
    (c := 3 / 2) (by norm_num) (fun w η pos => by
      have cont : Continuous fun g : PadicAbsoluteGaloisGroup₃ p => g • w.1 := (continuous_orbit_robbaInterval w.1.1).prodMk (continuous_orbit_robbaInterval w.1.2)
      have hU : {g : PadicAbsoluteGaloisGroup₃ p | ‖g • w.1 - w.1‖ < η} ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p) :=
        (isOpen_lt (cont.sub continuous_const).norm continuous_const).mem_nhds (by simpa using pos)
      obtain ⟨J, fin, β, hJ, nβ, βfix, tr⟩ := exists_trace_one hU (c := 3 / 2) (by norm_num)
      let : Fintype ((chi p).ker ⧸ J) := Fintype.ofFinite _
      refine ⟨J, fin, DistribSMul.toAddMonoidHom _ β, fun u hu => (hJ u hu).le, fun x => ?_, fun u hu x => ?_,
        fun x => ?_⟩
      · exact (norm_smul_le β x.1).trans (mul_le_mul_of_nonneg_right nβ (norm_nonneg _))
      · refine Subtype.ext ?_
        simp only [DistribSMul.toAddMonoidHom_apply, coe, Submodule.coe_smul]
        rw [smul_smul_prod, βfix u hu]
      · refine Subtype.ext ?_
        rw [finsum_eq_sum_of_fintype] at tr ⊢
        simp only [DistribSMul.toAddMonoidHom_apply, coe, Submodule.coe_smul, Submodule.coe_sum, smul_smul_prod,
          Subgroup.coe_inv, smul_inv_smul]
        rw [← Finset.sum_smul, tr, one_smul])
    (w := ⟨(1, b), by simp [mem_pairs]⟩) (δ := 1 / 2) (by norm_num) (fun h => by
      rw [Submodule.coe_norm, Submodule.coe_sub, coe, Prod.norm_def]
      refine max_le (by simp) ?_
      simp only [Prod.smul_mk, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      simpa [norm_smul_robbaInterval] using small)
  have lt : ‖1 - w.1.1‖ < 1 := by
    rw [norm_sub_rev]
    exact ((norm_fst_le (w.1 - (1, b))).trans near).trans_lt (by norm_num : (3 / 2 * (1 / 2) : ℝ) < 1)
  obtain ⟨v, hv⟩ : ∃ v, w.1.1 * v = 1 := by
    have := (Units.oneSub _ lt).isUnit
    rw [Units.val_oneSub, sub_sub_cancel] at this
    exact this.exists_right_inv
  refine ⟨w.1.2 * v, mem_LamInf_iff.2 fun g hg => ?_, ?_⟩
  · have e : g • w.1 = w.1 := congrArg Subtype.val (wfix ⟨g, hg⟩)
    have e₁ : g • w.1.1 = w.1.1 := congrArg Prod.fst e
    have e₂ : g • w.1.2 = w.1.2 := congrArg Prod.snd e
    have e₃ := congrArg (g • ·) hv
    simp only [smul_mul', smul_one, e₁] at e₃
    rw [smul_mul', e₂, left_inv_eq_right_inv ((mul_comm _ _).trans e₃) hv]
  · rw [map_mul, mem_pairs.1 w.2, mul_right_comm, ← map_mul, hv, map_one, one_mul]

theorem exists_lift {c : ℂ_[p]} (fix : ∀ g ∈ (chi p).ker, galoisPadicComplex g c = c) : ∃ a ∈ LamInf p, thetaI p a = c := by
  obtain ⟨r, hr⟩ := NormedField.exists_lt_norm ℚ_[p] (max ‖c‖ 2)
  have two : 2 < ‖r‖ := (le_max_right _ _).trans_lt hr
  have rpos : 0 < ‖r‖ := two_pos.trans two
  have ne : r ≠ 0 := norm_pos_iff.1 rpos
  obtain ⟨x, hx⟩ := exists_sharp_eq (c := r⁻¹ • c) (by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ rpos, mul_one]
    exact ((le_max_left _ _).trans_lt hr).le)
  have e : thetaI p (r⁻¹ • ainfToRobbaInterval p (WittVector.teichmuller p x)) = r⁻¹ • r⁻¹ • c := by
    rw [map_smul, thetaInterval_toInterval, theta_teichmuller, hx]
  obtain ⟨a, ha, ea⟩ := exists_lift_of_small (b := r⁻¹ • ainfToRobbaInterval p (WittVector.teichmuller p x)) (by
    rw [norm_smul, norm_inv, one_div]
    exact (mul_le_of_le_one_right (by positivity) (norm_toInterval_le_one _)).trans (inv_anti₀ two_pos two.le))
    (fun g hg => by rw [e]; simp only [Algebra.smul_def, map_mul, galoisPadicComplex_algebraMap, fix g hg])
  refine ⟨r • r • a, (LamInf p).smul_mem ((LamInf p).smul_mem ha r) r, ?_⟩
  rw [map_smul, map_smul, ea, e, smul_inv_smul₀ ne, smul_inv_smul₀ ne]

end DeRhamLocal.ControlsAux
