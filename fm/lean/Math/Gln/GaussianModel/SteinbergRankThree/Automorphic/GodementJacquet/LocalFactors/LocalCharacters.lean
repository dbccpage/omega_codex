import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Places
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.RamifiedCharacter

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Types

open NumberField GaussianFoundations.Ideles Filter Topology
open scoped Real

variable [Datum] {v : Place E} {θ η : Char (v.adicCompletion E)}

theorem comp_prime (χ a) : (Local.prime v).comp χ a = χ (atFin v a) := by
  rw [Local.comp_apply]; congr 2
  refine Units.ext (Prod.ext (add_zero _) (RestrictedProduct.ext _ _ fun w => ?_))
  show ev w (1 + adeleAt v (a.1 - 1)) = (fin w (atFin v a)).1
  obtain rfl | n := eq_or_ne w v
  · simp
  · simp [ev_adeleAt_ne n, fin_ne n]

@[simp] theorem depth_twist (t) : depth v (twist θ t) = depth v θ := by simp +contextual [depth, twist_apply]

theorem depth_le {n} : depth v θ ≤ n ↔ ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → θ u = 1 := by
  refine ⟨fun l u a b => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨r, p, h⟩ := exists_radius (θ.comp ⟨fin v, continuous_fin v⟩) v
  obtain ⟨k, q⟩ := exists_pow_lt v p
  exact Nat.sInf_mem (s := {n | ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → θ u = 1})
    ⟨k, fun u _ b => (congrArg θ (fin_self u)).symm.trans (h u (b.trans_lt q)).1⟩ u a
    (b.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le) l))

variable (v) in
theorem exists_depth (n) : ∃ θ, n ≤ depth v θ := by
  obtain ⟨χ, h⟩ := Automorphic.Standard.exists_ramified {v} fun v => pow_pos (inv_pos.2 (pnorm_pos v)) n
  obtain ⟨u, a, b, c⟩ := h v (by simp)
  exact ⟨(Local.prime v).comp χ, le_of_not_ge fun l => c (comp_prime χ u ▸ depth_le.1 l u a b.le)⟩

variable (v) in
def ϖ : (v.adicCompletion E)ˣ := fin v (primeIdele v)

@[simp] theorem norm_ϖ : ‖(ϖ v).1‖ = (pnorm v : ℝ)⁻¹ := norm_ev_primeIdele v
theorem comp_ϖ (χ) : (Local.prime v).comp χ (ϖ v) = χ (primeClass v) := (comp_prime χ _).trans (by simp only [ϖ, primeClass, primeIdele, fin_self])
theorem twist_ϖ (t) : twist θ t (ϖ v) = θ (ϖ v) * Circle.exp (-(t * Real.log (pnorm v))) := by simp [twist_apply]
theorem log_pnorm_pos : 0 < Real.log (pnorm v) := Real.log_pos (one_lt_pnorm' v)

theorem eq_twist {t} (h : ∀ u, ‖u.1‖ = 1 → θ u = η u) (e : θ (ϖ v) = η (ϖ v) * Circle.exp t) : θ = twist η (-t / Real.log (pnorm v)) := by
  ext1 u
  obtain ⟨n, k⟩ := exists_norm_eq_zpow u.ne_zero
  have o : ‖(u * ϖ v ^ n).1‖ = 1 := by simp [k, zpow_ne_zero _ (pnorm_pos v).ne']
  have : θ (u * ϖ v ^ n) = twist η (-t / Real.log (pnorm v)) (u * ϖ v ^ n) := by rw [h _ o, twist_apply, o]; simp
  simpa [twist_ϖ, e, div_mul_cancel₀ _ log_pnorm_pos.ne'] using this

theorem eq_twist_arg (h : ∀ u, ‖u.1‖ = 1 → θ u = η u) : θ = twist η (-(θ (ϖ v) / η (ϖ v) : Circle).1.arg / Real.log (pnorm v)) :=
  eq_twist h (by rw [Circle.exp_arg, mul_div_cancel])

theorem eq_one_of_depth (h : depth v θ = 0) (u) (e : ‖u.1‖ = 1) : θ u = 1 := depth_le.1 h.le u e (by simpa [e] using norm_sub_le_max u.1 1)

theorem exists_twist (a : depth v θ = 0) : ∃ t, θ = twist 1 t := ⟨_, eq_twist_arg (eq_one_of_depth a)⟩

theorem exists_twist_le (a : depth v θ = 0) (b : depth v η = 0) :
    ∃ t, θ = twist η t ∧ |t| ≤ π / 2 * ‖(θ (ϖ v) - η (ϖ v) : ℂ)‖ / Real.log (pnorm v) := by
  refine ⟨_, eq_twist_arg fun u e => by rw [eq_one_of_depth a u e, eq_one_of_depth b u e], ?_⟩
  rw [abs_div, abs_neg, abs_of_pos log_pnorm_pos]; gcongr
  simpa [Complex.angle_eq_abs_arg] using Complex.angle_le_mul_norm_sub (θ (ϖ v)).norm_coe (η (ϖ v)).norm_coe

variable (θ) in
theorem exists_period : ∃ c ≠ 0, Function.Periodic (twist θ) c :=
  ⟨-(2 * π) / Real.log (pnorm v), div_ne_zero (by simp) log_pnorm_pos.ne', fun t => twist_twist θ t _ ▸ (eq_twist (fun _ _ => rfl) (by simp)).symm⟩

variable (v) in
theorem finite_types (n) : {θ | depth v θ ≤ n ∧ θ (ϖ v) = 1}.Finite := by
  let U := (near (v.adicCompletion E) two_pos).toSubgroup
  have mem {u} : u ∈ U ↔ ‖u.1‖ = 1 := and_iff_left_of_imp fun e => (norm_sub_le_max _ _).trans_lt (by simp [e])
  have : CompactSpace U := isCompact_iff_compactSpace.1 <| by
    convert Units.isEmbedding_val₀.isCompact_preimage' (isCompact_sphere (0 : v.adicCompletion E) 1) fun x m =>
      ⟨.mk0 x (ne_of_mem_of_not_mem m (by simp)), rfl⟩
    ext; simpa using! mem
  let V := (near (v.adicCompletion E) (pow_pos (inv_pos.2 (pnorm_pos v)) n)).comap U.subtype continuous_subtype_val
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have one {θ} (l : depth v θ ≤ n) {u} (m : u ∈ V.toSubgroup) : θ u.1 = 1 := depth_le.1 l _ m.1 m.2.le
  refine .of_finite_image (f := fun θ (q : U ⧸ V.toSubgroup) => (θ q.out.1 : ℂ))
    ((Set.Finite.pi fun _ => (Polynomial.nthRootsFinset V.toSubgroup.index (1 : ℂ)).finite_toSet).subset ?_) fun θ a η b e => ?_
  · rintro _ ⟨θ, a, rfl⟩ q -
    refine (Polynomial.mem_nthRootsFinset Nat.card_pos _).2 ?_
    simpa using! congr(($(one a.1 (V.toSubgroup.pow_index_mem q.out)) : ℂ))
  · refine (eq_twist (η := η) (t := 0) (fun u m => ?_) (by simp [a.2, b.2])).trans (by simp)
    obtain ⟨x, k⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup ⟨u, mem.2 m⟩
    exact Circle.ext (by simpa [k, one a.1 x.2, one b.1 x.2] using congrFun e (⟨u, mem.2 m⟩ : U))

theorem bounded {f : Char (v.adicCompletion E) → ℝ} (c : ∀ θ, Continuous fun t => f (twist θ t)) (n) : ∀ᶠ C in atTop, ∀ θ, depth v θ ≤ n → f θ ≤ C := by
  have b (θ) : ∀ᶠ C in atTop, ∀ t, f (twist θ t) ≤ C := by
    obtain ⟨_, n, p⟩ := exists_period θ
    obtain ⟨C, h⟩ := ((p.comp f).compact_of_continuous n (c θ)).bddAbove
    exact (eventually_ge_atTop C).mono fun _ l t => (h ⟨t, rfl⟩).trans l
  filter_upwards [(finite_types v n).eventually_all.2 fun θ _ => b θ] with C h θ l
  let t := (θ (ϖ v)).1.arg / Real.log (pnorm v)
  simpa using h (twist θ t) ⟨by simpa, by simp [twist_ϖ, t, div_mul_cancel₀ _ log_pnorm_pos.ne']⟩ (-t)

end SteinbergRankThree.Analysis.Standard.Types
