import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Schur
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.EulerFactors
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Whittaker

noncomputable section

open NumberField Finset Science.SphericalFunctions
open LocalHarmonicAnalysis.Sph (ind)

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k r : ℕ} {W : Local v n → ℂ} {μ : Fin n → ℤ}

local notation "𝒪" => v.adicCompletionIntegers K

theorem twoRho_add (μ ν : Fin n → ℤ) : twoRho (μ + ν) = twoRho μ + twoRho ν := by simp [twoRho, add_mul, sum_add_distrib]

@[simp] theorem twoRho_zero : twoRho (0 : Fin n → ℤ) = 0 := by simp [twoRho]

theorem twoRho_one : twoRho (1 : Fin n → ℤ) = 0 := by
  refine self_eq_neg.1 ((Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).trans (sum_neg_distrib _))
  simp only [Pi.one_apply, Fin.revPerm_apply, Fin.val_rev]; omega

theorem delta_eq (μ : Fin n → ℤ) : (SymplecticTransfer.δnh v μ : ℂ) = (root v ^ twoRho μ)⁻¹ := by
  rw [SymplecticTransfer.δnh, twoRho, zpow_sum' (root_ne_zero v), ← prod_inv_distrib, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [root_eq_exp, ← Complex.ofReal_zpow, ← Complex.ofReal_inv, ← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_neg,
    show SymplecticTransfer.qv v = RamanujanSelberg.q v from rfl, Real.rpow_def_of_pos (q_pos v)]
  congr 2; push_cast; ring

def profile (W : Local v n → ℂ) (μ : Fin n → ℤ) : ℂ := root v ^ twoRho μ * W (torusAt v μ)

def FlatAt (W : Local v n → ℂ) (μ : Fin n → ℤ) : Prop :=
  ∀ u ∈ upperUnipotent (v.adicCompletion K) n, u ∈ RamanujanSelberg.KO v n → ∀ g, W (torusAt v μ * u * g) = W (torusAt v μ * g)

theorem profile_elementary (hW : Fixed (RamanujanSelberg.KO v n) W) (flat : FlatAt W μ) (le : r ≤ n) :
    profile (act (elementary v n r) W) μ = ∑ S ∈ powersetCard r univ, profile W (μ + ind S) := by
  wlog ne : W (torusAt v μ) ≠ 0 generalizing W
  · have h1 := this (W := fun g => W g + 1) (fun k hk g => by simp only [hW k hk]) (fun u hu hk g => by simp only [flat u hu hk])
      (by simp [not_not.1 ne])
    have h2 := this (W := fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) one_ne_zero
    simp only [profile, act_fun_add, mul_add, sum_add_distrib] at h1 h2 ⊢
    linear_combination h1 - h2
  have h := (heckeOperator_torus_iff (isUniformizer v) hW flat le (act (elementary v n r) W (torusAt v μ) / W (torusAt v μ))).1 (by
    rw [div_mul_cancel₀ _ ne]; simp [elementary, le, act_doubleCoset, sqrtCard_eq, root_ne_zero])
  simp only [sqrtCard_eq, smul_eq_mul] at h
  rwa [mul_left_comm, div_mul_cancel₀ _ ne] at h

theorem mem_orbit_iff {x y : Local v n} : (y : _ ⧸ RamanujanSelberg.KO v n) ∈ (finite_orbit' x).toFinset ↔
    ∃ k ∈ RamanujanSelberg.KO v n, ∃ k' ∈ RamanujanSelberg.KO v n, y = k * x * k' := by
  have (k : RamanujanSelberg.KO v n) : k • (x : _ ⧸ RamanujanSelberg.KO v n) = (k.1 * x : Local v n) := rfl
  simp only [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff, this, QuotientGroup.eq, Subtype.exists, exists_prop]
  exact exists_congr fun k => and_congr_right fun _ => ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨k', h, rfl⟩; rwa [inv_mul_cancel_left]⟩

theorem torusAt_one_comm (g : Local v n) : Commute (torusAt v 1) g := Matrix.GeneralLinearGroup.ext fun i j => by
  rw [torus_mul_apply, mul_torus_apply]; exact mul_comm _ _

theorem act_dual_elementary (hW : Fixed (RamanujanSelberg.KO v n) W) (le : r ≤ n) (g : Local v n) :
    act (push dual (elementary v n r)) W (g * torusAt v 1) = act (elementary v n (n - r)) W g := by
  let x (r : ℕ) : Local v n := torusAt v fun i => if (i : ℕ) < r then 1 else 0
  let φ (c : Local v n ⧸ RamanujanSelberg.KO v n) : Local v n ⧸ RamanujanSelberg.KO v n := (torusAt v 1 * dual c.out : Local v n)
  have mk (y : Local v n) : φ y = (torusAt v 1 * dual y : Local v n) := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) y
    simp only [φ, e, map_mul, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ (dual_mem_maximalCompact₂ k.2)
  have inv (c) : φ (φ c) = c := QuotientGroup.induction_on c fun y => by simp [mk, torusAt, torus_neg]
  have maps {r s} (e : r + s = n) (c) (hc : c ∈ (finite_orbit' (x r)).toFinset) : φ c ∈ (finite_orbit' (x s)).toFinset := by
    induction c using QuotientGroup.induction_on with | H y => ?_
    obtain ⟨k, hk, k', hk', rfl⟩ := mem_orbit_iff.1 hc
    obtain ⟨w, hw, conj⟩ := exists_torus_comp_perm (R := 𝒪) (ϖ := SymplecticTransfer.unif v) (fun i : Fin n => if (i : ℕ) < s then 1 else 0) Fin.revPerm
    replace hw : w ∈ RamanujanSelberg.KO v n := hw
    have flip : torusAt v 1 * dual (x r) = w * x s * w⁻¹ := by
      rw [← conj, dual_torusAt, ← torus_add]
      congr 1; funext i
      simp only [Pi.add_apply, Pi.one_apply, Pi.neg_apply, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      split_ifs <;> omega
    rw [mk, mem_orbit_iff]
    refine ⟨dual k * w, mul_mem (dual_mem_maximalCompact₂ hk) hw, w⁻¹ * dual k', mul_mem (inv_mem hw) (dual_mem_maximalCompact₂ hk'), ?_⟩
    rw [map_mul, map_mul, ← mul_assoc, (torusAt_one_comm _).left_comm, flip]; group
  simp only [elementary, le, Nat.sub_le, if_true, Nat.sub_sub_self le, mul_comm (n - r), doubleCoset, map_smul, map_sum, push_point,
    LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, act_point, mul_assoc]
  exact congrArg _ (sum_nbij' φ φ (maps (by omega)) (maps (by omega)) (fun c _ => inv c) (fun c _ => inv c)
    fun c _ => (apply_mul_out hW _ _).symm)

theorem profile_dual_elementary (hW : Fixed (RamanujanSelberg.KO v n) W) (flat : FlatAt W (μ - 1)) (le : r ≤ n) :
    profile (act (push dual (elementary v n r)) W) μ = ∑ S ∈ powersetCard r univ, profile W (μ - ind S) := by
  conv_lhs => rw [← sub_add_cancel μ 1, profile, twoRho_add, twoRho_one, add_zero, torusAt, torus_add, act_dual_elementary hW le,
    ← profile, profile_elementary hW flat (Nat.sub_le ..)]
  refine sum_nbij' compl compl ?_ ?_ (by simp) (by simp) fun S _ => congrArg _ (funext fun i => by by_cases h : i ∈ S <;> simp [ind, h])
  all_goals simp +contextual [card_compl, Nat.sub_sub_self le]

theorem superdiagonalSum_eq_superSum_matrix {R : Type} [CommRing R] (x : Matrix (Fin n) (Fin n) R) : SymplecticTransfer.supA x = superSum x := by
  simp [SymplecticTransfer.supA, superSum, Fin.covBy_iff, Nat.covBy_iff_add_one_eq, eq_comm]

structure IsWhittakerAt (W : Local v n → ℂ) : Prop where
  fixed : Fixed (RamanujanSelberg.KO v n) W
  left : ∀ u ∈ upperUnipotent (v.adicCompletion K) n, ∀ g, W (u * g) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (superSum u.val) * W g

namespace IsWhittakerAt

protected theorem act (h : IsWhittakerAt W) {t} (ht : t ∈ keeping (RamanujanSelberg.KO v n)) : IsWhittakerAt (act t W) :=
  ⟨ht W h.1, fun u hu => act_left_of_eq t (h.2 u hu)⟩

theorem flatAt (h : IsWhittakerAt W) (anti : Antitone μ) : FlatAt W μ := fun u hu hk g => by
  have mem : _ ∈ RamanujanSelberg.KO v n := torus_conj_mem_maximalCompact (isUniformizer v) anti hu hk
  have := h.2 _ (torus_conj_mem (ϖ := SymplecticTransfer.unif v) μ hu) (torusAt v μ * g)
  rwa [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv, Circle.coe_one, one_mul, mul_assoc, inv_mul_cancel_left] at this
  refine (RamanujanSelberg.HeckeCosetSatake.nle _).2 (sum_mem fun i _ => sum_mem fun j _ => ?_)
  split_ifs
  exacts [(RamanujanSelberg.HeckeCosetSatake.nle _).1 ((mem_maximalCompact_iff_integral_inv.1 mem).1 i j), zero_mem _]

theorem profile_eq_zero (h : IsWhittakerAt W) (unr : SymplecticTransfer.Unram v (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) (no : ¬Antitone μ) : profile W μ = 0 := by
  refine mul_eq_zero_of_right _ (Science.SphericalFunctions.IsWhittaker.torus_eq_zero (isUniformizer v)
    (ψ := Circle.coeHom.compAddChar (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) (fun x => ⟨fun H => ?_, ?_⟩) (fun u hu k hk g => ?_) no)
  · refine ⟨⟨x, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (not_lt.1 fun lt => ?_)⟩, rfl⟩
    obtain ⟨y, hy, ne⟩ := unr.2
    have x0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans lt)
    have le : RamanujanSelberg.q v ≤ ‖x‖ := by
      rw [norm_eq_zpow v x0] at lt ⊢
      simpa using zpow_le_zpow_right₀ (one_lt_q v).le (Int.add_one_le_of_lt ((one_lt_zpow_iff_right₀ (one_lt_q v)).1 lt))
    have := H ⟨y / x, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (by rw [norm_div]; exact div_le_one_of_le₀ (hy.trans le) (norm_nonneg _))⟩
    exact ne (Circle.coe_eq_one.1 (show Circle.coeHom (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v y) = 1 by simpa [x0] using this))
  · rintro ⟨x, rfl⟩ a
    exact Circle.coe_eq_one.2 (unr.1 _ ((RamanujanSelberg.HeckeCosetSatake.nle _).2 (a * x).2))
  · rw [h.1 k hk, h.2 u hu]; simp only [superSum, sum_filter]; rfl

theorem profile_linearFactor (h : IsWhittakerAt W) (anti : Antitone μ) (b : ℂ) :
    profile (act (push dual (linearFactor v n b)) W) μ = ∑ S : Finset (Fin n), (-b) ^ #S * profile W (μ - ind S) := by
  rw [← powerset_univ, sum_powerset, card_fin, profile, linearFactor]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, mul_sum, smul_eq_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_left_comm, ← profile, profile_dual_elementary h.1 (h.flatAt fun i j hij => by simpa using anti hij) (mem_range_succ_iff.1 hr), mul_sum]
  exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2]

theorem profile_eq_schur (h : IsWhittakerAt W) (unr : SymplecticTransfer.Unram v (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)) {D : ℕ} (low : ∀ μ : Fin n → ℤ, ∑ i, μ i < -D → profile W μ = 0)
    {z : Fin k → ℂ} {c : ℂ} (eq : ∀ μ, profile (act (push dual (eulerFactor v n z)) W) μ = (if μ = 0 then 1 else 0) * c) (μ) :
    profile W μ = schur z μ * c := by
  have total (μ : Fin n → ℤ) (S : Finset (Fin n)) : ∑ i, (μ - ind S) i = ∑ i, μ i - #S := by simp [ind]
  induction k generalizing W μ with
  | zero => rw [Subsingleton.elim z 0, zero_schur, ← eq]; simp [eulerFactor]
  | succ k ih =>
    have h' := h.act (dual_mem_keeping (linearFactor_mem (z 0)))
    replace ih := ih h' (fun μ lt => by
      by_cases anti : Antitone μ
      · rw [h.profile_linearFactor anti]; exact sum_eq_zero fun S _ => by rw [low _ (by rw [total]; omega), mul_zero]
      · exact h'.profile_eq_zero unr anti) (z := fun i => z i.succ) (by simpa only [eulerFactor, map_mul, Module.End.mul_apply] using eq)
    obtain ⟨m, hm⟩ := exists_nat_gt (∑ i, μ i + D)
    induction m generalizing μ with
    | zero =>
      rw [low μ (by omega), show schur z μ = 0 from by_contra fun ne => by
        have := sum_nonneg (s := univ) fun i _ => nonneg_of_schur_ne_zero ne i
        omega, zero_mul]
    | succ m step =>
      by_cases anti : Antitone μ
      swap; rw [h.profile_eq_zero unr anti, schur, if_neg anti, zero_mul]
      have e := ih μ
      rw [h.profile_linearFactor anti, schur_tail z anti, sum_mul, ← sub_eq_zero, ← sum_sub_distrib,
        Fintype.sum_eq_single ∅ fun S hS => ?_] at e
      · simpa [show ind (∅ : Finset (Fin n)) = 0 from rfl, sub_eq_zero] using e
      have := card_pos.2 (nonempty_iff_ne_empty.2 hS)
      rw [step _ (by rw [total]; omega)]; ring

end IsWhittakerAt

def exponent (g : Local v n) : Fin n → ℤ := iwasawaExponent 𝒪 (SymplecticTransfer.unif v) g

theorem exists_iwasawa (g : Local v n) : ∃ μ, ∃ u ∈ upperUnipotent (v.adicCompletion K) n, ∃ k ∈ RamanujanSelberg.KO v n, g = u * torusAt v μ * k :=
  ⟨_, iwasawaExponent_spec (isUniformizer v) g⟩

variable {u c : Local v n}

theorem exponent_eq (hu : u ∈ upperUnipotent _ n) (hc : c ∈ RamanujanSelberg.KO v n) : exponent (u * torusAt v μ * c) = μ :=
  iwasawaExponent_eq (isUniformizer v) hu hc μ

@[simp] theorem exponent_torusAt : exponent (torusAt v μ) = μ := by
  simpa using exponent_eq (v := v) (μ := μ) (one_mem _) (one_mem _)

theorem exponent_left (hu : u ∈ upperUnipotent _ n) (g : Local v n) : exponent (u * g) = exponent g := by
  obtain ⟨μ, u', hu', k, hk, rfl⟩ := exists_iwasawa g
  rw [← mul_assoc, ← mul_assoc, exponent_eq (mul_mem hu hu') hk, exponent_eq hu' hk]

theorem exponent_right (hc : c ∈ RamanujanSelberg.KO v n) (g : Local v n) : exponent (g * c) = exponent g := by
  obtain ⟨μ, u, hu, k, hk, rfl⟩ := exists_iwasawa g
  rw [mul_assoc _ k, exponent_eq hu (mul_mem hk hc), exponent_eq hu hk]

theorem exponent_of_mem (hc : c ∈ RamanujanSelberg.KO v n) : exponent c = 0 := by
  simpa [torus_zero] using exponent_eq (μ := 0) (one_mem _) hc

theorem order_of_unipotent (hu : u ∈ upperUnipotent _ n) : order u = 0 := by
  simp [order, Matrix.det_of_upperTriangular hu.1, hu.2]

theorem order_eq_sum (g : Local v n) : order g = ∑ i, exponent g i := by
  obtain ⟨μ, u, hu, k, hk, rfl⟩ := exists_iwasawa g
  simp [exponent_eq hu hk, order_of_unipotent hu, (mem_maximalCompact_iff_order_eq_zero.1 hk).2]

end FontaineMazurTheory.Automorphy.Hecke
