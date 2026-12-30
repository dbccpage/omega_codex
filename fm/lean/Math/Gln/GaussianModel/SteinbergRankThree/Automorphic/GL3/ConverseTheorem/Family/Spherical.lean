import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Spherical.Pieri
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.AsaiResidue

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {ψ : AddChar (Adele k) Circle} {α : Multiset ℂ} {W : G k n → ℂ}
open MeasureTheory ComplexConjugate

structure IsSpherical (v : Place k) (ψ : AddChar (Adele k) Circle) (α : Multiset ℂ) (W : G k n → ℂ) : Prop
    extends IsWhittakerAt v ψ W where
  isLocal : IsLocal (some v) W
  card : α.card = n
  eigen (j : ℕ) : hecke v j W = heckeValue n v j α • W

namespace Spherical
variable {N : ℕ} {W : G k (N + 1) → ℂ} {l : ℕ → ℕ}

theorem isPieri_value (hW : IsSpherical v ψ α W) (c : ℤ) : IsPieri N α (value v W c) := fun l hl j => by
  have := root_ne_zero v
  rw [hecke_diag hW.toIsWhittakerAt c hl, hW.eigen]
  simp only [value, heckeValue, ← root.eq_1, geo, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
  field_simp

theorem value_add_column (c : ℤ) : value v W c (fun i => l i + column (N + 1) i) = value v W (c + 1) l := by
  have e : ∑ i : Fin (N + 1), (N - 2 * i.1 : ℤ) = ∑ i : Fin (N + 1), -(N - 2 * i.1 : ℤ) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [Finset.sum_neg_distrib, CharZero.eq_neg_self_iff] at e
  simp only [value, column, Fin.is_lt, ite_true, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib, e, add_zero,
    add_assoc, add_comm c]

theorem value_succ (hW : IsSpherical v ψ α W) (c : ℤ) (hl : Short N l) : value v W (c + 1) l = α.prod * value v W c l := by
  induction α using Quotient.inductionOn with | _ L =>
  have e (c) {l} := (isPieri_value hW c).eq_schur (L := L) (l := l) hW.card.le
  have col := schur_column (N := N) L hW.card.le
  rw [show L.length = N + 1 from hW.card] at col
  rw [e _ hl, e _ hl, ← value_add_column, e c fun i hi => by simp [column, hi]]
  simp only [Pi.zero_apply, zero_add, col, Multiset.quot_mk_to_coe, Multiset.prod_coe]; ring

theorem sum_eq (hW : IsSpherical v ψ α W) {z : ℂ} (h : HasSum (fun l : Fin N → ℤ =>
    W (diag v (Fin.snoc (fun i => 2 * l i) 0)) * ∏ i, (ResidueFieldSize v : ℂ) ^ (l i * (N - 1 - 2 * i.1))) z) :
    ((symSq α).map (1 - · * (ResidueFieldSize v : ℂ)⁻¹)).prod * z = (1 - α.prod ^ 2 * (ResidueFieldSize v : ℂ)⁻¹ ^ (N + 1)) * W 1 := by
  have sq : (ResidueFieldSize v : ℂ) = root v ^ (2 : ℤ) := by
    rw [root, zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (placeNorm_pos₈ v).le]; rfl
  let P (m) := (parts N m).filter (· N = 0)
  have mem {m l} : l ∈ P m ↔ (∀ i, N ≤ i → l i = 0) ∧ ∑ i : Fin N, l i = m := by
    simp only [P, Finset.mem_filter, mem_parts, wt, Finset.sum_range_succ, Finset.sum_range (n := N), Short]
    exact ⟨fun h => ⟨fun i hi => hi.eq_or_lt.elim (· ▸ h.2) (h.1.1 i), by omega⟩,
      fun h => ⟨⟨fun i hi => h.1 i hi.le, by rw [h.1 N le_rfl, h.2, add_zero]⟩, h.1 N le_rfl⟩⟩
  let ι (x : Σ m, P m) (i : Fin N) : ℤ := x.2.1 i
  have inj : ι.Injective := by
    rintro ⟨m, l, hl⟩ ⟨m', l', hl'⟩ e
    obtain rfl : l = l' := funext fun i => (le_or_gt N i).elim (fun hi => by rw [(mem.1 hl).1 i hi, (mem.1 hl').1 i hi])
      fun hi => Nat.cast_injective (congrFun e ⟨i, hi⟩)
    obtain rfl := (mem.1 hl).2.symm.trans (mem.1 hl').2
    rfl
  rw [← inj.hasSum_iff] at h
  swap
  · refine fun l no => mul_eq_zero_of_left (not_not.1 fun ne => no ?_) _
    have anti := hW.toIsWhittakerAt.antitone (l := Fin.snoc (fun i => 2 * l i) 0) (g := 1) (fun i => val_unif_zpow _) .rfl (by rwa [mul_one])
    refine ⟨⟨_, pad fun i => (l i).toNat, mem.2 ⟨fun i => pad_of_le _, rfl⟩⟩, funext fun i => ?_⟩
    simpa [ι] using anti (Fin.le_last i.castSucc)
  have h1 : HasSum (fun m => (PowerSeries.mk fun m => ∑ l ∈ P m, value v W 0 fun i => 2 * l i).coeff m * (ResidueFieldSize v : ℂ)⁻¹ ^ m) z := by
    refine h.sigma fun m => ?_
    convert hasSum_fintype (β := P m) _ using 1
    rw [PowerSeries.coeff_mk, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Fintype.sum_congr _ _ fun ⟨l, hl⟩ => ?_
    obtain ⟨h0, e⟩ := mem.1 hl
    have : (fun i : Fin (N + 1) => ((2 * l i : ℕ) + 0 : ℤ)) = Fin.snoc (fun i : Fin N => 2 * (l i : ℤ)) 0 :=
      funext (Fin.lastCases (by simp [h0]) (by simp))
    simp only [value, this, Function.comp, ι]
    rw [mul_comm (root v ^ _), mul_assoc, ← e, ← Finset.prod_pow_eq_pow_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, h0 N le_rfl, mul_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_castSucc]
    have sum (f : Fin N → ℤ) : root v ^ ∑ i, f i = ∏ i, root v ^ f i := by
      induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction <;> simp_all [zpow_add₀ (root_ne_zero v)]
    rw [sum, ← Finset.prod_mul_distrib]
    congr 2; funext i
    rw [sq, ← zpow_neg, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (root_ne_zero v)]
    congr 1; push_cast; ring
  rw [(isPieri_value hW 0).littlewood_identity_last_row_empty hW.card fun l hl => by rw [value_add_column, value_succ hW _ hl],
    ← mul_assoc, mul_comm _ (geo _)] at h1
  refine (hasSum_of_geo_mul h1).unique (hasSum_one_sub_mul ?_ _ _)
  convert hasSum_ite_eq 0 (W 1) using 2 with m
  by_cases e : m = 0 <;> simp [PowerSeries.coeff_C, e, value, diag, ← Pi.one_def]

end Spherical
open Spherical

theorem IsSpherical.eq_zero (hW : IsSpherical v ψ α W) (h : W 1 = 0) : W = 0 := by
  rcases n with _ | N
  · exact funext fun g => by rwa [Subsingleton.elim g 1]
  have zero (c : ℤ) : value v W c 0 = 0 := by
    have step (c) := value_succ hW c (l := 0) fun _ _ => rfl
    by_cases e : α.prod = 0
    · simpa [e] using step (c - 1)
    induction c using Int.induction_on with
    | zero => simpa [value, diag, ← Pi.one_def] using h
    | succ c ih => rw [step, ih, mul_zero]
    | pred c ih => simpa [ih, e] using step (-c - 1)
  funext g
  obtain ⟨u, hu, t, κ, hκ, rfl, -⟩ := iwasawa g
  obtain ⟨c, hc⟩ := (Set.finite_range fun i => ideleOrd (t i) v).bddBelow
  have := (isPieri_value hW c).eq_zero (zero c) (l := pad fun i => (ideleOrd (t i) v - c).toNat) fun i => pad_of_le _
  simp only [value, pad_val, fun i => Int.toNat_of_nonneg (sub_nonneg.2 (hc ⟨i, rfl⟩)), sub_add_cancel] at this
  rw [mul_right hW.1 hW.isLocal (hκ.2 v), mul_left hW.1 hW.isLocal hu, torus_eq hW.1 hW.isLocal fun i => val_eq_ideleOrd (t i) v,
    (mul_eq_zero.1 this).resolve_left (zpow_ne_zero _ (root_ne_zero v))]
  simp

open scoped ComplexOrder in
theorem IsSpherical.period_nonneg [IsImaginaryQuadratic k] (hW : IsSpherical v ψ α W) (hn : 2 ≤ n)
    (ram : (below v : ℤ) ∣ discr k) (real : α.map conj = α) (le : ∀ z ∈ α, ‖z‖ ≤ 1)
    (int : Integrable W (periodMeasure (below v))) (hψ : ∀ x ∈ realAdeles k, ψ x = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∫ g, W g ∂periodMeasure (below v) = c * W 1 := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hp := prime_below v
  have only : {w | under w = below v} = {some v} := by
    ext (_ | w)
    · simpa [under] using hp.ne_zero.symm
    · refine ⟨fun h => congrArg some ((eq_or_eq_bar h).elim id fun e => e.trans ?_), fun h => h ▸ rfl⟩
      exact not_not.1 fun h => not_dvd_discr_of_split h ram
  obtain ⟨ϖ, hϖ⟩ : IsUnit (1 + idem {some v} * (below v - 1) : Adele k) := by
    refine adele_isUnit_iff.2 ⟨by simp, fun w => ?_, (Filter.eventually_cofinite_ne v).mono fun w h => by simp [h]⟩
    have : (below v : w.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).1 (val_natCast_ne_zero hp.ne_zero w)
    by_cases h : w = v <;> simp [h, this]
  obtain ⟨c, hc, sum⟩ := exists_integral_periodMeasure hp ϖ (by rwa [only]) N
  replace sum := sum W (Spherical.continuous hW.1 hW.isLocal).measurable (fun u hu g => by
    rw [only] at hu
    rw [hW.left u ⟨hu.1, hu.2.2.2⟩, generic, hψ _ (sum_mem fun i _ => sum_mem fun j _ => mem_real_iff.1 hu.2.2.1 i j)]; simp)
    (fun κ hκ => mul_right hW.1 hW.isLocal (hκ.1.2 v)) int
  change HasSum _ (∫ g, W g ∂periodMeasure (below v)) at sum
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by simpa using hc.ne'
  have val : Valued.v (ϖ.1.2 v) = WithZero.exp (-2 : ℤ) := by rw [← val_below_of_ramified ram, hϖ]; simp
  have e := sum_eq hW (z := ((c : ℝ) : ℂ)⁻¹ * ∫ g, W g ∂periodMeasure (below v)) (by
    convert sum.mul_left ((c : ℝ) : ℂ)⁻¹ using 2 with l
    rw [inv_mul_cancel_left₀ hc', norm_eq_below_of_ramified ram, torus_eq hW.1 hW.isLocal (l := Fin.snoc (fun i => 2 * l i) 0)]
    refine Fin.lastCases (by simp) fun i => ?_
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, val_zpow, val, ← WithZero.exp_zsmul]; congr 1; simp [mul_comm])
  set x : ℝ := (ResidueFieldSize v : ℝ)⁻¹ with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x < 1 := inv_lt_one_of_one_lt₀ (mod_cast two_le_placeNorm₃ v)
  rw [show (ResidueFieldSize v : ℂ)⁻¹ = x by simp [hx]] at e
  have prod (β) (h : β ≤ α) : ‖β.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) β
    (fun a b ha hb => by simpa using mul_le_mul ha hb (norm_nonneg b) zero_le_one) (by simp) fun z hz => le z (Multiset.mem_of_le h hz)
  have bound (z) (hz : z ∈ symSq α) : ‖z‖ ≤ 1 := by
    simp only [symSq, Multiset.mem_add, Multiset.mem_map, Multiset.mem_powersetCard] at hz
    obtain ⟨a, ha, rfl⟩ | ⟨β, hβ, rfl⟩ := hz
    · simpa using le a ha
    · exact prod β hβ.1
  have h1 := Spectral.Phase.prod_one_sub_nonneg (m := symSq α) (by
    conv_rhs => rw [← real]
    simp [symSq, Multiset.powersetCard_map, map_multiset_prod]) bound x0 x1
  have h2 := Spectral.Phase.prod_one_sub_nonneg (m := {α.prod ^ 2}) (by simp [map_multiset_prod, real])
    (by simpa using prod α le_rfl) (pow_nonneg x0 (N + 1)) (pow_lt_one₀ x0 x1 N.succ_ne_zero)
  rw [Multiset.map_singleton, Multiset.prod_singleton, Complex.ofReal_pow] at h2
  have ne : ((symSq α).map (1 - · * (x : ℂ))).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    have := congrArg norm (sub_eq_zero.1 e)
    rw [norm_one, norm_mul, Complex.norm_of_nonneg x0] at this
    nlinarith [bound z hz]
  obtain ⟨d, hd, eq⟩ := RCLike.nonneg_iff_exists_ofReal.1 (mul_nonneg (Complex.zero_le_real.2 c.2) (div_nonneg h2 h1))
  refine ⟨d, hd, ?_⟩
  rw [show (d : ℂ) = _ from eq, mul_assoc, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ ne]
  exact (mul_inv_cancel_left₀ hc' _).symm

end AutomorphicGLn.Family
