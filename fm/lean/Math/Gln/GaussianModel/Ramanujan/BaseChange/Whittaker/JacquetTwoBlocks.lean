import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Main
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.CasselmanShalikaLattices
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.RadicalLatticeSum

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology Constant
variable {a b : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

def jacquet (W : GL (Fin (a + b)) (Loc v) → ℂ) (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) : ℂ :=
  ((√(‖g.1.det‖ ^ b / ‖g'.1.det‖ ^ a))⁻¹ : ℝ) * ∫ x, W (weyl a b _ * radical x * levi (g, g'))

def jacquetZero (W : GL (Fin (a + b)) (Loc v) → ℂ) (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) : ℂ :=
  if ‖g.1.det‖ = 1 then jacquet W g g' else 0

namespace Whittaker
open RamanujanBound.Lat
variable {n : ℕ} {ψ : AddChar (Loc v) ℂ}
local notation "𝒪" => v.adicCompletionIntegers E

theorem jacquet_eq {w : LatAt (a + b) v → ℂ} (t : Tame w) (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) :
    jacquet (fun x : GL _ (Loc v) => w (x • std 𝒪 (Loc v) (a + b))) g g' = push w (g • std 𝒪 (Loc v) a) (g' • std 𝒪 (Loc v) b) := by
  classical
  obtain ⟨s, h⟩ := t.finset (join (low (g • std 𝒪 (Loc v) a)) (low (g' • std 𝒪 (Loc v) b)))
  simp only [jacquet, mul_smul]
  rw [integral_radical (fun L => w (weyl a b (Loc v) • L)) g g'
    {L ∈ s.preimage _ (MulAction.injective (weyl a b (Loc v))).injOn | part L = g • std 𝒪 (Loc v) a ∧ quot L = g' • std 𝒪 (Loc v) b} ?mem,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_eq_div, Real.div_sqrt, sqrt_modulus]
  case mem => simp +contextual [h, low_weyl, iff_def]
  exact congrArg _ (finsum_cond_eq_sum_of_cond_iff _ (by simp +contextual [h, low_weyl])).symm

theorem atOne_lattice (w : LatAt n v → ℂ) (h m) (g : GL (Fin n) (Loc v)) :
    atOne 𝒪 h m (fun x => w ((g * x) • std 𝒪 (Loc v) n)) = act 𝒪 h w ((g • std 𝒪 (Loc v) n).scale (-m)) := by
  simp only [atOne_apply, mul_smul, rep_smul, act_smul, smul_scale]

theorem eq_base {W : GL (Fin n) (Loc v) → ℂ} (s : SelfDual ψ) (w : IsWhittaker ψ W) (one : W 1 = 1) (z : ∀ g, W g ≠ 0 → ∃ y, upper y * g ∈ maximalCompact n v) :
    W = fun x => base 𝒪 ψ n (x • std 𝒪 (Loc v) n) := by
  rw [← (isWhittakerEquivariant_rep w).eq_base (dual s) (by simpa [one] using w.spherical.rep 1) fun A ne => ?_]
  · simp only [w.spherical.rep]
  obtain ⟨y, m⟩ := z _ ne
  simpa [mul_smul] using congrArg gr (smul_std_eq.2 m)

end Whittaker

open Whittaker RamanujanBound.Lat Finset in
variable (E) in
theorem exists_jacquet (pa : 0 < a) (pb : 0 < b) : ∃ C : ℝ, ∀ (v : Place E) (ψ : AddChar (Loc v) ℂ) (W : GL (Fin (a + b)) (Loc v) → ℂ),
    SelfDual ψ → IsWhittaker ψ W → W 1 = 1 → (∀ g, W g ≠ 0 → ∃ y, upper y * g ∈ maximalCompact (a + b) v) →
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (h : ι → Hecke a) (h' : ι → Hecke b) (m m' : ι → ℤ), ∑ i, ‖c i‖ ≤ C / v.asIdeal.absNorm ∧
      (∀ i, ∃ d d' : ℕ, Small d (h i) ∧ Small d' (h' i) ∧ d < a * m i) ∧
      ∀ g g', jacquet W g g' = jacquetZero W g g' + ∑ i, c i * atOne (v.adicCompletionIntegers E) (h i) (m i) fun x =>
        atOne (v.adicCompletionIntegers E) (h' i) (m' i) fun y => jacquetZero W (g * x) (g' * y) := by
  obtain ⟨h, h', small, e⟩ := exists_cross a b
  refine ⟨#({∅}ᶜ : Finset (Finset (Fin a × Fin b))), fun v ψ W s w one z => ?_⟩
  let O := v.adicCompletionIntegers E
  have pos {S : Finset (Fin a × Fin b)} (m : S ∈ ({∅}ᶜ : Finset _)) : #S ≠ 0 := by simpa using m
  have lt {S : Finset (Fin a × Fin b)} (m : S ∈ ({∅}ᶜ : Finset _)) : (#Sᶜ : ℤ) < a * b := by
    have := pos m
    have := card_add_card_compl S
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast by omega
  have full (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) := (congrArg (jacquet · g g') (eq_base s w one z)).trans ((jacquet_eq tame_base g g').trans (congrFun₂ ((dual s).push_base (e _)) _ _))
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, tensor, smul_eq_mul] at full
  have zero (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) : jacquetZero W g g' = base O ψ a (g • std O (Loc v) a) * base O ψ b (g' • std O (Loc v) b) := by
    simp only [jacquetZero, Whittaker.norm_det, zpow_eq_one_iff_right₀ (pnorm_pos v).le (one_lt_pnorm' v).ne']
    split_ifs with l; swap
    · rw [not_not.1 (mt level_of_base l), zero_mul]
    rw [full, add_eq_left]
    refine sum_eq_zero fun S m => ?_
    obtain ⟨t, c, p, q⟩ := exists_sum (h S) b O (Loc v)
    rw [← atOne_lattice, p, t.sum_eq_zero fun x k => mul_eq_zero_of_right _ (not_not.1 (mt level_of_base ?_)), zero_mul, mul_zero]
    rw [mul_smul, level_smul, l, q _ (small S).1.1 x k]
    linarith [lt m]
  refine ⟨({∅}ᶜ : Finset (Finset (Fin a × Fin b))), inferInstance, fun S => (-(residues O : ℂ)⁻¹) ^ #S.1, (h ·), (h' ·), fun _ => b, fun _ => 0, ?_,
    fun S => ⟨_, _, (small S).1, (small S).2, lt S.2⟩, fun g g' => ?_⟩
  · rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Fintype.card_coe]
    refine sum_le_card_nsmul _ _ _ fun S _ => ?_
    rw [norm_pow, norm_neg, norm_inv, Complex.norm_natCast, residues_eq]
    exact pow_le_of_le_one (by positivity) (Nat.cast_inv_le_one _) (pos S.2)
  have mul {n} (h : Hecke n) (m z) (f : GL (Fin n) (Loc v) → ℂ) : atOne O h m (fun x => z * f x) = z * atOne O h m f := map_smul _ z f
  rw [full, zero, ← sum_coe_sort]
  refine congrArg _ (sum_congr rfl fun S _ => congrArg _ ?_)
  simp only [zero, O] at mul ⊢
  simp only [mul, atOne_lattice, neg_zero, scale_zero]
  simp only [mul_comm _ (act _ (h' S) _ _), mul, atOne_lattice]

end RamanujanBound.Change
