import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoVarietyAlgebra
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit Filter FormsAsCovers.Tests

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over)

variable (X) in
def HasUnits : Prop := ∀ u ∈ units P, ∀ ε > 0, ∃ n φ, ∀ p, |X.val n p φ - u p| ≤ ε * X.weak p

theorem HasUnits.exists_near (h : HasUnits X) {u} (m : u ∈ units P) : ∃ φ : ∀ n, X.E n, X.Near u (fun n G => G (φ n)) ∧ X.Near (-u) fun n G => G (-φ n) := by
  obtain ⟨J, top, h⟩ := Tower.exists_slow (F := fun n j => ∃ φ, 0 < j → ∀ p, |X.val n p φ - u p| ≤ (j : ℝ)⁻¹ * X.weak p) (fun _ => ⟨0, by simp⟩) fun j => by
    obtain ⟨m, φ, l⟩ := h u m (max j 1 : ℕ)⁻¹ (by positivity)
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop m)] with n k
    obtain ⟨f, -, e⟩ := X.mono k
    exact ⟨f φ, fun z p => by simpa only [← e, max_eq_left (show 1 ≤ j from z)] using! l p⟩
  choose φ l using h
  have lim (ε) (z : 0 < ε) := ((top.eventually_gt_atTop 0).and (top.eventually ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const z))).mono
    fun n k p => (l n k.1 p).trans (mul_le_mul_of_nonneg_right k.2 (X.weak_pos p).le)
  exact ⟨φ, ⟨Divisors.unit_mem m, fun n => ⟨{φ n}, by simp, rfl⟩, lim⟩, Divisors.unit_mem (neg_mem m), fun n => ⟨{-φ n}, by simp, rfl⟩,
    fun ε z => (lim ε z).mono fun n l p => (l p).trans' (by rw [abs_sub_comm _ (u p), ← neg_sub_neg (X.val n p _), ← map_neg]; rfl)⟩

scoped instance : Algebra ℚ Y.Ring := (Y.const.comp (Pi.constRingHom ℕ _ |>.comp (algebraMap ℚ _))).toAlgebra' fun q s => by
  generalize Y.const.comp _ = f
  have u := (IsUnit.mk0 (q.den : ℚ) (by simp)).map f
  have a : Commute (f q.den) s := by simpa using Nat.cast_commute q.den s
  exact u.mul_left_cancel (by rw [a.left_comm, ← mul_assoc, ← map_mul, Rat.den_mul_eq_num, map_intCast, Int.cast_comm])

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety in
theorem hasCopies : HasCopies Y.all := by
  refine ⟨fun b s n => move (cond b TestsBoundedBy.even TestsBoundedBy.odd) (s n), fun s t => funext fun n => (commute_evenEmbedding_oddEmbedding (t n) (s n)).eq.symm, fun b => frequently_iff.2 fun m => ?_⟩
  obtain ⟨S, l, c, sub⟩ := mem_countableGenerate_iff.1 m
  choose! t eq using l
  obtain ⟨s, all⟩ := Set.countable_iff_exists_subset_range.1 (c.image (@t ·))
  have key (n) : ∃ θ : (Y.tower.X n).Limˣ, θ.1 ∈ (Y.tower.X n).𝒜 0 ∧ θ⁻¹.1 ∈ (Y.tower.X n).𝒜 0 ∧ ∀ i, θ.1 * s i n = move (cond b TestsBoundedBy.even TestsBoundedBy.odd) (s i n) * θ.1 := by
    obtain ⟨γ, k⟩ := exists_move_on (cond b TestsBoundedBy.even TestsBoundedBy.odd) (Set.countable_range (s · n))
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower Y.K (hyperfilter ℕ)) γ ∅ (s · n) Set.countable_empty (by simp)
    exact ⟨θ.map (emb _ (Y.tower.X n).Lim).toRingHom.toMonoidHom, (Y.tower.X n).const_mem θ, (Y.tower.X n).const_mem θ⁻¹.1, fun i => k _ ⟨i, rfl⟩ ▸ e i⟩
  choose θ x y e using key
  refine ⟨MulEquiv.piUnits.symm θ, sub fun u m => ?_, (Tower.mem_sec Y.tower.zero).2 (.of_mem x), (Tower.mem_sec Y.tower.zero).2 (.of_mem y)⟩
  obtain ⟨i, k⟩ := all ⟨u, m, rfl⟩
  exact (eq m).le (show SemiconjBy _ _ _ from (show s i = @t u from k) ▸ funext (e · i))

theorem HasUnits.isModel (h : HasUnits X) : IsModel Y.all where
  zero := rfl
  copies := hasCopies Y
  rat _ := (Tower.mem_sec Y.tower.zero).2 (.of_mem fun n => (Y.variety n).const_mem _)
  exact _ _ c _ q _ m z := Y.koszul_of_isChart c q m z
  scalar m := by
    obtain ⟨φ, a, b⟩ := h.exists_near m
    let x (φ : ∀ n, X.E n) : Subring.center Y.Ring := ⟨fun n => (Y.variety n).unit (φ n), Subring.mem_center_iff.2 fun _ => funext fun n => ((Y.variety n).commute_unit ..).symm⟩
    exact ⟨.mkOfMulEqOne (x (-φ)) (x φ) (Subtype.ext (funext fun n => (AddChar.map_add_eq_mul ..).symm.trans (by simp))),
      (Tower.mem_sec (T := Y.tower) b).2 (.of_mem fun n => (Y.variety n).unit_mem fun _ => le_rfl), (Tower.mem_sec (T := Y.tower) a).2 (.of_mem fun n => (Y.variety n).unit_mem fun _ => le_rfl)⟩

end FormsAsCovers.Summit.Fibres.Finer
