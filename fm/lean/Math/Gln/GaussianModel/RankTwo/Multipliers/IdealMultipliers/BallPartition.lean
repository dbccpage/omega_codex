import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Main

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Surf Finset Filter Topology
open scoped RealInnerProductSpace

variable {K L : Ground} {O : Origin K} {B : Ball} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Groups (O : Origin K) (B : Ball) (ι : Type) [Fintype ι] (q : ℕ) (h : ℝ) where
  small : O.Small B
  pos : 0 < h
  of : Fin q → ι
  sum (w : ι → ℝ) : O.weight B * ∑ j, w (of j) = h ^ 2 * ∑ i, w i

omit [DecidableEq ι] in
theorem nonempty_groups (s : O.Small B) {g : ℕ} (p : 0 < g) : Nonempty (Groups O B ι (Fintype.card ι * g ^ 2) (g * √(O.weight B))) := by
  have w := s.weight_pos
  let E : Fin (Fintype.card ι * g ^ 2) ≃ ι × Fin (g ^ 2) := Fintype.equivOfCardEq (by simp)
  refine ⟨s, by positivity, fun j => (E j).1, fun f => ?_⟩
  rw [E.sum_comp fun i => f i.1, mul_pow, Real.sq_sqrt w.le]
  simp [Fintype.sum_prod_type, ← mul_sum]
  ring

namespace Groups
variable {q : ℕ} {h : ℝ} (G : Groups O B ι q h)

def add (d : Fin q → (K.upow (tower q)).S.SystemClass₂) (i : ι) := h⁻¹ • ∑ j, if G.of j = i then d j else 0

def unit (i : ι) := (G.add (fun j => O.divisor (K.centres q j) B) i).2

theorem sum_add (d) (w : ι → ℝ) : ∑ i, w i • G.add d i = h⁻¹ • ∑ j, w (G.of j) • d j := by
  simp only [add, smul_comm (w _), ← smul_sum]
  simp [smul_sum, sum_comm (γ := ι)]

theorem mk_unit (i) : (0, G.unit i) = G.add (fun j => O.divisor (K.centres q j) B) i :=
  Prod.ext (by simp [add, Prod.fst_sum, apply_ite Prod.fst, G.small.divisor_fst]) rfl

theorem comb_eq (w) : comb G.unit w = h⁻¹ • ∑ j, w (G.of j) • O.divisor (K.centres q j) B := by
  rw [← sum_add]
  ext : 1 <;> simp [← mk_unit, comb, Prod.fst_sum, Prod.snd_sum]

theorem orthonormal : Orthonormal ℝ G.unit := orthonormal_iff_ite.2 fun i j => by
  have p := G.pos
  have key (w w') : dot (comb G.unit w) (comb G.unit w') = -2 * ∑ i, w' i * w i := by
    have := G.sum fun i => w' i * w i
    simp only [comb_eq, dot_smul_left, dot_smul_right, dot_sum_left, dot_sum_right, G.small.dot_divisor_centres, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [mul_left_comm _ h⁻¹, ← mul_sum, ← mul_assoc (w' _), ← sum_mul]
    field_simp
    linarith
  have := key (Pi.single i 1) (Pi.single j 1)
  simp [comb, dot, Pi.single_apply] at this
  split_ifs at this ⊢ <;> linarith

theorem tendsto_add (i) : Tendsto (fun n : ℕ => G.add (fun j => (n : ℝ)⁻¹ • (K.upow _).S.div (O.ideal (K.centres q j) B n)) i) atTop (𝓝 (0, G.unit i)) := by
  rw [mk_unit]
  refine (tendsto_finsetSum _ fun j _ => ?_).const_smul _
  by_cases e : G.of j = i <;> simp only [e, ite_true, ite_false, tendsto_const_nhds]
  exact (G.small.proper.tendsto_div (K.centres q j)).congr fun _ => congrArg _ (O.div_ideal ..).symm

theorem leaves (f : K.Hom L) {ξ : L.S.SystemClass₂} (n : Nef ξ) {W θ : ℝ} (θ0 : 0 ≤ θ) (thin : 4 * O.degree B * W ≤ h * θ) :
    Leaves ((L.diag _).cl ξ) ((f.upow _).prim ∘ G.unit) W θ := by
  have p := G.pos
  have eq (w) : comb ((f.upow _).prim ∘ G.unit) w = ∑ j, (h⁻¹ * w (G.of j)) • (O.map f).divisor (L.centres q j) B := by
    rw [← cl_comb (f.upow (tower q))]
    simp only [comb_eq, G.small.divisor_centres, map_smul, map_sum, smul_sum, mul_smul]
  refine ⟨(L.diag _).change.nef n, fun i => ?_, fun {w ρ} m ρ0 l => ?_⟩
  · have : dot ((L.diag _).cl ξ) (comb ((f.upow _).prim ∘ G.unit) (Pi.single i 1)) = 0 := by
      simp only [eq, dot_sum_right, dot_smul_right, (G.small.map f).dot_centres]; simp
    simpa [comb, dot, Pi.single_apply] using this
  have d := O.degree_nonneg B
  convert (G.small.map f).nef_add_sub_sum (w := fun j => h⁻¹ * w (G.of j)) (n.add ((L.S.nef_rulings zero_le_one).smul ρ0)) θ0
    (fun j => mul_nonneg (by positivity) (m _).1) (fun j => ?_) ?_ using 1
  · rw [eq]; congr 1; ext <;> simp [add_assoc]
  · grw [O.degree_map, (m _).2, mul_left_comm, thin, inv_mul_cancel_left₀ p.ne']
  · rw [G.small.proper.weight_map, mul_assoc, G.sum fun i => (h⁻¹ * w i) ^ 2]
    simp only [mul_pow, ← mul_sum, inv_pow, mul_inv_cancel_left₀ (pow_pos p 2).ne']
    rw [(L.diag (tower q)).change.dot_cl, (L.diag (tower q)).change.cl_fst] at l
    simp
    nlinarith

end Groups
end RankTwoForms.Label
