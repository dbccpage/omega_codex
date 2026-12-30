import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.MatrixValues
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.WordsInProjections
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Diagonal

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {Q : Width τ} {a b : Fld} {x y : ℝ} {v c : τ → ℕ}

theorem centre_mul {n} (S T : Matrix (Fin n) (Fin n) Fld) : centre a S * centre a T = centre a (S * T) := by
  simp [centre, mul_assoc, ← mul_assoc (subst _ a), subst_mul]

theorem admissible_centre (s : Short Q) {T : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Fld} (h : Adic.Admissible T) : Adic.Admissible fun i => centre a (T i) :=
  ((Digits.subst _ s).mul h Small.poly).mul (Digits.subst _ s) Small.poly

theorem Integral.centre {q n} [Above q] {T : Matrix (Fin n) (Fin n) Fld} (h : Integral q T) (m : a ∈ integralSubring₃ q) : Integral q (centre a T) :=
  .mul (.mul (subst_mem (neg_mem m)) h) (subst_mem m)

section
variable (F : Frame W Q) [Q.Linear]

theorem cut_eq_act (r : Q.Ratio c x) : F.cut Unit x = act W F.chart fun i => cut _ (c i) := by
  rw [← F.rem_X_pow r, Acts.rem, Jensen.oper_unit, ← frame_act F Digits.cut]; congr 1; ext i u v
  obtain l | l := lt_or_ge v.1 (c i)
  · simp [operMatrix, (modByMonic_eq_self_iff (monic_X_pow (R := Qbar) (c i))).2 (show (X ^ v.1).degree < _ by simpa), cut, Matrix.diagonal_apply, Fin.val_inj]
    split <;> simp [*]
  · simp [operMatrix, (modByMonic_eq_zero_iff_dvd (monic_X_pow (R := Qbar) _)).2 (pow_dvd_pow X l), cut, Matrix.diagonal_apply]
    split <;> simp [*, l.not_gt]

theorem jet_eq_act (r : Q.Ratio c x) (z) : F.jet Unit (datum.emb a) x z = act W F.chart (fun i => cut _ (c i) * subst _ a) z := by
  rw [F.jet_eq (fun _ => Adm.pow _), cut_eq_act F r, ← op_op _ _ Digits.cut (Digits.subst a Width.Linear.short), Acts.affine, Jensen.oper_unit, ← act.eq_1 W _ fun _ => subst _ a,
    ← frame_act F (Digits.subst a Width.Linear.short)]
  congr 3; ext; simp [operMatrix, subst, coeff_X_add_C_pow, mul_comm]

theorem isProj (r : Q.Ratio v x) (s : Q.Ratio c y) (l : ∀ᶠ i in τ.𝒰, v i + c i ≤ Q i) : IsProj F b x y (act W F.chart fun i => projAt _ b (v i) (c i)) := by
  have short := Width.Linear.short (Q := Q)
  have p : Adic.Admissible fun i => projAt (Q i) b (v i) (c i) := admissible_centre short (Digits.proj short l)
  have j {c : τ → ℕ} {a} := (Digits.cut (c := c)).mul (Digits.subst a short) Small.poly
  refine fun z => ⟨⟨F.mem_polys.2 ?_, Lin.Map.mem_preimage.2 ?_⟩, by simp [F.polys_eq_top], Lin.Map.mem_preimage.2 ?_⟩
  · rw [cut_eq_act F (Q.ratio_add r s), op_op _ _ Digits.cut p]; congr 2; funext i
    rw [projAt, ← cut_proj le_rfl, ← mul_assoc (subst _ _), ← mul_assoc, ← mul_assoc, cut_subst]
  · have e (i) : cut (Q i) (v i) * proj (Q i) (Q i) (v i) (c i) = 0 := by ext; simp +contextual [cut, proj, shiftedLagrangePoly_eq_zero]
    rw [jet_eq_act F r, op_op _ _ j p]; simp [projAt, ← mul_assoc, mul_assoc (cut _ _) (subst _ _) (subst _ _), subst_mul, e]
  · rw [map_sub, show datum.emb b + 1 = datum.emb (b + 1) by simp, jet_eq_act F s, jet_eq_act F s, op_op _ _ j p, Lin.Sub.mem_bot, sub_eq_zero]
    refine congrArg (· z) (op_congr _ _ (l.mono fun i l => ?_) j)
    simp only [projAt, ← mul_assoc, mul_assoc (cut _ _) (subst _ _) (subst _ _), subst_mul, add_neg_cancel_comm, jet_proj l, add_comm 1 b]

theorem kernel_eq_ker (z : 0 ≤ x) : F.kernel Unit 1 (datum.emb a) x = (act W F.chart fun i => centre a (cut _ (Q.len x i))).ker := by
  have s (a) := Digits.subst a (Width.Linear.short (Q := Q))
  have inj : Function.Injective (act W F.chart fun i => subst _ (-a)) :=
    Function.LeftInverse.injective (g := act W F.chart fun i => subst _ a) fun y => by
      simpa [op_op _ _ (s _) (s _), subst_mul] using congrArg (· y) (Factor.of F).full
  ext v
  simp only [Acts.kernel, F.polys_eq_top (κ := Unit) (v := 1) (by simp), top_inf_eq, Lin.Map.mem_preimage, Lin.Sub.mem_bot, centre, mul_assoc]
  rw [jet_eq_act F (c := Q.len x) (Q.ratio_floor z), ← op_op _ _ (s _) (Digits.cut.mul (s a) Small.poly), map_eq_zero_iff _ inj]

end

namespace Huge
variable (H : Huge Ω W) {Q : H.J → Width τ} (F : ∀ j, Frame W (Q j))

def jet (a : Fld) (x : ℝ) := H.value fun j => act W (F j).chart fun i => centre a (cut _ ((Q j).len x i))

variable [∀ j, (Q j).Linear]

theorem gives_jet (a x) : H.Gives (H.jet F a x) (fun j => .of (F j)) fun j i => centre a (cut _ ((Q j).len x i)) :=
  have := gives_value (exists_gives (fun j => .of (F j)) (fun j => admissible_centre (a := a) (Q := Q j) Width.Linear.short (Digits.cut (c := (Q j).len x)))
    ((H.eventually_mem_integers_ultrafilter a).mono fun _ h => .of_forall fun _ => Integral.centre .cut h))
  by simpa only [jet, Factor.of_chart] using this

theorem jet_mul_jet : H.jet F a x * H.jet F a y = H.jet F a (min x y) :=
  ((H.gives_jet F a x).mul (H.gives_jet F a y)).unique (H.gives_jet F a _) <| .of_forall fun j => .of_forall fun i => by
    simp [centre_mul, Width.len, min_mul_of_nonneg, Nat.floor_mono.map_min]

theorem jet_mul_of_le (l : y ≤ x) : H.jet F a x * H.jet F b y = H.jet F b y :=
  ((H.gives_jet F a x).mul (H.gives_jet F b y)).unique (H.gives_jet F b y) <| .of_forall fun j => .of_forall fun i => by
    have : (Q j).len y i ≤ (Q j).len x i := by unfold Width.len; gcongr
    have k : cut (Q j i) ((Q j).len x i) * (subst _ (a + -b) * cut _ ((Q j).len y i)) = subst (Q j i) (a + -b) * cut _ ((Q j).len y i) := by
      rw [← cut_subst, ← mul_assoc, cut_mul_cut, min_eq_right this]
    simp only [centre, ← mul_assoc]
    rw [mul_assoc _ (subst _ a), subst_mul, mul_assoc _ (subst _ (a + -b)), mul_assoc (subst _ (-a)), k, ← mul_assoc, subst_mul, neg_add_cancel_left]

theorem rk_jet (z : 0 ≤ x) : rk (H.jet F a x).range = min x 1 := by
  have same : (H.jet F a x).range = (H.jet F 0 x).range := by
    apply le_antisymm <;> exact Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, trivial, congrArg (· v) (H.jet_mul_of_le F le_rfl)⟩)
  have r (j) : rk (act W (F j).chart fun i => centre 0 (cut _ ((Q j).len x i))).range = min x 1 := by
    simpa [Acts.polys, cut_eq_act (F j) (c := (Q j).len x) ((Q j).ratio_floor z)] using (F j).rk_polys_eq_min (κ := Unit) z
  have g := (H.gives_jet F 0 x).2
  refine same ▸ (g.rk_le (.of_forall fun j => (r j).le)).antisymm (((H.point.rk_eq _).trans (rk_ultralimit_eq (tendsto_const_nhds.congr fun j => (r j).symm))).ge.trans
    (rk_mono fun v m => Lin.Map.mem_image.2 ⟨v, trivial, sub_eq_zero.1 (Lin.Map.mem_preimage.1 ((g.sub .one).le_ker (fun j => ?_) m))⟩))
  exact Lin.Map.image_le_iff.2 fun _ _ => by simp [op_op _ _ Digits.cut Digits.cut]

theorem lim_polys (z : 0 ≤ x) : (H.lim fun j => (F j).polys Unit x) = (H.jet F 0 x).range := .symm <| eq_of_le_of_rk_le
  (by simpa [Acts.polys, cut_eq_act (F _) (c := (Q _).len x) ((Q _).ratio_floor z)] using (H.gives_jet F 0 x).2.range_le)
  ((H.point.rk_eq _).trans (rk_ultralimit_eq (by simp [Acts.rk_polys_eq_min _ z, H.rk_jet F z]))).le

theorem lim_kernel (z : 0 ≤ x) (l : x ≤ 1) : (H.lim fun j => (F j).kernel Unit 1 (datum.emb a) x) = (H.jet F a x).ker := by
  refine eq_of_le_of_rk_le ((H.gives_jet F a x).2.le_ker fun j => (kernel_eq_ker (F j) z).le) ((H.point.rk_eq _).trans (rk_ultralimit_eq ?_)).ge
  simp [fun j => (F j).rk_kernel (κ := Unit) (c := datum.emb a) (fun _ => Adm.pow _) z l (by simp), eq_sub_of_add_eq (H.jet F a x).rk_ker_add_range, H.rk_jet F z, l]

end Huge
end RankTwoForms.Integers.Frobenius
