import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.VariableSubstitution
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.DivisionModuloPower

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact Polynomial
open scoped Kronecker

namespace Band
variable (B : Band) {q d m k r : ℕ} (R : Room (q * B.e) d) {a b t : Fld} (ξ : Fld[X][X])

theorem lift_of_lt {u v : ((Fin m × Fin B.n) × Fin B.e) × Two d} (h : v.1.1.1 < u.1.1.1) : B.lift R (subst m ξ) u v = 0 := by simp [lift_apply, subst_of_lt _ h]

theorem lift_smul (z : t ≠ 0) : B.lift R (subst m (t⁻¹ • ξ)) =
    Matrix.diagonal (fun u : ((Fin m × Fin B.n) × Fin B.e) × Two d => t ^ u.1.1.1.1) * B.lift R (subst m ξ) *
      Matrix.diagonal fun u : ((Fin m × Fin B.n) × Fin B.e) × Two d => (t ^ u.1.1.1.1)⁻¹ := by
  ext u v; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  obtain l | l := lt_or_ge v.1.1.1 u.1.1.1; · simp [B.lift_of_lt R _ l]
  have : subst m (t⁻¹ • ξ) u.1.1.1 v.1.1.1 = t⁻¹ ^ (v.1.1.1.1 - u.1.1.1) • subst m ξ u.1.1.1 v.1.1.1 := by simp [subst, _root_.smul_pow]
  simp only [lift_apply, this, AlgHom.map_smul_of_tower, Matrix.smul_apply, map_smul, smul_eq_mul, inv_pow_sub₀ z l]; ring

theorem lift_centre (g : Fld[X]) : B.lift (room (q * B.e) d k r b a) (subst m (C g)) = B.lift (room (q * B.e) d k r 0 a) (subst m (C (taylor (-b) g))) := by
  ext; rw [← subst_map C, ← subst_map C, lift_C, lift_C]; simp [Room.line, room, subst, taylor_apply]

end Band

namespace Setting.Rig
variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {S : Setting Ω W} (G : S.Rig) {a b c : Fld} {x y v w : ℝ} {ξ : S.J → Fld[X][X]}

theorem _root_.RankTwoForms.Integers.Frobenius.Setting.ε_mem (S : Setting Ω W) : S.ε ∈ Set.Icc 0 (3 / 4) := ⟨S.ε_pos.le, S.ε_le.trans (by norm_num)⟩

theorem variable_fermat (b c) : S.Variable fun j => .C (fermat (S.q j) (S.t j) b - fermat (S.q j) (S.t j) c) :=
  .C (((S.eventually_mem_integers_ultrafilter b).and (S.eventually_mem_integers_ultrafilter c)).mono fun j h => sub_mem (fermat_mem (S.q_div_t j) h.1) (fermat_mem (S.q_div_t j) h.2))

def change (a b c : Fld) := G.shift S.plainC b a S.ε S.zeta * (G.shift S.plainC 0 a S.ε fun j => .C (fermat (S.q j) (S.t j) b - fermat (S.q j) (S.t j) c)) *
  G.shift S.plainC c a S.ε fun j => -S.zeta j

theorem hasValue_fermat (a) : S.HasValue (fun j => Frobenius.shift S.C (S.Q j) (fun i => (X - .C a) ^ (S.Mq j).len S.ε i) (fermat (S.q j) (S.t j) a))
    (G.shift S.plainC 0 a S.ε fun j => .C (fermat (S.q j) (S.t j) a - fermat (S.q j) (S.t j) 0)) := by
  convert G.hasValue_shift S.plainC S.ε_mem 0 a (variable_fermat a 0) using 2 with j
  rw [Frobenius.shift, dite_eq_left (by exact S.plainC.disjoint j)]; simp [fermat]

theorem ev_eq (a) : S.ev a = G.shift S.plainC 0 a S.ε fun j => .C (fermat (S.q j) (S.t j) a - fermat (S.q j) (S.t j) 0) := (G.hasValue_fermat a).value_eq

theorem _root_.RankTwoForms.Integers.Frobenius.Setting.hasValue_ev (S : Setting Ω W) (a) :
    S.HasValue (fun j => Frobenius.shift S.C (S.Q j) (fun i => (X - .C a) ^ (S.Mq j).len S.ε i) (fermat (S.q j) (S.t j) a)) (S.ev a) :=
  S.nonempty_rig.elim fun G => G.ev_eq a ▸ G.hasValue_fermat a

theorem change_change : G.change a b c * G.change a c b = S.jetQ a S.ε := by
  have z := Variable.zeta (S := S)
  have {A B C C' B' A' : Ω.Map Unit Unit} : A * B * C * (C' * B' * A') = A * (B * (C * C') * B') * A' := rfl
  rw [change, change, this, G.shift_cancel _ S.ε_mem z.neg z (by simp), G.shift_jet _ S.ε_mem (variable_fermat ..),
    G.shift_cancel _ S.ε_mem (variable_fermat ..) (variable_fermat ..) (by simp), G.shift_jet _ S.ε_mem z, G.shift_cancel _ S.ε_mem z z.neg (by simp)]

theorem change_mem {p : RayPrime} (ha : a ∈ integralSubring₃ p) (hb : b ∈ integralSubring₃ p) (hc : c ∈ integralSubring₃ p) : G.change a b c ∈ S.intrinsic p G.all := by
  have z := Variable.zeta (S := S)
  let 𝓦 := S.words p G.all
  have mid (n sz) : 𝓦.Formula sz fun j i => (thinBandParameters S.M n i).lift (S.room n 0 a S.ε j i) (subst (S.Mc i) (.C (.C (b - c)))) :=
    (𝓦.formula_const S.Λ (bands S.M n) (b := 0) (A := fun i => subst (S.Mc i) (b - c) ⊗ₖ 1 ⊗ₖ 1) ha S.ε_mem
      ⟨((Digits.subst _ Width.Linear.short).kronecker .one).kronecker .one, fun _ => .kronecker (.kronecker (subst_mem (sub_mem hb hc)) .one) .one⟩).congr fun j =>
      (S.Λ.le (bands S.M n).copies j).mono fun i l => by
        have r := len_le (Q := S.Mq j) (S.ε_le.trans (by norm_num)) i
        rw [mul_left_comm] at l
        erw [blow_algebraMap, hom_one l r, ← subst_map (algebraMap Fld Fld[X][X]), Band.lift_const _ r, room_k l]
  have f (n) := ((formula_subst 𝓦 n hb ha (one_mem _) S.ε_mem).mul (mid n _)).mul (formula_subst 𝓦 n hc ha (neg_mem (one_mem _)) S.ε_mem)
  refine S.mem_intrinsic p _ (fun n => S.formula_mem p _ (G.coords S.plainC n) (G.coords_le_all ..) (fun j => G.all_two j (G.coords_le_all ..)) (size_le n) (f n)) ?_
  convert! (((G.gives_shift S.plainC S.ε_mem b a z).mul (G.gives_shift _ S.ε_mem 0 a (variable_fermat b c))).mul (G.gives_shift _ S.ε_mem c a z.neg)).2 using 2 with j
  have e (s) := G.act_whole S.plainC (S.n j) j (S.admissible_scaling s j) .one .one
  simp only [show act W (S.Q j).chart _ = 1 from (Factor.of _).full, show act W (S.Q' j).chart _ = 1 from (Factor.of _).full, mul_one] at e
  have adm (s) := (((S.admissible_scaling s j).kronecker (.one (ι := fun i => Fin (thinBandParameters S.M (S.n j) i).n))).kronecker (.one (ι := fun i => Fin (thinBandParameters S.M (S.n j) i).e))).kronecker
    ((Adic.Admissible.one (ι := fun i => Fin (S.Mq j i))).kronecker (.one (ι := fun i => Fin (S.Mq j i))))
  rw [show S.scaling 1 j = _ from (e 1).symm, show S.scaling (-1) j = _ from (e (-1)).symm, ← op_mul _ _ (adm _) ((f _).1 j),
    ← op_mul _ _ ((adm _).mul ((f _).1 j) Small.poly) (adm _)]
  refine congrArg _ (funext fun i => ?_)
  let T (b ξ) := (thinBandParameters S.M (S.n j) i).lift (S.room (S.n j) b a S.ε j i) (subst (S.Mc i) ξ)
  have add (b ξ η) : T b (ξ + η) = T b ξ * T b η := by simp only [T, ← map_mul, subst_mul]
  have cen (b g) : T b (.C g) = T 0 (.C (taylor (-b) g)) := Band.lift_centre ..
  trans T b ((S.t j)⁻¹ • X) * T 0 ((S.t j)⁻¹ • .C (.C (b - c))) * T c ((S.t j)⁻¹ • -X)
  · simp only [T, Band.lift_smul _ _ _ (S.t_ne j), ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp [mul_assoc, ← mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), S.t_ne]
  · change _ = T b _ * T 0 _ * T c _
    rw [show -S.zeta j = .C ((S.t j)⁻¹ • X ^ (S.q j).1) + (S.t j)⁻¹ • -X by simp [Frobenius.zeta, ← smul_C, sub_eq_add_neg],
      show S.zeta j = (S.t j)⁻¹ • X + .C (-((S.t j)⁻¹ • X ^ (S.q j).1)) by simp [Frobenius.zeta, ← smul_C, sub_eq_add_neg], add, add, cen b, cen c]
    simp only [← mul_assoc]; simp only [mul_assoc (T b _), ← add]; congr 3
    simp [fermat, Algebra.smul_def]; ring

theorem shift_mem_range (b a) (h : S.Variable ξ) {z} (m : z ∈ (S.jet (fun _ => S.C) 0 x).range) : G.shift S.plainC b a S.ε ξ z ∈ (S.jet (fun _ => S.C) 0 x).range := by
  obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m
  have c : S.Gives _ (fun j => G.whole S.plainC (S.n j) j) _ := (S.gives_jet (fun _ => S.C) 0 x).left.left.left
  have s := (G.gives_shift S.plainC S.ε_mem b a h).mul c
  refine Lin.Map.mem_image.2 ⟨_, trivial, congrArg (· z) ((c.mul s).unique s (.of_forall fun j => .of_forall fun i => ?_))⟩
  simp only [centre_zero, cut, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  ext u v; have := (thinBandParameters S.M (S.n j) i).lift_of_lt (S.room (S.n j) b a S.ε j i) (ξ j) (u := u) (v := v)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]; grind

theorem shift_congr (hx : x ∈ Set.Icc 0 (3 / 4)) (z : 0 ≤ v) (l : v + S.m < w) (same : ∀ j i (g : Fld[X]), g.natDegree + (S.Mq j).len v i ≤ (S.Mq j).len w i →
      centre b (cut _ ((S.Mq j).len y i)) * mulMod (S.Mq j i) (X ^ (S.Mq j).len (3 / 4) i) g * cut _ ((S.Mq j).len v i) =
        mulMod _ ((X - .C a) ^ (S.Mq j).len x i) g * cut _ ((S.Mq j).len v i)) :
    S.jetQ b y * (G.shift S.plainC 0 0 (3 / 4) fun j => -S.zeta j) * S.jetQ 0 v = (G.shift S.plainC 0 a x fun j => -S.zeta j) * S.jetQ 0 v := by
  refine (((G.gives_jetQ S.plainC b y).mul (G.gives_shift _ (by norm_num) 0 0 Variable.zeta.neg)).mul (G.gives_jetQ _ 0 v)).unique
    ((G.gives_shift _ hx 0 a Variable.zeta.neg).mul (G.gives_jetQ _ 0 v)) ?_
  filter_upwards [S.eventually_κ (fun κ => (1 + 2 * κ) * (S.m + κ * 2) + v) (c := w) (by linarith)] with j lt
  have r := ((((S.Λ.ratio S.ratio_c j).add_const (S.κ j * 2)).const_mul (1 + 2 * S.κ j)).add ((S.Mq j).ratio_floor z)).eventually_lt
    ((S.Mq j).ratio_floor (by linarith [S.M.ratio_nonneg S.ratio_c])) lt
  filter_upwards [r, thin S.M (S.n j), S.level j] with i r t e
  simp only [Band.lift_eq, centre_zero]
  conv_rhs => rw [← one_mul (blow _ _), ← Matrix.one_kronecker_one, ← Matrix.one_kronecker_one (m := Fin (S.Mq j i))]
  rw [mul_blow_mul, mul_blow_mul]; ext u u'
  refine congrFun₂ (Room.hom_congr _ (by rfl) fun s s' => ?_) ..
  simp only [Room.line, room_b, room_f (len_le (hx.2.trans (by norm_num)) _), room_f (len_le (t := 3 / 4) (by norm_num) _), neg_zero, taylor_zero, map_zero, sub_zero, one_mul]
  refine same j i _ ?_
  have d := t.natDegree_le (q := S.q j) (i := u.1.1.2) (s := u'.1.1.1 - u.1.1.1.1) (v := u'.1.1.2) u.1.2 u'.1.2 s s'
  grw [Nat.sub_le, u'.1.1.1.2.le, u'.1.1.2.2.le, t.cast_n_le] at d
  simp only [Band.mat, Matrix.of_apply, subst, Frobenius.zeta, ← neg_smul, _root_.smul_pow, smul_mul_assoc, LinearMap.map_smul_of_tower, Matrix.smul_apply]
  grw [natDegree_smul_le, natDegree_smul_le, ← Nat.cast_le (α := ℝ), Nat.cast_add, d, ← κ]
  have p := (S.Mq j).cast_pos i
  field_simp at r; simp only [Width.len]; rw [e] at r ⊢; push_cast at r ⊢; ring_nf at r ⊢; linarith

theorem jet_shift_zero (z : 0 ≤ v) (l : v + S.m < w) (h : w ≤ 3 / 4) :
    S.jetQ 0 w * (G.shift S.plainC 0 0 (3 / 4) fun j => -S.zeta j) * S.jetQ 0 v = (G.shift S.plainC 0 0 (3 / 4) fun j => -S.zeta j) * S.jetQ 0 v ∧
      ∀ a, S.jetQ a S.ε * (G.shift S.plainC 0 0 (3 / 4) fun j => -S.zeta j) * S.jetQ 0 v = (G.shift S.plainC 0 a S.ε fun j => -S.zeta j) * S.jetQ 0 v :=
  have le (j i) : (S.Mq j).len w i ≤ (S.Mq j).len (3 / 4) i := by unfold Width.len; gcongr
  ⟨G.shift_congr (by norm_num) z l fun j i _ d => by simpa using cut_mulMod d (le j i), fun a => G.shift_congr S.ε_mem z l fun j i _ d => by
    rw [centre, ← mulMod_one _ (len_le (S.ε_le.trans (by norm_num)) _), mulMod_mulMod _ (d.trans (le j i)) (len_le (by norm_num) _)]⟩

end Setting.Rig
end RankTwoForms.Integers.Frobenius
