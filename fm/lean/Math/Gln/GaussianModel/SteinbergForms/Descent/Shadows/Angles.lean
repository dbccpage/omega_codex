import Gln.GaussianModel.SteinbergForms.Descent.Shadows.EulerConvexity
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.SumsAndDistance

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Maass SteinbergRankThree.Picard.Slices Real Finset Filter Topology Weight Shadow

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I : Type} [DecidableEq I] [Fintype I] {w w' : Weight I} {A G : Cx Ω (Finset I)} {C : CoinSiteAssignment Ω I}
  {P : Class Ω} {θ θ' r : ℝ}

namespace CoinSiteAssignment

theorem isIn_cls {Ω : Lin} [Tensor Ω] {I : Type} [DecidableEq I] {C : CoinSiteAssignment Ω I} {G : Cx Ω (Finset I)} {P} (g : G.In (C.within P)) : G.In C.cls :=
  fun n S => (g n S).1

theorem tendsto_down (θ : ℝ) : Tendsto (fun n : ℤ => θ + n * π) atBot atBot :=
  tendsto_atBot_add_const_left _ _ ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const pi_pos)

def charge (C : CoinSiteAssignment Ω I) (w : Weight I) (G : Cx Ω (Finset I)) : ℂ := ∑ S, w.val S * (G.euler S / C.unit S : ℝ)

section
variable (s : w.IsStable) (g : G.In C.cls)
include s g

theorem χ_atBot : ∀ᶠ θ in atBot, C.χ w θ G = 0 := (eventually_forall_le_atBot.2 (eventually_rank s g).1).mono fun θ h =>
  finsum_eq_zero_of_forall_eq_zero fun i => mul_eq_zero_of_right _ (h _ (by push_cast; nlinarith [pi_pos, i.cast_nonneg (α := ℝ)]))

theorem χ_add (θ) : C.χ w θ G + C.χ w (θ + π) G = C.rank w θ G := by
  have sum θ : HasSum (fun i : ℕ => (-1) ^ i * C.rank w (θ + (-1 - i : ℤ) * π) G) (C.χ w θ G) := by
    have f := ((finite_rank s g θ).preimage (f := fun i : ℕ => -1 - (i : ℤ)) (by simp [Set.InjOn])).subset
      (Function.support_mul_subset_right (fun i => (-1) ^ i) fun i : ℕ => C.rank w (θ + (-1 - i : ℤ) * π) G)
    unfold χ; rw [← tsum_eq_finsum (L := .unconditional _) f]; exact (summable_of_hasFiniteSupport f).hasSum
  have := ((hasSum_nat_add_iff' 1).2 (sum (θ + π))).unique ((sum θ).neg.congr_fun fun i => by push_cast; ring_nf)
  simp at this; linarith

theorem χ_succ (θ : ℝ) (n : ℤ) : C.χ w (θ + n * π) G + C.χ w (θ + (n + 1 : ℤ) * π) G = C.rank w (θ + n * π) G := by
  rw [← χ_add s g]; push_cast; ring_nf

theorem χ_eq (f : ℤ → ℝ) (z : ∀ᶠ n in atBot, f n = 0) (e : ∀ n : ℤ, f n + f (n + 1) = C.rank w (θ + n * π) G) : C.χ w θ G = f 0 := by
  simpa using Cx.eq_of_succ (f := fun n => C.χ w (θ + n * π) G) (g := f) ((((tendsto_down θ).eventually (χ_atBot s g)).and z).mono fun _ h => h.1.trans h.2.symm)
    (fun n h => by linarith [χ_succ s g θ n, e n]) 0

theorem χ_congr (s' : w'.IsStable) (z : 0 ≤ r) (e : ∀ S (n : ℤ), C.table w' (θ' + n * π) S = r * C.table w (θ + n * π) S) :
    C.χ w' θ' G = r * C.χ w θ G := by
  unfold χ; rw [mul_finsum]
  refine finsum_congr fun i => ?_
  rw [mul_left_comm, ← rank_congr s s' g z]
  exact fun S n => by simpa only [Int.cast_add, add_mul, add_assoc] using e S (-1 - i + n)

theorem χ_cone_le (a : A.In C.cls) (f : A.Hom G) (θ) : C.χ w θ G ≤ C.χ w θ A + C.χ w θ f.cone := by
  obtain ⟨R, r⟩ := rank_cone s g a f θ
  rw [χ_eq s (a.cone g f) fun n => C.χ w (θ + n * π) G - C.χ w (θ + n * π) A + (C.rank w (θ + n * π) A - R n)]
  · have := (r 0).2.1
    simp only [Int.cast_zero, zero_mul, add_zero] at this ⊢; linarith
  · filter_upwards [(tendsto_down θ).eventually ((χ_atBot s g).and ((χ_atBot s a).and (eventually_rank s a).1))] with n ⟨x, y, z⟩
    linarith [(r n).1, (r n).2.1]
  · exact fun n => by linarith [χ_succ s g θ n, χ_succ s a θ n, (r n).2.2.2]

theorem rank_eq_zero (z : ∀ S, (w S).1 = 0 ∨ ∀ n, G.h n S = 0) (θ) : C.rank w θ G = 0 :=
  ((rank_le_split s g θ).trans_eq (sum_eq_zero fun S _ => by rcases z S with z | z <;> simp [table, z])).antisymm (rank_nonneg s g θ)

theorem rank_quasi (a : A.In C.cls) {f : A.Hom G} (q : f.IsQuasi) (θ) : C.rank w θ A = C.rank w θ G := by
  obtain ⟨R, r⟩ := rank_cone s g a f θ
  simp only [rank_eq_zero s (a.cone g f) fun S => .inr (Cx.Hom.isQuasi_iff.1 q · S)] at r
  have x := r 0
  have y := r (-1)
  simp only [neg_add_cancel, Int.cast_zero, zero_mul, add_zero] at x y; grind

theorem χ_faces (k θ) : C.χ w θ G ≤ C.χ (w.face k false) θ G + C.χ (w.face k true) θ G := by
  obtain ⟨R, r⟩ := morse_faces s g k θ
  have f := stable_face s k
  rw [χ_eq s g fun n => C.χ (w.face k false) (θ + n * π) G + C.χ (w.face k true) (θ + n * π) G - R n]
  · simpa using (r 0).1
  · filter_upwards [(tendsto_down θ).eventually (eventually_all.2 fun b => (χ_atBot (f b) g).and (eventually_rank (f b) g).1)] with n h
    have := r n
    simp only [h] at this ⊢; linarith [this.1, this.2, (r (n + 1)).1, rank_nonneg s g (θ + n * π)]
  · exact fun n => by linarith [χ_succ (f false) g θ n, χ_succ (f true) g θ n, (r n).2]

theorem χ_atTop : ∀ᶠ θ in atTop, C.χ w θ G = sin θ * (C.charge w G).re - cos θ * (C.charge w G).im := by
  let f θ := ∑ S, ∑ m ∈ G.degrees, G.h m S * ((w S).1 * sin (max 0 (θ - m * π - (w S).2)) / C.unit S)
  have all {ℱ} {p : ℝ → Finset I → ℤ → Prop} (h : ∀ S m, ∀ᶠ θ in ℱ, p θ S m) := eventually_all.2 fun S => G.degrees.eventually_all.2 fun m _ => h S m
  have add θ : f θ + f (θ + π) = C.split w θ G := by
    have (x : ℝ) : bump x = sin (max 0 (-x)) + sin (max 0 (π - x)) := by
      rcases le_total x 0 with a | a <;> rcases le_total x π with b | b <;> simp [bump_eq, a, b, pi_pos.le]; linarith [pi_pos]
    simp only [f, split, table, ← sum_add_distrib, this]; congr! 2; ring_nf
  filter_upwards [(eventually_split C w G).2, all fun S m => eventually_ge_atTop ((w S).2 + m * π)] with θ z big
  obtain ⟨R, r⟩ := morse s g θ
  have zero (n : ℤ) (z : C.split w (θ + n * π) G = 0) : R n = 0 := by linarith [(r n).1, (r n).2, (r (n + 1)).1, rank_nonneg s g (θ + n * π)]
  rw [χ_eq s g fun n => f (θ + n * π) - R n]
  · simp only [zero 0 (by simpa), Int.cast_zero, zero_mul, add_zero, sub_zero, charge, Complex.re_sum, Complex.im_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [Complex.re_mul_ofReal, Complex.im_mul_ofReal, Cx.euler,
      finsum_eq_sum_of_support_subset (s := G.degrees) _ (Function.support_subset_iff'.2 fun _ n => by simp [h_eq_zero n S])]
    simp only [sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m d => ?_
    rw [max_eq_right (by linarith [big S m d]), sub_right_comm, sin_sub_int_mul_pi, sin_sub]; simp [Weight.val]; ring
  · filter_upwards [(tendsto_down θ).eventually (Eventually.and (eventually_split C w G).1 (all fun S m => eventually_le_atBot ((w S).2 + m * π)))] with n h
    rw [zero n h.1, sub_zero]
    exact sum_eq_zero fun S _ => sum_eq_zero fun m d => by rw [max_eq_left (by linarith [h.2 S m d])]; simp
  · exact fun n => by rw [Int.cast_add, Int.cast_one, add_one_mul, ← add_assoc θ]; linarith [add (θ + n * π), (r n).2]

end

variable (C P) in
def liftχ (s : w.IsStable) (θ : ℝ) : QuasiIsoClass (C.within P) → ℝ := QuasiIsoClass.lift (C.χ w θ) fun _ _ _ a e q => by simp only [χ, rank_quasi s (isIn_cls e) (isIn_cls a) q]

theorem liftχ_cl (s : w.IsStable) (g : G.In (C.within P)) (θ) : C.liftχ P s θ (cl _ G) = C.χ w θ G := QuasiIsoClass.lift_cl _ _ g

def liftCharge (C : CoinSiteAssignment Ω I) (P) (w : Weight I) : QuasiIsoClass (C.within P) → ℂ := QuasiIsoClass.lift (C.charge w) fun _ _ _ _ _ q => by simp only [charge, Cx.euler, q.h_eq]

omit [Complete Ω] [IsRich Ω] in
theorem liftCharge_cl (g : G.In (C.within P)) : C.liftCharge P w (cl _ G) = C.charge w G := QuasiIsoClass.lift_cl _ _ g

variable (C P) in
def angles (s : w.IsStable) : Angles (QuasiIsoClass (C.within P)) where
  Z := C.liftCharge P w
  χ := C.liftχ P s
  Z_add t := by
    obtain ⟨A, E, f, a, e, rfl, rfl, rfl⟩ := QuasiIsoClass.exists_hom t
    rw [liftCharge_cl a, liftCharge_cl e, liftCharge_cl (a.cone e f)]
    simp [charge, f.euler_cone, sub_div, mul_sub]
  χ_le t θ := by
    obtain ⟨A, E, f, a, e, rfl, rfl, rfl⟩ := QuasiIsoClass.exists_hom t
    simpa only [liftχ_cl, a, e, a.cone e f] using χ_cone_le s (isIn_cls e) (isIn_cls a) f θ
  χ_zero θ := (liftχ_cl s .zero θ).trans (by simp [χ, rank_eq_zero s .zero (C := C) fun _ => .inr fun _ => Cx.h_zero])
  χ_shift θ X := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    rw [shift_cl e, liftχ_cl s e, liftχ_cl s (e.shift 1)]
    refine finsum_congr fun i => congrArg _ ?_
    obtain ⟨D, h, o, -⟩ := exists_steady_datum (J := univ) (S₀ := ∅) s C (θ + (-1 - i : ℤ) * π) (by simp) (by simp) E E
    simpa [add_right_comm θ π] using tendsto_nhds_unique (h.tendsto (isIn_cls (e.shift 1)) (fun i => (o i).shift 1) 0)
      ((h.tendsto (isIn_cls e) o 1).congr fun _ => by simp only [Datum.h, h_value_shift, zero_add])
  convex X a b c p q l := by
    obtain ⟨E, e, rfl⟩ := X.exists_eq
    simp only [liftχ_cl s e]
    obtain l | rfl := l.lt_or_eq
    · exact χ_convex s (isIn_cls e) p q l
    rw [add_sub_cancel_left, sin_pi, zero_mul, show a + π - b = π - (b - a) by ring, sin_pi_sub, ← mul_add, χ_add s (isIn_cls e)]
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (rank_nonneg s (isIn_cls e) a)
  χ_atBot X := by obtain ⟨E, e, rfl⟩ := X.exists_eq; simpa only [liftχ_cl s e] using χ_atBot s (isIn_cls e)
  χ_atTop X := by obtain ⟨E, e, rfl⟩ := X.exists_eq; simpa only [liftχ_cl s e, liftCharge_cl e] using χ_atTop s (isIn_cls e)

variable (C P) in
open Classical in
def σ (w : Weight I) : Angles (QuasiIsoClass (C.within P)) := if s : w.IsStable then C.angles P s else C.angles P (.single ∅)

variable (s : w.IsStable) (g : G.In (C.within P))
include s g

theorem σ_χ (θ) : (C.σ P w).χ θ (cl _ G) = C.χ w θ G := by rw [σ, dite_eq_left s]; exact liftχ_cl s g θ

theorem σ_Z : (C.σ P w).Z (cl _ G) = C.charge w G := by rw [σ, dite_eq_left s]; exact liftCharge_cl g

theorem σ_h (θ) : (C.σ P w).h θ (cl _ G) = C.rank w θ G := by rw [Angles.h, σ_χ s g, σ_χ s g, χ_add s (isIn_cls g)]

theorem σ_mass : (C.σ P w).mass (cl _ G) = C.mass w G := by simp only [Angles.mass, σ_h s g, mass]

end CoinSiteAssignment
end SteinbergForms.Descent
