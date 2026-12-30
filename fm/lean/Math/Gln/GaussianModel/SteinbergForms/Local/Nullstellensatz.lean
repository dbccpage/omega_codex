import Gln.GaussianModel.SteinbergForms.Local.Tube
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.IntegralPoints

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set MvPolynomial IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {α S : Type} {Y : Set S} {u : α → S → Cl} {f g : MvPolynomial α Cl}

theorem one_lt_p : (1 : ℝ) < ℓ := mod_cast one_lt_ell
theorem p_pos : (0 : ℝ) < ℓ := one_pos.trans one_lt_p
theorem inv_p_pos : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 p_pos
theorem inv_p_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_p

omit [SteinbergRankThree.Datum] in
theorem add_le {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E] {x y : E} {r} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max ..).trans (max_le a b)

omit [SteinbergRankThree.Datum] in
theorem sub_le {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E] {x y : E} {r} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r :=
  sub_eq_add_neg x y ▸ add_le a (by rwa [norm_neg])

omit [SteinbergRankThree.Datum] in
theorem norm_eq_of_near {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

variable (α) in
def intPolys : Subring (MvPolynomial α Cl) where
  carrier := {f | ∀ d, ‖f.coeff d‖ ≤ 1}
  zero_mem' := by simp
  one_mem' d := by classical rw [coeff_one]; split <;> simp
  neg_mem' := by simp
  add_mem' a b d := add_le (a d) (b d)
  mul_mem' a b d := by
    classical
    rw [coeff_mul]; exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by grw [norm_mul, a _, b _, mul_one]

theorem C_mem_intPolys {c : Cl} (h : ‖c‖ ≤ 1) : C c ∈ intPolys α := fun d => by classical rw [coeff_C]; split <;> simp [h]
theorem X_mem_intPolys (a : α) : X a ∈ intPolys α := fun d => by classical rw [X, coeff_monomial]; split <;> simp

theorem norm_eval_le (h : f ∈ intPolys α) {w : α → Cl} (l : ∀ a, ‖w a‖ ≤ 1) : ‖eval w f‖ ≤ 1 := by
  rw [eval_eq]; refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  grw [norm_mul, h d, one_mul, norm_prod]
  exact Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) (fun _ _ a b => ⟨mul_nonneg a.1 b.1, by nlinarith⟩) (by simp)
    (fun a _ => ⟨norm_nonneg _, by grw [norm_pow, l, one_pow]⟩) |>.2

theorem exists_lipschitz (f : MvPolynomial α Cl) : ∃ s : Finset α, ∃ L > 0, ∀ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) → ‖eval w f‖ ≤ L ∧
    ∀ v : α → Cl, (∀ a, ‖v a‖ ≤ 1) → ∀ δ ≥ 0, (∀ a ∈ s, ‖v a - w a‖ ≤ δ) → ‖eval v f - eval w f‖ ≤ L * δ := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨∅, ‖c‖ + 1, by positivity, fun w _ => ⟨by simp, fun _ _ _ _ _ => by simp only [eval_C, sub_self, norm_zero]; positivity⟩⟩
  | add f g a b =>
    obtain ⟨⟨s, L, p, a⟩, t, M, q, b⟩ := And.intro a b
    refine ⟨s ∪ t, L + M, by positivity, fun w l => ⟨by grw [map_add, norm_add_le, (a w l).1, (b w l).1], fun v k δ o h => ?_⟩⟩
    rw [Finset.forall_mem_union] at h
    grw [map_add, map_add, add_sub_add_comm, norm_add_le, (a w l).2 v k δ o h.1, (b w l).2 v k δ o h.2, add_mul]
  | mul_X f x a =>
    obtain ⟨s, L, p, a⟩ := a
    simp only [map_mul, eval_X]
    refine ⟨insert x s, L, p, fun w l => ⟨by grw [norm_mul, l, (a w l).1, mul_one], fun v k δ o h => ?_⟩⟩
    rw [Finset.forall_mem_insert] at h
    rw [show eval v f * v x - eval w f * w x = (eval v f - eval w f) * v x + eval w f * (v x - w x) by ring]
    exact add_le (by grw [norm_mul, k, (a w l).2 v k δ o h.2, mul_one]) (by grw [norm_mul, (a w l).1, h.1])

theorem exists_of_no_zero (Q : Finset (MvPolynomial α Cl)) (h : ∀ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) → ¬∀ q ∈ Q, eval w q = 0) :
    ∃ v ∈ intPolys α, 1 - ℓ * v ∈ Ideal.span (Q : Set (MvPolynomial α Cl)) := by
  classical
  let ψ (p : Coef × Finset α) : MvPolynomial p.2 p.1.int →ₐ[p.1.int] MvPolynomial α Cl := aeval fun a => X a.1
  have H (q : MvPolynomial α Cl) : ∀ᶠ p in atTop ×ˢ atTop, ∃ (M : ℕ) (g : _), ψ p g = (ℓ : MvPolynomial α Cl) ^ M * q := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨M, l⟩ := pow_unbounded_of_one_lt ‖c‖₊ one_lt_ell
      filter_upwards [(Coef.eventually_mem (ℓ ^ M * c)).prod_inl _] with p m
      refine ⟨M, C ⟨_, m, ?_⟩, (aeval_C ..).trans (show C (ℓ ^ M * c : Cl) = _ by simp)⟩
      simpa using inv_mul_le_one_of_le₀ l.le zero_le
    | add f g a b =>
      filter_upwards [a, b] with p ⟨M, f, a⟩ ⟨N, g, b⟩
      exact ⟨M + N, (ℓ ^ N : ℕ) * f + (ℓ ^ M : ℕ) * g, by simp [a, b]; ring⟩
    | mul_X f x a =>
      filter_upwards [a, (eventually_ge_atTop {x}).prod_inr _] with p ⟨M, f, a⟩ m
      exact ⟨M, f * X ⟨x, by simpa using m⟩, by rw [map_mul, a, aeval_X, mul_assoc]⟩
  obtain ⟨p, H⟩ := (Q.eventually_all.2 fun q _ => H q).exists
  obtain ⟨v, m, k, e⟩ := nullstellensatz p.1 ((Ideal.span Q).comap (ψ p)) (.span {(ℓ : MvPolynomial p.2 p.1.int)}) (Ideal.mem_span_singleton_self _) (h := 1)
    fun φ l _ z => by
      let w (a) : Cl := if m : a ∈ p.2 then φ (X ⟨a, m⟩) else 0
      have e : φ = ((aeval w).restrictScalars _).comp (ψ p) := algHom_ext fun a => by simp [ψ, w]
      refine (h w (fun a => by unfold w; split; exacts [l _, by simp]) fun q m => ?_).elim
      obtain ⟨M, g, k⟩ := H q m
      have := z g (by rw [Ideal.mem_comap, k]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span m))
      simpa [e, k, (Fact.out : Nat.Prime ℓ).ne_zero] using this
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 m
  have U : IsUnit (ℓ : MvPolynomial α Cl) := by simpa using (Ne.isUnit (NeZero.natCast_ne ℓ Cl)).map (C (σ := α))
  refine ⟨ψ p v, ?_, by simpa [Ideal.mul_unit_mem_iff_mem _ (U.pow k)] using e⟩
  clear e m
  induction v using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact C_mem_intPolys c.2.2
  | add f g a b => rw [map_add]; exact add_mem a b
  | mul_X f x a => rw [map_mul, aeval_X]; exact mul_mem a (X_mem_intPolys _)

namespace Saturated
variable (h : Saturated Y u)
include h

theorem near_eval (s : Finset α) (f : MvPolynomial α Cl) {ε} (p : 0 < ε) : ∃ Q : Finset (MvPolynomial α Cl), (∀ q ∈ Q, ∀ y ∈ Y, eval (u · y) q = 0) ∧
    ∀ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) → (∀ q ∈ Q, eval w q = 0) → ∃ y ∈ Y, ‖eval (u · y) f - eval w f‖ ≤ ε ∧ ∀ a ∈ s, ‖u a y - w a‖ ≤ ε := by
  classical
  obtain ⟨t, L, q, k⟩ := exists_lipschitz f
  refine (h.near (s ∪ t) (min ε (ε / L)) (by positivity)).imp fun Q => .imp_right fun H w l z => (H w l z).imp fun y ⟨m, e⟩ => ?_
  simp only [Finset.forall_mem_union, le_min_iff] at e
  exact ⟨m, ((k w l).2 _ (h.le · y m) (ε / L) (by positivity) fun a m => (e.2 a m).2).trans (mul_div_cancel₀ _ q.ne').le, fun a m => (e.1 a m).1⟩

theorem exists_inv {c ε : ℝ} (p : 0 < c) (l : ∀ y ∈ Y, c ≤ ‖eval (u · y) f‖) (e : 0 < ε) : ∃ g, ∀ y ∈ Y, ‖1 - eval (u · y) f * eval (u · y) g‖ ≤ ε := by
  classical
  obtain ⟨Q, r, H⟩ := h.near_eval ∅ f (half_pos p)
  obtain ⟨v, i, m⟩ := exists_of_no_zero (insert f Q) fun w k z => by
    rw [Finset.forall_mem_insert] at z
    obtain ⟨y, m, a, -⟩ := H w k z.2
    rw [z.1, sub_zero] at a; linarith [l y m]
  rw [Finset.coe_insert, Ideal.mem_span_insert] at m
  obtain ⟨g, q, m, E⟩ := m
  obtain ⟨k, o⟩ := exists_pow_lt_of_lt_one e inv_p_lt
  refine ⟨g * ∑ j ∈ .range k, (ℓ * v) ^ j, fun y my => ?_⟩
  have z : eval (u · y) q = 0 := (Ideal.span_le (I := RingHom.ker (eval (u · y)))).2 (fun q m => r q m y my) m
  have E := congr(eval (u · y) $E)
  simp only [map_add, z, add_zero, map_sub, map_one, map_mul, map_natCast] at E
  simp only [map_mul, map_sum, map_pow, map_natCast]
  grw [← mul_assoc, mul_comm (eval _ f), ← E, mul_neg_geom_sum, sub_sub_cancel, norm_pow, norm_mul, norm_eval_le i (h.le · y my), ← o]; simp

theorem localise (f : MvPolynomial α Cl) {c : Cl} (z : c ≠ 0) :
    Saturated {y ∈ Y | ‖c‖ ≤ ‖eval (u · y) f‖} fun (a : Option α) y => a.elim (c / eval (u · y) f) (u · y) where
  le | none, y, m => by simpa using div_le_one_of_le₀ m.2 (norm_nonneg _)
     | some a, y, m => h.le a y m.1
  near s ε p := by
    classical
    have q := norm_pos_iff.2 z
    obtain ⟨Q, r, H⟩ := h.near_eval s.eraseNone f (ε := min ε (min (ε * ‖c‖) (‖c‖ / 2))) (by positivity)
    refine ⟨insert (X none * rename some f - C c) (Q.image (rename some)), ?_⟩
    simp only [Finset.forall_mem_insert, Finset.forall_mem_image, map_sub, map_mul, eval_rename, eval_X, eval_C, sub_eq_zero, le_min_iff] at H ⊢
    refine ⟨⟨fun y m => div_mul_cancel₀ _ (norm_pos_iff.1 (q.trans_le m.2)), fun _ k y m => r _ k y m.1⟩, fun w l ⟨e, k⟩ => ?_⟩
    obtain ⟨y, m, ⟨-, a, b⟩, d⟩ := H (w ∘ some) (fun _ => l _) k
    have o : ‖c‖ ≤ ‖eval (w ∘ some) f‖ := by grw [← e, norm_mul, l, one_mul]
    rw [← norm_eq_of_near (x := eval (u · y) f) (y := eval (w ∘ some) f) (by linarith)] at o
    refine ⟨y, ⟨m, o⟩, fun | some a, m => (d a (by simpa)).1 | none, _ => ?_⟩
    have n := q.trans_le o
    rw [Option.elim_none, div_sub' (norm_pos_iff.1 n), norm_div, div_le_iff₀ n]
    nth_rw 1 [← e]
    grw [mul_comm, ← sub_mul, norm_mul, l, mul_one, norm_sub_rev, a, o]

theorem exists_int {q : ℝ} (p : q < 1) (l : ∀ y ∈ Y, ‖eval (u · y) f‖ ≤ q) : ∃ D > 0, ∃ g ∈ intPolys α, ∀ y ∈ Y, ‖eval (u · y) g‖ = ‖eval (u · y) f‖ ^ D := by
  classical
  obtain ⟨Q, r, H⟩ := h.near_eval ∅ f (half_pos (sub_pos.2 p))
  obtain ⟨v, i, m⟩ := exists_of_no_zero (insert (X none * rename some f - 1) (Q.image (rename some))) fun w k z => by
    simp only [Finset.forall_mem_insert, Finset.forall_mem_image, map_sub, map_mul, eval_rename, eval_X, map_one, sub_eq_zero] at z
    obtain ⟨y, m, a, -⟩ := H (w ∘ some) (fun _ => k _) z.2
    have : ‖(1 : Cl)‖ ≤ ‖eval (w ∘ some) f‖ := by grw [← z.1, norm_mul, k, one_mul]
    rw [norm_one] at this; linarith [l y m, norm_le_insert (eval (u · y) f) (eval (w ∘ some) f)]
  let ψ : MvPolynomial α Cl →+* Y → Cl := RingHom.pi fun y => eval (u · y)
  let A := (intPolys α).map ψ
  obtain ⟨P, E⟩ : ∃ P : Polynomial A, ∀ (y : Y) (t : Cl), P.eval₂ ((Pi.evalRingHom _ y).comp A.subtype) t = eval (Option.elim · t (u · y)) v := by
    let P := (optionEquivLeft Cl α v).map ψ
    obtain ⟨R, e⟩ : P ∈ Polynomial.lifts A.subtype := (Polynomial.lifts_iff_coeff_lifts _).2 fun k =>
      ⟨⟨_, (optionEquivLeft Cl α v).coeff k, fun d => by
        have := optionEquivLeft_coeff_some_coeff_none Cl α (d.optionElim k) v
        simp only [Finsupp.some_optionElim, Finsupp.optionElim_apply_none] at this
        exact this ▸ i _, rfl⟩, by simp [P]⟩
    refine ⟨R, fun y t => ?_⟩
    rw [← Polynomial.eval₂_map, show R.map _ = P from e, Polynomial.eval₂_map, optionEquivLeft_elim_eval, Polynomial.eval_map]; rfl
  let d := P.natDegree + 1
  let R := Polynomial.X ^ d - Polynomial.C (ℓ : A) * P.reflect d
  have Z : Polynomial.aeval (ψ f) R = 0 := funext fun y => by
    change Pi.evalRingHom _ y (R.eval₂ A.subtype _) = 0
    rw [Polynomial.hom_eval₂]
    simp only [R, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Pi.evalRingHom_apply]
    by_cases z : ψ f y = 0
    · simp [z, d, Polynomial.eval₂_at_zero]
    let _ := invertibleOfNonzero (inv_ne_zero z)
    have a := Polynomial.eval₂_reflect_mul_pow ((Pi.evalRingHom _ y).comp A.subtype) (ψ f y)⁻¹ d P (Nat.le_succ _)
    have b : eval (Option.elim · (ψ f y)⁻¹ (u · y)) (1 - ℓ * v) = 0 := (Ideal.span_le (I := RingHom.ker (eval _))).2 (by
      simp only [subset_def, SetLike.mem_coe, Finset.forall_mem_insert, Finset.forall_mem_image, RingHom.mem_ker, map_sub, map_mul, eval_rename, eval_X, map_one, sub_eq_zero]
      exact ⟨inv_mul_cancel₀ z, fun q m => r q m y y.2⟩) m
    rw [invOf_eq_inv, inv_inv, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ z), E] at a
    simp only [map_sub, map_one, map_mul, map_natCast] at b ⊢
    rw [a]; linear_combination ψ f y ^ d * b
  obtain rfl | ⟨y₀, m₀⟩ := Y.eq_empty_or_nonempty
  · exact ⟨1, one_pos, 1, one_mem _, by simp⟩
  have U (y : Y) : ‖(R.coeff d).1 y‖ = 1 := by
    obtain ⟨g, i, e⟩ := ((P.reflect d).coeff d).2
    refine (norm_eq_of_near ?_).trans norm_one
    have : ‖ψ g y‖ ≤ 1 := norm_eval_le i (h.le · y y.2)
    simpa [R, ← e, -Polynomial.coeff_reflect] using (mul_le_of_le_one_right inv_p_pos.le this).trans_lt inv_p_lt
  have D : R.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (by grw [Polynomial.natDegree_sub_le, Polynomial.natDegree_X_pow_le, Polynomial.natDegree_C_mul_le, Polynomial.natDegree_reflect_le]; simp [d])
    fun e => by simpa [e] using U ⟨y₀, m₀⟩
  let w := R.coeff d • ψ f
  have I : IsIntegral A w := by simpa only [Polynomial.leadingCoeff, D] using isIntegral_leadingCoeff_smul R _ Z
  have W : w ^ d = ℓ * Polynomial.aeval w (∑ k ∈ .range (d + 1), Polynomial.monomial k ((P.reflect d).coeff k * R.coeff d ^ (d - k))) := by
    have : ψ f ^ d = ℓ * Polynomial.aeval (ψ f) (P.reflect d) := by simpa [R, sub_eq_zero] using Z
    rw [smul_pow, this, ← mul_smul_comm, Polynomial.aeval_eq_sum_range' (n := d + 1) (by grw [Polynomial.natDegree_reflect_le]; simp [d]), map_sum, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k m => ?_)
    rw [← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 m)]
    simp only [Polynomial.aeval_monomial, w, Algebra.smul_def, map_mul, map_pow]; ring
  have den (g : MvPolynomial α Cl) : ∀ᶠ M in atTop, (ℓ : Y → Cl) ^ M * ψ g ∈ A := by
    filter_upwards [g.support.eventually_all.2 fun d _ => (tendsto_pow_atTop_atTop_of_one_lt one_lt_p).eventually_ge_atTop ‖g.coeff d‖] with M l
    refine ⟨C ((ℓ : Cl) ^ M) * g, fun d => ?_, by simp⟩
    rw [coeff_C_mul]; by_cases z : g.coeff d = 0
    · simp [z]
    · simpa using inv_mul_le_one_of_le₀ (l d (by simpa)) (by positivity)
  obtain ⟨t, T⟩ := I.fg_adjoin_singleton
  have rg (x) (m : x ∈ Algebra.adjoin A {w}) : x ∈ ψ.range := by
    have a (c : A) : c.1 ∈ ψ.range := c.2.imp fun _ => And.right
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m ▸ mul_mem (a _) ⟨f, rfl⟩
    | algebraMap c => exact a c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  obtain ⟨M, k, o⟩ := ((t.eventually_all (p := fun x M => (ℓ : Y → Cl) ^ M * x ∈ A)).2 (fun x m => by
    obtain ⟨g, rfl⟩ := rg x (T.le (Submodule.subset_span m)); exact den g) |>.and (eventually_gt_atTop 0)).exists
  have K (x) (m : x ∈ Submodule.span A (t : Set (Y → Cl))) : (ℓ : Y → Cl) ^ M * x ∈ A := by
    induction m using Submodule.span_induction with
    | mem x m => exact k x m
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul c _ _ a => rw [mul_smul_comm]; exact mul_mem c.2 a
  obtain ⟨g, i, e⟩ : (w ^ d) ^ M ∈ A := by rw [W, mul_pow]; exact K _ (T.ge (Subalgebra.pow_mem _ (Polynomial.aeval_mem_adjoin_singleton A w) M))
  refine ⟨d * M, by positivity, g, i, fun y m => congr(‖$e ⟨y, m⟩‖).trans ?_⟩
  change ‖(((R.coeff d).1 ⟨y, m⟩ * eval (u · y) f) ^ d) ^ M‖ = _
  rw [norm_pow, norm_pow, norm_mul, U, one_mul, pow_mul]

end Saturated
end SteinbergForms.Local
