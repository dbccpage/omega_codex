import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.BallClassLimit
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.ClassLimit
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Ideals.SchwarzLemma

namespace RankTwoForms.Hybrid.Origins₃
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology
variable {A A' L : Multi} {n l : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {t : ℝ}

theorem pow_sum_pullback (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) {a : ∀ j : Fin n, (A.S j).SystemClass₂} (x : ∀ j, Surf.Nef (a j)) (s : Finset (Fin n)) :
    letI V := ∑ j ∈ s, (A.pullback u j (a j) : Cyc (A.scaled u n))
    V ^ (2 * s.card) = ((2 * s.card).factorial * ∏ j ∈ s, Surf.dot (a j) (a j) / 2) • ∏ j ∈ s, A.pt u j ∧ V ^ (2 * s.card + 1) = 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert j s m ih =>
    have one := (A.S j).nef_rulings (a := 1) zero_le_one
    have sq := pullback_mul_pullback pos top j (x j) (x j)
    have z : (A.pullback u j (1, 0) : Cyc (A.scaled u n)) * A.pt u j = 0 := by
      simp only [pullback_rulings pos, pt, Fin.sum_univ_two, Fin.prod_univ_two, Pi.one_apply, one_smul, NS.coe_add]
      ring_nf; simp only [NS.ruling_sq, zero_mul, mul_zero, add_zero]
    have cube : (A.pullback u j (a j) : Cyc (A.scaled u n)) ^ 3 = 0 := by
      have := congrArg (· * (A.pullback u j (a j) : Cyc (A.scaled u n))) (pullback_mul_pullback pos top j one one)
      simp only [mul_assoc, pullback_mul_pullback pos top j one (x j), mul_smul_comm, z, smul_zero, smul_mul_assoc] at this
      rw [pow_three', sq, smul_mul_assoc, (smul_eq_zero.1 this.symm).resolve_left (by simp [Surf.dot]), smul_zero]
    simp only [Finset.sum_insert m, Finset.prod_insert m, Finset.card_insert_of_notMem m]
    refine ⟨?_, (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero cube ih.2 (by omega)⟩
    rw [add_pow, Finset.sum_eq_single_of_mem 2 (by simp) fun k _ ne => ne.lt_or_gt.elim (fun _ => by rw [pow_eq_zero_of_le (by omega) ih.2]; simp)
      fun l => by simp [pow_eq_zero_of_le l cube], mul_add_one, Nat.add_sub_cancel, ih.1, pow_two, sq, ← Nat.add_choose_mul_factorial_mul_factorial,
      smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; push_cast [Nat.factorial_two]; ring

namespace Small
variable (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

omit ne pos in
theorem scalar_singleton (p : 0 < l) (j : Fin n) :
    localShare ((A.gen n).scaled u n) (fun i => O.ham {j} B (l * u i)) (fun i => O.ham {j} B (l * u i)) ≤ 0 := by
  have x := Hybrid.isIdeal_hamming (h j) (A.point j) top p
  have := localShare_value_le (A := A.gen n) (j := j) x x.1 (by positivity) <| localShare_le_of_error₃ (ε := 0) (h j) (A.point j) top p
    ⟨x.isOver, _, (Nagata.rational_pow top ((O.of j).fixed_prod B.members)).pow l, .of_forall fun i => by
      rw [(O.of j).whole_hamming₄ (A.point j), Pi.pow_apply, ← pow_mul', map_pow]⟩
    (by simpa only [one_mul] using! ((h j).error_hamming (A.point j) (top.const_mul_atTop' p) le_rfl one_pos).le)
  simpa only [hamming_singleton₂, zero_mul, Real.sqrt_zero, mul_zero, zero_smul] using this

theorem localShare_self (p : 0 < l) : localShare ((A.gen n).scaled u n) (fun i => O.ham s B (l * u i)) (fun i => O.ham s B (l * u i)) = 0 :=
  localShare_around_self top p B.pos (h.factors s) (Multiset.forall_mem_map_iff.2 fun j _ γ m =>
    scalar_singleton (B := ⟨B.members, γ, m.1⟩) (fun j => (h j).mono ⟨le_rfl, m.2⟩) top p j) (by simpa using ne.ne_empty) pos (Growth.exists_big _ top)

theorem localShare_singleton (p : 0 < l) {j} (m : j ∈ s) :
    localShare ((A.gen n).scaled u n) (fun i => O.ham s B (l * u i)) (fun i => O.ham {j} B (l * u i)) = 0 := by
  have x := h.isIdeal_hamming₃ ne pos top p
  have y := h.isIdeal_hamming₃ (Finset.singleton_nonempty j) pos top p
  refine le_antisymm ?_ (localShare_nonneg x y.1)
  obtain e | ne := (s.erase j).eq_empty_or_nonempty
  · rw [← Finset.insert_erase m, e]; exact h.scalar_singleton top p j
  have r := (h.isIdeal_hamming₃ ne pos top p).whole
  have f := isIdeal_full r
  have := localShare_mul_mul y f y.1 isIdeal_one.1
  grw [mul_one, h.scalar_singleton top p, localShare_le_divisor f isIdeal_one.1, divisor_full r, add_zero] at this
  refine (localShare_anti (y.mul f) x (.of_forall fun i => ?_) y.1).trans this
  have e (S : Multiset (SubsystemClass (MultiSurfaceFunctions n (A.gen n).k))) (r) : SubsystemClass.full (among S r).whole = among S 0 := by
    obtain ⟨α, _, X, L, s, -, -, rfl, -⟩ := exists_layout S 0
    simp [L.among_eq, Layout.among, Layout.words]
  simp only [Pi.mul_apply, ham, e]
  refine (among_mul_le ..).trans_eq ?_
  rw [← smul_add, ← Multiset.map_add, Finset.singleton_val, Multiset.singleton_add, Finset.erase_val, Multiset.cons_erase m, add_zero]

theorem neronSeveri_ball_mem₂ (z : (A.gen n).Hom L) {j} (m : j ∈ s) : z.ns (O.ball u s B) ∈ Set.Icc 0
    (L.pullback u j (z.cl j ((A.point j).cl ((A.S j).cls ((O.of j).prod B.members)))) - L.pullback u j (z.cl j ((O.of j).rest (A.point j) B))) := by
  have one := Finset.singleton_nonempty j
  have x := h.isIdeal_hamming₃ ne pos top one_pos
  have y := h.isIdeal_hamming₃ one pos top one_pos
  have e := h.localShare_singleton ne pos top one_pos m
  have w := (Hybrid.isIdeal_hamming (h j) (A.point j) top one_pos).sub
  simp only [one_mul] at x y e w
  have c := carries_neronSeveri₂ (u := u) (n := n) z
  have nef := (h j).proper.nef_rest (A.point j)
  refine ⟨(divisor_nonneg (c.isPart x.1)).trans_eq (c.divisor x.1), (c.divisor x.1).ge.trans ((divisor_le_add (c.isIdeal x) (c.isIdeal y)).trans_eq ?_)⟩
  have := (h.rest_eq_cls one pos top).trans (c := (A.gen n).pullback u j ((O.of j).rest (A.point j) B)) <| by
    rw [funext (O.hamming_singleton₂ j B)]
    simpa only [SitedFieldEmbedding.sub_subsystemMap] using
      (lift_cls (A := A.gen n) (j := j) w).symm.trans (lift_of_hasTerms pos top ((h j).proper.hasTerms_sub (A.point j) top) nef)
  rw [c.localShare x.1 y.1, e, map_zero, add_zero, c.divisor y.1, ← z.numericalMap_pullback pos top j nef, ← this, map_sub, whole, Finset.sum_singleton,
    Hom.numericalMap_pullback pos top _ j (Surf.nef_cls _), z.numericalMap_pullback pos top j (((A.diag _).change j).nef (Surf.nef_cls _))]
  exact (sub_sub_cancel ..).symm

theorem ball_mul_pullback (z : (A.gen n).Hom L) {j} (m : j ∈ s) {a} (x : Surf.Nef a) :
    (z.ns (O.ball u s B) : Cyc (L.scaled u n)) * (z.ns ((A.diag _).ns (A.pullback u j a)) : Cyc (L.scaled u n)) = 0 := by
  have up {a} (x : Surf.Nef a) := ((A.diag (Fun.tuples n)).change j).nef (α := a) x
  have y := (z.change j).nef (up x)
  obtain ⟨lo, hi⟩ := h.neronSeveri_ball_mem₂ ne pos top z m
  rw [Hom.numericalMap_pullback pos top _ j x, z.numericalMap_pullback pos top j (up x)]
  refine Cyc.ext_moving fun c v => ?_
  replace v := (Cyc.Moving.of (steady_pullback (j := j) pos top y).nef).mul v.cyc
  rw [zero_mul, map_zero, mul_assoc]
  refine ((Cyc.deg_mul_mono hi v).trans_eq ?_).antisymm (Cyc.deg_mul_nonneg lo v)
  erw [← mul_assoc, NS.coe_sub, sub_mul, pullback_mul_pullback pos top j ((z.change j).nef (up (Surf.nef_cls _))) y,
    pullback_mul_pullback pos top j ((z.change j).nef ((h j).proper.nef_rest (A.point j))) y]
  rw [← sub_smul, show _ - _ = (0 : ℝ) from ?_, zero_smul, zero_mul, map_zero]
  refine .trans ?_ (((h j).isGeneric (A.point j)).orthogonal a)
  rw [(z.change j).dot_cl, (z.change j).dot_cl, Origin₃.rest, Surf.dot_sub_left]
  exact (sub_sub_cancel ..).trans (Surf.dot_comm ..)

theorem degree_ball (i) : NS.degree i (O.ball u s B) = 0 := by
  obtain ⟨j, m⟩ := id ne
  obtain ⟨lo, hi⟩ := h.neronSeveri_ball_mem₂ ne pos top (A.gen n).id m
  rw [Hom.numericalMap_id] at lo hi
  refine ((NS.degree_mono i hi).trans_eq ?_).antisymm (by simpa using NS.degree_mono i lo)
  rw [map_sub, degree_pullback pos top j (((A.gen n).id.change j).nef ((A.point j).change.nef (Surf.nef_cls _))),
    degree_pullback pos top j (((A.gen n).id.change j).nef ((h j).proper.nef_rest (A.point j))), sub_eq_zero]
  congr 1
  exact (sub_eq_self.2 (congrFun ((h j).divisor_fst (A.point j)) i.2)).symm

theorem rest_pow (z : (A.gen n).Hom L) : (z.ns ((A.diag _).ns (O.whole u s B) - O.ball u s B) : Cyc (L.scaled u n)) ^ (2 * s.card) =
    (z.ns ((A.diag _).ns (O.whole u s B)) : Cyc (L.scaled u n)) ^ (2 * s.card) + (z.ns (O.ball u s B) : Cyc (L.scaled u n)) ^ (2 * s.card) := by
  have {a b : Cyc (L.scaled u n)} (z : b * a = 0) (m) : (a - b) ^ (m + 1) = a ^ (m + 1) + (-b) ^ (m + 1) := by
    induction m with
    | zero => ring
    | succ m ih => rw [pow_succ, ih]; linear_combination -(a ^ m + (-b) ^ m) * z
  rw [← (even_two_mul s.card).neg_pow (z.ns (O.ball u s B) : Cyc (L.scaled u n)), ← Nat.sub_one_add_one (a := 2 * s.card) (by simpa using ne.ne_empty), map_sub, NS.coe_sub]
  refine this ?_ _
  simp only [whole, map_sum, NS.coe_sum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j m => h.ball_mul_pullback ne pos top z m (Surf.nef_cls _)

theorem ball_pow (z : (A.gen n).Hom L) : (z.ns (O.ball u s B) : Cyc (L.scaled u n)) ^ (2 * s.card) =
    (-((2 * s.card).factorial * O.mass u s B)) • ∏ j ∈ s, L.pt u j := by
  have o (j) (m : j ∉ s) (i) : NS.degree (j, i) ((A.diag (Fun.tuples n)).ns (O.whole u s B)) = 0 := (Hom.degree_neronSeveri ..).trans <| (map_sum ..).trans <| Finset.sum_eq_zero fun k x =>
    (degree_pullback pos top k (Surf.nef_cls _) _).trans (ite_eq_right (ne_of_mem_of_not_mem x m).symm)
  have := sub_eq_of_eq_add' (h.rest_pow ne pos top z)
  rw [pow_eq_smul_pt (z.nef_neronSeveri (h.steady_rest ne pos top).nef) fun j m i => by rw [z.degree_neronSeveri, map_sub, o j m, h.degree_ball ne pos top, sub_self],
    pow_eq_smul_pt (z.nef_neronSeveri (Hom.nef_neronSeveri _ (O.whole_steady s B pos top).nef)) fun j m i => (z.degree_neronSeveri ..).trans (o j m i), ← sub_smul] at this
  rw [mass, mul_div_cancel₀ _ (by positivity), neg_neg, ← Hom.Same.deg (f := z) (((Hom.Same.of _).pow _).mul (.prod fun j _ => .pt j)), ← this,
    smul_mul_assoc, Finset.prod_mul_prod_compl, map_smul, deg_prod_pt, smul_eq_mul, mul_one]

theorem mass_mem : O.mass u s B ∈ Set.Icc 0 (∏ j ∈ s, (O.of j).degree B ^ 2) := by
  have e := h.rest_pow ne pos top (A.gen n).id
  have x := (h.steady_rest ne pos top).nef
  have m : Cyc.Moving (∏ j ∈ sᶜ, (A.gen n).pt u j) := .prod fun _ _ => .prod fun _ _ => .of (NS.nef_ruling _)
  have lo := (((Cyc.Moving.of x).pow (2 * s.card)).mul m).deg_nonneg
  have hi := Cyc.deg_pow_mul_mono x (Hom.nef_neronSeveri _ (O.whole_steady s B pos top).nef) (sub_le_self _ (divisor_nonneg ((h.seed ne).isPart top _))) (2 * s.card) m
  simp only [Hom.numericalMap_id] at e
  rw [e, add_mul, map_add] at lo hi
  refine ⟨div_nonneg (by linarith) (by positivity), le_trans ?_ (Finset.prod_le_prod₀ (s := s) (fun j _ =>
    have x := Surf.nef_cls (S := A.S j) ((O.of j).prod B.members); div_nonneg (x.dot_nonneg x) two_pos.le) fun j _ => ?_)⟩
  · rw [Hom.Same.deg (f := A.diag _) (((Hom.Same.of _).pow _).mul (.prod fun j _ => .pt j)), whole, NS.coe_sum, (pow_sum_pullback pos top (fun _ => Surf.nef_cls _) s).1,
      smul_mul_assoc, Finset.prod_mul_prod_compl, map_smul, deg_prod_pt, smul_eq_mul, mul_one] at lo
    exact (div_le_iff₀' (by positivity)).2 (by linarith)
  simp only [Origin₃.degree, Surf.dot, inner_zero_left, Pi.one_apply]
  generalize (A.S j).cls ((O.of j).prod B.members) = a
  nlinarith [real_inner_self_nonneg (x := a.2), sq_nonneg (a.1 0 - a.1 1), sq_nonneg (a.1 0 + a.1 1)]

end Small
end RankTwoForms.Hybrid.Origins₃
