import Gln.GaussianModel.Foundations.Motives.EllipticExample.Degree

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Filter

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k} {φ : Module.End ℤ W.Point} {u v : k[X]} {x y c z : k}

theorem IsRep.root_iff (h : IsRep φ u v) (hx : W.Nonsingular x y) (hc : W.Nonsingular c z) :
    (u - C c * v).IsRoot x ↔ φ (.some x y hx) = .some c z hc ∨ φ (.some x y hx) = -.some c z hc := by
  obtain ⟨t, ht, e, f⟩ := h.eval hx
  rw [← Point.xRep_eq_xRep_iff, IsRoot, eval_sub, eval_C_mul, e, f]
  cases φ (.some x y hx) <;> simp [← Point.zero_def, ht, sub_eq_zero, mul_comm c]

theorem IsRep.degree_sub (h : IsRep φ u v) (c : k) : (u - C c * v).degree = u.degree :=
  degree_sub_eq_left_of_degree_lt ((degree_C_mul_le' _ _).trans_lt h.lt)

theorem IsRep.sub_ne_zero (h : IsRep φ u v) (c : k) : u - C c * v ≠ 0 := ne_zero_of_degree_gt (h.degree_sub c ▸ h.lt)

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.exists_preimage (h : IsRep φ u v) (hc : W.Nonsingular c z) (hx : (u - C c * v).IsRoot x) :
    ∃ P, φ P = .some c z hc ∧ P.xRep 0 = x := by
  obtain ⟨y, hy⟩ := exists_point W x
  rcases (h.root_iff hy hc).1 hx with e | e
  · exact ⟨_, e, by simp⟩
  · exact ⟨-.some x y hy, by rw [map_neg, e, neg_neg], by simp⟩

theorem IsRep.surjective (h : IsRep φ u v) (hu : 0 < u.natDegree) : Function.Surjective φ := by
  rintro (_ | ⟨c, z, hc⟩)
  · exact ⟨0, map_zero φ⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ ((h.degree_sub c).trans_ne (natDegree_pos_iff_degree_pos.1 hu).ne')
  exact (h.exists_preimage hc hx).imp fun _ => And.left

theorem IsRep.encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := W.Ψ₂Sq_ne_zero fun e => mul_ne_zero h2 h2 (by linear_combination e)
  filter_upwards [(finite_setOf_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])

theorem HasDeg.encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) (h2 : (2 : k) ≠ 0) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (h.encard_ker hd h2).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem IsRep.card_ker (h : IsRep φ u v) (h2 : (2 : k) ≠ 0) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((h.encard_ker hu h2).and
    ((finite_setOf_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable (W) in
theorem torsion [CharZero k] {n : ℕ} (hn : 0 < n) :
    (∀ P : W.Point, ∃ Q, n • Q = P) ∧ Nat.card {P : W.Point | n • P = 0} = n ^ 2 := by
  obtain ⟨u, v, h, e⟩ := hasDeg_int (W := W) n
  rw [Int.cast_natCast] at h
  have e : u.natDegree = n ^ 2 := mod_cast e
  have hu : 0 < u.natDegree := by rw [e]; positivity
  refine ⟨h.surjective hu, (h.card_ker two_ne_zero (Nat.cast_injective.ne (ne_of_gt ?_))).trans e⟩
  obtain rfl | hv := eq_or_ne v 0
  exacts [hu, natDegree_lt_natDegree hv h.lt]

end GaussianFoundations.Motives.Example
