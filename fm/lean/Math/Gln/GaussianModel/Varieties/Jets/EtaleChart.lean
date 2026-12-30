import Gln.GaussianModel.Varieties.Jets.Defs

noncomputable section
namespace GaussianVarieties.Jets
open MvPolynomial Finset Function

theorem taylor {σ A L : Type} [Fintype σ] [DecidableEq σ] [CommRing A] [CommRing L] [Algebra A L] (y : σ → A) (w : σ → L) {W : Submodule A L}
    (two : ∀ p q, w p * w q ∈ W) (mul : ∀ p, ∀ m ∈ W, m * w p ∈ W) (g : MvPolynomial σ ℤ) :
    aeval (fun p => algebraMap A L (y p) + w p) g - algebraMap A L (aeval y g) - ∑ p, aeval y (pderiv p g) • w p ∈ W := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g a b => convert add_mem a b using 1; simp only [map_add, add_smul, sum_add_distrib]; ring
  | mul_X g q h =>
    convert add_mem (add_mem (W.smul_mem (y q) h) (mul q _ h)) (W.sum_mem (t := univ) fun p _ => W.smul_mem (aeval y (pderiv p g)) (two p q)) using 1
    have this (p) : aeval y (pderiv p (g * X q)) • w p = y q • aeval y (pderiv p g) • w p + if q = p then aeval y g • w p else 0 := by
      by_cases h : q = p <;> simp [h, add_smul, mul_smul, add_comm]
    simp only [this, sum_add_distrib, ← smul_sum, ← smul_mul_assoc, ← sum_mul]
    simp [Algebra.smul_def]; ring

theorem aeval_sub_mem {σ L : Type} [CommRing L] {N : Ideal L} {x y : σ → L} (h : ∀ p, x p - y p ∈ N) (g : MvPolynomial σ ℤ) : aeval x g - aeval y g ∈ N := by
  rw [← Ideal.Quotient.eq]
  induction g using MvPolynomial.induction_on <;> simp [*, Ideal.Quotient.eq.2 (h _)]

structure Chart (F : Factor) where
  eq : Fin F.c → MvPolynomial F.Var ℤ
  mem (r) : eq r ∈ F.eqs
  var : Option (Fin F.d) ⊕ Fin F.c ≃ F.Var
  f : MvPolynomial F.Var ℤ
  axis_dvd : X (var (.inl none)) ∣ f
  det_dvd : (Matrix.of fun r q => pderiv (var (.inr q)) (eq r)).det ∣ f
  span : ∀ g ∈ F.eqs, f * g ∈ Ideal.span (.range eq)

variable {F : Factor} {A L K : Type} [CommRing A] [CommRing L] [Algebra A L] [Field K]

theorem exists_chart {x : F.Var → K} (n : x ≠ 0) (z : ∀ f ∈ F.eqs, aeval x f = 0) {f : Fin F.c → MvPolynomial F.Var ℤ} (mem : ∀ i, f i ∈ F.eqs)
    (ind : LinearIndependent K fun i j => aeval x (pderiv j (f i)))
    (span : ∀ g ∈ F.eqs, ∃ u : MvPolynomial F.Var ℤ, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range f)) : ∃ χ : Chart F, aeval x χ.f ≠ 0 := by
  obtain ⟨j, n : x j ≠ 0⟩ := Function.ne_iff.1 n
  let M : Matrix (Fin F.c) F.Var K := .of fun i j => aeval x (pderiv j (f i))
  have top : Submodule.span K (.range fun p : {p // p ≠ j} => M.col p) = ⊤ := by
    have : Submodule.span K (.range M.col) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← M.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := M) ind]; simp)
    refine top_unique (this.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_)))
    by_cases h : p = j
    · have : ∑ p, x p • M.col p = 0 := funext fun i => by
        simpa [M, z _ (mem i)] using congrArg (aeval x) (F.homogeneous (mem i)).choose_spec.sum_X_mul_pderiv
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_eq_zero_iff_eq_neg] at this
      rw [h, SetLike.mem_coe, ← Submodule.smul_mem_iff _ n, this]
      exact neg_mem (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
    · exact Submodule.subset_span ⟨⟨p, h⟩, rfl⟩
  obtain ⟨dep, i, ne, li⟩ : ∃ dep : Fin F.c → F.Var, Injective dep ∧ (∀ r, dep r ≠ j) ∧ LinearIndependent K fun r => M.col (dep r) := by
    obtain ⟨κ, a, i, s, li⟩ := exists_linearIndependent' K fun p : {p // p ≠ j} => M.col p
    let e := (Pi.basisFun K (Fin F.c)).indexEquiv (.mk li (s.trans top).ge)
    exact ⟨fun r => a (e r), Subtype.val_injective.comp (i.comp e.injective), fun r => (a (e r)).2, li.comp e e.injective⟩
  have card : #(insert j (univ.image dep))ᶜ = F.d := by
    rw [card_compl, card_insert_of_notMem (by simpa using ne), card_image_of_injective _ i]; simp
  have bij : Bijective (Sum.elim (fun o : Option (Fin F.d) => o.elim j (orderEmbOfFin _ card)) dep) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun p => ?_, by simp; omega⟩
    by_cases h : p ∈ insert j (univ.image dep)
    · obtain rfl | ⟨r, rfl⟩ : p = j ∨ ∃ r, dep r = p := by simpa using h
      exacts [⟨.inl none, rfl⟩, ⟨.inr r, rfl⟩]
    · exact ((range_orderEmbOfFin _ card).ge (mem_compl.2 h)).imp' (.inl ∘ some) fun _ => id
  have det : aeval x (Matrix.of fun r q => pderiv (dep q) (f r)).det ≠ 0 := by
    rw [AlgHom.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_cols_iff_isUnit.1 li
  choose! u hu span using span
  refine ⟨⟨f, mem, .ofBijective _ bij, X j * (Matrix.of fun r q => pderiv (dep q) (f r)).det * ∏ g ∈ F.finite.toFinset, u g,
    (dvd_mul_right ..).mul_right _, (dvd_mul_left ..).mul_right _,
    fun g m => Ideal.mem_of_dvd _ (mul_dvd_mul_right ((dvd_prod_of_mem u (F.finite.mem_toFinset.2 m)).mul_left _) g) (span g m)⟩, ?_⟩
  simpa only [map_mul, map_prod, aeval_X] using mul_ne_zero (mul_ne_zero n det) (prod_ne_zero_iff.2 fun g m => hu g (F.finite.mem_toFinset.1 m))

namespace Chart
variable (χ : Chart F)

abbrev axis := χ.var (.inl none)

abbrev free (r : Fin F.d) := χ.var (.inl r)

theorem exists_inverse : ∃ N : Matrix (Fin F.c) (Fin F.c) (MvPolynomial F.Var ℤ), ∀ p q,
    ∑ r, N p r * pderiv (χ.var (.inr q)) (χ.eq r) = (if p = q then χ.f else 0) ∧
    ∑ r, pderiv (χ.var (.inr r)) (χ.eq p) * N r q = if p = q then χ.f else 0 := by
  obtain ⟨g, h⟩ := χ.det_dvd
  set M := Matrix.of fun r q => pderiv (χ.var (.inr q)) (χ.eq r)
  refine ⟨g • M.adjugate, fun p q => ⟨show (g • M.adjugate * M) p q = _ from ?_, show (M * g • M.adjugate) p q = _ from ?_⟩⟩ <;>
    simp [Matrix.adjugate_mul, Matrix.mul_adjugate, h, Matrix.one_apply, mul_comm]

theorem generates {y : F.Var → A} {w : F.Var → L} (hy : ∀ g ∈ F.eqs, aeval y g = 0) (hw : ∀ g ∈ F.eqs, aeval (fun p => algebraMap A L (y p) + w p) g = 0)
    (zero : w χ.axis = 0) {W : Submodule A L} (two : ∀ p q, w p * w q ∈ W) (mul : ∀ p, ∀ m ∈ W, m * w p ∈ W) (p) :
    aeval y χ.f • w p ∈ Submodule.span A (.range fun r => w (χ.free r)) ⊔ W := by
  set V := Submodule.span A (.range fun r => w (χ.free r)) ⊔ W
  have free : ∀ o, w (χ.var (.inl o)) ∈ V := Option.rec (zero ▸ zero_mem _) fun r => Submodule.mem_sup_left (Submodule.subset_span ⟨r, rfl⟩)
  obtain ⟨o | p, rfl⟩ := χ.var.surjective p
  · exact V.smul_mem _ (free o)
  have this (r) : ∑ q, aeval y (pderiv (χ.var (.inr q)) (χ.eq r)) • w (χ.var (.inr q)) ∈ V := by
    have : _ ∈ V := Submodule.mem_sup_right (taylor y w two mul (χ.eq r))
    rwa [hy _ (χ.mem r), hw _ (χ.mem r), map_zero, sub_self, zero_sub, neg_mem_iff, ← χ.var.sum_comp, Fintype.sum_sum_type,
      V.add_mem_iff_right (sum_mem fun o _ => V.smul_mem _ (free o))] at this
  obtain ⟨N, h⟩ := χ.exists_inverse
  convert V.sum_mem (t := univ) fun r _ => V.smul_mem (aeval y (N p r)) (this r) using 1
  simp only [smul_sum, smul_smul, ← map_mul]
  rw [sum_comm]
  simp only [← sum_smul, ← map_sum, (h _ _).1]
  simp [apply_ite (aeval y)]

theorem exists_lift {y : F.Var → L} (hy : ∀ g ∈ F.eqs, aeval y g = 0) (unit : IsUnit (aeval y χ.f)) {N : Ideal L} {n} (nil : N ^ n = ⊥)
    (z : Option (Fin F.d) → N) : ∃ x : F.Var → L, (∀ p, x p - y p ∈ N) ∧ (∀ o, x (χ.var (.inl o)) - y (χ.var (.inl o)) = z o) ∧ ∀ g ∈ F.eqs, aeval x g = 0 := by
  have units {x : F.Var → L} (h : ∀ p, x p - y p ∈ N) : IsUnit (aeval x χ.f) := by
    simpa using IsNilpotent.isUnit_add_right_of_commute ⟨n, nil.le (Ideal.pow_mem_pow (aeval_sub_mem h χ.f) n)⟩ unit (.all ..)
  suffices ∀ n, ∃ x : F.Var → L, (∀ p, x p - y p ∈ N) ∧ (∀ o, x (χ.var (.inl o)) - y (χ.var (.inl o)) = z o) ∧ ∀ r, aeval x (χ.eq r) ∈ N ^ (n + 1) by
    refine (this n).imp fun x ⟨a, b, c⟩ => ⟨a, b, fun g m => (units a).mul_right_eq_zero.1 ((map_mul ..).symm.trans ?_)⟩
    exact (Ideal.span_le (I := RingHom.ker (aeval x))).2 (Set.range_subset_iff.2 fun r => nil.le (Ideal.pow_le_pow_right n.le_succ (c r))) (χ.span g m)
  intro n
  induction n with
  | zero =>
    let w (p) : N := (χ.var.symm p).elim z 0
    exact ⟨fun p => y p + w p, by simp, by simp [w], fun r => by
      simpa [hy _ (χ.mem r)] using aeval_sub_mem (N := N) (x := fun p => y p + w p) (y := y) (by simp) (χ.eq r)⟩
  | succ n ih =>
    obtain ⟨x, a, b, c⟩ := ih
    obtain ⟨M, h⟩ := χ.exists_inverse
    obtain ⟨u, hu⟩ := (units a).exists_right_inv
    let w (p) : L := (χ.var.symm p).elim 0 fun r => ∑ q, aeval x (M r q) * (-u * aeval x (χ.eq q))
    have mem : ∀ p, w p ∈ N ^ (n + 1) := χ.var.surjective.forall.2 <| Sum.rec (by simp [w]) fun r => by
      simpa only [w, Equiv.symm_apply_apply, Sum.elim_inr] using sum_mem fun q _ => Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (c q))
    have one (p) : w p ∈ N := Ideal.pow_le_self n.succ_ne_zero (mem p)
    refine ⟨fun p => x p + w p, fun p => add_sub_right_comm (x p) .. ▸ add_mem (a p) (one p), by simpa [w], fun r => ?_⟩
    have := taylor (A := L) x w (W := N ^ (n + 1 + 1)) (fun p q => pow_succ N _ ▸ Ideal.mul_mem_mul (mem p) (one q)) (fun _ _ => Ideal.mul_mem_right _ _) (χ.eq r)
    have e : ∑ p, aeval x (pderiv p (χ.eq r)) • w p = -aeval x (χ.eq r) := by
      simp only [← χ.var.sum_comp, Fintype.sum_sum_type, w, Equiv.symm_apply_apply, Sum.elim_inr, smul_eq_mul, mul_sum, ← mul_assoc, ← map_mul]
      rw [sum_comm]
      simp only [← sum_mul, ← map_sum, (h _ _).2]
      simp [apply_ite (aeval x), hu]
    rw [e] at this
    simpa only [Algebra.algebraMap_self_apply, sub_neg_eq_add, sub_add_cancel] using this

theorem poles {y : F.Var → A} {w : F.Var → L} (hy : ∀ g ∈ F.eqs, aeval y g = 0) (hw : ∀ g ∈ F.eqs, aeval (fun p => algebraMap A L (y p) + w p) g = 0)
    (zero : w χ.axis = 0) {t : ℕ} (nil : Ideal.span (.range w) ^ t = ⊥) {N : Subalgebra A L} (free : ∀ r, w (χ.free r) ∈ N) {m}
    (h : m ∈ Algebra.adjoin A (.range w)) : aeval y χ.f ^ (2 * t) • m ∈ N := by
  let Z := Submodule.span A (.range fun r => w (χ.free r))
  let W := Submodule.span A (.range w)
  let V (n : ℕ) := N.toSubmodule.comap (LinearMap.lsmul A L (aeval y χ.f ^ n))
  have hW (p) : w p ∈ W := Submodule.subset_span ⟨p, rfl⟩
  have gen : W ≤ (Z ⊔ ⨆ e, W ^ (2 + e)).comap (LinearMap.lsmul A L (aeval y χ.f)) := Submodule.span_le.2 <| Set.range_subset_iff.2 <|
    χ.generates hy hw zero (fun p q => Submodule.mem_iSup_of_mem 0 (sq W ▸ Submodule.mul_mem_mul (hW p) (hW q))) fun p m h =>
      ((Submodule.iSup_mul ..).trans_le (iSup_mono' fun e => ⟨e + 1, (pow_succ ..).ge⟩) : (⨆ e, W ^ (2 + e)) * W ≤ ⨆ e, W ^ (2 + e))
        (Submodule.mul_mem_mul h (hW p))
  have key (n) : ∀ a b, 2 * t ≤ n + 2 * a + b → Z ^ a * W ^ b ≤ V n := by
    induction n with intro a b l
    | zero =>
      have : Z ^ a * W ^ b ≤ W ^ (a + b) := by rw [pow_add]; gcongr; exact Submodule.span_mono (Set.range_comp_subset_range ..)
      refine this.trans ((Submodule.span_pow ..).trans_le (Submodule.span_le.2 fun m h => ?_))
      obtain rfl : m = 0 := nil.le (Ideal.pow_le_pow_right (by omega : t ≤ a + b) ((Submodule.span_pow ..).ge (Submodule.subset_span h)))
      exact zero_mem _
    | succ n ih =>
      obtain _ | b := b
      · rw [pow_zero, mul_one]
        exact fun m h => N.smul_mem (Submodule.pow_induction_on_left Z (C := (· ∈ N)) N.algebraMap_mem (fun _ _ => add_mem)
          (fun _ z _ => mul_mem (Submodule.span_le (p := N.toSubmodule) |>.2 (Set.range_subset_iff.2 free) z)) h) _
      have : Z ^ a * W ^ b * (Z ⊔ ⨆ e, W ^ (2 + e)) ≤ V n := by
        rw [Submodule.mul_sup, Submodule.mul_iSup]
        exact sup_le (le_of_eq_of_le (by ring) (ih (a + 1) b (by omega))) (iSup_le fun e => le_of_eq_of_le (by ring) (ih a (b + 2 + e) (by omega)))
      rw [pow_succ, ← mul_assoc]
      exact Submodule.mul_le.2 fun m hm x hx => by simpa [V, pow_succ', mul_smul] using this (Submodule.mul_mem_mul hm (gen hx))
  refine (Algebra.adjoin_toSubmodule_le A (t := V (2 * t))).2 (fun m h => ?_) h
  obtain ⟨b, h⟩ : ∃ b : ℕ, m ∈ W ^ b := Submonoid.closure_induction (fun m h => ⟨1, by simpa using Submodule.subset_span h⟩)
    ⟨0, Submodule.one_le.1 le_rfl⟩ (fun _ _ _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, pow_add W .. ▸ Submodule.mul_mem_mul h k⟩) h
  exact key _ 0 b (by omega) (by simpa)

end Chart
end GaussianVarieties.Jets
