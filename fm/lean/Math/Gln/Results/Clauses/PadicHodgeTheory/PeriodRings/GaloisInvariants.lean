import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.ArithmeticFrobenius

set_option autoImplicit false

noncomputable section

open PadicHodge Polynomial

namespace MainClauses.ArithmeticGeometry.Ring

namespace RingConstants

theorem ratio_coeff {A B F Q : Type} [CommRing A] [CommRing B] [Field F] [Field Q] [IsAlgClosed Q] (α : A →+* B) (β : A →+* Q)
    (j : B →+* F) (f : Q →+* F) (comm : j.comp α = f.comp β) (u : F) (inj : Function.Injective (eval₂RingHom j u)) {a : Q} {m : A[X]}
    (m0 : m.map β ≠ 0) (ha : m.eval₂ β a = 0) {P R : B[X]} (R0 : R ≠ 0) (h : P.eval₂ j u = f a * R.eval₂ j u) :
    j (P.coeff R.natDegree) = f a * j R.leadingCoeff := by
  have : IsDomain B[X] := inj.isDomain _
  have ij : Function.Injective j := fun x y e => C_injective (inj (by simpa using e))
  let i : F[X] →+* FractionRing F[X] := algebraMap _ _
  have ii : Function.Injective i := IsFractionRing.injective _ _
  have i2 : Function.Injective (i.comp (mapRingHom j)) := ii.comp (map_injective j ij)
  let k : B[X] →+* FractionRing B[X] := algebraMap _ _
  let e₁ : FractionRing B[X] →+* F := IsFractionRing.lift inj
  let e₂ : FractionRing B[X] →+* FractionRing F[X] := IsFractionRing.lift i2
  have k₁ (x) : e₁ (k x) = x.eval₂ j u := IsFractionRing.lift_algebraMap inj x
  have k₂ (x) : e₂ (k x) = i (x.map j) := IsFractionRing.lift_algebraMap i2 x
  have r₁ : R.eval₂ j u ≠ 0 := (map_ne_zero_iff _ inj).2 R0
  have r₂ : i (R.map j) ≠ 0 := (map_ne_zero_iff _ i2).2 R0
  have z : m.eval₂ (k.comp (C.comp α)) (k P / k R) = 0 := e₁.injective (by
    have : e₁.comp (k.comp (C.comp α)) = f.comp β := by rw [← comm]; ext x; simp [k₁]
    rw [hom_eval₂, this, map_div₀, k₁, k₁, h, mul_div_cancel_right₀ _ r₁, ← hom_eval₂, ha, map_zero, map_zero])
  obtain ⟨b, hb⟩ : e₂ (k P / k R) ∈ (i.comp (C.comp f)).range := by
    refine (IsAlgClosed.splits (m.map β)).mem_range_of_isRoot m0 ?_
    have : e₂.comp (k.comp (C.comp α)) = (i.comp (C.comp f)).comp β := by
      ext x; simpa [k₂] using congrArg (fun y => i (C y)) (RingHom.congr_fun comm x)
    rw [Polynomial.map_map, IsRoot, eval_map, ← this, ← hom_eval₂, z, map_zero]
  rw [map_div₀, k₂, k₂, eq_div_iff r₂] at hb
  have e : C (f b) * R.map j = P.map j := ii (by rw [map_mul]; exact hb)
  have e' := congrArg (eval u) e
  rw [eval_mul, eval_C, eval_map, eval_map, h] at e'
  rw [← mul_right_cancel₀ r₁ e', ← coeff_map, ← e, coeff_C_mul, coeff_map, leadingCoeff]

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_near {Q : ℕ} (hQ : ¬ p ∣ Q) {x y : Qp p} (hx : x ^ Q = 1) (hy : y ^ Q = 1) (h : ‖x - y‖ < 1) : x = y := by
  have Q0 : Q ≠ 0 := by rintro rfl; exact hQ (dvd_zero p)
  have n (z : Qp p) (hz : z ^ Q = 1) : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) Q0).1 (by rw [← norm_pow, hz, norm_one])
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [n y hy]; exact one_ne_zero)
  have hη : (x / y) ^ Q = 1 := by rw [div_pow, hx, hy, div_one]
  have h1 : ‖x / y - 1‖ < 1 := by rwa [div_sub_one y0, norm_div, n y hy, div_one]
  by_contra ne
  have ne' : x / y - 1 ≠ 0 := by rw [div_sub_one y0]; exact div_ne_zero (sub_ne_zero.2 ne) y0
  generalize x / y = η at hη h1 ne'
  have add {a b : Qp p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
  have h2 (i : ℕ) : ‖η ^ i - 1‖ < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact add (by rwa [norm_mul, n η hη, one_mul]) h1
  have h3 (i : ℕ) : ‖∑ k ∈ Finset.range i, η ^ k - i‖ < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact add ih (h2 i)
  have h4 : ∑ k ∈ Finset.range Q, η ^ k = 0 := by
    have := geom_sum_mul η Q
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right ne'
  have h5 := h3 Q
  rw [h4, zero_sub, norm_neg, ← map_natCast (algebraMap ℚ_[p] (Qp p))] at h5
  exact hQ (Padic.norm_natCast_lt_one_iff.1 ((PadicAlgCl.norm_extends p _).symm.trans_lt h5))

theorem mem_of_fixed {K : PadicCoeffField p} {a : Qp p} (h : ∀ g ∈ K.fixingSubgroup, g a = a) : a ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
  exact h

theorem mem_unramifiedPart {K : PadicCoeffField p} {a : Qp p} : a ∈ unramifiedPart K ↔ a ∈ K ∧ ∀ g : Γ p, HasDegree g 0 0 → g a = a := by
  rw [unramifiedPart, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]
  exact and_congr_right fun _ => ⟨fun h g hg => h g (Subgroup.subset_closure hg),
    fun h g hg => (Subgroup.closure_le (MulAction.stabilizer (Γ p) a)).2 h hg⟩

theorem finite_adjoin (s : Set (Qp p)) [Finite s] : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] s) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem isField (l : Laws p) : IsField (BdR p) :=
  have := l.deRham.2.2.1
  @Field.toIsField _ (IsFractionRing.toField (BdRPlus p))

theorem fZ_injective (l : Laws p) : Function.Injective (W.fZ p) :=
  have := (isField l).nontrivial
  (W.fZ p).toRingHom.injective

theorem deRham (l : Laws p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (y : BdR p) :
    (∀ g ∈ K.fixingSubgroup, σD g y = y) ↔ ∃ a ∈ K, y = W.fZ p a := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := W.D_inv K.fixingSubgroup_isOpen y h
    exact ⟨a, mem_of_fixed fun g hg => fZ_injective l ((W.fZ_σ g a).symm.trans (h g hg)), rfl⟩
  · rintro ⟨a, ha, rfl⟩ g hg
    rw [W.fZ_σ, (K.mem_fixingSubgroup_iff g).1 hg a ha]

theorem unramified_of_ratio (l : Laws p) (inj : Function.Injective (semistableRingToDeRhamRing p)) (u : St_unramified p) {x y : Bst p} {a : Qp p}
    (y0 : y ≠ 0) (h : semistableRingToDeRhamRing p x = W.fZ p a * semistableRingToDeRhamRing p y) : ∀ g : Γ p, HasDegree g 0 0 → g a = a := by
  let := (isField l).toField
  obtain ⟨m, m0, hm⟩ : IsAlgebraic ℤ_[p] a :=
    (IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] (Qp p)).2 (Algebra.IsAlgebraic.isAlgebraic a)
  have ib : Function.Injective (algebraMap ℤ_[p] (Qp p)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Qp p)]
    exact (algebraMap ℚ_[p] (Qp p)).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have e := ratio_coeff (algebraMap ℤ_[p] (Bcris p)) (algebraMap ℤ_[p] (Qp p)) (crisToDeRham p).toRingHom (W.fZ p).toRingHom
    (RingHom.ext fun z => ((crisToDeRham p).commutes z).trans ((W.fZ p).commutes z).symm) (algebraMap (BdRPlus p) _ (logPFlatDivP p)) inj
    ((Polynomial.map_ne_zero_iff ib).2 m0) hm y0 h
  obtain ⟨x', y', d, hx, hy⟩ := IsLocalization.surj₂ (muMon p) (Bcris p) (x.coeff y.natDegree) y.leadingCoeff
  refine u x' y' a ?_ ?_
  · rintro rfl
    rw [map_zero, (IsLocalization.map_units (Bcris p) d).mul_left_eq_zero] at hy
    exact y0 (leadingCoeff_eq_zero.1 hy)
  · rw [← l.toDeRham_cris.1, ← l.toDeRham_cris.1, ← hx, ← hy, map_mul, map_mul, ← mul_assoc]
    exact congrArg (· * _) e

theorem ratio (l : Laws p) (inj : Function.Injective (semistableRingToDeRhamRing p)) (u : St_unramified p) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K]
    {x y : Bst p} (y0 : y ≠ 0) (h : ∀ g ∈ K.fixingSubgroup, σS g x * y = x * σS g y) :
    ∃ a ∈ unramifiedPart K, semistableRingToDeRhamRing p x = W.fZ p a * semistableRingToDeRhamRing p y := by
  obtain ⟨z, hz⟩ := (isField l).mul_inv_cancel ((map_ne_zero_iff _ inj).2 y0)
  obtain ⟨a, ha, e⟩ := (deRham l K (semistableRingToDeRhamRing p x * z)).1 fun g hg => by
    have h1 := congrArg (semistableRingToDeRhamRing p) (h g hg)
    have h2 := congrArg (σD g) hz
    rw [map_mul, map_mul, l.toDeRham_act, l.toDeRham_act] at h1
    rw [map_mul, map_one] at h2
    rw [map_mul]
    linear_combination (z * σD g z) * h1 - σD g (semistableRingToDeRhamRing p x) * σD g z * hz + semistableRingToDeRhamRing p x * z * h2
  have e' : semistableRingToDeRhamRing p x = W.fZ p a * semistableRingToDeRhamRing p y := by linear_combination semistableRingToDeRhamRing p y * e - semistableRingToDeRhamRing p x * hz
  exact ⟨a, mem_unramifiedPart.2 ⟨ha, unramified_of_ratio l inj u y0 e'⟩, e'⟩

theorem cris_teichmuller (z : Ainf p) : crisToDeRham p (W.cB (W.aC z)) = W.dD p (aD p z) := by
  have : crisToDeRham p (W.cB (W.aC z)) = Z.κT (W.βT _ (W.cB (W.aC z))) := rfl
  rw [this, W.βT_c, Z.κT_b, ← Z.ιp_i]
  exact congrArg (fun y => W.dD p (Z.ιp (mB p _ y))) (cM_alg _)

theorem exists_cris (w : St_words p) (l : Laws p) (c : Crystalline p) {a : Qp p} (ha : ∀ g : Γ p, HasDegree g 0 0 → g a = a) :
    ∃ x, crisToDeRham p x = W.fZ p a ∧ ∀ g : Γ p, HasDegree g 1 0 → crisToDeRham p (φB x) = W.fZ p (g a) := by
  have := (isField l).isDomain
  obtain ⟨Q, ζ, pos, fb, prim, hζ⟩ := Z.ex_zeta (Z := MulAction.stabilizer (Γ p) a) (stabilizer_isOpen_of_isIntegral a)
    fun g hg => ha g ((w.deg g 0 0).1 hg)
  have : NeZero Q := ⟨pos.ne'⟩
  have hQ : ¬ p ∣ Q := fun d => prim.neZero'.out ((CharP.cast_eq_zero_iff (Fl p) p Q).2 d)
  have one : W.dD p (aD p (tm ζ)) ^ Q = 1 := by rw [← map_pow, ← map_pow, ← map_pow, prim.pow_eq_one, map_one, map_one, map_one]
  obtain ⟨z, hz : W.fZ p z = _⟩ : W.dD p (aD p (tm ζ)) ∈ (W.fZ p).toRingHom.range :=
    (IsAlgClosed.splits (X ^ Q - C 1)).mem_range_of_isRoot (X_pow_sub_C_ne_zero pos 1) (by simp [one])
  have z1 : z ^ Q = 1 := fZ_injective l (by rw [map_pow, hz, one, map_one])
  have mem : a ∈ IntermediateField.adjoin ℚ_[p] {z} := mem_of_fixed fun g hg => hζ g (by
    have h1 := W.fZ_σ g z
    rw [(IntermediateField.mem_fixingSubgroup_iff _ g).1 hg z (IntermediateField.mem_adjoin_simple_self _ z), hz, W.sD_d,
      G.galois_ainfToBdRPlus] at h1
    have h2 := congrArg (thD p) (W.dD_injective h1)
    rw [l.deRham.2.2.2.2.2.1, l.deRham.2.2.2.2.2.1, θ_σA, theta_teichmuller_eq_untilt₂, ← untilt_σF] at h2
    exact (fb.σ g).eq fb ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [h2, sub_self, norm_zero]; exact one_pos)))
  have mem' : a ∈ Algebra.adjoin ℚ_[p] {z} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic z)]; exact mem
  clear mem hζ ha
  induction mem' using Algebra.adjoin_induction with
  | mem b hb =>
    obtain rfl : b = z := hb
    refine ⟨W.cB (W.aC (tm ζ)), (cris_teichmuller _).trans hz.symm, fun g hg => ?_⟩
    have n : ‖b‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg b) pos.ne').1 (by rw [← norm_pow, z1, norm_one])
    have e : g b = b ^ p := eq_of_near hQ (by rw [← map_pow, z1, map_one]) (by rw [← pow_mul, mul_comm, pow_mul, z1, one_pow])
      (by simpa using hg b n.le)
    have t : φA (tm ζ) = tm ζ ^ p := (WittVector.map_teichmuller ..).trans (map_pow ..)
    rw [φB, W.extendBcris_acrisToBcris, W.eA_aC_eq_aC_map, cris_teichmuller, t, e, map_pow, map_pow, map_pow, hz]
  | algebraMap r =>
    obtain ⟨⟨x, h1, h2⟩, -⟩ := (c.fundamental.1 _).2 ⟨r, rfl⟩
    exact ⟨x, h2, fun g _ => by rw [h1, h2, g.commutes]⟩
  | add b b' _ _ h h' =>
    obtain ⟨x, h1, h2⟩ := h
    obtain ⟨x', h1', h2'⟩ := h'
    exact ⟨x + x', by simp only [map_add, h1, h1'], fun g hg => by simp only [map_add, h2 g hg, h2' g hg]⟩
  | mul b b' _ _ h h' =>
    obtain ⟨x, h1, h2⟩ := h
    obtain ⟨x', h1', h2'⟩ := h'
    exact ⟨x * x', by simp only [map_mul, h1, h1'], fun g hg => by simp only [map_mul, h2 g hg, h2' g hg]⟩

theorem disjoint (l : Laws p) (inj : Function.Injective (semistableRingToDeRhamRing p)) (u : St_unramified p) (K : PadicCoeffField p) (m : ℕ) (a : Fin m → Qp p)
    (ha : ∀ i, a i ∈ K) (li : LinearIndependent (unramifiedPart K) a) (s : Finset (Fin m)) :
    ∀ x : Fin m → Bst p, ∑ i ∈ s, W.fZ p (a i) * semistableRingToDeRhamRing p (x i) = 0 → ∀ i ∈ s, x i = 0 := by
  have := (isField l).isDomain
  let L := IntermediateField.adjoin ℚ_[p] (Set.range a)
  have : FiniteDimensional ℚ_[p] L := finite_adjoin _
  have le : L ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 ha)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro x h
    rw [Finset.sum_insert hj] at h
    have xj : x j = 0 := by
      by_contra x0
      have key (i) : ∃ b : unramifiedPart K, i ∈ s → semistableRingToDeRhamRing p (x i) = W.fZ p b * semistableRingToDeRhamRing p (x j) := by
        by_cases hi : i ∈ s
        · obtain ⟨b, hb, e⟩ := ratio l inj u L (x := x i) x0 fun g hg => sub_eq_zero.1 (by
            refine ih (fun i => σS g (x i) * x j - x i * σS g (x j)) ?_ i hi
            have fix (i) : g (a i) = a i :=
              (L.mem_fixingSubgroup_iff g).1 hg _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
            have h' := congrArg (σD g) h
            simp only [map_add, map_sum, map_mul, map_zero, W.fZ_σ, fix] at h'
            simp only [map_sub, map_mul, l.toDeRham_act, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
            linear_combination semistableRingToDeRhamRing p (x j) * h' - σD g (semistableRingToDeRhamRing p (x j)) * h)
          exact ⟨⟨b, inf_le_inf_right _ le hb⟩, fun _ => e⟩
        · exact ⟨0, fun h => (hi h).elim⟩
      choose b hb using key
      have e : W.fZ p (a j + ∑ i ∈ s, b i • a i) * semistableRingToDeRhamRing p (x j) = 0 := by
        rw [← h, map_add, map_sum, add_mul, Finset.sum_mul]
        refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
        rw [hb i hi, show b i • a i = a i * b i from mul_comm _ _, map_mul, mul_assoc]
      have e' := (map_eq_zero_iff _ (fZ_injective l)).1 ((mul_eq_zero.1 e).resolve_right ((map_ne_zero_iff _ inj).2 x0))
      have := linearIndependent_iff'.1 li (insert j s) (Function.update b j 1) (by
        rw [Finset.sum_insert hj, Function.update_self, one_smul, ← e']
        exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)])) j
        (Finset.mem_insert_self j s)
      simp at this
    rw [xj, map_zero, mul_zero, zero_add] at h
    exact Finset.forall_mem_insert .. |>.2 ⟨xj, ih x h⟩

end RingConstants

open RingConstants in
theorem constants (p : ℕ) [Fact p.Prime] (w : St_words p) (l : Laws p) (c : Crystalline p) (inj : Function.Injective (semistableRingToDeRhamRing p))
    (_t : St_transcendental p) (u : St_unramified p) : Constants p :=
  have := (isField l).nontrivial
  have := (semistableRingToDeRhamRing p).toRingHom.domain_nontrivial
  { deRham K _ := deRham l K
    semistable K _ := ⟨fun x => ⟨fun h => by
        simpa using ratio l inj u K (x := x) one_ne_zero fun g hg => by rw [h g hg, map_one],
      fun ⟨a, ha, e⟩ g hg => inj (by rw [l.toDeRham_act, e, W.fZ_σ, (K.mem_fixingSubgroup_iff g).1 hg a (mem_unramifiedPart.1 ha).1])⟩,
      fun a ha => (exists_cris w l c (mem_unramifiedPart.1 ha).2).imp fun _ h => h.1⟩
    frobenius := ⟨exists_frobenius p, fun g hg x a e => by
      obtain ⟨y, h1, h2⟩ := exists_cris w l c (unramified_of_ratio l inj u (x := x) (a := a) one_ne_zero (by rw [e, map_one, mul_one]))
      obtain rfl : x = C y := inj (e.trans ((l.toDeRham_cris.2 y).trans h1).symm)
      rw [W.φS_C]
      exact (l.toDeRham_cris.2 _).trans (h2 g hg)⟩
    disjoint K m a x ha li h := funext fun i => disjoint l inj u K m a ha li _ x h i (Finset.mem_univ i) }

end MainClauses.ArithmeticGeometry.Ring
