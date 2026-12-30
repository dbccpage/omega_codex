import Gln.GaussianModel.Ramanujan.Tube.Display.Defs

noncomputable section
namespace RamanujanBound.Tube
open RamanujanBound.Witt Matrix

section
variable {k S : Type} [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {f : S}

variable (k) in
theorem exists_point (J : Ideal S) [J.IsMaximal] : ∃ s : S →ₐ[k] k, ∀ f, s f = 0 ↔ f ∈ J := by
  let _ := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing k (S ⧸ J)
  exact ⟨(IsAlgClosed.lift : S ⧸ J →ₐ[k] k).comp (Ideal.Quotient.mkₐ k J), by simp [Ideal.Quotient.eq_zero_iff_mem]⟩

theorem mem_radical_of_points {I : Ideal S} (h : ∀ s : S →ₐ[k] k, (∀ g ∈ I, s g = 0) → s f = 0) : f ∈ I.radical := by
  have := isJacobsonRing_of_finiteType (A := k) (B := S)
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun J ⟨l, _⟩ => ?_
  obtain ⟨s, e⟩ := exists_point k J
  exact (e f).1 (h s fun g m => (e g).2 (l m))

theorem nil_of_points (h : ∀ s : S →ₐ[k] k, s f = 0) : IsNilpotent f := mem_radical_of_points (I := ⊥) fun s _ => h s

theorem isUnit_of_points (h : ∀ s : S →ₐ[k] k, s f ≠ 0) : IsUnit f := by
  by_contra n
  obtain ⟨J, _, m⟩ := exists_max_ideal_of_mem_nonunits n
  obtain ⟨s, e⟩ := exists_point k J
  exact h s ((e f).2 m)
end

namespace Setup
variable {𝔖 : Setup} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] {e : ℕ} {s : S →ₐ[𝔖.k] 𝔖.k} {z w : 𝔖.W₀ S}

@[simp] theorem coeff_point (i : ℕ) : (𝔖.point s z).coeff i = s (z.coeff i) := rfl
@[simp] theorem res_point : res (𝔖.point s z) = s (res z) := rfl
theorem val_apply : 𝔖.val s z = algebraMap _ _ (𝔖.point s z) := rfl
theorem ϖL_eq : 𝔖.ϖL = algebraMap (𝔖.F.W 𝔖.k) _ (ϖ _) := IsScalarTower.algebraMap_apply ..
theorem σL_algebraMap (x : 𝔖.F.W 𝔖.k) : 𝔖.σL (algebraMap _ _ x) = algebraMap _ _ (σ x) := by
  simp only [σL, IsFractionRing.map, IsLocalization.map_eq]; rfl
@[simp] theorem σL_ϖL : 𝔖.σL 𝔖.ϖL = 𝔖.ϖL := by rw [ϖL_eq, σL_algebraMap, map_ϖ]

theorem val_eq_zero : 𝔖.val s z = 0 ↔ ∀ i, s (z.coeff i) = 0 := by
  rw [val_apply, IsFractionRing.to_map_eq_zero_iff, Witt.ext_iff, funext_iff]; rfl

theorem dvd_of_roots (r : ∀ i, ∃ t, t ^ 𝔖.F.p ^ e = z.coeff i) (m : z ∈ tail _ e) : ϖ _ ^ e ∣ z := by
  choose t h using r
  refine ⟨⟨fun i => t (i + e)⟩, ?_⟩
  ext i; rw [coeff_ϖ_pow_mul]; split_ifs with l
  · exact mem_tail.1 m i l
  · simp [h, Nat.sub_add_cancel (not_lt.1 l)]

theorem ϖ_smul_injective [IsReduced S] {I J : Type} {ι : 𝔖.F.𝔽 →+* S} : Function.Injective fun M : Matrix I J (Witt ι) => ϖ ι • M :=
  fun _ _ e => Matrix.ext fun i j => isRegular_ϖ.left congr($e i j)

theorem mul_wt_injective [IsReduced S] {ι : 𝔖.F.𝔽 →+* S} (t : Finset 𝔖.N) : Function.Injective fun M : Matrix 𝔖.N 𝔖.N _ => M * wt ι t :=
  fun _ _ e => ϖ_smul_injective (by simpa [mul_assoc, wt_mul_compl] using congr($e * wt ι tᶜ))

def uniformizerOverFrobenius (U : GL 𝔖.N (𝔖.W₁ S)) (V : GL 𝔖.N (𝔖.W₀ S)) : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S) :=
  wt (𝔖.ι₀ S) 𝔖.firstᶜ * U⁻¹.1.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.first * V⁻¹.1

theorem slope_mul_coslope (U : GL 𝔖.N (𝔖.W₁ S)) (V : GL 𝔖.N (𝔖.W₀ S)) : slope U.1 V.1 * uniformizerOverFrobenius U V = ϖ (𝔖.ι₀ S) ^ 2 • 1 := by
  have : U.1.map (𝔖.step₁ S).φ * U⁻¹.1.map (𝔖.step₁ S).φ = 1 := by rw [← Matrix.map_mul, U.mul_inv]; simp
  simp only [slope, uniformizerOverFrobenius, mul_assoc]
  rw [← mul_assoc (wt _ 𝔖.first), wt_mul_compl, smul_one_mul, mul_smul_comm, ← mul_assoc (U.1.map _), this, one_mul, mul_smul_comm,
    ← mul_assoc, wt_compl_mul, smul_one_mul, mul_smul_comm, mul_smul_comm, V.mul_inv, pow_two, mul_smul]

theorem Display.isUnit_g (x : 𝔖.Display S) (s) : IsUnit (x.g s) :=
  let ⟨_, u, e⟩ := x.det_g s; (isUnit_iff_isUnit_det _).2 (e ▸ u.map _)

theorem Display.slope_smul (x : 𝔖.Display S) (h : 𝔖.Gauge S) :
    slope (h • x).U.1 (h • x).V.1 * (Gauge.lin₀ h).1.map σ = (Gauge.lin₀ h).1 * slope x.U.1 x.V.1 := by
  simp only [smul_U, smul_V, Units.val_mul]
  rw [slope_gauge, mul_assoc, ← Matrix.map_mul, map_inv, Units.inv_mul]; simp

variable [Algebra.FiniteType 𝔖.k S]

variable (𝔖 S) in
theorem exists_exponent : ∃ e, ∀ f : S, IsNilpotent f → f ^ 𝔖.F.p ^ e = 0 := by
  have := Algebra.FiniteType.isNoetherianRing 𝔖.k S
  obtain ⟨e, h⟩ := IsNoetherianRing.isNilpotent_nilradical S
  exact ⟨e, fun f n => pow_eq_zero_of_le (Nat.lt_pow_self 𝔖.F.p_prime.one_lt).le (h.le (Ideal.pow_mem_pow (I := nilradical S) n e))⟩

variable (𝔖 S) in
theorem exists_roots (e : ℕ) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra 𝔖.k T) (_ : Algebra.FiniteType 𝔖.k T) (a : S →ₐ[𝔖.k] T),
    a.toRingHom.FaithfullyFlat ∧ ∀ f, ∃ t, t ^ 𝔖.F.p ^ e = a f := by
  have key (s : Finset S) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra 𝔖.k T) (_ : Algebra.FiniteType 𝔖.k T) (a : S →ₐ[𝔖.k] T),
      a.toRingHom.FaithfullyFlat ∧ ∀ f ∈ s, ∃ t, t ^ 𝔖.F.p ^ e = a f := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨S, _, _, ‹_›, .id _ _, .of_bijective Function.bijective_id, by simp⟩
    | cons f s _ ih =>
      obtain ⟨T, _, _, _, a, flat, r⟩ := ih
      obtain _ | _ := subsingleton_or_nontrivial T
      · exact ⟨T, _, _, ‹_›, a, flat, fun _ _ => ⟨0, Subsingleton.elim ..⟩⟩
      let P : Polynomial T := .X ^ 𝔖.F.p ^ e - .C (a f)
      have m : P.Monic := Polynomial.monic_X_pow_sub_C _ (by simp)
      have : Nonempty (Fin P.natDegree) := ⟨0, by simpa only [P, Polynomial.natDegree_X_pow_sub_C] using pow_pos 𝔖.F.p_pos e⟩
      have : Module.FaithfullyFlat T (AdjoinRoot P) := .of_linearEquiv _ _ (AdjoinRoot.powerBasisAux' m).repr
      refine ⟨AdjoinRoot P, _, _, inferInstance, (IsScalarTower.toAlgHom _ T _).comp a,
        RingHom.FaithfullyFlat.stableUnderComposition _ _ flat (RingHom.faithfullyFlat_algebraMap_iff.2 this), ?_⟩
      rw [Finset.forall_mem_cons]
      refine ⟨⟨.root P, ?_⟩, fun g h => let ⟨t, e⟩ := r g h; ⟨algebraMap _ _ t, by simp [← e]⟩⟩
      have := AdjoinRoot.eval₂_root P
      rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
  obtain ⟨s, top⟩ := Algebra.FiniteType.out (R := 𝔖.k) (A := S)
  obtain ⟨T, _, _, _, a, flat, r⟩ := key s
  refine ⟨T, _, _, ‹_›, a, flat, fun f => ?_⟩
  refine Algebra.adjoin_le (S := { (frob (𝔖.ι₀ T) e).rangeS.comap a.toRingHom with algebraMap_mem' c := ?_ }) r (top.ge (Algebra.mem_top (x := f)))
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos 𝔖.F.p_pos e)
  exact ⟨algebraMap _ _ t, by simp⟩

theorem nil_of_val (h : ∀ s, 𝔖.val s z = 0) (i : ℕ) : IsNilpotent (z.coeff i) := nil_of_points fun s => val_eq_zero.1 (h s) i

theorem eq_of_val [IsReduced S] (h : ∀ s, 𝔖.val s z = 𝔖.val s w) : z = w :=
  sub_eq_zero.1 (by ext i; exact (nil_of_val (by simp [h]) i).eq_zero)

variable (𝔖 S) in
theorem exists_torsion : ∃ e, ∀ z w : 𝔖.W₀ S, (∀ s, 𝔖.val s z = 𝔖.val s w) → ϖ _ ^ e * z = ϖ _ ^ e * w :=
  (𝔖.exists_exponent S).imp fun e h z w k => by
    rw [← sub_eq_zero, ← mul_sub]; ext i; simp [coeff_ϖ_pow_mul, h _ (nil_of_val (z := z - w) (by simp [k]) _)]

theorem dvd_of_points [IsReduced T] (a : S →ₐ[𝔖.k] T) (r : ∀ f, ∃ t, t ^ 𝔖.F.p ^ e = a f) (h : ∀ s, ϖ _ ^ e ∣ 𝔖.point s z) :
    ϖ _ ^ e ∣ 𝔖.map₀ a z :=
  dvd_of_roots (fun _ => r _) <| mem_tail.2 fun i l =>
    ((nil_of_points (f := z.coeff i) fun s => mem_tail.1 (mem_tail_of_dvd (h s)) i l).map a).eq_zero

theorem rigid {U : GL 𝔖.N (𝔖.W₁ S)} {V : GL 𝔖.N (𝔖.W₀ S)} {G : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)}
    (eq : ϖ (𝔖.ι₀ S) • G.map σ = G * slope U.1 V.1) (h : ∀ s, G.map (𝔖.val s) = 0) : G.map σ = 0 := by
  have eq : ϖ (𝔖.ι₀ S) ^ 2 • G = ϖ (𝔖.ι₀ S) • (G.map σ * uniformizerOverFrobenius U V) := by rw [← smul_mul_assoc, eq, mul_assoc, slope_mul_coslope]; simp
  have key (e : ℕ) (z : ∀ i j l, (G i j).coeff l ^ 𝔖.F.p ^ (e + 2) = 0) : G.map σ = 0 := by
    have := 𝔖.two_le
    induction e with
    | zero => ext i j l; exact pow_eq_zero_of_le (Nat.pow_le_pow_right 𝔖.F.p_pos this) (z i j l)
    | succ e ih =>
      refine ih fun i j l => ?_
      let g := Witt.map (ι := 𝔖.ι₀ S) (κ := (frob (𝔖.ι₀ S) (e + 1)).comp _) (frob (𝔖.ι₀ S) (e + 1)) fun _ => rfl
      have a : (G.map σ).map g = 0 := by
        ext i j l
        simpa [g, 𝔖.F.q_eq, ← pow_mul, ← pow_add] using
          pow_eq_zero_of_le (Nat.pow_le_pow_right 𝔖.F.p_pos (by omega : _ ≤ 𝔖.F.f + (e + 1))) (z i j l)
      have b : (G.map σ * uniformizerOverFrobenius U V).map g = 0 := by rw [Matrix.map_mul, a, zero_mul]
      have c := congr(($eq i j).coeff (l + 1 + 1))
      simp only [Matrix.smul_apply, smul_eq_mul, coeff_ϖ_pow_mul, coeff_ϖ_mul, show ¬ l + 1 + 1 < 2 by omega, reduceIte] at c
      rw [add_comm, pow_add, pow_mul]
      exact congr($c ^ _).trans (by rw [← pow_mul, ← pow_succ']; exact congr(($b i j).coeff (l + 1)))
  obtain ⟨e, z⟩ := 𝔖.exists_exponent S
  exact key e fun i j l => by simp [pow_add, pow_mul, z _ (nil_of_val (fun s => congr($(h s) i j)) l)]

namespace Display
open Gauge
variable (x : 𝔖.Display S) {y : 𝔖.Display S}

theorem exists_matrix : ∃ (n : ℕ) (G : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)), (∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ n • x.g s) ∧
    ϖ (𝔖.ι₀ S) • G.map σ = G * slope x.U.1 x.V.1 := by
  obtain ⟨n, G, h⟩ := x.regular
  obtain ⟨e, t⟩ := 𝔖.exists_torsion S
  refine ⟨e + n, ϖ (𝔖.ι₀ S) ^ e • G, fun s => by simp [Matrix.map_smul' _ _ _ (map_mul _), h, pow_add, mul_smul], ?_⟩
  rw [Matrix.map_smul' _ _ _ (map_mul _), map_pow, map_ϖ, smul_comm, smul_mul_assoc]
  refine Matrix.ext fun i j => t _ _ fun s => ?_
  have : 𝔖.ϖL • (G.map (𝔖.val s)).map 𝔖.σL = (G * slope x.U.1 x.V.1).map (𝔖.val s) := by
    rw [Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul _), smul_comm, x.eq]; simp
  simpa only [Matrix.smul_apply, map_apply, smul_eq_mul, map_mul, val_σ, val_ϖ] using congr($this i j)

variable {x} [IsReduced S]

theorem exists_gauge_of_eq (e : x.g = y.g) : ∃ h, y = ((1, h) : 𝔖.Gauge S) • x := by
  have sl : slope y.U.1 y.V.1 = slope x.U.1 x.V.1 := Matrix.ext fun i j => eq_of_val fun s => by
    have := y.eq s
    rw [← e, x.eq] at this; exact congr($((x.isUnit_g s).mul_left_cancel this) i j).symm
  have key : wt (𝔖.ι₀ S) 𝔖.firstᶜ * (y.U * x.U⁻¹).1.map (𝔖.step₁ S).φ = (y.V⁻¹ * x.V).1 * wt (𝔖.ι₀ S) 𝔖.firstᶜ := by
    simpa [-coe_units_inv, -Matrix.map_mul, mul_assoc, ← Matrix.map_mul] using congr(y.V⁻¹.1 * $(mul_wt_injective _ sl) * x.U⁻¹.1.map (𝔖.step₁ S).φ)
  have m : (y.U * x.U⁻¹).1 ∈ ParahoricSubring _ 𝔖.first := fun i a j b => IsReduced.eq_zero _ ⟨𝔖.F.p ^ (𝔖.F.f - 2 + 1), by
    simpa only [wt, diagonal_mul, mul_diagonal, Finset.mem_compl, a, b, not_true, not_false_iff, reduceIte, one_mul, map_apply,
      Step.res_φ, map_mul res, res_ϖ, mul_zero] using congr(res ($key i j))⟩
  let h : 𝔖.Gauge S := (1, (ParahoricSubring.isUnit_iff (h := ⟨_, m⟩).2 (y.U * x.U⁻¹).isUnit).unit)
  have a : lin₁ h = y.U * x.U⁻¹ := Units.ext rfl
  have b : Φ₁ h = y.V⁻¹ * x.V := Units.ext (mul_wt_injective _ (((𝔖.step₁ S).Φ_mul_wt h.2.1).trans key))
  have c : lin₀ h = 1 := rfl
  have d : Φ₀ h = 1 := map_one Φ₀
  refine ⟨h.2, show y = h • x from ?_⟩
  ext1 <;> simp [smul_U, smul_V, funext_iff, smul_g, a, b, c, d, e]

theorem exists_gauge {H : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)} (m : H ∈ ParahoricSubring _ 𝔖.firstᶜ) (e : ∀ s, x.g s = y.g s * H.map (𝔖.val s)) :
    ∃ h : 𝔖.Gauge S, (lin₀ h).1 = H ∧ y = h • x := by
  have u : IsUnit H := by
    rw [isUnit_iff_isUnit_det, Witt.isUnit_iff]
    refine isUnit_of_points fun s : S →ₐ[𝔖.k] 𝔖.k => ?_
    obtain ⟨⟨a, i, ha⟩, b, -, hb⟩ := And.intro (x.det_g s) (y.det_g s)
    rw [e, det_mul, hb, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, val_apply, ← map_mul] at ha
    exact (Witt.isUnit_iff.1 (isUnit_of_mul_isUnit_right (IsFractionRing.injective _ 𝔖.L ha ▸ i))).ne_zero
  let g : 𝔖.Gauge S := ((ParahoricSubring.isUnit_iff (h := ⟨_, m⟩).2 u).unit, 1)
  have a : (lin₀ g).1 = H := rfl
  obtain ⟨h, k⟩ := exists_gauge_of_eq (x := g • x) (y := y) <| funext fun s => by
    rw [smul_g, e, mul_assoc, ← Matrix.map_mul, ← a, map_inv, Units.mul_inv]; simp
  exact ⟨(1, h) * g, by rw [map_mul, Units.val_mul, a]; exact Matrix.one_mul H, by rwa [mul_smul]⟩

end Display
end Setup
end RamanujanBound.Tube
