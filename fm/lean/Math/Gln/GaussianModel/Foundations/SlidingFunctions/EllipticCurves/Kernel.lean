import Gln.GaussianModel.Foundations.Motives.EllipticExample.Charpoly

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Filter Matrix PadicInt Motives.Example

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {u v : k[X]}

theorem encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := fun e => W.isUnit_Δ.ne_zero <| by
    have h₀ : W.b₆ = 0 := by simpa [Ψ₂Sq] using congrArg (coeff · 0) e
    have h₂ : W.b₂ = 0 := by simpa [Ψ₂Sq, -map_mul] using congrArg (coeff · 2) e
    have h₃ : (4 : k) = 0 := by simpa using congrArg (coeff · 3) e
    rw [Δ, h₀, h₂]
    linear_combination -2 * W.b₄ ^ 3 * h₃
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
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

theorem encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (encard_ker h hd).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem card_ker (h : IsRep φ u v) (hs : (u.natDegree : k) ≠ v.natDegree) :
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
  obtain ⟨c, hc, hn⟩ := ((encard_ker h hu).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable {a b : ℤ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.Point}

theorem le_of_kills (h : HasDeg φ b) (hb : 0 < b) (hq : Embeds q) {n} (e : ∀ v, φ (q n v) = 0) :
    ((ℓ : ℤ) ^ n) ^ 2 ≤ b := by
  lift b to ℕ using hb.le
  let f (z : Fin 2 → ZMod (ℓ ^ n)) := q n fun i => ((z i).val : ℕ)
  have : f.Injective := fun z w e => funext fun i => by
    simpa only [pow_dvd_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hq.eq_iff.1 e i
  have := (Set.encard_le_encard_of_injOn (s := .univ) (f := f) (t := {P | φ P = 0}) (fun z _ => e _) this.injOn).trans (encard_le h (mod_cast hb))
  simp at this
  exact_mod_cast this

theorem trace_det (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (hq : Embeds q)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : ∀ n v, φ (q n v) = q n (M *ᵥ v)) : M.trace = a ∧ M.det = b := by
  obtain ⟨j, j0, hj⟩ := hφ.quadratic h
  have e : j • (M * M - a • M + b • 1) = 0 := mulVec_injective <| funext fun v => hq.ext fun n => by
    simpa only [smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, map_add, map_sub, map_zero, ← hM,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun hj (q n v)
  replace e (i j) := congrFun₂ ((smul_eq_zero_iff_right j0).1 e) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at e
  simp [Matrix.mul_apply] at e
  rw [trace_fin_two, det_fin_two]
  by_contra H
  obtain ⟨e₁, e₂, e₃⟩ : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
    have : M 0 0 + M 1 1 - a ≠ 0 := by clear * - e H; grind
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ this <;> clear * - e <;> grind
  have lt := (hφ.sq_le h).lt_of_ne fun d => H <| by
    replace d : (a : ℤ_[ℓ]) ^ 2 = 4 * b := mod_cast d
    have : 2 * M 0 0 - a = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination 4 * e.1.1 + d - 4 * M 1 0 * e₁)
    clear * - this e e₁ e₃
    grind
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * b) (mod_cast hℓ.out.one_lt : (1 : ℤ) < ℓ)
  have big (m : ℤ) (hm : (ℓ : ℤ_[ℓ]) ^ n ∣ M 0 0 - m) := le_of_kills (hφ.affine h 1 m) (n := n) (by nlinarith [sq_nonneg (2 * m - a)]) hq
    fun v => by
      change (1 : ℤ) • φ (q n v) - m • q n v = 0
      rw [one_smul, hM, ← map_zsmul, sub_eq_zero, hq.eq_iff]
      refine fun i => (hm.mul_right (v i)).trans (dvd_of_eq ?_)
      fin_cases i <;> simp [e₁, e₂, e₃, sub_mul]
  have hm := Ideal.mem_span_singleton.1 (appr_spec n (M 0 0))
  have l : ((M 0 0).appr n : ℤ) < ℓ ^ n := mod_cast appr_lt _ n
  generalize (M 0 0).appr n = m at hm l
  have b₁ := big m (by simpa)
  have b₂ := big (m - ℓ ^ n) (by simpa [← sub_add] using hm)
  generalize (ℓ : ℤ) ^ n = N at b₁ b₂ l hn
  have : N ^ 2 ≤ m * (N - m) + b := le_of_mul_le_mul_left (a := N)
    (by linarith [mul_le_mul_of_nonneg_left b₁ (sub_pos.2 l).le, mul_le_mul_of_nonneg_left b₂ m.cast_nonneg]) (by omega)
  linarith [sq_nonneg (2 * m - N), Int.le_self_sq N, sq_nonneg a]

end GaussianFoundations.SlidingFunctions.Elliptic
