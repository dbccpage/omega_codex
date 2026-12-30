import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Covers

noncomputable section

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Kummer.Jets

variable {L B R Γ β : Type} [CommRing L] [CommRing B] [CommRing R] [Algebra L B] [Algebra L R] {y : R}

theorem finite_idempotents [IsNoetherianRing R] : {e : R | IsIdempotentElem e}.Finite := by
  have := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  have key {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
      (h : ∀ p : minimalPrimes R, f ∈ p.1 → e ∈ p.1) : e * (1 - f) = 0 :=
    (he.mul hf.one_sub).eq_zero_of_isNilpotent <| nilpotent_iff_mem_prime.2 fun q _ => by
      obtain ⟨p, min, le⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := q))
      exact le ((min.1.1.mem_or_mem_of_mul_eq_zero hf.mul_one_sub_self).elim
        (fun m => p.mul_mem_right _ (h ⟨p, min⟩ m)) (p.mul_mem_left _))
  refine .of_finite_image (f := fun e (p : minimalPrimes R) => e ∈ p.1) (Set.toFinite _) fun e he f hf h => ?_
  linear_combination key he hf (fun p => (congrFun h p).mpr) - key hf he fun p => (congrFun h p).mp

theorem exists_atoms (t : Finset R) (h : ∀ e ∈ t, IsIdempotentElem e) : ∃ (σ : Type) (_ : Fintype σ) (P : σ → R),
    CompleteOrthogonalIdempotents P ∧ ∀ e ∈ t, ∀ s, e * P s = 0 ∨ e * P s = P s := by
  classical
  simp only [CompleteOrthogonalIdempotents.iff_ortho_complete]
  induction t using Finset.induction with
  | empty => exact ⟨Unit, inferInstance, 1, ⟨Subsingleton.pairwise, by simp⟩, by simp⟩
  | insert e t _ ih =>
    obtain ⟨he : e * e = e, ht⟩ := (forall_mem_insert ..).1 h
    obtain ⟨σ, _, P, ⟨ortho, one⟩, atom⟩ := ih ht
    refine ⟨σ × Bool, inferInstance, fun s => P s.1 * if s.2 then e else 1 - e,
      ⟨?_, by simpa only [Fintype.sum_prod_type, ← mul_sum, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
        add_sub_cancel, mul_one] using one⟩, (forall_mem_insert ..).2 ⟨fun s => by grind, fun f hf s => ?_⟩⟩
    · rintro ⟨s, b⟩ ⟨s', b'⟩ ne
      rw [mul_mul_mul_comm]
      by_cases h : s = s'
      · exact mul_eq_zero_of_right _ (by cases b <;> cases b' <;> simp [h, mul_sub, sub_mul, he] at ne ⊢)
      · exact mul_eq_zero_of_left (ortho h) _
    · have := atom f hf s.1
      grind

variable [HenselianRing R (Ideal.span {y})]

variable (y) in
theorem isUnit_one_add (k : R) : IsUnit (1 + y * k) :=
  add_comm (y * k) 1 ▸ Ideal.mem_jacobson_bot.1 (HenselianRing.jac (Ideal.mem_span_singleton_self y)) k

theorem idempotent_eq {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : y ∣ e - f) : e = f := by
  obtain ⟨k, hk⟩ := h
  refine sub_eq_zero.1 ((isUnit_one_add y (k * (f - e))).mul_right_eq_zero.1 ?_)
  rw [← mul_assoc, ← hk]
  linear_combination (3 * f - e - 1) * he.eq - (3 * e - f - 1) * hf.eq

theorem exists_idempotent {p : R} (h : y ∣ p * p - p) : ∃ e, IsIdempotentElem e ∧ y ∣ e - p := by
  obtain ⟨e, root, near⟩ := HenselianRing.is_henselian (I := Ideal.span {y}) (X * (X - C 1))
      (monic_X.mul (monic_X_sub_C 1)) p (by simpa [Ideal.mem_span_singleton, mul_sub] using h) <| .map _ <| by
    obtain ⟨k, hk⟩ := h
    exact isUnit_of_dvd_unit ⟨2 * p - 1, by simp; linear_combination -4 * hk⟩ (isUnit_one_add y (4 * k))
  exact ⟨e, by simpa [mul_sub, sub_eq_zero, IsIdempotentElem] using root, Ideal.mem_span_singleton.1 near⟩

variable [IsDomain L] (flat : ∀ {d : L} {f : R}, d ≠ 0 → y ∣ d • f → y ∣ f)
include flat

theorem exists_basis [IsPrincipalIdealRing L] [Module.Finite L (R ⧸ Ideal.span {y})] (reg : IsLeftRegular y) :
    ∃ (β : Type) (_ : Fintype β) (ω : β → R), IsChart (chart L y ω) y ∧
      ∀ e, IsIdempotentElem e → ∀ b, e * ω b = 0 ∨ e * ω b = ω b := by
  let q := Ideal.Quotient.mkₐ L (Ideal.span {y})
  have zero (f) : q f = 0 ↔ y ∣ f := Ideal.Quotient.eq_zero_iff_dvd ..
  have : Module.IsTorsionFree L (R ⧸ Ideal.span {y}) := .of_smul_eq_zero fun d => Ideal.Quotient.mk_surjective.forall.2
    fun f h => or_iff_not_imp_left.2 fun ne => (zero f).2 (flat ne ((zero _).1 h))
  have := IsNoetherianRing.of_finite L (R ⧸ Ideal.span {y})
  obtain ⟨t, ht⟩ := (Set.Finite.of_injOn (s := {e : R | IsIdempotentElem e}) (f := q) (fun _ h => IsIdempotentElem.map h q)
    (fun e he f hf h => idempotent_eq he hf ((zero _).1 (by rw [map_sub, h, sub_self]))) finite_idempotents).exists_finset
  obtain ⟨σ, _, P, hP, atom⟩ := exists_atoms t fun e => (ht e).1
  let M (s : σ) := LinearMap.range (q.toLinearMap ∘ₗ .mulLeft L (P s))
  let b (s : σ) := Module.finBasis L (M s)
  have (s : σ) (k) : ∃ v, q (P s * v) = b s k := (b s k).2
  choose v hv using this
  have comb (s : σ) (a : _ → L) : q (∑ k, a k • (P s * v s k)) = (∑ k, a k • b s k).1 := by
    simp only [map_sum, map_smul, hv, Submodule.coe_sum, Submodule.coe_smul]
  refine ⟨Σ s, Fin (Module.finrank L (M s)), inferInstance, fun k => P k.1 * v k.1 k.2,
    isChart_chart reg (fun a h k => ?_) fun g => ?_, fun e he k => ?_⟩
  · refine Fintype.linearIndependent_iff.1 (b k.1).linearIndependent (fun m => a ⟨k.1, m⟩)
      (Subtype.ext ((comb ..).symm.trans ((zero _).2 ?_))) k.2
    have := h.mul_left (P k.1)
    rw [mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single k.1 fun s ne => by simp [← mul_assoc, hP.ortho ne.symm]] at this
    simpa only [mul_smul_comm, ← mul_assoc, (hP.idem _).eq] using this
  · have mem (s : σ) : q (P s * g) ∈ M s := ⟨g, rfl⟩
    refine ⟨fun k => (b k.1).repr ⟨_, mem k.1⟩ k.2, (zero _).1 ?_⟩
    rw [map_sub, Fintype.sum_sigma, map_sum, sub_eq_zero]
    trans ∑ s, q (P s * g)
    · exact sum_congr rfl fun s _ => (comb s _).trans (congrArg Subtype.val ((b s).sum_repr ⟨_, mem s⟩))
    · rw [← map_sum, ← sum_mul, hP.complete, one_mul]
  · rcases atom e ((ht e).2 he) k.1 with h | h <;> simp [← mul_assoc, h]

variable [Fintype Γ] [DecidableEq Γ] {ϖ r : L} {z : Γ → L} {𝔡 b₀ : ℕ} (hz : IsCluster ϖ z r 𝔡 b₀)
  (cancel : ∀ {d : L}, d ≠ 0 → IsLeftRegular (algebraMap L R d))
include hz cancel

theorem exists_parts {c e : R} (eq : aeval c (Lagrange.nodal univ z) = ϖ ^ (b₀ + 𝔡) • (y * e)) (unit : IsUnit e)
    (int : ∀ g, algebraMap L R (ϖ ^ 𝔡) ∣ aeval c (Lagrange.nodal (univ.erase g) z)) :
    ∃ (E : Γ → R) (u : Γ → Rˣ), CompleteOrthogonalIdempotents E ∧
      ∀ g, E g * c = E g * (algebraMap L R (z g) + algebraMap L R r * (y * u g)) := by
  have ne := pow_ne_zero 𝔡 hz.ne_zero
  choose d hd using fun g => (hz.different g).symm
  obtain ⟨s, hs⟩ := hz.radius.symm
  let Q (g : Γ) := Lagrange.nodal (univ.erase g) z * C (d g).1
  have value (g h : Γ) : (Q g).eval (z h) = if h = g then ϖ ^ 𝔡 else 0 := by
    split_ifs with e <;> simp [Q, e, hd, Lagrange.eval_nodal_at_node]
  have (g : Γ) : algebraMap L R (ϖ ^ 𝔡) ∣ aeval c (Q g) := (int g).trans (_root_.map_dvd _ (dvd_mul_right ..))
  choose p hp using this
  have near (g) : p g * (c - algebraMap L R (z g)) = algebraMap L R r * (y * (e * algebraMap L R (s * d g).1)) := by
    have := hp g
    rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ g), pow_add, ← hs] at eq
    apply cancel ne
    simp only [Q, map_mul, map_sub, aeval_X, aeval_C, Algebra.smul_def, Units.val_mul] at this eq ⊢
    linear_combination algebraMap L R (d g) * eq - (c - algebraMap L R (z g)) * this
  have vanish (P : L[X]) (h : ∀ g, P.eval (z g) = 0) : y ∣ aeval c P :=
    (eq ▸ dvd_smul_of_dvd _ (dvd_mul_right y e)).trans (_root_.map_dvd (aeval c) (hz.nodal_dvd h))
  have idem (g) : y ∣ p g * p g - p g := flat (mul_ne_zero ne ne) <| by
    convert vanish (Q g * (Q g - C (ϖ ^ 𝔡))) (fun h => by rw [eval_mul, eval_sub, value]; split_ifs <;> simp) using 1
    simp only [map_mul, map_sub, hp, aeval_C, Algebra.smul_def]; ring
  choose E hE close using fun g => exists_idempotent (idem g)
  have ortho : OrthogonalIdempotents E := ⟨hE, fun g g' h => idempotent_eq (y := y) ((hE g).mul (hE g')) .zero <| by
    rw [sub_zero, dvd_iff_dvd_of_dvd_sub (dvd_mul_sub_mul (close g) (close g'))]
    refine flat (mul_ne_zero ne ne) ?_
    convert vanish (Q g * Q g') (fun h => by rw [eval_mul, value, value]; grind) using 1
    simp only [map_mul, hp, Algebra.smul_def]; ring⟩
  have one : y ∣ ∑ g, p g - 1 := flat ne <| by
    convert vanish (∑ g, Q g - C (ϖ ^ 𝔡)) (fun h => by simp [eval_finsetSum, value]) using 1
    simp only [map_sub, map_sum, hp, aeval_C, Algebra.smul_def, mul_sub, mul_sum, mul_one]
  have (g : Γ) : ∃ u : Rˣ, E g * c = E g * (algebraMap L R (z g) + algebraMap L R r * (y * u)) := by
    obtain ⟨k, hk⟩ := close g
    obtain ⟨v, hv⟩ := (isUnit_one_add y (-k)).exists_left_inv
    refine ⟨((IsUnit.of_mul_eq_one _ hv).mul (unit.mul ((s * d g).isUnit.map (algebraMap L R)))).unit, ?_⟩
    rw [IsUnit.unit_spec]
    linear_combination E g * v * near g + (c - algebraMap L R (z g)) * (E g * v * hk - E g * hv - v * (hE g).eq)
  choose u hu using this
  exact ⟨E, u, ⟨ortho, idempotent_eq (y := y) ortho.isIdempotentElem_sum .one
    (by simpa using (dvd_sum (s := univ) fun g _ => close g).add one)⟩, hu⟩

theorem exists_isPullback {i : B →ₐ[L] R} {x c e : B} {Δ A : ℕ} {ω : β → R} (sum : b₀ + 𝔡 = Δ + A)
    (hx : i x = ϖ ^ Δ • y) (ne : ∀ b, ω b ≠ 0) (atom : ∀ e, IsIdempotentElem e → ∀ b, e * ω b = 0 ∨ e * ω b = ω b)
    (eq : aeval c (Lagrange.nodal univ z) = ϖ ^ A • (x * e)) (cop : IsCoprime e x)
    (int : ∀ g, algebraMap L R (ϖ ^ 𝔡) ∣ aeval (i c) (Lagrange.nodal (univ.erase g) z)) :
    ∃ θ π, IsPullback ϖ i y ω z r A θ π ∧ ∀ b, y ∣ i (c - algebraMap L B (z (π b))) * ω b := by
  have unit : IsUnit (i e) := by
    obtain ⟨p, q, one⟩ : IsCoprime (i e) y :=
      IsCoprime.of_isCoprime_of_dvd_right (y := i x) (cop.map i.toRingHom) (hx ▸ dvd_smul_of_dvd _ dvd_rfl)
    exact isUnit_of_dvd_unit ⟨p, by linear_combination -one⟩ (isUnit_one_add y (-q))
  obtain ⟨E, u, hE, hu⟩ := exists_parts flat hz cancel (c := i c)
    (by rw [aeval_algHom_apply, eq, map_smul, map_mul, hx, smul_mul_assoc, smul_smul, ← pow_add, sum, add_comm]) unit int
  have glue (f f' : Γ → R) : (∑ g, E g * f g) * ∑ g, E g * f' g = ∑ g, E g * (f g * f' g) := by
    simp [sum_mul_sum, mul_mul_mul_comm _ (f _), hE.mul_eq]
  obtain ⟨θ, hθ⟩ : ∃ θ : (Γ → L[X]) →ₐ[L] R, ∀ f, θ f = ∑ g, E g * aeval (y * u g) (f g) :=
    ⟨{ toFun := fun f => ∑ g, E g * aeval (y * u g) (f g)
       map_one' := by simp [hE.complete]
       map_mul' := by simp [glue]
       map_zero' := by simp
       map_add' := by simp [mul_add, sum_add_distrib]
       commutes' := by simp [← sum_mul, hE.complete] }, fun _ => rfl⟩
  have poly (P : L[X]) : θ (expansion z r P) = i (aeval c P) :=
    AlgHom.congr_fun (φ₁ := θ.comp (expansion z r)) (φ₂ := i.comp (aeval c))
      (algHom_ext (by simp [hθ, expansion_apply, ← hu, ← sum_mul, hE.complete])) P
  have (b : β) : ∃ g, E g * ω b = ω b := by
    obtain ⟨g, -, h⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun g => E g * ω b)
      (by simpa [← sum_mul, hE.complete] using ne b)
    exact ⟨g, (atom _ (hE.idem g) b).resolve_left h⟩
  choose π hπ using this
  refine ⟨θ, π, ⟨⟨∑ g, E g * u g, ⟨∑ g, E g * (u g)⁻¹.1, 0, by simp [glue, hE.complete]⟩,
    by simp [hθ, mul_sum, mul_left_comm]⟩, fun g b => ?_, fun P => ⟨_, (poly P).symm⟩, fun t ht => ?_⟩, fun b => ?_⟩
  · rw [hθ, Fintype.sum_eq_single g fun _ h => by simp [h], Pi.single_eq_same, map_one, mul_one]
    split_ifs with h
    exacts [h ▸ hπ b, by rw [← hπ b, ← mul_assoc, hE.ortho (Ne.symm h), zero_mul]]
  · refine i.mem_range.2 ⟨x * e, cancel (pow_ne_zero A hz.ne_zero) ?_⟩
    simp only [← Algebra.smul_def, ← map_smul, ht, poly, eq]
  rw [← hπ b, map_sub, i.commutes]
  exact ⟨E (π b) * algebraMap L R r * u (π b) * ω b, by linear_combination ω b * hu (π b)⟩

end FontaineMazurTheory.DeRham.Kummer.Jets
