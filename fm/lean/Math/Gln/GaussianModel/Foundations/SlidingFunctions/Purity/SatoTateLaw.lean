import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Conjugates

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Real
open scoped Classical ComplexConjugate
variable {ℓ p : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {f u v : GalQ → ℂ} {H : Subgroup GalQ} {w w' : ℤ}
  [Calculus] [IntegerFacts] [Relations] [Cancellation ℓ]

omit [Calculus] [IntegerFacts] [Relations] in
theorem radius_eq_exp (p : Nat.Primes) : radius p w = exp (w / 2 * log p) := by rw [radius, rpow_def_of_pos (Integers.prime_pos p), mul_comm]

theorem mean_zero (m : IsMotive ι ⊤ u) (h : OfWeight u w) (no : ∀ j, u ≠ cycloPow ι j) : PrimeMean (fun p => u (frobOf p) / radius p w) 0 := by
  obtain ⟨f, s, m⟩ := m
  obtain ⟨S, -, mem⟩ := exists_without s
  have m : u ∈ pieces (⊥ : IntermediateField ℚ Qbar).fixingSubgroup (S.char ι) := by simpa using (mem u).2 ⟨m, no⟩
  obtain ⟨M, of, t⟩ := Links.exists_coefs (r_pos m)
  obtain ⟨n, x, a, e, k⟩ := (S.relations ι).spans of t u m
  have int (j) {p σ} (g : S.Good p) (f : IsFrobMod p σ) : ι (M.form 0 σ ⬝ᵥ x j : ℤ_[ℓ]) = M.int (x j) 0 σ := by
    simp [(k j).1.int 0 (g.frobPow f)]
  have key (j) : PrimeMean (fun p => M.int (x j) 0 (frobOf p) * exp (-(w / 2) * log p)) 0 := by
    obtain ⟨b, c, e⟩ := (k j).2
    simp only [Pi.one_apply, mul_one] at e
    refine (Cancellation.cancels (ι := ι) of t (fun j m => ((mem _).1 m).2 j rfl) (k j).1.integral ((eventually_good S).mono fun p g σ f => ?_)).mean ?_
    · have f' := (isFrobenius_frobOf p.2).mod
      refine congrArg _ (Int.cast_injective (α := ℂ) ?_)
      rw [← int j g f, ← int j g f', e, e]
      refine Finset.sum_congr rfl fun v m => congrArg _ ?_
      simpa using (good_of_mem g (mem_parts.1 m)).frob_pow (by simpa using (isIrr_of_mem (mem_parts.1 m)).isChar.mem_classes) f f' 1
    obtain ⟨C, l⟩ := OfWeight.sum (w := w) (s := parts (⊥ : IntermediateField ℚ Qbar).fixingSubgroup (S.char ι)) (f := fun v => b v • v) fun v _ =>
      if z : b v = 0 then by simpa [z] using .zero else (ofWeight_conjugates m h (c v z).choose_spec).smul _
    refine grows_of_eventually (C := C) ?_
    filter_upwards [l, eventually_good S] with p l g
    have f := (isFrobenius_frobOf p.2).mod
    rw [← Complex.norm_intCast, ← int j g f, e]
    simpa [radius_eq_exp] using l _ f 1
  have := PrimeMean.sum .univ fun j _ => ((key j).map Complex.ofRealCLM).const_mul (a j)
  simp only [map_zero, mul_zero, Finset.sum_const_zero] at this
  refine this.congr ((eventually_good S).mono fun p g => ?_)
  have := e 0 (frobOf p)
  simp only [Pi.one_apply, one_mul, int _ g (isFrobenius_frobOf p.2).mod] at this
  simp only [this, neg_mul, exp_neg, ← radius_eq_exp, Complex.ofRealCLM_apply, Finset.sum_div]
  push_cast
  simp only [div_eq_mul_inv, mul_assoc]

theorem mean_rational (m : IsMotive ι ⊤ u) (h : OfWeight u w) :
    PrimeMean (fun p => u (frobOf p) / radius p w) (mult ⊤ u (cycloPow ι (w / 2))) := by
  rw [m.isIrr.mult_eq]
  by_cases! no : ∀ j, u ≠ cycloPow ι j
  · simpa [(no _).symm] using mean_zero m h no
  obtain ⟨j, rfl⟩ := no
  obtain rfl := h.unique (.cycloPow ι j) m.isIrr
  simp only [Int.mul_ediv_cancel_left _ two_ne_zero, ite_true, Nat.cast_one]
  refine (PrimeMean.const 1).congr ((eventually_primes_iff.2 m.eventually_good).mono fun p g => ?_)
  rw [cycloPow_frob p.2 g.ne (isFrobenius_frobOf p.2).mod, radius_two_mul]
  push_cast
  rw [div_self (zpow_ne_zero _ (mod_cast p.2.ne_zero))]

theorem mean_char [H.FiniteIndex] (c : IsChar H f) (m : ∀ u ∈ pieces H f, IsMotive ι H u) (h : OfWeight f w) :
    PrimeMean (fun p => induce H ⊤ f (frobOf p) / radius p w) (mult H (⇑(cycloPow ι (-(w / 2))) * f) (unit H)) := by
  have d := c.induce le_top
  have : ⇑(cycloPow ι (-(w / 2))) * f = f * dual (cycloPow ι (w / 2)) := by
    funext σ; simp only [Pi.mul_apply, dual, map_inv]; simp [mul_comm]
  rw [this, ← Products.mult_induce c le_top (by simpa using isIrr_hom (H := ⊤) (cycloPow ι (w / 2)))]
  have := PrimeMean.sum (parts ⊤ (induce H ⊤ f)) fun v i => (mean_rational (ι := ι) (by
    obtain ⟨u, a, b⟩ := Multiset.mem_bind.1 (c.pieces_induce le_top ▸ mem_parts.1 i)
    exact (m u a).of_induce le_top b) (h.induce.of_mem d (mem_parts.1 i))).const_mul (mult ⊤ (induce H ⊤ f) v : ℂ)
  convert this using 1
  · nth_rw 1 [← d.sum_parts]; simp [Finset.sum_div, mul_div_assoc]
  · rw [d.map_eq (fun f => (mult ⊤ f (cycloPow ι (w / 2)) : ℂ)) fun x y a b => by simp [a.mult_add b], Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]; rfl

omit [IntegerFacts] [Relations] [Cancellation ℓ] in
theorem twists_iff_eq (m' : IsMotive ι H v) (h : OfWeight u w) (h' : OfWeight v w') : Twists ι u v ↔ v = ⇑(cycloPow ι (-((w + w') / 2) + w')) * u := by
  have := m'.finiteIndex
  refine twists_iff.trans ⟨fun ⟨j, e⟩ => ?_, fun e => ⟨_, e⟩⟩
  have := h'.unique (e ▸ h.twist ι j) m'.isIrr
  rwa [show -((w + w') / 2) + w' = j by omega]

theorem mean_mul (m : IsMotive ι H u) (m' : IsMotive ι H v) (h : OfWeight u w) (h' : OfWeight v w') :
    PrimeMean (fun p => induce H ⊤ (u * conj v) (frobOf p) / radius p (w + w')) (if Twists ι u v then 1 else 0) := by
  obtain ⟨_, ⟨k, _, S, rfl, rfl⟩, i⟩ := id m'
  have d : IsMotive ι _ _ := ⟨_, S.isSystem ι, dual_mem i h'⟩
  have := mean_char (m.isChar.mul d.isChar) (fun _ => m.of_mul d) (h.mul (w' := w') (by convert h'.dual.twist ι w'; ring))
  rw [show ⇑(cycloPow ι (-((w + w') / 2))) * (u * (⇑(cycloPow ι w') * dual v)) = ⇑(cycloPow ι (-((w + w') / 2) + w')) * u * dual v by
    funext σ; simp only [Pi.mul_apply, cycloPow_apply, zpow_add₀ cyclo_ne_zero]; ring, (m.isIrr.twist _).mult_mul_dual m'.isIrr] at this
  simp only [← twists_iff_eq m' h h', Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this
  refine this.congr ((eventually_good S).mono fun p g => ?_)
  simp only [induce_apply]
  congr 2 with γ
  exact congrArg (u _ * ·) (conj_eq i h' (g.frobPow (by simpa using (isFrobenius_frobOf p.2).mod.conj γ⁻¹))).symm

theorem mean (m : IsMotive ι H u) (h : OfWeight u w) :
    PrimeMean (fun p => induce H ⊤ u (frobOf p) / radius p w) (if Twists ι (unit H) u then 1 else 0) := by
  have e : u * conj (unit H) = u := funext fun σ => by by_cases i : σ ∈ H <;> simp [i, m.isChar.eq_zero]
  have s {u v} : Twists ι u v → Twists ι v u := fun ⟨j, e⟩ => ⟨-j, funext fun σ => by simp [e, zpow_ne_zero j (cyclo_ne_zero (ι := ι) (σ := σ))]⟩
  simpa only [e, add_zero, Iff.intro (s (u := u)) s] using mean_mul m (.unit m.isOpen) h .unit

theorem mean_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {len : ℝ}
    (m : IsMotive ι H u) (m' : IsMotive ι H v) (h : OfWeight u w) (h' : OfWeight v w') (l : 0 ≤ len) :
    Tendsto (fun P => ∫ ω, u (T.galois (T.θ ω)) / radius ω.1 w * conj (v (T.galois (T.θ ω)) / radius ω.1 w') ∂Integers.window D len P) atTop
      (𝓝 (if Twists ι u v then len / H.index else 0)) := by
  have := (mean_mul m m' h h').const_mul (H.index : ℂ)⁻¹ len l
  simp only [mul_ite, smul_ite, mul_one, mul_zero, Complex.real_smul, ← div_eq_mul_inv] at this
  refine this.congr' ((Integers.eventually_primesIn ((eventually_primes_iff.2 m.eventually_good).and
    (eventually_primes_iff.2 m'.eventually_good)) len).mono fun P g => ?_)
  have k (p : Nat.Primes) (i) := Densities.integral_places T (p := p) (x := fun σ => u σ * conj (v σ)) m.isOpen
    (m.isChar.mul (m'.isChar.map conj)).mem_classes ((g p i).1.mul ((g p i).2.comp conj)).le (isFrobenius_frobOf p.2).mod
  simp only [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
  rw [integral_places]
  swap; · intro p i; dsimp only; exact (k p i).1.div_const _
  refine Finset.sum_congr rfl fun p i => ?_
  simp only [integral_div, (k p i).2, Complex.real_smul, radius_add p.2, Complex.ofReal_mul, show u * conj v = fun σ => u σ * conj (v σ) from rfl]
  ring

theorem isSystem_part (s : IsSystem ι H f) (w) : IsSystem ι H (weightPart H f w) := by
  obtain ⟨k, _, S, rfl, rfl⟩ := s
  exact isSystem_filter S _ fun _ _ _ m c h => ofWeight_conjugates m h c

theorem pureMotives (ι : ℚ_[ℓ] →+* ℂ) : PureMotives ι where
  exists_weight := by rintro _ u ⟨_, ⟨k, _, S, rfl, rfl⟩, m⟩; exact (ofWeight_of_mem m).imp fun _ h => ⟨weight_nonneg m h, h⟩
  isSystem_part := isSystem_part
  mult_dual := by rintro _ _ u w ⟨k, _, S, rfl, rfl⟩ m h; rw [mul_cyclo_zpow, mult_dual m h]
  mean := mean
  mean_mul := mean_mul
  mean_places T := mean_places T

end GaussianFoundations.SlidingFunctions.Rankin
