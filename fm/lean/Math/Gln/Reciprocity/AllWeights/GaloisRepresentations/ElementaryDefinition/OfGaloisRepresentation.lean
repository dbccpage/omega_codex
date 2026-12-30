import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.EllAdicIntegers
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Lemmas

noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix Filter Topology
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

section
variable {R S : Type} [CommRing R] [CommRing S]

theorem map_monic (f : R →+* S) (x : R) (l : List R) : f (monic x l) = monic (f x) (l.map f) := by
  induction l with
  | nil => exact map_one f
  | cons c l h =>
    show f (c + x * monic x l) = f c + f x * monic (f x) (l.map f)
    rw [map_add, map_mul, h]

theorem Integral.map {A : R → Prop} {B : S → Prop} {x : R} (h : Integral A x) (f : R →+* S) (le : ∀ c, A c → B (f c)) : Integral B (f x) := by
  obtain ⟨l, mem, e⟩ := h
  refine ⟨l.map f, fun c m => ?_, by rw [← map_monic, e, map_zero]⟩
  obtain ⟨a, k, rfl⟩ := List.mem_map.1 m
  exact le a (mem a k)

theorem Integral.whole {x : R} (h : IsIntegral ℤ x) (f : R →+* S) : Integral Whole (f x) := (integral_whole _).2 (map_isIntegral_int f h)
end

variable {E Ω C : Type} [Field E] [CommRing C] {κ : E → Ω} {ℓ n : ℕ} {A : C → Prop} (Ψ : C ≃+* ℂ)

theorem IsAdic.prime' (h : IsAdic ℓ A) : ℓ.Prime :=
  Nat.prime_def.2 ⟨h.two, fun a ⟨b, e⟩ => (h.prime a b e.symm).imp_right fun k => by rw [e, k, mul_one]⟩

theorem IsAdic.exists_equiv [Fact ℓ.Prime] (h : IsAdic ℓ A) : ∃ σ : PadicAlgCl ℓ ≃+* ℂ, ∀ c, A c ↔ ∃ a, Ψ c = adic σ a := by
  have : IsDomain C := Ψ.toMulEquiv.isDomain ℂ
  have : CharZero C := Ψ.toRingHom.charZero
  obtain ⟨f, hf⟩ := exists_padicInt_hom (ℓ := ℓ) (A := A) (fun m => h.whole _ ⟨m, (int_eq m).symm⟩) h.add h.mul
    (by simpa only [nat_eq] using h.nonunit) (by simpa only [nat_eq, pow_eq, int_eq] using h.dense)
    (by simpa only [nat_eq, pow_eq] using h.separated) (by simpa only [nat_eq, pow_eq, int_eq] using h.complete)
  obtain ⟨g, hg⟩ := exists_padic_hom (Ψ.toRingHom.comp f)
  obtain ⟨σ, hσ⟩ := exists_closure_equiv g fun x => by
    obtain ⟨x, rfl⟩ := Ψ.surjective x
    refine (integral_iff g _).1 ((h.algebraic x).map Ψ.toRingHom ?_)
    rintro c ⟨m, k⟩
    obtain ⟨a, e⟩ := (hf _).1 k
    have e : (ℓ : ℂ) ^ m * Ψ c = g a := by
      rw [hg]
      show _ = Ψ (f a)
      rw [← e, pow_eq, nat_eq, map_mul, map_pow, map_natCast]
    refine ⟨a / ℓ ^ m, ?_⟩
    rw [map_div₀, map_pow, map_natCast, ← e, mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 h.prime'.ne_zero))]
    rfl
  refine ⟨σ, fun c => (hf c).trans (exists_congr fun a => ?_)⟩
  rw [show adic σ a = Ψ (f a) from (adic_apply σ a).trans ((hσ a).trans (hg a)), Ψ.injective.eq_iff]

theorem IsClosure.exists_equiv [Field Ω] (h : IsClosure κ) : ∃ Θ : Ω ≃+* AlgebraicClosure E, ∀ a, Θ (κ a) = algebraMap E _ a := by
  have : IsAlgClosed Ω := .of_exists_root _ fun p m irr => by
    obtain ⟨_ | ⟨c, l⟩, rfl, -⟩ := exists_poly m
    · exact absurd irr not_irreducible_one
    obtain ⟨x, e⟩ := h.closed c l
    exact ⟨x, (eval₂_poly (RingHom.id Ω) x (c :: l)).trans ((congrArg (monic x) (List.map_id _)).trans e)⟩
  let g : E →+* Ω := RingHom.mk' ⟨⟨κ, h.map_one⟩, h.map_mul⟩ h.map_add
  obtain ⟨σ, hσ⟩ := exists_closure_equiv g fun x => (integral_iff g x).1 (h.algebraic x)
  exact ⟨σ.symm, fun a => σ.symm_apply_eq.2 (hσ a).symm⟩

theorem IsClosure.exists_equiv' [R : CommRing Ω] (h : IsClosure κ) : ∃ Θ : Ω ≃+* AlgebraicClosure E, ∀ a, Θ (κ a) = algebraMap E _ a :=
  @IsClosure.exists_equiv E Ω _ κ (IsField.toField ⟨⟨1, 0, h.ne⟩, mul_comm, fun k => h.inv _ k⟩) h

variable [CommRing Ω] {Θ : Ω ≃+* AlgebraicClosure E} (hΘ : ∀ a, Θ (κ a) = algebraMap E _ a)
include hΘ

theorem exists_gal : ∃ gal : (Ω → Ω) → Gal(AlgebraicClosure E/E), ∀ g, Aut κ g → ∀ x, gal g (Θ x) = Θ (g x) := by
  have each (g : Ω → Ω) (h : Aut κ g) : ∃ s : Gal(AlgebraicClosure E/E), ∀ x, s (Θ x) = Θ (g x) := by
    let φ : AlgebraicClosure E →ₐ[E] AlgebraicClosure E :=
      ⟨Θ.toRingHom.comp ((RingHom.mk' ⟨⟨g, h.1.1⟩, h.1.3⟩ h.1.2).comp Θ.symm.toRingHom), fun a => by
        show Θ (g (Θ.symm _)) = _
        rw [← hΘ, Θ.symm_apply_apply, h.2]⟩
    exact ⟨.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), fun x => congrArg (fun y => Θ (g y)) (Θ.symm_apply_apply x)⟩
  choose! gal h using each
  exact ⟨gal, h⟩

variable [NumberField E]

theorem Over.exists_ideal {v : HeightOneSpectrum (𝓞 E)} {P : Ω → Prop} (h : Over κ (fun a => v.valuation E a < 1) P) :
    ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure E)), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ y, y ∈ 𝔓 ↔ P (Θ.symm y) := by
  let t : 𝓞 (AlgebraicClosure E) →+* Ω := Θ.symm.toRingHom.comp (algebraMap _ _)
  have int (y) : Integral Whole (t y) := Integral.whole (RingOfIntegers.isIntegral y) t
  let 𝔓 : Ideal (𝓞 (AlgebraicClosure E)) :=
    { carrier := {y | P (t y)}
      add_mem' := fun a b => (congrArg P (map_add t _ _)).mpr (h.add _ _ a b)
      zero_mem' := (congrArg P (map_zero t)).mpr h.zero
      smul_mem' := fun c _ b => (congrArg P (map_mul t _ _)).mpr (h.mul _ _ (int c) b) }
  refine ⟨𝔓, Ideal.isMaximal_iff.2 ⟨fun k => h.ne ((congrArg P (map_one t)).mp k), fun J x le no mem => ?_⟩, ⟨Ideal.ext fun b => ?_⟩, fun _ => .rfl⟩
  · obtain ⟨y, i, k⟩ := h.max _ (int x) no
    let z : 𝓞 (AlgebraicClosure E) := ⟨Θ y, map_isIntegral_int Θ.toRingHom ((integral_whole _).1 i)⟩
    have e : t (z * x + -1) = y * t x + -1 := by rw [map_add, map_mul, map_neg, map_one, show t z = y from Θ.symm_apply_apply y]
    have := J.sub_mem (J.mul_mem_left z mem) (le (show z * x + -1 ∈ 𝔓 from (congrArg P e).mpr k))
    rwa [show z * x - (z * x + -1) = 1 by ring] at this
  · have e : t (algebraMap (𝓞 E) _ b) = κ b := Θ.symm_apply_eq.2 (hΘ b).symm
    exact (v.valuation_lt_one_iff_mem (K := E) b).symm.trans ((h.lies b (e ▸ int _)).trans (iff_of_eq (congrArg P e.symm)))

omit hΘ in
theorem small_map {C' : Type} [CommRing C'] [TopologicalSpace C] [TopologicalSpace C'] (f : C →+* C') (cont : Continuous f) {u : C} (h : GeneralLinearForms.RamanujanBridge.Small u) :
    GeneralLinearForms.RamanujanBridge.Small (f u) := by
  rw [GeneralLinearForms.RamanujanBridge.small_iff] at h ⊢
  have := (cont.tendsto 0).comp h
  rw [map_zero] at this
  exact this.congr fun m => map_pow f u m

theorem words [TopologicalSpace C] (cont : Continuous Ψ) [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} (hA : ∀ c, A c ↔ ∃ a, Ψ c = adic σ a)
    {Sat : HeightOneSpectrum (𝓞 E) → Multiset ℂ → Prop}
    (h : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* PadicAlgCl ℓ) (w : ℕ)
      (ρ : Gal(AlgebraicClosure E/E) →* GL (Fin n) (PadicAlgCl ℓ)) (S : Finset (HeightOneSpectrum (𝓞 E))) (P : HeightOneSpectrum (𝓞 E) → K[X]),
      Continuous ρ ∧
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure E)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure E/E), ρ g = 1) ∧
        ∀ g : Gal(AlgebraicClosure E/E), (∀ x : 𝓞 (AlgebraicClosure E), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
      (∀ 𝔭 ∉ S, ∀ e : K →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      ∀ 𝔭 ∉ S, Sat 𝔭 (((P 𝔭).map (σ.toRingHom.comp j)).roots.map fun α : ℂ => α / ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ))) :
    ∃ (w d : ℕ) (β : Fin d → C) (ρ : (Ω → Ω) → Mat n C) (S : Finset (HeightOneSpectrum (𝓞 E))), (∀ i, Integral Whole (β i)) ∧ IsRep κ ρ ℓ A ∧
      ∀ v ∉ S, ∃ α : Fin n → C, Sat v (Finset.univ.val.map fun i => Ψ (α i)) ∧
        AtPlace κ ρ β (fun a => v.valuation E a < 1) (Ideal.absNorm v.asIdeal) (Ψ.symm (√(Ideal.absNorm v.asIdeal) : ℝ) ^ w)
          fun i => Ψ.symm (√(Ideal.absNorm v.asIdeal) : ℝ) ^ w * α i := by
  obtain ⟨K, _, _, j, w, ρ, S, P, contρ, good, int, pure, sat⟩ := h
  obtain ⟨gal, hgal⟩ := exists_gal hΘ
  obtain ⟨d, b, hb, span⟩ := exists_span K
  let μ : PadicAlgCl ℓ →+* C := Ψ.symm.toRingHom.comp σ.toRingHom
  have ext {s t : Gal(AlgebraicClosure E/E)} (e : ∀ x, s (Θ x) = t (Θ x)) : s = t := AlgEquiv.ext (Θ.surjective.forall.2 e)
  have one {g : Ω → Ω} (e : ρ (gal g) = 1) : (ρ (gal g)).val.map μ = diagonalMatrix fun _ => 1 := by
    rw [e]; exact Matrix.map_one _ (map_zero μ) (map_one μ)
  have act (g) (hg : Aut κ g) (y : 𝓞 (AlgebraicClosure E)) : Θ.symm (gal g • y : 𝓞 (AlgebraicClosure E)) = g (Θ.symm y) :=
    Θ.symm_apply_eq.2 ((congrArg (gal g) (Θ.apply_symm_apply _).symm).trans (hgal g hg _))
  have whole (y : 𝓞 (AlgebraicClosure E)) : Integral Whole (Θ.symm y) := Integral.whole y.2 Θ.symm.toRingHom
  refine ⟨w, d, fun i => μ.comp j (b i), fun g => (ρ (gal g)).val.map μ, S, fun i => Integral.whole (hb i) _,
    ⟨one ?_, fun g k hg hk => ?_, fun m => ?_⟩, fun v hv => ?_⟩
  · rw [ext (t := 1) (hgal _ ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩), map_one]
  · have both : Aut κ fun x => g (k x) := ⟨⟨(congrArg g hk.1.1).trans hg.1.1, fun x y => (congrArg g (hk.1.2 x y)).trans (hg.1.2 _ _),
      fun x y => (congrArg g (hk.1.3 x y)).trans (hg.1.3 _ _)⟩, fun a => (congrArg g (hk.2 a)).trans (hg.2 a)⟩
    have e : gal (fun x => g (k x)) = gal g * gal k := ext fun x => by rw [hgal _ both, AlgEquiv.mul_apply, hgal k hk, hgal g hg]
    refine .trans ?_ (mul_eq _ _).symm
    show (ρ (gal fun x => g (k x))).val.map μ = _
    rw [e, map_mul, Units.val_mul, Matrix.map_mul]
  · obtain ⟨l, hl⟩ := exists_fixing contρ m
    refine ⟨l.map Θ.symm, fun g hg fix a c => ?_⟩
    obtain ⟨y, i, e⟩ := hl (gal g) (fun x mem => by
      have := hgal g hg (Θ.symm x)
      rwa [fix _ (List.mem_map_of_mem mem), Θ.apply_symm_apply] at this) a c
    refine ⟨μ y, ((integral_iff (algebraMap ℤ_[ℓ] _) y).2 i).map μ ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (hA _).2 ⟨z, Ψ.apply_symm_apply _⟩
    · show μ ((ρ (gal g)).val a c) = _
      rw [e, map_add, map_mul, map_pow, map_natCast, pow_eq, nat_eq]
      exact congrArg (· + _) (congrFun₂ (Matrix.map_one μ (map_zero μ) (map_one μ)) a c)
  have size : (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2) = √(Ideal.absNorm v.asIdeal) ^ w := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
  have pos : (0 : ℝ) < √(Ideal.absNorm v.asIdeal) ^ w :=
    pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)))) w
  have pure := pure v hv
  have sat := sat v hv
  rw [size] at pure sat
  rw [← map_pow, ← Complex.ofReal_pow]
  generalize √(Ideal.absNorm v.asIdeal) ^ w = r at pos pure sat
  have ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pos.ne'
  obtain ⟨mo, deg⟩ : (P v).Monic ∧ (P v).natDegree = n := by
    obtain ⟨𝔓, g, max, lies, frob⟩ := exists_frobenius v
    have e := (good v hv 𝔓 max lies).2 g frob
    exact ⟨monic_of_injective j.injective (e ▸ Matrix.charpoly_monic _),
      (natDegree_map j).symm.trans (e ▸ (Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin n))⟩
  have card := IsAlgClosed.card_roots_eq_natDegree (p := (P v).map (σ.toRingHom.comp j))
  obtain ⟨γ, hγ⟩ := exists_fn (card.trans ((natDegree_map _).trans deg))
  have scaled (i) : Ψ.symm r * Ψ.symm (γ i / r) = Ψ.symm (γ i) := by rw [← map_mul, mul_div_cancel₀ _ ne]
  have value (x : C) : (P v).eval₂ (μ.comp j) x = prod fun i => x + -(Ψ.symm r * Ψ.symm (γ i / r)) := Ψ.injective <| by
    have e := congrArg (eval (Ψ x)) (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (mo.map (σ.toRingHom.comp j)) card)
    rw [hγ, eval_map, eval_multiset_prod, Multiset.map_map, Multiset.map_map] at e
    refine (hom_eval₂ (P v) _ Ψ.toRingHom x).trans ?_
    rw [show Ψ.toRingHom.comp (μ.comp j) = σ.toRingHom.comp j from RingHom.ext fun _ => Ψ.apply_symm_apply _, GeneralLinearForms.AdelicTransferComparison.prod_eq, _root_.map_prod]
    refine e.symm.trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [scaled, map_add, map_neg, Ψ.apply_symm_apply]
    simp [sub_eq_add_neg]
  refine ⟨fun i => Ψ.symm (γ i / r), ?_, fun Q g o hg k => ?_, fun Q g g' o hg hg' inv k x => ?_, ?_, fun i => ?_⟩
  · rw [hγ, Multiset.map_map] at sat
    simp only [RingEquiv.apply_symm_apply]
    exact sat
  · obtain ⟨𝔓, max, lies, mem⟩ := o.exists_ideal hΘ
    refine one ((good v hv 𝔓 max lies).1 _ fun y => (mem _).2 ?_)
    have := k _ (whole y)
    rwa [← act g hg, ← sub_eq_add_neg, ← map_sub] at this
  · obtain ⟨𝔓, max, lies, mem⟩ := o.exists_ideal hΘ
    have e := (good v hv 𝔓 max lies).2 (gal g) fun y => (mem _).2 (by
      have := k _ (whole y)
      rwa [← act g hg, pow_eq, ← map_pow, ← sub_eq_add_neg, ← map_sub] at this)
    rw [← show gal g' = (gal g)⁻¹ from eq_inv_of_mul_eq_one_right (ext fun x => by rw [AlgEquiv.mul_apply, hgal g' hg', hgal g hg, inv]; rfl)] at e
    refine (det_charpoly ((ρ (gal g')).val.map μ) x).trans ?_
    rw [Matrix.charpoly_map, e, Polynomial.map_map, eval_map, value]
  · obtain ⟨l, e, -⟩ := exists_poly mo
    refine ⟨l.map (μ.comp j), fun c m => ?_, fun x => by rw [← eval₂_poly, e, value]⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 m
    obtain ⟨M, k, e⟩ := span a
    refine ⟨M, k, fun i => by rw [Nat.zero_mul]; exact Nat.zero_le _, ?_⟩
    have e := congrArg (μ.comp j) e
    rw [map_mul, map_natCast, map_sum] at e
    rw [nat_eq, comb_eq, e]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_intCast]
  · obtain ⟨Q, m, root, all⟩ := exists_weil mo (int v hv) pure _ (hγ ▸ Multiset.mem_map_of_mem γ (Finset.mem_univ_val i))
    obtain ⟨l, rfl, -⟩ := exists_poly m
    have move (x : C) : Ψ (monic x (l.map (algebraMap ℤ C))) = (poly l).eval₂ (algebraMap ℤ ℂ) (Ψ x) := by
      rw [← eval₂_poly, Subsingleton.elim (algebraMap ℤ ℂ) (Ψ.toRingHom.comp (algebraMap ℤ C))]
      exact hom_eval₂ _ _ Ψ.toRingHom x
    refine ⟨l.map (algebraMap ℤ C), fun c k => (List.mem_map.1 k).imp fun a k => k.2.symm.trans (int_eq a).symm, Ψ.injective ?_, fun δ k => ?_⟩
    · rw [move, scaled, Ψ.apply_symm_apply, root, map_zero]
    have unit := (norm_eq_one_iff (Ψ δ / r)).2 (by
      rw [norm_div, all _ ((move δ).symm.trans ((congrArg Ψ k).trans (map_zero Ψ))), Complex.norm_real, Real.norm_of_nonneg pos.le, div_self pos.ne'])
    refine ⟨Ψ.symm (Ψ δ / r), by rw [← map_mul, mul_div_cancel₀ _ ne, Ψ.symm_apply_apply], fun s => unit.1 ?_,
      fun u e s => unit.2 (Ψ u) ?_ (small_map Ψ.toRingHom cont s)⟩
    · exact Ψ.apply_symm_apply (Ψ δ / r) ▸ small_map Ψ.toRingHom cont s
    · have := congrArg Ψ e
      rwa [map_mul, Ψ.apply_symm_apply, map_one] at this

end ReciprocityAllWeights.RankinSelbergTransfers
