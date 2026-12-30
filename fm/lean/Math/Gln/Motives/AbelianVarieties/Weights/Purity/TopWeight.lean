import Gln.Motives.AbelianVarieties.Weights.Purity.ExteriorPowers
import Gln.Motives.AbelianVarieties.Weights.Purity.ConjugateBounds
import Gln.Motives.AbelianVarieties.Weights.Purity.MeanSquareBound
import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Weights.Purity
open Weights.Statement Weights.Rep Weights.Field Module Filter Polynomial

section Continuity
variable {k G V U : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  {ρ : Representation k G V} {τ : Representation k G U}

theorem isContinuous_of_basis {ι : Type} [Finite ι] (b : Basis ι k V)
    (h : ∀ i j, Continuous fun σ => b.repr (ρ σ (b i)) j) : IsContinuous ρ := fun v l => by
  have := Fintype.ofFinite ι
  have e (l : V →ₗ[k] k) (v : V) : l v = ∑ i, b.repr v i * l (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
  refine Continuous.congr ?_ fun σ => (e (l ∘ₗ ρ σ) v).symm
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (Continuous.congr ?_ fun σ => (e l _).symm)
  exact continuous_finsetSum _ fun j _ => (h i j).mul continuous_const

theorem isContinuous_tprod (h : IsContinuous ρ) (h' : IsContinuous τ) : IsContinuous (ρ.tprod τ) :=
  isContinuous_of_basis ((finBasis k V).tensorProduct (finBasis k U)) fun ⟨i, i'⟩ ⟨j, j'⟩ => by
    simpa using (h' (finBasis k U i') ((finBasis k U).coord j')).fun_mul (h (finBasis k V i) ((finBasis k V).coord j))

omit [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G] in
theorem repr_extPow {d n : ℕ} (b : Basis (Fin d) k V) (σ : G) (s t) :
    (b.exteriorPower n).repr (extPow ρ n σ (b.exteriorPower n s)) t = (Matrix.of fun i j =>
      b.coord (Set.powersetCard.ofFinEmbEquiv.symm t j) (ρ σ (b (Set.powersetCard.ofFinEmbEquiv.symm s i)))).det := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact (congrArg _ (exteriorPower.map_apply_ιMulti _ _)).trans (exteriorPower.ιMultiDual_apply_ιMulti ..)

theorem isContinuous_extPow (h : IsContinuous ρ) (n : ℕ) : IsContinuous (extPow ρ n) :=
  isContinuous_of_basis ((finBasis k V).exteriorPower n) fun s t => by
    simp only [repr_extPow]
    exact Continuous.matrix_det (continuous_matrix fun i j => by simp only [Matrix.of_apply]; exact h _ _)

end Continuity

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V} {p p₀ : ℕ} {σ : AbsoluteGaloisGroupOfRationals} {θ : ℝ}

theorem character_wedge (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (n : ℕ) (σ : AbsoluteGaloisGroupOfRationals) :
    algebraMap _ _ ((extPow ρ n).character σ) = (extPow (overClosure ρ) n).character σ := by
  classical
  let b := finBasis ℚ_[ℓ] V
  rw [Representation.character, Representation.character, LinearMap.trace_eq_matrix_trace _ (b.exteriorPower n),
    LinearMap.trace_eq_matrix_trace _ ((b.baseChange (PadicAlgCl ℓ)).exteriorPower n), Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, repr_extPow, RingHom.map_det]
  congr 1
  ext i j
  have (v : V) : overClosure ρ σ (1 ⊗ₜ v) = 1 ⊗ₜ ρ σ v := rfl
  simp [this, Algebra.smul_def]

theorem trace_frobenius_eq (hp : p.Prime) (hu : ∀ σ, IsInertia p σ → ρ σ = 1) {σ' : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p σ)
    (h' : IsFrobenius p σ') : ρ.character σ = ρ.character σ' := by
  obtain ⟨v, rfl⟩ := exists_below ℚ hp
  obtain ⟨P, hP, mem, h⟩ := h
  obtain ⟨P', hP', mem', h'⟩ := h'
  obtain ⟨g, hg⟩ := exists_smul_mem_iff v.asIdeal P P' ((liesOver_iff v P).2 mem) ((liesOver_iff v P').2 mem')
  have := hu (g⁻¹ * σ' * g * σ⁻¹) ⟨P, hP, mem, fun x => by
    have : (g⁻¹ * σ' * g * σ⁻¹) • x - (σ⁻¹ • x) ^ below v ∈ P :=
      (hg _).1 (by simpa [smul_sub, mul_smul] using h' (g • σ⁻¹ • x))
    simpa using P.sub_mem this (h (σ⁻¹ • x))⟩
  rw [← ρ.char_conj σ' g⁻¹, inv_inv, ← inv_mul_cancel_right (g⁻¹ * σ' * g) σ]
  simp only [Representation.character]
  rw [map_mul, this, one_mul]

theorem χ_frobenius (hp : p.Prime) (ne : p ≠ ℓ) (h : IsFrobenius p σ) : χ ℓ σ = p := by
  obtain ⟨v, rfl⟩ := exists_below ℚ hp
  rw [← placeNorm_rat_eq_below]
  exact χ_frobeniusAt ne ((isFrobeniusAt_rat v σ).2 h)

theorem eventually_good (h : IsGaloisRep ρ) (p₀ : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime → Good p₀ ρ p := by
  filter_upwards [h.unramified, eventually_ge_atTop p₀, eventually_ne_atTop ℓ] with p a b c hp using ⟨hp, b, c, a hp⟩

theorem densityOne_of_large {P : ℕ → Prop} (h : ∀ᶠ p : ℕ in atTop, p.Prime → P p) :
    DensityOne (fun p : Nat.Primes => p.val) fun p => P p.val :=
  densityOne_of_sq (a := 0) le_rfl le_rfl (by norm_num) (.of_norm_eventuallyLE (by simp [EventuallyLE]))
    (h.mono fun _ h hp _ => h hp)

theorem conj_of_mem {Q : ℤ[X]} (h : (ρ σ).charpoly = Q.map (Int.castRingHom _)) {z} (hz : z ∈ spec (overClosure ρ) σ) :
    Conj z fun c => aeval c Q = 0 := by
  refine conj_of_root (by rintro rfl; exact (ρ σ).charpoly_monic.ne_zero (by simpa using h)) ?_
  have := isRoot_of_mem_roots hz
  rw [charpoly_overClosure, h, Polynomial.map_map, IsRoot, eval_map] at this
  rw [aeval_def]
  exact (congrArg (eval₂ · z Q) (RingHom.ext_int _ _)).trans this

theorem smallTrace_extPow {r : ℝ} (h : SmallRoots (ρ σ) r) {n : ℕ} (hn : n ≤ finrank ℚ_[ℓ] V) :
    ∃ a : ℤ, (spec (overClosure ρ) σ).esymm n = a ∧
      |(a : ℝ)| ≤ (finrank ℚ_[ℓ] V).choose n * r ^ n := by
  obtain ⟨Q, e, hQ⟩ := h
  have mon : Q.Monic := monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (e ▸ (ρ σ).charpoly_monic)
  have deg : Q.natDegree = finrank ℚ_[ℓ] V := by rw [← (ρ σ).charpoly_natDegree, e, mon.natDegree_map]
  have deg' : (overClosure ρ σ).charpoly.natDegree = finrank ℚ_[ℓ] V := by
    rw [charpoly_overClosure, natDegree_map, LinearMap.charpoly_natDegree]
  refine ⟨(-1) ^ n * Q.coeff (finrank ℚ_[ℓ] V - n), ?_, ?_⟩
  · have := coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits (overClosure ρ σ).charpoly) (Nat.sub_le _ n)
    rw [deg', Nat.sub_sub_self hn, (LinearMap.charpoly_monic _).leadingCoeff] at this
    conv_lhs at this => rw [charpoly_overClosure, e, Polynomial.coeff_map, Polynomial.coeff_map, eq_intCast, map_intCast]
    push_cast
    rw [this, one_mul, ← mul_assoc, ← mul_pow]
    simp [spec, eigs]
  · have := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := r) (finrank ℚ_[ℓ] V - n) mon (IsAlgClosed.splits _)
      fun z hz => hQ z (mem_aroots.1 hz).2
    simpa [deg, Nat.sub_sub_self hn, Nat.choose_symm hn, mul_comm] using this

theorem exists_top (hA : MostPrimesBoundEveryPrime ℓ p₀) (hB : TheoremB ℓ) (h : IsGaloisRep ρ) (sm : MostlySmall ρ θ) :
    ∃ w : ℕ, (∀ p σ, Good p₀ ρ p → IsFrobenius p σ → SmallRoots (ρ σ) ((p : ℝ) ^ (w / 2 : ℝ))) ∧
      (w = 0 ∨ multiplicityOf (overClosure (ρ.tprod ρ)) (χPow ℓ w) ≠ 0) := by
  have bdd : BddBelow {θ | MostlySmall ρ θ} := ⟨0, fun _ h => h.1⟩
  have cl := csInf_mem_closure (s := {θ | MostlySmall ρ θ}) ⟨θ, sm⟩ bdd
  have β0 : 0 ≤ sInf {θ | MostlySmall ρ θ} := le_csInf ⟨θ, sm⟩ fun _ h => h.1
  have min (θ) (h : MostlySmall ρ θ) := csInf_le bdd h
  generalize sInf {θ | MostlySmall ρ θ} = β at cl β0 min
  have roots (p σ) (g : Good p₀ ρ p) (f : IsFrobenius p σ) : SmallRoots (ρ σ) ((p : ℝ) ^ β) := by
    obtain ⟨Q, e, -⟩ := hA V ρ θ h sm p σ g f
    refine ⟨Q, e, fun z hz => closure_minimal (t := {θ : ℝ | ‖z‖ ≤ (p : ℝ) ^ θ}) (fun θ sm => ?_)
      (isClosed_le continuous_const (Real.continuous_const_rpow (mod_cast g.1.ne_zero))) cl⟩
    obtain ⟨Q', e', h⟩ := hA V ρ θ h sm p σ g f
    exact h z (Polynomial.map_injective _ (RingHom.injective_int _) (e.symm.trans e') ▸ hz)
  have ex (p : ℕ) : ∃ a : ℤ, |(a : ℝ)| ≤ finrank ℚ_[ℓ] V * (p : ℝ) ^ β ∧
      (Good p₀ ρ p → ∀ σ, IsFrobenius p σ → ρ.character σ = a) := by
    by_cases g : Good p₀ ρ p
    · obtain ⟨σ, f⟩ := exists_isFrobenius g.1
      rcases Nat.eq_zero_or_pos (finrank ℚ_[ℓ] V) with z | pos
      · have : Subsingleton V := finrank_zero_iff.1 z
        exact ⟨0, by simp [z], fun _ σ _ => by simp [Representation.character, Subsingleton.elim (ρ σ) 0]⟩
      obtain ⟨a, e, le⟩ := smallTrace_extPow (roots p σ g f) pos
      refine ⟨a, by simpa using le, fun _ σ' f' => (algebraMap _ (PadicAlgCl ℓ)).injective ?_⟩
      rw [trace_frobenius_eq g.1 g.2.2.2 f' f, ← character_overClosure, ← tr_spec, map_intCast, ← e]
      simp [tr, Multiset.esymm, Multiset.powersetCard_one]
    · exact ⟨0, by simp; positivity, fun h => (g h).elim⟩
  choose a le eq using ex
  have can := hB _ (ρ.tprod ρ) (fun p => a p ^ 2) (2 * β)
    ⟨isContinuous_tprod h.1 h.1, h.2.mono fun p h hp σ i => by simp [h hp σ i]⟩
    ⟨by positivity, (eventually_good h p₀).mono fun p g hp σ f => (congrFun (ρ.char_tensor ρ) σ).trans (by
      simp [eq p (g hp) σ f, sq]), finrank ℚ_[ℓ] V ^ 2, fun p _ => by
      rw [mul_comm 2, Real.rpow_mul (by positivity), Real.rpow_two, ← mul_pow, Int.cast_pow, abs_pow]
      gcongr; exact le p⟩
  have key (u : ℝ) (h1 : 1 ≤ u) (h2 : 2 * β + 1 / 2 < u) 
      (h3 : (multiplicityOf (overClosure (ρ.tprod ρ)) (χPow ℓ ⌊2 * β⌋₊) : ℝ) = 0 ∨ ⌊2 * β⌋₊ + 1 ≤ u) : 1 + 2 * β ≤ u := by
    have big := isBigO_of_cancels can h2 h3
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    have := min ((t - 1) / 2) ⟨by linarith, 1, densityOne_of_sq (a := fun p => a p) (u := u) (θ := (t - 1) / 2)
      (P := fun p => ∀ σ, IsFrobenius p σ → SmallTrace (ρ σ) (1 * (p : ℝ) ^ ((t - 1) / 2)))
      (by linarith) (by linarith) (by linarith) (by simpa using big)
      ((eventually_good h p₀).mono fun p g hp le σ f => ⟨a p, eq p (g hp) σ f, by simpa using le⟩)⟩
    linarith
  rcases β0.eq_or_lt with rfl | pos
  · exact ⟨0, by simpa using roots, .inl rfl⟩
  have fl : (⌊2 * β⌋₊ : ℝ) = 2 * β := by
    have := key (max (⌊2 * β⌋₊ + 1) (2 * β + 3 / 4)) (le_max_of_le_left (by simp))
      (lt_max_of_lt_right (by linarith)) (.inr (le_max_left _ _))
    exact (Nat.floor_le (by linarith)).antisymm (by rcases le_max_iff.1 this with h | h <;> linarith)
  refine ⟨⌊2 * β⌋₊, by simpa [fl] using roots, .inr fun z => ?_⟩
  have := key (max 1 (2 * β + 3 / 4)) (le_max_left _ _) (lt_max_of_lt_right (by linarith)) (.inl (by simp [z]))
  rcases le_max_iff.1 this with h | h <;> linarith

variable (ℓ) in
def gauge (D : ℕ → Prop) : Gauge (PadicAlgCl ℓ) AbsoluteGaloisGroupOfRationals where
  Le w σ z := ∀ p : ℕ, p.Prime → D p → IsFrobenius p σ → Conj z (‖·‖ ≤ (p : ℝ) ^ (w / 2 : ℝ))
  one σ p _ _ _ := by simpa using conj_rat (k := PadicAlgCl ℓ) (q := 1) (P := (‖·‖ ≤ 1)) (by simp)
  mul hx hy p hp d f := (hx p hp d f).mul (hy p hp d f) fun a b ha hb => by
    rw [norm_mul, Int.cast_add, add_div, Real.rpow_add (mod_cast hp.pos)]; gcongr
  mono h le p hp d f := (h p hp d f).mono fun c hc =>
    hc.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast hp.pos) (by gcongr))

theorem hasTop (hA : MostPrimesBoundEveryPrime ℓ p₀) (hB : TheoremB ℓ) (h : IsGaloisRep ρ) (sm : MostlySmall ρ θ)
    (ne : spec (overClosure ρ) 1 ≠ 0) {D : ℕ → Prop} (hD : ∀ p, D p → Good p₀ ρ p) :
    (gauge ℓ D).HasTop (spec (overClosure ρ)) := by
  obtain ⟨w, roots, top⟩ := exists_top hA hB h sm
  have bd : (gauge ℓ D).Bd w (spec (overClosure ρ)) := fun σ z hz p _ d f => by
    obtain ⟨Q, e, hQ⟩ := roots p σ (hD p d) f
    exact (conj_of_mem e hz).mono (by simpa using hQ)
  refine ⟨w, bd, fun low => ?_⟩
  rcases top with rfl | top
  · refine (isSpec _).not_misses ne (low _ (isSpec _).dual fun σ =>
      Multiset.forall_mem_map_iff.2 fun z hz p _ d f => ?_)
    obtain ⟨Q, e, hQ⟩ := roots p σ (hD p d) f
    have mon : Q.Monic := monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (e ▸ (ρ σ).charpoly_monic)
    have h0 : Q.coeff 0 ≠ 0 := fun z => (isSpec (overClosure ρ)).ne_zero (σ := σ)
      ((mem_roots (LinearMap.charpoly_monic _).ne_zero).2 (by
        rw [IsRoot, ← coeff_zero_eq_eval_zero, charpoly_overClosure, e]; simp [z])) rfl
    refine (conj_of_mem e hz).inv.mono fun c hc => ?_
    have := one_le_norm_root mon h0 (by simpa using hQ) hc
    rw [norm_inv, one_le_inv_iff₀] at this
    simpa using this.2
  · have := low _ (isSpec (twist (overClosure ρ) (χHom ℓ (-w)))) fun σ z hz => by
      change z ∈ eigs (χHom ℓ (-w) σ • overClosure ρ σ) at hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (eigs_smul (χHom ℓ (-w) σ) (overClosure ρ σ) ▸ hz)
      refine (gauge ℓ D).mono ((gauge ℓ D).mul (a := -2 * w) (fun p hp d f => ?_) (bd σ y hy)) (by omega)
      rw [show χHom ℓ (-w) σ = ((p ^ (-w : ℤ) : ℚ) : PadicAlgCl ℓ) by simp [χPow, χ_frobenius hp (hD p d).2.2.1 f]]
      exact conj_rat (by simp [neg_div])
    rw [tr_spec, tr_spec, ← Representation.char_tensor, misses_iff] at this
    refine top (Eq.trans ?_ this)
    rw [← coe_χHom, ← multiplicityOf_twist (τ := (overClosure ρ).tprod (twist (overClosure ρ) (χHom ℓ (-w))))
      (χHom ℓ (-w)) fun σ => ?_]
    · congr 1; ext σ
      have : χ ℓ σ ≠ 0 := ((Group.isUnit σ).map (χ₁ ℓ)).ne_zero
      simp [χPow, this]
    · have e : (twist (overClosure ρ) (χHom ℓ (-w))).character σ = χHom ℓ (-w) σ * (overClosure ρ).character σ :=
        map_smul (LinearMap.trace _ _) _ _
      simp only [Representation.char_tensor, Pi.mul_apply, e, character_overClosure, map_mul]
      ring

theorem theoremC (hA : MostPrimesBoundEveryPrime ℓ p₀) (hB : TheoremB ℓ) : PurityOfConstituents ℓ p₀ := by
  intro V _ _ _ ρ θ h sm A B hAB
  have roots := hA V ρ θ h sm
  have card : (spec (overClosure ρ) 1).card = finrank ℚ_[ℓ] V := (card_eigs _).trans finrank_baseChange
  have mixed : Mixed (gauge ℓ (Good p₀ ρ)).Pure (spec (overClosure ρ)) := by
    refine Gauge.mixed (b := ⌈2 * θ⌉) (isSpec _) (fun n _ hn => ?_) fun σ z hz p hp g f => ?_
    · have e : spec (overClosure (extPow ρ n)) = wedge n (spec (overClosure ρ)) := funext fun σ =>
        (congrArg Polynomial.roots (charpoly_congr (fun σ => (character_overClosure _ σ).trans
          (character_wedge ρ n σ)) σ)).trans (eigs_extPow _ n σ)
      have one {σ} (h : ρ σ = 1) : extPow ρ n σ = 1 := (congrArg (exteriorPower.map n) h).trans exteriorPower.map_id
      refine e ▸ hasTop (θ := θ * n) hA hB ⟨isContinuous_extPow h.1 n, h.2.mono fun p h hp σ i => one (h hp σ i)⟩
        ⟨mul_nonneg sm.1 n.cast_nonneg, (finrank ℚ_[ℓ] V).choose n, densityOne_of_large
          (P := fun p => ∀ σ, IsFrobenius p σ → SmallTrace (extPow ρ n σ) (_ * (p : ℝ) ^ (θ * n))) ?_⟩ ?_
        fun p g => ⟨g.1, g.2.1, g.2.2.1, fun σ i => one (g.2.2.2 σ i)⟩
      · filter_upwards [eventually_good h p₀] with p g hp σ f
        obtain ⟨a, e, le⟩ := smallTrace_extPow (roots p σ (g hp) f) (card ▸ hn)
        refine ⟨a, (algebraMap _ (PadicAlgCl ℓ)).injective ((character_wedge ρ n σ).trans ?_), ?_⟩
        · rw [character_extPow, map_intCast]; exact e
        · rwa [Real.rpow_mul_natCast (by positivity)]
      · rw [e, ← Multiset.card_pos]
        simpa [wedge] using Nat.choose_pos hn
    · obtain ⟨Q, e, hQ⟩ := roots p σ g f
      exact (conj_of_mem e hz).mono fun c hc => (hQ c hc).trans
        (Real.rpow_le_rpow_of_exponent_le (mod_cast hp.pos) (by linarith [Int.le_ceil (2 * θ)]))
  obtain ⟨w, hw⟩ := mixed_iff.1 mixed A B hAB
  refine ⟨w, fun p σ g f z hz => ?_⟩
  obtain ⟨z0, h1, h2⟩ := hw σ z hz
  have := Conj.norm_eq (Real.rpow_pos_of_pos (mod_cast g.1.pos) _) z0 (h1 p g.1 g f)
    (by simpa [neg_div, Real.rpow_neg] using h2 p g.1 g f)
  exact this

end Weights.Purity
