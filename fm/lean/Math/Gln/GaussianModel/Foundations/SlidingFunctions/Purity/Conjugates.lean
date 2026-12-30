import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Weight

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ j : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : System k ℓ} {σ : GalQ} {z : ℂ}
  {f u v : GalQ → ℂ} {H : Subgroup GalQ} {w : ℤ} {τ : ℂ ≃+* ℂ} [Calculus]

omit [Calculus] in
open Polynomial Matrix in
theorem eigen_dual (c : IsChar H u) (i : σ ∈ H) : eigen (dual u) σ = (eigen u σ).map (·⁻¹) := by
  have ne {z} (e : z ∈ eigen u σ) := (c.mem_eigen_dual i e).1
  rw [eigen_congr (u := dual u) (v := u) (τ := σ⁻¹) fun j => by rw [inv_pow, dual]]
  obtain ⟨n, ρ, rfl⟩ := c
  lift σ to H using i
  simp only [← H.coe_inv, eigen_char] at ne ⊢
  have inv : ρ σ⁻¹ * ρ σ = 1 := by simp [← map_mul]
  rw [← roots_multiset_prod_X_sub_C (Multiset.map ..)]
  refine congrArg _ (eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun x (h : x ≠ 0) => ?_))
  refine mul_right_cancel₀ (det_ne_zero_of_left_inverse inv) ?_
  have : (scalar _ x - ρ σ⁻¹) * ρ σ = -x • (scalar _ x⁻¹ - ρ σ) := by
    simp [sub_mul, inv, ← smul_one_eq_diagonal, smul_sub, h, neg_add_eq_sub]
  have card : (-x) ^ Fintype.card (Fin n) = ((ρ σ).charpoly.roots.map fun _ => -x).prod := by simp [IsAlgClosed.card_roots_eq_natDegree]
  rw [eval_charpoly, ← det_mul, this, det_smul, ← eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (charpoly_monic _), card,
    det_eq_prod_roots_charpoly, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  conv_rhs => rhs; rw [← Multiset.map_id (roots _)]
  simp only [← Multiset.prod_map_mul]
  exact congrArg _ (Multiset.map_congr rfl fun z e => by have := ne e; simp; field_simp; ring)

theorem exists_linear (i : IsIrr H u) : ∃ Λ : (GalQ → ℂ) →ₗ[ℂ] ℂ, ∀ f, IsChar H f → Λ f = mult H f u := by
  obtain ⟨g, e⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 (Characters.independent H))
  refine ⟨Finsupp.lapply ⟨u, i⟩ ∘ₗ g, fun f c => ?_⟩
  rw [c.map_eq _ fun x y _ _ => map_add _ x y, c.map_eq (fun f => (mult H f u : ℂ)) fun x y a b => by simp [a.mult_add b]]
  refine congrArg _ (Multiset.map_congr rfl fun v m => ?_)
  have : g v = .single ⟨v, isIrr_of_mem m⟩ 1 := by simpa using LinearMap.congr_fun e (.single ⟨v, isIrr_of_mem m⟩ 1)
  simp [this, (isIrr_of_mem m).mult_eq, Finsupp.single_apply, eq_comm]

theorem good_of_mem (g : S.Good p) (m : u ∈ pieces k.fixingSubgroup (S.char ι)) : IsGood ℓ u p := (g.isGood ι).of_mem (S.isChar ι) m

theorem exists_pow (U : Motive S ι) {𝔭 σ} (g : S.GoodAt 𝔭) (h : IsFrobAt 𝔭 σ) : ∃ (p : ℕ) (F : GalQ) (j : ℕ), S.Good p ∧ IsFrobMod p F ∧
    F ^ j ∈ k.fixingSubgroup ∧ (U.ρ σ).charpoly.roots = eigen U.char (F ^ j) ∧ normOf 𝔭 = p ^ j := by
  have g := System.goodAt_iff.1 g
  obtain ⟨F, s, i⟩ := Ideals.isFrobAt_exists_pow h g.inertia_le
  exact ⟨_, F, _, g, s.isFrobenius.mod, s.pow_mem.2 dvd_rfl, (eigen_char U.ρ σ).symm.trans (eigen_congr ((good_of_mem g U.char_mem).apply_pow i)),
    Ideals.normOf_eq 𝔭⟩

variable [IntegerFacts] [Relations] [Cancellation ℓ]

section
variable (m : u ∈ pieces k.fixingSubgroup (S.char ι))
include m

theorem ofWeight_of_mem : ∃ w, OfWeight u w := (pure m).imp fun _ h =>
  (isIrr_of_mem m).isChar.ofWeight_iff.2 <| (eventually_good S).mono fun p g σ j f i z e => h p σ j g f i z e 1

variable (h : OfWeight u w)
include h

theorem norm_map_eigen (g : S.Good p) (f : IsFrobMod p σ) (i : σ ^ j ∈ k.fixingSubgroup) (e : z ∈ eigen u (σ ^ j)) (τ : ℂ ≃+* ℂ) :
    ‖τ z‖ = radius p w ^ j := by
  obtain ⟨w', t⟩ := pure m
  rw [t p σ j g f i z e, h.unique (w' := w') _ (isIrr_of_mem m)]
  exact (isIrr_of_mem m).isChar.ofWeight_iff.2 <| (eventually_good S).mono fun p g σ j f i z e => t p σ j g f i z e 1

theorem conj_map_eigen (g : S.Good p) (f : IsFrobMod p σ) (i : σ ^ j ∈ k.fixingSubgroup) (e : z ∈ eigen u (σ ^ j)) (τ : ℂ ≃+* ℂ) :
    conj (τ z) = τ (cycloPow ι w (σ ^ j) * z⁻¹) := by
  have n : τ z ≠ 0 := by simpa using ((isIrr_of_mem m).isChar.mem_eigen_dual i e).1
  rw [map_mul, map_inv₀, eq_mul_inv_iff_mul_eq₀ n, Complex.conj_mul', norm_map_eigen m h g f i e, map_pow, cycloPow_frob g.prime g.ne f,
    ← Complex.ofReal_pow, pow_right_comm, radius_sq]
  simp

theorem conj_map (f : S.FrobPow σ) (τ : ℂ ≃+* ℂ) : conj (τ (u σ)) = τ ((⇑(cycloPow ι w) * dual u) σ) := by
  obtain ⟨p, F, j, g, f, e⟩ := f
  have a := (good_of_mem g m).apply_pow e 1
  have b := (((Operations.isGood_cyclo (ι := ι) g.prime g.ne).comp (· ^ w)).mul (good_of_mem g m).dual).apply_pow e 1
  simp only [pow_one] at a b
  rw [a, show (⇑(cycloPow ι w) * dual u) σ = cycloPow ι w (F ^ j) * dual u (F ^ j) from b]
  have c := (isIrr_of_mem m).isChar
  by_cases i : F ^ j ∈ k.fixingSubgroup
  swap; · simp [c.eq_zero i, c.dual.eq_zero i]
  rw [← c.sum_eigen i, ← c.dual.sum_eigen i, eigen_dual c i, ← Multiset.sum_map_mul_left]
  simp only [map_multiset_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun z e => conj_map_eigen m h g f i e τ)

theorem conj_eq (f : S.FrobPow σ) : conj (u σ) = (⇑(cycloPow ι w) * dual u) σ := conj_map m h f 1

theorem weight_nonneg : 0 ≤ w := by
  obtain ⟨p, g⟩ := (eventually_good S).exists
  obtain ⟨j, pos, -, i⟩ := k.fixingSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (frobOf p)
  obtain ⟨z, e⟩ := Multiset.card_pos_iff_exists_mem.1 ((isIrr_of_mem m).isChar.card_eigen i ▸ (isIrr_of_mem m).dim_pos)
  have f := (isFrobenius_frobOf p.2).mod
  have int := isIntegral_eigen g f i (mem_eigen (S.isChar ι) m i e)
  have := (int.map (starRingEnd ℂ).toIntAlgHom).mul int
  rw [RingHom.toIntAlgHom_apply, Complex.conj_mul', show ‖z‖ = _ from norm_map_eigen m h g f i e 1, ← Complex.ofReal_pow, pow_right_comm,
    radius_sq] at this
  obtain ⟨a, e⟩ := this.exists_int_iff_exists_rat.1 ⟨((p : ℚ) ^ w) ^ j, by simp⟩
  replace e : ((p : ℝ) ^ w) ^ j = a := Complex.ofReal_injective e
  have pp := Integers.prime_pos p
  by_contra! neg
  have : (0 : ℝ) < a ∧ (a : ℝ) < 1 := e ▸ ⟨by positivity, pow_lt_one₀ (by positivity) (zpow_lt_one_of_neg₀ (mod_cast p.2.one_lt) neg) pos.ne'⟩
  norm_cast at this
  omega

theorem mult_dual : mult k.fixingSubgroup (S.char ι) (⇑(cycloPow ι w) * dual u) = mult k.fixingSubgroup (S.char ι) u := by
  obtain ⟨v, c⟩ := (S.relations ι).conjugates starRingAut u m
  have adic {u} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) := IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (weight_nonneg m h)
  obtain ⟨a, b⟩ := eq_of_traces S ((isIrr_of_mem m).dual.twist (cycloPow ι n)) (isIrr_of_mem c.mem)
    (mul_mem (pow_mem (Operations.cyclo (ι := ι)).mem_adic n) (comp_mem_adic (adic m) continuous_inv)) (adic c.mem) (mult_pos.2 m)
    fun σ f => conj_eq m h f ▸ c.eq f
  rw [a, b]

theorem dual_mem : ⇑(cycloPow ι w) * dual u ∈ pieces k.fixingSubgroup (S.char ι) := mult_pos.1 (mult_dual m h ▸ mult_pos.2 m)

theorem ofWeight_conjugates (c : S.Conjugates ι τ u v) : OfWeight v w :=
  (isIrr_of_mem c.mem).isChar.ofWeight_iff.2 <| (eventually_good S).mono fun _ g _ j f i => τ.surjective.forall.2 fun z e =>
    norm_map_eigen m h g f i (((S.relations ι).eigen z m c ((g.frobPow f).pow j) i).1 e) τ

end

theorem exists_moved {Λ : (GalQ → ℂ) →ₗ[ℂ] ℂ} (h : ∀ f, IsChar k.fixingSubgroup f → Λ f = mult k.fixingSubgroup f (⇑(cycloPow ι w) * unit k.fixingSubgroup))
    (τ : ℂ ≃+* ℂ) (c : IsChar k.fixingSubgroup f) (l : pieces k.fixingSubgroup f ⊆ pieces k.fixingSubgroup (S.char ι)) :
    ∃ y ∈ adic ι, Λ y = Λ f ∧ ∀ σ, S.FrobPow σ → τ (f σ) = y σ := by
  rw [← c.sum_pieces]
  refine Multiset.sum_induction (fun f : GalQ → ℂ => ∃ y ∈ adic ι, Λ y = Λ f ∧ ∀ σ, S.FrobPow σ → τ (f σ) = y σ) _
    (fun f f' ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨_, add_mem a a', by simp [b, b'], fun σ f => by simp [e σ f, e' σ f]⟩) ⟨0, by simp⟩ fun u m => ?_
  have m := l m
  by_cases e : u = ⇑(cycloPow ι w) * unit k.fixingSubgroup
  · refine ⟨u, IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩, rfl, fun σ ⟨p, F, j, g, f, i⟩ => ?_⟩
    rw [eq_of_mem_kernel ((good_of_mem g m).le i), e, Pi.mul_apply, map_pow, cycloPow_frob g.prime g.ne f, unit_apply]
    split_ifs <;> simp
  obtain ⟨v, c⟩ := (S.relations ι).conjugates τ u m
  have e' : v ≠ ⇑(cycloPow ι w) * unit k.fixingSubgroup := fun x => e <| by
    rw [← mul_cyclo_zpow] at x ⊢; exact (S.relations ι).power w m (x ▸ c)
  refine ⟨(mult k.fixingSubgroup (S.char ι) v / mult k.fixingSubgroup (S.char ι) u : ℂ) • v,
    Subalgebra.smul_mem _ (IsMotive.mem_adic ⟨_, S.isSystem ι, c.mem⟩) _, ?_, fun σ f => ?_⟩
  · simp [h _ (isIrr_of_mem m).isChar, h _ (isIrr_of_mem c.mem).isChar, (isIrr_of_mem m).mult_eq, (isIrr_of_mem c.mem).mult_eq, Ne.symm e, e'.symm]
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← c.eq f, mul_div_cancel_left₀ _ (mod_cast (mult_pos.2 m).ne')]

theorem mult_conjugates (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (c : S.Conjugates ι τ u v) :
    mult k.fixingSubgroup (S.char ι) u = mult k.fixingSubgroup (S.char ι) v := by
  obtain ⟨w, h⟩ := ofWeight_of_mem m
  have h' := ofWeight_conjugates m h c
  obtain ⟨Λ, hΛ⟩ := exists_linear ((isIrr_unit (H := k.fixingSubgroup)).twist (cycloPow ι w))
  have one {u} (i : IsIrr k.fixingSubgroup u) : Λ (u * (⇑(cycloPow ι w) * dual u)) = 1 := by
    rw [mul_left_comm, hΛ _ ((i.isChar.mul i.isChar.dual).twist _), (i.isChar.mul i.isChar.dual).mult_twist, i.mult_mul_dual i]; simp
  obtain ⟨S', e⟩ := ((S.isSystem ι).mul (S.isSystem ι)).exists_system rfl
  obtain ⟨y, a, b, t⟩ := exists_moved (S := S') hΛ τ ((isIrr_of_mem m).isChar.mul (isIrr_of_mem (dual_mem m h)).isChar) fun x i => by
    rw [e, (S.isChar ι).pieces_mul (S.isChar ι)]; exact Multiset.mem_bind.2 ⟨_, m, Multiset.mem_bind.2 ⟨_, dual_mem m h, i⟩⟩
  have : mult k.fixingSubgroup (S.char ι) u ^ 2 • y = mult k.fixingSubgroup (S.char ι) v ^ 2 • (v * (⇑(cycloPow ι w) * dual v)) := by
    refine eq_of_adic (nsmul_mem a _) (nsmul_mem (mul_mem (IsMotive.mem_adic ⟨_, S.isSystem ι, c.mem⟩)
      (IsMotive.mem_adic ⟨_, S.isSystem ι, dual_mem c.mem h'⟩)) _) ?_
    filter_upwards [usual_of_cofinite (eventually_good S), usual_of_cofinite (eventually_good S')] with p g g' σ f
    have F := g.frobPow f.mod
    have := congrArg (fun z => z * conj z) (c.eq F)
    simp only [map_mul, map_natCast, conj_map m h F, conj_eq c.mem h' F] at this
    simp only [Pi.smul_apply, ← t σ (g'.frobPow f.mod), Pi.mul_apply u, Pi.mul_apply v, map_mul, nsmul_eq_mul, Nat.cast_pow]
    linear_combination this
  have := congrArg Λ this
  rw [map_nsmul, map_nsmul, b, one (isIrr_of_mem m), one (isIrr_of_mem c.mem), nsmul_one, nsmul_one] at this
  exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective this)

theorem hasWeight {U : Motive S ι} (h : OfWeight U.char w) : U.HasWeight w := fun 𝔭 σ g f z e => by
  obtain ⟨p, F, j, g, f, i, r, n⟩ := exists_pow U g f
  rw [n, Nat.cast_pow, ← Real.rpow_pow_comm p.cast_nonneg]
  exact norm_map_eigen U.char_mem h g f i (r ▸ e) 1

theorem hasWeight_iff {U : Motive S ι} : U.HasWeight w ↔ OfWeight U.char w := by
  refine ⟨fun h => ?_, hasWeight⟩
  obtain ⟨w', h'⟩ := ofWeight_of_mem U.char_mem
  obtain ⟨p, g⟩ := (eventually_good S).exists
  obtain ⟨𝔭, e, -⟩ := Ideals.exists_selects (k := k) p.2 (isFrobenius_frobOf p.2) g.inertia_le
  have g : S.GoodAt (𝔭 1) := System.goodAt_iff.2 ((e _).2 ⟨1, rfl⟩ ▸ g)
  have f : IsFrobAt (𝔭 1) (frobAt (𝔭 1)) := @Ideals.isFrobAt_frobAt k ‹_› _ _
  obtain ⟨z, m⟩ := Multiset.card_pos_iff_exists_mem.1 (U.isMotive.isChar.card_eigen (frobAt (𝔭 1)).2 ▸ U.isMotive.isIrr.dim_pos)
  rw [eigen_char] at m
  have one : (1 : ℝ) < normOf (𝔭 1) := by
    rw [Ideals.normOf_eq]; exact_mod_cast one_lt_pow₀ (Ideals.prime_primeOf _).one_lt (Ideals.degOf_pos _).ne'
  have := (Real.rpow_right_inj (by positivity) one.ne').1 ((h _ _ g f z m).symm.trans (hasWeight h' _ _ g f z m))
  rwa [show w = w' by simpa using this]

end Rankin

open GaussianFoundations.Motives Systems Rankin
variable [Calculus] [IntegerFacts] [Relations] [∀ (ℓ : ℕ) [Fact ℓ.Prime], Cancellation ℓ]

theorem Rankin.purity : Purity := fun k _ ℓ _ S ι U => by
  obtain ⟨w, h⟩ := ofWeight_of_mem U.char_mem
  refine ⟨w, hasWeight h, fun 𝔭 σ g f z e => ?_⟩
  obtain ⟨p, F, j, g, f, i, r, -⟩ := exists_pow U g f
  rw [r] at e
  refine ⟨isIntegral_eigen g f i (mem_eigen (S.isChar ι) U.char_mem i e), fun z' m => ?_⟩
  obtain ⟨τ, rfl⟩ := Relations.exists_automorphism_root m
  exact (norm_map_eigen U.char_mem h g f i e τ).trans (norm_map_eigen U.char_mem h g f i e 1).symm

theorem Rankin.traceFields : TraceFields := fun k _ ℓ _ S ι U => by
  obtain ⟨E, n, h⟩ := (S.relations ι).field
  refine ⟨E, n, fun 𝔭 σ g f => by simpa using h _ U.char_mem _ ((S.relations ι).frobPow g f), fun φ => ?_⟩
  obtain ⟨τ, e⟩ := Relations.exists_automorphism φ
  obtain ⟨v, c⟩ := (S.relations ι).conjugates τ _ U.char_mem
  obtain ⟨U', rfl⟩ := Links.mem_pieces.1 c.mem
  refine ⟨U', fun 𝔭 σ g f t x => ?_⟩
  simpa [mult_conjugates U.char_mem c, (mult_pos.2 c.mem).ne', ← x, e] using c.eq ((S.relations ι).frobPow g f)

end GaussianFoundations.SlidingFunctions
