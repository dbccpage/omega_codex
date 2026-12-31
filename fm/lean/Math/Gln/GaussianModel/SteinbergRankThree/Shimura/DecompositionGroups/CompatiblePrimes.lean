import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import Mathlib.NumberTheory.Padics.Complex

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations GaussianFoundations.Motives NumberField IntermediateField
open GaussianFoundations.Ideles (Place)
open NumberField.RingOfIntegers (mapRingHom)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

theorem numberField_adjoin (s : Set Qbar) [Finite s] : NumberField (adjoin ℚ s) :=
  { to_finiteDimensional := by convert finiteDimensional_adjoin (K := ℚ) (S := s) fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isIntegral.isIntegral x }

attribute [local instance] numberField_adjoin

theorem exists_pair (x y : 𝓞 Qbar) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* Qbar) (a b : _), mapRingHom i a = x ∧ mapRingHom i b = y :=
  let E := adjoin ℚ {x.1, y.1}
  have int {z : 𝓞 Qbar} (m : z.1 ∈ E) : IsIntegral ℤ (⟨z.1, m⟩ : E) := (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom Subtype.val_injective).1 z.2
  ⟨E, _, inferInstance, E.val.toRingHom, ⟨_, int (z := x) (subset_adjoin _ _ (.inl rfl))⟩, ⟨_, int (z := y) (subset_adjoin _ _ (.inr rfl))⟩, rfl, rfl⟩

theorem exists_least (x : 𝓞 Qbar) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (k : K →+* Qbar) (b : 𝓞 K),
    ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) (a), mapRingHom i a = x → ∃ f : K →+* F, i.comp f = k ∧ mapRingHom f b = a := by
  let E := adjoin ℚ {x.1}
  refine ⟨E, _, inferInstance, E.val.toRingHom,
    ⟨⟨x.1, subset_adjoin _ _ rfl⟩, (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom Subtype.val_injective).1 x.2⟩, fun i a e => ?_⟩
  have le : E ≤ i.fieldRange.toIntermediateField fun q => by simp := adjoin_simple_le_iff.2 ⟨a, congrArg Subtype.val e⟩
  let f := i.rangeRestrictFieldEquiv.symm.toRingHom.comp (E.val.toRingHom.codRestrict i.fieldRange fun y => le y.2)
  have k y : i (f y) = y := i.rangeRestrictFieldEquiv_apply_symm_apply _
  exact ⟨f, RingHom.ext k, Subtype.ext (i.injective ((k _).trans (congrArg Subtype.val e).symm))⟩

omit [NumberField F] in
theorem norm_le_one (e : F →+* PadicAlgCl p) (a : 𝓞 F) : ‖e a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).isIntegral_iff_v_le_one.1 (a.2.map e.toIntAlgHom).tower_top

theorem exists_emb_of_prime (𝔓 : Ideal (𝓞 Qbar)) [𝔓.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔓) : ∃ e : Qbar →+* PadicAlgCl p, ∀ a, a ∈ 𝔓 ↔ ‖e a‖ < 1 := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Qbar →+* PadicAlgCl p := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := PadicAlgCl p)).toRingHom
  let 𝔔 : Ideal (𝓞 Qbar) :=
    { carrier := {a | ‖e a‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} h k => by simpa using (IsUltrametricDist.norm_add_le_max (e a) (e b)).trans_lt (max_lt h k)
      smul_mem' := fun a b h => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one e a)).trans_lt h }
  have mem a : a ∈ 𝔔 ↔ ‖e a‖ < 1 := .rfl
  have : 𝔔.IsPrime := ⟨by simp [Ideal.eq_top_iff_one, mem], fun {a b} h => by
    contrapose! h; simp only [mem, not_lt] at h ⊢; simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  obtain ⟨g, rfl⟩ := Arithmetic.exists_smul_prime hp.out (𝔭 := 𝔔) ((mem _).2 (by
    simpa only [map_natCast] using (norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one)) m
  exact ⟨e.comp (g⁻¹ : GalQ), fun a => Ideal.mem_pointwise_smul_iff_inv_smul_mem⟩

theorem exists_emb (v : ∀ {F : Type} [Field F] [NumberField F], (F →+* Qbar) → Place F) (m : (p : 𝓞 ℚ) ∈ (v (Rat.castHom _)).asIdeal)
    (h : ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] (i : F →+* Qbar) (f : K →+* F), v (i.comp f) = primeUnder f (v i)) :
    ∃ e : Qbar →+* PadicAlgCl p, ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) (a), a ∈ (v i).asIdeal ↔ ‖e (i a)‖ < 1 := by
  have (x : 𝓞 Qbar) : ∃ P, ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) (a), mapRingHom i a = x → (P ↔ a ∈ (v i).asIdeal) := by
    obtain ⟨K, _, _, k, b, least⟩ := exists_least x
    refine ⟨b ∈ (v k).asIdeal, fun i a e => ?_⟩
    obtain ⟨f, rfl, rfl⟩ := least i a e
    rw [h]; rfl
  choose P k using this
  replace k {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) (a) := k _ i a rfl
  let 𝔓 : Ideal (𝓞 Qbar) :=
    { carrier := {x | P x}
      zero_mem' := by simpa using k (Rat.castHom _) 0
      add_mem' := fun {x y} => by
        obtain ⟨F, _, _, i, a, b, rfl, rfl⟩ := exists_pair x y
        simpa only [Set.mem_ofPred_eq, ← map_add, k] using add_mem
      smul_mem' := fun x y => by
        obtain ⟨F, _, _, i, a, b, rfl, rfl⟩ := exists_pair x y
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, ← map_mul, k] using Ideal.mul_mem_left _ a }
  have mem a : a ∈ 𝔓 ↔ P a := .rfl
  have : 𝔓.IsPrime := ⟨fun e => (v (Rat.castHom _)).isPrime.one_notMem ((k ..).1 ((mem _).1 (e ▸ trivial))), fun {x y} => by
    obtain ⟨F, _, _, i, a, b, rfl, rfl⟩ := exists_pair x y
    simpa only [mem, ← map_mul, k] using (v i).isPrime.mem_or_mem⟩
  obtain ⟨e, l⟩ := exists_emb_of_prime (p := p) 𝔓 (by simpa only [map_natCast, mem] using (k ..).2 m)
  exact ⟨e, fun i a => (k i a).symm.trans (l _)⟩

theorem emb_unique (j : F →+* ℚ_[p]) (e : F →+* PadicAlgCl p) (h : ∀ a, a ∈ (padicPlace j).asIdeal ↔ ‖e a‖ < 1) (a) : e a = algebraMap ℚ_[p] _ (j a) := by
  have int b (l : ‖j b‖ ≤ 1) : ‖e b‖ ≤ 1 := by
    rw [← padicEquiv_algebraMap, norm_padicEquiv, Valued.toNormedField.norm_le_one_iff, Ideles.valued_algebraMap] at l
    obtain ⟨n, d, k⟩ := (padicPlace j).exists_primeCompl_mul_eq_of_integer b l
    have := norm_le_one e n
    rw [show (n : F) = _ from k.symm, map_mul, norm_mul] at this
    exact (le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (h d).2 d.2))).trans this
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (half_pos pos) (Padic.norm_p_lt_one (p := p))
  have r : 0 < ‖(p : ℚ_[p])‖ ^ n := pow_pos (norm_pos_iff.2 (mod_cast hp.out.ne_zero)) n
  obtain ⟨q, near⟩ := Padic.rat_dense p (j a) r
  have := int ((a - q) / p ^ n) (by simpa only [map_div₀, map_sub, map_ratCast, map_pow, map_natCast, norm_div, norm_pow, div_le_one r] using near.le)
  rw [map_div₀, map_sub, map_ratCast, map_pow, map_natCast, norm_div, norm_pow, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', div_le_one r] at this
  rw [← norm_algebraMap' (PadicAlgCl p) (_ - _), map_sub, map_ratCast] at near
  grw [dist_triangle_right _ _ (q : PadicAlgCl p), dist_eq_norm, dist_eq_norm]; linarith

end SteinbergRankThree.Decomposition
