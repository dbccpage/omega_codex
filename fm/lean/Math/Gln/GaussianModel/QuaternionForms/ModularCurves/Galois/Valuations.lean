import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace QuaternionForms.Modular
open GaussianFoundations.Motives NumberField Filter Topology
open scoped NNReal Pointwise

def embed : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)

theorem exists_embed {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ x, embed x = z :=
  (IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ Qbar))).mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero h.isIntegral))
    (by rw [Polynomial.map_map, Subsingleton.elim (embed.comp _) (algebraMap ℚ ℂ)]; simp)

theorem exists_extend (g : GalQ) : ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (embed x) = embed (g x) := by
  obtain ⟨τ, h⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_extension _ (embed.rangeRestrictFieldEquiv.symm.trans (g.toRingEquiv.trans embed.rangeRestrictFieldEquiv))
  exact ⟨τ, fun x => by simpa using h (embed.rangeRestrictFieldEquiv x)⟩

def extend (g : GalQ) : ℂ →+* ℂ := (exists_extend g).choose

@[simp] theorem extend_embed (g : GalQ) (x : Qbar) : extend g (embed x) = embed (g x) := (exists_extend g).choose_spec x

theorem val_integer (v : Valuation Qbar ℝ≥0) (x : 𝓞 Qbar) : v x ≤ 1 := (Valuation.integer.integers v).mem_of_integral x.isIntegral_coe.tower_top

def centre (v : Valuation Qbar ℝ≥0) : Ideal (𝓞 Qbar) :=
  (IsLocalRing.maximalIdeal v.valuationSubring).comap ((algebraMap (𝓞 Qbar) Qbar).codRestrict v.valuationSubring (val_integer v))

instance (v) : (centre v).IsPrime := Ideal.comap_isPrime _ _

theorem mem_centre {v : Valuation Qbar ℝ≥0} {x : 𝓞 Qbar} : x ∈ centre v ↔ v x < 1 := Valuation.mem_maximalIdeal_iff _ _

variable {p : ℕ} (hp : p.Prime)
include hp

open Cardinal in
theorem exists_valuation {𝔓 : Ideal (𝓞 Qbar)} [𝔓.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔓) : ∃ v : Valuation ℂ ℝ≥0, centre (v.comap embed) = 𝔓 := by
  have := Fact.mk hp
  have a : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have b : #(PadicAlgCl p) = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le a aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] _).injective))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl p) (L := ℂ) (b ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by simp [b]))
  obtain ⟨v, l⟩ : ∃ v : Valuation ℂ ℝ≥0, v p < 1 := ⟨Valued.v.comap e.symm.toRingHom, by
    rw [Valuation.comap_apply, map_natCast, PadicAlgCl.valuation_p, one_div]; exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)⟩
  obtain ⟨g, rfl⟩ := Arithmetic.exists_smul_prime hp (𝔭 := centre (v.comap embed)) (by simpa [mem_centre]) m
  exact ⟨v.comap (extend g⁻¹), Ideal.ext fun x => by
    simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_centre, Valuation.comap_apply, extend_embed]; rfl⟩

open IntermediateField in
theorem exists_fraction {v : Valuation Qbar ℝ≥0} (l : v p < 1) {x : Qbar} (h : v x ≤ 1) : ∃ a b : 𝓞 Qbar, v b = 1 ∧ x * b = a := by
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x) }
  let i := algebraMap (𝓞 ℚ⟮x⟯) (𝓞 Qbar)
  obtain ⟨a, ⟨b, n⟩, e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
    ⟨(centre v).comap i, inferInstance, (Submodule.ne_bot_iff _).2 ⟨p, by simpa [mem_centre], mod_cast hp.ne_zero⟩⟩ (AdjoinSimple.gen ℚ x)
  have u : v (i b) = 1 := (val_integer v _).eq_of_not_lt (mt mem_centre.2 n)
  obtain e | e := e
  · exact ⟨i a, i b, u, congrArg Subtype.val e⟩
  have e : x * i a = i b := congrArg Subtype.val e
  exact ⟨i b, i a, eq_one_of_one_le_mul_right h (val_integer v _) (by rw [← map_mul, e, u]), e⟩

theorem exists_congruence {g : GalQ} {n : ℕ} (h : ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔓 ∧ ∀ x, g • x - x ^ n ∈ 𝔓) :
    ∃ v : Valuation ℂ ℝ≥0, v p < 1 ∧ (∀ m : ℕ, ¬ p ∣ m → v m = 1) ∧ ∀ z, IsAlgebraic ℚ z → v z ≤ 1 → v (extend g z - z ^ n) < 1 := by
  obtain ⟨𝔓, i, m, h⟩ := h
  obtain ⟨v, rfl⟩ := exists_valuation hp m
  refine ⟨v, by simpa [mem_centre] using m, fun k d => ?_, fun z a l => ?_⟩
  · simpa using (val_integer (v.comap embed) k).eq_of_not_lt (mt mem_centre.2 (i.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.2 d).cast m))
  obtain ⟨x, rfl⟩ := exists_embed a
  rw [extend_embed, ← map_pow, ← map_sub]
  rw [← Valuation.comap_apply] at l ⊢
  generalize v.comap embed = v at *
  obtain ⟨a, b, u, e⟩ := exists_fraction hp (mem_centre.1 m) l
  replace h (a : 𝓞 Qbar) : v (g a - (a : Qbar) ^ n) < 1 := mem_centre.1 (h a)
  have k : v (g b) = 1 := by simpa [u] using v.map_eq_of_sub_lt (x := (b : Qbar) ^ n) (y := g b) (by simpa [u] using h b)
  have := v.map_sub_lt (h a) (y := x ^ n * (g b - (b : Qbar) ^ n)) (by rw [map_mul, map_pow]; exact mul_lt_of_le_one_of_lt (pow_le_one' l n) (h b))
  rwa [show g a - (a : Qbar) ^ n - x ^ n * (g b - (b : Qbar) ^ n) = (g x - x ^ n) * g b by rw [← e, map_mul]; ring, map_mul, k, mul_one] at this

end QuaternionForms.Modular
