import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Profinite
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations GaussianFoundations.Motives Conductors Statement NumberField Set WeilGroup Group IsDedekindDomain
open scoped Pointwise
variable {p j : ℕ} [hp : Fact p.Prime] (ι : Qbar →ₐ[ℚ] PadicAlgCl p) {g : GalQ} {A B : Set GalQ}

def weilElementsOfDegree (j : ℕ) : Set GalQ := conjugatesOfSet (res ι '' {w | deg w = j})

theorem isCompact_weilElementsOfDegree : IsCompact (weilElementsOfDegree ι j) := isCompact_conjugates ((isCompact_deg _).image (continuous_res ι))

theorem mem_frobs : g ∈ weilElementsOfDegree ι j ↔ ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, g • x - x ^ p ^ j ∈ 𝔭 := by
  refine mem_conjugates.trans ⟨fun ⟨x, a, m, e⟩ => ⟨x • place ι, inferInstance, Arithmetic.natCast_mem_smul (prime_mem ι) x,
    e ▸ Arithmetic.conj_mem ((exists_res_iff ι).1 m) x⟩, fun ⟨𝔭, _, m, h⟩ => ?_⟩
  obtain ⟨x, e⟩ := Arithmetic.exists_smul_prime hp.out m (prime_mem ι)
  exact ⟨x⁻¹, _, (exists_res_iff ι).2 (e ▸ Arithmetic.conj_mem h x), by group⟩

theorem res_mem_inertia {w} (z : deg w = 0) : res ι w ∈ Motives.inertia p :=
  InInertia.mem ⟨place ι, inferInstance, prime_mem ι, by simpa using (exists_res_iff ι (j := 0)).1 ⟨w, z, rfl⟩⟩

theorem mangoldt_ne_zero (F : Type) [Field F] [NumberField F] (pos : 0 < j) : (1 : Hecke F).mangoldt (p ^ j) ≠ 0 ↔
    ∃ P : Ideal (𝓞 F), P.IsPrime ∧ (p : 𝓞 F) ∈ P ∧ ∀ y, y ^ p ^ j - y ∈ P := by
  rw [mangoldt_one, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  refine ⟨fun ne => ?_, fun ⟨P, i, m, h⟩ => ?_⟩
  · obtain ⟨x, e, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    replace e : x.1.asIdeal.absNorm ^ (x.2 : ℕ) = _ := HeckeCharacters₂.mem_powers.1 e
    have m : (p : 𝓞 F) ∈ x.1.asIdeal := x.1.2.mem_of_pow_mem j (by
      rw [← Nat.cast_pow, ← e, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.pos)
    obtain ⟨f, norm, dvd, -⟩ := exists_degree hp.out x.1 m (ZMod p)
    exact ⟨_, x.1.2, m, (dvd j).1 ⟨x.2, Nat.pow_right_injective hp.out.two_le (by simp only [pow_mul, ← norm, e])⟩⟩
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, i, (Submodule.ne_bot_iff _).2 ⟨p, m, by simp [hp.out.ne_zero]⟩⟩
  obtain ⟨f, norm, dvd, -⟩ := exists_degree hp.out v m (ZMod p)
  obtain ⟨n, rfl⟩ := (dvd j).2 h
  exact (Finset.sum_pos' (fun _ _ => Real.log_natCast_nonneg _) ⟨(v, ⟨n, Nat.pos_of_mul_pos_left pos⟩), HeckeCharacters₂.mem_powers.2 (by rw [pow_mul, ← norm]; rfl),
    Real.log_pos (mod_cast (HeckeCharacters₂.isPrimePow_absNorm v).one_lt)⟩).ne'

theorem mangoldt_iff (F : IntermediateField ℚ Qbar) [NumberField F] (pos : 0 < j) :
    (1 : Hecke F).mangoldt (p ^ j) ≠ 0 ↔ ∃ g ∈ weilElementsOfDegree ι j, g ∈ F.fixingSubgroup := by
  simp only [mangoldt_ne_zero F pos, mem_frobs]
  refine ⟨fun ⟨P, _, m, h⟩ => ?_, fun ⟨g, ⟨𝔭, _, m, h⟩, f⟩ => ⟨𝔭.comap (algebraMap ..), inferInstance, by simpa, fun y => ?_⟩⟩
  · obtain ⟨𝔭, _, ⟨rfl⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 Qbar)))
    replace m : (p : 𝓞 Qbar) ∈ 𝔭 := by simpa using m
    obtain ⟨ψ, s, e⟩ := Arithmetic.exists_pow_hom hp.out m j
    obtain ⟨g, k, f⟩ := Arithmetic.exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed F) Ideal.Quotient.mk_surjective s fun x f =>
      ((e x).trans (Ideal.Quotient.eq.2 (h ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup F).le fun g => congrArg Subtype.val (f g g.2)⟩,
        (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩))).symm
    exact ⟨g, ⟨𝔭, ‹_›, m, fun x => Ideal.Quotient.eq.1 ((f x).trans (e x))⟩, k⟩
  have : g • algebraMap _ (𝓞 Qbar) y = algebraMap _ _ y := RingOfIntegers.ext (f y)
  simpa [this] using neg_mem (h (algebraMap _ _ y))

variable (p j) in
def HasDegree (A : Set GalQ) : Prop := ∀ (m : ℕ) [NeZero m], p.Coprime m → ∀ g ∈ A, ((exists_cyclotomic m).choose g).1 = p ^ j

theorem hasDegree_weilElementsOfDegree : HasDegree p j (weilElementsOfDegree ι j) := fun m _ cop g k => by
  obtain ⟨i, f⟩ := (exists_cyclotomic m).choose_spec.2 p hp.out cop
  generalize (exists_cyclotomic m).choose = c at *
  obtain ⟨x, _, ⟨w, d, rfl⟩, rfl⟩ := mem_conjugates.1 k
  obtain ⟨θ, e⟩ := Local.deg_surjective (p := p) 1
  have : c (res ι w) = c (res ι θ) ^ j := by simpa [mul_inv_eq_one] using i (res_mem_inertia ι (w := w * (θ ^ j)⁻¹) (by simp [d.out, e]))
  simp [this, f (res ι θ) ⟨place ι, inferInstance, prime_mem ι, by simpa using (exists_res_iff ι (j := 1)).1 ⟨θ, e, rfl⟩⟩]

theorem HasDegree.subset (a : HasDegree p j A) (b : HasDegree p j B) (pos : 0 < j) (closed : IsClosed B)
    (h : ∀ V : Subgroup GalQ, IsOpen (V : Set GalQ) → (∃ g ∈ A, g ∈ V) → ∃ g ∈ B, g ∈ V) : A ⊆ B := fun g m => mem_of_quotients closed fun U _ o => by
  have := U.quotient_finite_of_isOpen o
  have n := mul_ne_zero pos.ne' U.index_ne_zero_of_finite
  have l := Nat.one_lt_pow n hp.out.one_lt
  have : NeZero (p ^ (j * U.index) - 1) := ⟨by omega⟩
  have cop : p.Coprime (p ^ (j * U.index) - 1) := .coprime_dvd_left (dvd_pow_self p n) ((Nat.coprime_self_sub_right l.le).2 (by simp))
  have oc := (exists_cyclotomic (p ^ (j * U.index) - 1)).choose_spec.1
  replace a := a _ cop g m; replace b := b _ cop
  generalize (exists_cyclotomic (p ^ (j * U.index) - 1)).choose = c at *
  let f := (QuotientGroup.mk' U).prod c
  obtain ⟨σ, s, e⟩ := h ((Subgroup.zpowers (f g)).comap f) (Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) (by simpa [f, MonoidHom.ker_prod] using o.inter oc))
    ⟨g, m, Subgroup.mem_zpowers _⟩
  obtain ⟨k, e⟩ := (isOfFinOrder_of_finite (f g)).mem_powers_iff_mem_zpowers.2 (div_mem e (Subgroup.mem_zpowers (f g)))
  have d : p ^ (j * U.index) - 1 ∣ p ^ (j * k) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 ((ZMod.natCast_eq_natCast_iff ..).1 (by
    simpa [f, Units.ext ((b σ s).trans a.symm), a, pow_mul _ j k] using congrArg (·.2.1) e.symm))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one] at d
  obtain ⟨k, rfl⟩ : U.index ∣ k := Nat.dvd_of_mul_dvd_mul_left pos (Nat.dvd_of_mod_eq_zero (by_contra fun n => by have := Nat.one_lt_pow n hp.out.one_lt; omega))
  exact ⟨σ, s, div_eq_one.1 ((congrArg (·.1) e.symm).trans (show (g : GalQ ⧸ U) ^ (U.index * k) = 1 by simp [pow_mul, Subgroup.index]))⟩

end QuaternionForms.Weil.Numbers
