import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Kronecker
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Arithmetic NumberField Filter Topology
open GaussianFoundations.Ideles (Place pnorm)
open NumberField.RingOfIntegers (mapRingHom)
open scoped Classical Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {i : F →+* Qbar} {σ τ : GalQ} {p : Nat.Primes} {𝔭 𝔮 : Place F}

@[simps] def below (f : K →+* F) (𝔭 : Place F) : Place K := ⟨𝔭.asIdeal.comap (mapRingHom f), inferInstance, (exists_mem_primesAbove 𝔭).elim fun p m =>
  (Submodule.ne_bot_iff _).2 ⟨p.1, by simpa using m, mod_cast p.2.ne_zero⟩⟩

@[simp] theorem below_one : below (1 : Gal(F/ℚ)) 𝔭 = 𝔭 := rfl

theorem below_mem {f : K →+* F} : below f 𝔭 ∈ primesAbove K p ↔ 𝔭 ∈ primesAbove F p := by simp

theorem prime_unique {q} (h : 𝔭 ∈ primesAbove F p) (k : 𝔭 ∈ primesAbove F q) : p = q := by
  obtain ⟨f, a, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 h)
  obtain ⟨g, -, -, e'⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 k)
  exact Subtype.ext (Nat.prime_eq_prime_of_dvd_pow p.2 q.2 (e' ▸ e ▸ dvd_pow_self _ a.ne'))

theorem isGalois_of_two (two : Module.finrank ℚ F = 2) : IsGalois ℚ F :=
  have : Algebra.IsQuadraticExtension ℚ F := ⟨two⟩; inferInstance

theorem exists_below (two : Module.finrank ℚ F = 2) (h : 𝔭 ∈ primesAbove F p) (k : 𝔮 ∈ primesAbove F p) : ∃ g : Gal(F/ℚ), below g 𝔮 = 𝔭 := by
  have := isGalois_of_two two
  have := liesOver p.2 (mem_primesAbove.1 h)
  have := liesOver p.2 (mem_primesAbove.1 k)
  obtain ⟨g, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (.span {(p.1 : ℤ)}) 𝔭.asIdeal 𝔮.asIdeal Gal(F/ℚ)
  exact ⟨g, IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => show g • a ∈ 𝔮.asIdeal ↔ _ from e ▸ Ideal.smul_mem_pointwise_smul_iff)⟩

instance instIsGaloisRatQbar : IsGalois ℚ Qbar := have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩; inferInstance

variable (i) in
def fixing : Subgroup GalQ := i.toRatAlgHom.fieldRange.fixingSubgroup

theorem mem_fixing : σ ∈ fixing i ↔ ∀ a, σ (i a) = i a := by simp [fixing]

variable (i) in
theorem isOpen_fixing : IsOpen (fixing i : Set GalQ) :=
  have : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finiteDimensional
  IntermediateField.fixingSubgroup_isOpen _

variable (i) in
theorem index_fixing : (fixing i).index = Module.finrank ℚ F :=
  ((AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv.finrank_eq.trans i.toRatAlgHom.fieldRange.finrank_eq_fixingSubgroup_index).symm

def FrobAt (i : F →+* Qbar) (p : Nat.Primes) (𝔭 : Place F) (σ : GalQ) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (∀ a, mapRingHom i a ∈ 𝔓 ↔ a ∈ 𝔭.asIdeal) ∧ ∀ a, σ • a - a ^ p.1 ∈ 𝔓

theorem eventually_eq_of_congr (x y : 𝓞 Qbar) : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime → ↑p.1 ∈ 𝔓 → x - y ∈ 𝔓 → x = y := by
  obtain e | n := eq_or_ne x y
  · simp [e]
  obtain ⟨k, m, z⟩ := (Submodule.ne_bot_iff _).1 (Ideal.under_ne_bot_of_integral_mem (R := ℤ) (sub_ne_zero.2 n) (Ideal.mem_span_singleton_self _) (x - y).isIntegral)
  refine (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually k.natAbs.divisors.eventually_cofinite_notMem).mono fun p h 𝔓 _ a b => (h ?_).elim
  exact Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 ((liesOver p.2 a).over.ge ((Ideal.span_singleton_le_iff_mem _).2 b m))), by simpa⟩

variable (i) in
theorem eventually_fixing : ∀ᶠ p in cofinite, ∀ 𝔭 ∈ primesAbove F p, ∀ σ, FrobAt i p 𝔭 σ → (σ ∈ fixing i ↔ pnorm 𝔭 = p) := by
  filter_upwards [eventually_all.2 fun j : F →+* Qbar => eventually_all.2 fun k =>
    eventually_eq_of_congr (mapRingHom j (RingOfIntegers.basis F k)) (mapRingHom i (RingOfIntegers.basis F k))] with p big 𝔭 m σ ⟨𝔓, prime, lies, fr⟩
  replace m := mem_primesAbove.1 m
  simp only [Fields.pnorm_eq_iff p.2, m, true_and]
  simp only [← lies, map_sub, map_pow, map_natCast, mem_fixing] at m ⊢
  refine ⟨fun h a => by simpa only [show σ • mapRingHom i a = mapRingHom i a from Subtype.ext (h a)] using fr (mapRingHom i a), fun h => ?_⟩
  refine LinearMap.congr_fun ((integralBasis F).ext (f₁ := (σ.toAlgHom.comp i.toRatAlgHom).toLinearMap) (f₂ := i.toRatAlgHom.toLinearMap) fun k => ?_)
  rw [integralBasis_apply]
  exact congrArg Subtype.val (big (.comp σ i) k 𝔓 prime m (sub_sub_sub_cancel_right (G := 𝓞 Qbar) .. ▸ sub_mem (fr (mapRingHom i (RingOfIntegers.basis F k))) (h _)))

theorem FrobAt.exists_conj (h : FrobAt i p 𝔭 σ) (k : FrobAt i p 𝔮 τ) (a : 𝔭 ∈ primesAbove F p) (b : 𝔮 ∈ primesAbove F p) (ne : 𝔭 ≠ 𝔮) :
    ∃ g ∉ fixing i, (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p := by
  obtain ⟨𝔓, _, lies, fr⟩ := h
  obtain ⟨𝔔, prime, lies', fr'⟩ := k
  have m : ↑p.1 ∈ 𝔔 := by simpa [← lies'] using b
  obtain ⟨g, rfl⟩ := exists_smul_prime (𝔭 := 𝔓) p.2 (by simpa [← lies] using a) m
  refine ⟨g, fun f => ne (IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)), (inertia_normal p).mem_comm (InInertia.mem ⟨_, prime, m, fun x => ?_⟩)⟩
  · rw [← lies, ← lies', ← Ideal.smul_mem_pointwise_smul_iff (a := g), show g • mapRingHom i x = mapRingHom i x from Subtype.ext (mem_fixing.1 f x)]
  · have := sub_mem (fr' ((g * σ * g⁻¹)⁻¹ • x)) (conj_mem fr g ((g * σ * g⁻¹)⁻¹ • x))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, smul_smul] at this

def bit (σ : GalQ) (b : Qbar) : ZMod 2 := if σ b = b then 0 else 1

def sign : AddChar (ZMod 2) Qbar := AddChar.zmodChar 2 neg_one_sq

theorem sign_injective : Function.Injective sign := by
  have e : sign 1 = -1 := pow_one _
  refine AddChar.injective_iff.2 fun s h => ?_
  obtain rfl | rfl := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s
  exacts [rfl, by norm_num [e] at h]

theorem apply_root {a b} (e : b ^ 2 = i a) (m : σ ∈ fixing i) : σ b = sign (bit σ b) * b := by
  unfold bit; split_ifs with h
  · simpa
  · rw [show sign 1 = -1 from pow_one _, neg_one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, e, mem_fixing.1 m])).resolve_left h

theorem bit_mul {a b} (e : b ^ 2 = i a) (m : σ ∈ fixing i) (n : τ ∈ fixing i) : bit (σ * τ) b = bit σ b + bit τ b := by
  obtain rfl | z := eq_or_ne b 0
  · simp [bit]
  refine sign_injective (mul_right_cancel₀ z ?_)
  rw [← apply_root e (mul_mem m n), AlgEquiv.mul_apply, apply_root e n, map_mul, apply_root e m, add_comm, sign.map_add_eq_mul, mul_assoc]
  simp [sign, AddChar.zmodChar_apply]

theorem exists_bits {J : Type} [Fintype J] {a : J → F} {b : J → Qbar} (e : ∀ j, b j ^ 2 = i (a j))
    (free : ∀ S : Finset J, IsSquare (∏ j ∈ S, a j) → ∀ j, j ∉ S) (s : J → ZMod 2) : ∃ σ ∈ fixing i, ∀ j, bit σ (b j) = s j := by
  let κ : Additive (fixing i) →+ J → ZMod 2 := .mk' (fun σ j => bit σ.toMul.1 (b j)) fun σ τ => funext fun j => bit_mul (e j) σ.toMul.2 τ.toMul.2
  suffices s ∈ κ.range.toZModSubmodule 2 from let ⟨σ, h⟩ := this; ⟨_, σ.toMul.2, congrFun h⟩
  by_contra n
  obtain ⟨φ, z, h⟩ := Submodule.exists_le_ker_of_notMem n
  let S := Finset.univ.filter fun j => φ (Pi.single j 1) ≠ 0
  have sum (t : J → ZMod 2) : φ t = ∑ j ∈ S, t j := by
    conv_lhs => rw [pi_eq_sum_univ' t]
    simp only [map_sum, map_smul, S, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by convert (by decide : ∀ x y : ZMod 2, x • y = if y ≠ 0 then x else 0) _ _
  obtain ⟨c, (eq : i c = _)⟩ : ∏ j ∈ S, b j ∈ i.toRatAlgHom.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup i.toRatAlgHom.fieldRange, IntermediateField.mem_fixedField_iff]
    intro σ m
    have : ∏ j ∈ S, sign (bit σ (b j)) = sign (∑ j ∈ S, bit σ (b j)) := (map_prod sign.toMonoidHom (fun j => .ofAdd (bit σ (b j))) S).symm
    rw [map_prod, Finset.prod_congr rfl fun j _ => apply_root (e j) m, Finset.prod_mul_distrib, this, ← sum,
      show φ (fun j => bit σ (b j)) = 0 from h ⟨.ofMul ⟨σ, m⟩, rfl⟩, sign.map_zero_eq_one, one_mul]
  exact z (by rw [sum, Finset.eq_empty_of_forall_notMem (free S ⟨c, i.injective (by simp [← sq, eq, ← Finset.prod_pow, e])⟩), Finset.sum_empty])

theorem exists_valuations (T : Finset (Place F)) (𝔭 : Place F) : ∃ a : 𝓞 F, ∀ v ∈ T, if v = 𝔭 then v.intValuation a = .exp (-1) else a ∉ v.asIdeal := by
  obtain ⟨a, h⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (·.asIdeal) (fun _ => 2) (fun v _ => v.prime)
    (fun _ _ _ _ => mt IsDedekindDomain.HeightOneSpectrum.ext) fun v => if v.1 = 𝔭 then Ideles.uniformiser v.1 else 1
  refine ⟨a, fun v m => ?_⟩
  replace h := h v m
  split_ifs at h ⊢
  · rw [← Ideles.intValuation_uniformiser v]
    exact Valuation.map_eq_of_sub_lt _ (((v.intValuation_le_pow_iff_mem _ _).2 h).trans_lt (by rw [Ideles.intValuation_uniformiser, WithZero.exp_lt_exp]; decide))
  · exact fun k => v.asIdeal.one_notMem (by simpa using sub_mem k (Ideal.pow_le_self two_ne_zero h))

variable (two : Module.finrank ℚ F = 2) (splits : ∃ᶠ p : Nat.Primes in cofinite, Splits F p) (n : ℕ)
include two splits

theorem exists_free : ∃ a : Fin n → F, ∀ S : Finset (Fin n × Gal(F/ℚ)), IsSquare (∏ j ∈ S, j.2 (a j.1)) → ∀ j, j ∉ S := by
  let p := Fin.valEmbedding (n := n).trans (frequently_cofinite_iff_infinite.1 splits).natEmbedding
  choose 𝔭 𝔮 ne x y using fun k => (p k).2
  replace x k := mem_primesAbove_of_eq (x k)
  let P (j : Fin n × Gal(F/ℚ)) : Place F := below j.2 (𝔭 j.1)
  have inj k g m (e : P (k, g) = 𝔭 m) : k = m ∧ g = 1 := by
    obtain rfl : k = m := p.injective (Subtype.ext (prime_unique (e ▸ below_mem.2 (x k)) (x m)))
    obtain ⟨c, h⟩ := exists_below two (mem_primesAbove_of_eq (y k)) (x k)
    have := isGalois_of_two two
    refine ⟨rfl, by_contra fun z => ne k (e.symm.trans ?_)⟩
    rwa [((Nat.card_eq_two_iff' (1 : Gal(F/ℚ))).1 ((IsGalois.card_aut_eq_finrank ℚ F).trans two)).unique (y₂ := c) z (by rintro rfl; exact ne k h)]
  choose a val using fun k => exists_valuations (Finset.univ.image P) (𝔭 k)
  replace val k j := val k (P j) (by simp)
  refine ⟨(a ·), fun S ⟨c, e⟩ ⟨k, g⟩ m => ?_⟩
  replace e := congrArg (fun x => (𝔭 k).valuation F (g⁻¹ x)) e
  simp only [map_prod, map_mul] at e
  rw [Finset.prod_eq_single_of_mem _ m, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply,
    ((𝔭 k).valuation_of_algebraMap (a k)).trans (show _ = WithZero.exp (-1) by simpa [P] using val k (k, 1))] at e
  · have z : (𝔭 k).valuation F (g⁻¹ c) ≠ 0 := left_ne_zero_of_mul (e ▸ WithZero.exp_ne_zero)
    have := congrArg WithZero.log e
    rw [WithZero.log_exp, WithZero.log_mul z z] at this; omega
  · rintro ⟨m, h⟩ - z
    have := val m (k, g⁻¹ * h)
    rw [ite_eq_right fun e => z (by simpa [inv_mul_eq_one, eq_comm] using inj _ _ _ e)] at this
    exact ((𝔭 k).valuation_of_algebraMap ((g⁻¹ * h) • a m)).trans (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2 this)

variable (i) in
theorem exists_kummer : ∃ (κ : GalQ → Fin n → ZMod 2) (T : Subgroup GalQ), (∀ᶠ τ in 𝓝 1, ∀ σ, κ (σ * τ) = κ σ) ∧
    (∀ g ∈ fixing i, ∀ σ ∈ fixing i, κ (g * σ * g⁻¹) = κ σ) ∧ T.Normal ∧ IsOpen (T : Set GalQ) ∧ T.index = 2 ^ n * 2 ∧ ∀ γ ∉ fixing i,
      (∀ s t, ∃ σ ∈ fixing i, κ σ = s ∧ κ (γ * σ * γ⁻¹) = t) ∧ ∀ σ, σ ∈ T ↔ σ ∈ fixing i ∧ κ (γ * σ * γ⁻¹) = κ σ := by
  obtain ⟨a, free⟩ := exists_free two splits n
  choose b e using fun k => IsAlgClosed.exists_pow_nat_eq (i (a k)) two_pos
  let κ σ k := bit σ (b k)
  have index := (index_fixing i).trans two
  have normal := Subgroup.normal_of_index_eq_two index
  have mul {σ τ} (m : σ ∈ fixing i) (k : τ ∈ fixing i) : κ (σ * τ) = κ σ + κ τ := funext fun j => bit_mul (e j) m k
  have inner g (m : g ∈ fixing i) σ (k : σ ∈ fixing i) : κ (g * σ * g⁻¹) = κ σ := by
    rw [mul (mul_mem m k) (inv_mem m), add_comm, ← mul (inv_mem m) (mul_mem m k), inv_mul_cancel_left]
  have outer {γ g σ} (m : γ ∉ fixing i) (l : g ∉ fixing i) (k : σ ∈ fixing i) : κ (g * σ * g⁻¹) = κ (γ * σ * γ⁻¹) := by
    rw [← inner (g * γ⁻¹) (by simp [Subgroup.mul_mem_iff_of_index_two index, m, l]) _ (normal.conj_mem σ k γ)]; group
  have near : ∀ᶠ τ in 𝓝 1, ∀ σ, κ (σ * τ) = κ σ := (eventually_all.2 fun k => (GalQ.isOpen_apply (b k) (b k)).eventually_mem (x := 1) rfl).mono
    fun τ (h : ∀ k, τ (b k) = b k) σ => by simp [κ, bit, h]
  have onto {γ} (m : γ ∉ fixing i) s t : ∃ σ ∈ fixing i, κ σ = s ∧ κ (γ * σ * γ⁻¹) = t := by
    obtain ⟨c, h⟩ : ∃ c : Gal(F/ℚ), ∀ x, i (c x) = γ⁻¹ (i x) := by
      let := i.toAlgebra; have := isGalois_of_two two
      exact ⟨_, γ⁻¹.restrictNormal_commutes F⟩
    have z : c ≠ 1 := by rintro rfl; exact m (inv_mem_iff.1 (mem_fixing.2 fun x => (h x).symm))
    let f : Fin n ⊕ Fin n ↪ Fin n × Gal(F/ℚ) := ⟨Sum.elim (·, 1) (·, c), by rintro (x | x) (y | y) <;> simp [z, z.symm]⟩
    obtain ⟨σ, k, bits⟩ := exists_bits (i := i) (a := fun j => (f j).2 (a (f j).1)) (b := Sum.elim b fun k => γ⁻¹ (b k))
      (Sum.rec e fun k => by simp only [Sum.elim_inr, ← map_pow, e]; exact (h _).symm)
      (fun S sq j => by simpa using free (S.map f) (by rwa [Finset.prod_map]) (f j)) (Sum.elim s t)
    exact ⟨σ, k, funext (bits <| .inl ·), funext fun k => .trans (if_congr γ.eq_symm_apply.symm rfl rfl) (bits (.inr k))⟩
  obtain ⟨γ, out, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.1 index
  let ψ : fixing i →* Multiplicative (Fin n → ZMod 2) := .mk' (fun σ => .ofAdd (κ (γ * σ * γ⁻¹) - κ σ)) fun σ τ => by
    rw [Subgroup.coe_mul, ← conj_mul, mul (normal.conj_mem _ σ.2 γ) (normal.conj_mem _ τ.2 γ), mul σ.2 τ.2, add_sub_add_comm]; rfl
  let T := ψ.ker.map (fixing i).subtype
  have mem {g} (m : g ∉ fixing i) σ : σ ∈ T ↔ σ ∈ fixing i ∧ κ (g * σ * g⁻¹) = κ σ :=
    ⟨fun ⟨σ, h, e⟩ => e ▸ ⟨σ.2, (outer out m σ.2).trans (sub_eq_zero.1 h)⟩, fun h => ⟨⟨σ, h.1⟩, sub_eq_zero.2 ((outer m out h.1).trans h.2), rfl⟩⟩
  refine ⟨κ, T, near, inner, ⟨fun σ m g => ?_⟩, T.isOpen_of_mem_nhds (g := 1) ?_, ?_, fun g m => ⟨onto m, mem m⟩⟩
  · have k := ((mem out σ).1 m).1
    have all g : κ (g * σ * g⁻¹) = κ σ := (em (g ∈ fixing i)).elim (inner g · σ k) fun l => ((mem l σ).1 m).2
    exact (mem out _).2 ⟨normal.conj_mem σ k g, by rw [all g, ← all (γ * g)]; group⟩
  · filter_upwards [(isOpen_fixing i).mem_nhds (one_mem _), near, ((IsTopologicalGroup.continuous_conj γ).tendsto' 1 1 (by simp)).eventually near] with σ m x y
    exact (mem out σ).2 ⟨m, by simpa only [one_mul] using (y 1).trans (x 1).symm⟩
  · rw [Subgroup.index_map_subtype, Subgroup.index_ker, index, ψ.range_eq_top.2 fun t => ?_]
    · simp
    obtain ⟨σ, m, x, y⟩ := onto out 0 t.toAdd
    exact ⟨⟨σ, m⟩, by simp [ψ, x, y]⟩

end Maass.Legs.ReciprocityClassField.ClassField
