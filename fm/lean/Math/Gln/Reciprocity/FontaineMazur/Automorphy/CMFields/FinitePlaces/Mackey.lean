import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.AttachedRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {p : Nat.Primes}

def Carries (p : Nat.Primes) (x : CharactersWithLocalConditions.G) (v : Place F) : Prop := (chosen p).ideal = x • (WeilDeligneTheory.ptV F v).P

theorem liesOver_placeAt_iff {v : Place F} : AutomorphicRepresentationsGL.PlaceLiesOver₆ (show rationals ≤ F from bot_le) (placeAt p) v ↔ v.residueChar = p := by
  rw [← Nat.prime_dvd_prime_iff_eq v.residueChar_prime p.2, ← Completion.natCast_mem_iff]
  refine ⟨fun h => by simpa using Eq.ge h (Ideal.mem_span_singleton_self _), fun h => ?_⟩
  exact ((placeAt p).isMaximal.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))).symm

theorem parameterTrace_finsetSum {x : WeilDeligneTheory.Pt} {ι : Type} (s : Finset ι) (ψ : ι → WeilDeligneTheory.Par x) (g : CharactersWithLocalConditions.G) : WeilDeligneTheory.chP x (∑ i ∈ s, ψ i) g = ∑ i ∈ s, WeilDeligneTheory.chP x (ψ i) g :=
  map_sum (AddMonoidHom.mk' (WeilDeligneTheory.chP x · g) fun a b => congrFun (LocalLanglandsCorrespondence.recs.paramChar_add a b) g) ψ s

namespace Carries

variable {x x' : CharactersWithLocalConditions.G} {v v' : Place F}

theorem lies_over_of_carries (h : Carries p x v) : WeilDeligneTheory.Ov (pointAt p) (WeilDeligneTheory.ptV F v) x⁻¹ := ⟨bot_le (a := F), mem_gal _, eq_inv_smul_iff.2 h.symm⟩

theorem mem_iff (h : Carries p x v) (a : 𝓞 F) : a ∈ v.asIdeal ↔ x • algebraMap (𝓞 F) CharactersWithLocalConditions.Zb a ∈ (chosen p).ideal := by
  rw [h, Ideal.smul_mem_pointwise_smul_iff]
  exact (SetLike.ext_iff.1 (WeilDeligneTheory.ptV F v).ov a).symm

theorem residueChar_eq (h : Carries p x v) : v.residueChar = p := by
  rw [← Nat.prime_dvd_prime_iff_eq v.residueChar_prime p.2, ← Completion.natCast_mem_iff, h.mem_iff, map_natCast,
    ← MulSemiringAction.toRingHom_apply, map_natCast]
  exact (chosen p).mem

theorem place_eq (h : Carries p x v) (h' : Carries p x' v') (mem : x⁻¹ * x' ∈ galois F) : v = v' := by
  ext a
  have fixed : (x⁻¹ * x') • algebraMap (𝓞 F) CharactersWithLocalConditions.Zb a = algebraMap (𝓞 F) CharactersWithLocalConditions.Zb a := RingOfIntegers.ext (mem_range_inclusion_iff.1 mem a)
  rw [mul_smul, inv_smul_eq_iff] at fixed
  rw [h.mem_iff, h'.mem_iff, fixed]

theorem parameterTrace_congr (h : Carries p x v) (h' : Carries p x' v') (mem : x⁻¹ * x' ∈ galois F) (ψ : ∀ v : Place F, WeilDeligneTheory.Par (WeilDeligneTheory.ptV F v)) (g : CharactersWithLocalConditions.G) :
    WeilDeligneTheory.chP _ (ψ v) (x⁻¹ * g * x) = WeilDeligneTheory.chP _ (ψ v') (x'⁻¹ * g * x') := by
  obtain rfl := h.place_eq h' mem
  have fixed : (x⁻¹ * x') • (WeilDeligneTheory.ptV F v).P = (WeilDeligneTheory.ptV F v).P := by rw [mul_smul, ← h', h, inv_smul_smul]
  rw [← LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_conj (ψ v) (d := x⁻¹ * x') ⟨fixed, (galois_eq F).le mem⟩]
  congr 1; group

theorem mem_weil_iff (h : Carries p x v) {j : ℕ} {φ : (chosen p).group} (deg : HasDegree j φ) :
    x⁻¹ * φ * x ∈ (WeilDeligneTheory.ptV F v).W ↔ x⁻¹ * φ * x ∈ galois F := by
  rw [h.lies_over_of_carries.eqW WeilDeligneTheory.weil, galois_eq]
  exact and_iff_right ((h.lies_over_of_carries.memW WeilDeligneTheory.weil).2 (by simpa [mul_assoc] using (hasDegree_iff_deg.1 deg).1))

theorem deg_eq (h : Carries p x v) {g : CharactersWithLocalConditions.G} (mem : g ∈ (WeilDeligneTheory.ptV F v).W) :
    WeilDeligneTheory.deg (pointAt p).k (pointAt p).P (x * g * x⁻¹) = residueDegree v * WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g := by
  obtain ⟨f, -, q, deg, -⟩ := h.lies_over_of_carries.exf WeilDeligneTheory.weil
  obtain rfl : residueDegree v = f := Nat.pow_right_injective p.2.two_le <| by
    rw [q_pointAt, (WeilDeligneTheory.weil.phi _).2.2.2] at q
    exact (h.residueChar_eq ▸ pow_residueDegree v).trans q
  exact ((deg g mem).symm.trans (by rw [h.lies_over_of_carries.deg WeilDeligneTheory.weil, inv_inv])).symm

theorem nrm_half (h : Carries p x v) {j : ℕ} {φ : (chosen p).group} (deg : HasDegree j φ) (mem : x⁻¹ * φ * x ∈ galois F) (w : ℕ) :
    WeilDeligneTheory.nrm F (WeilDeligneTheory.ptV F v).P (w / 2) (x⁻¹ * φ * x) = (((√(p : ℕ) : ℝ) : ℂ) ^ (j * w))⁻¹ := by
  refine (h.lies_over_of_carries.nrm WeilDeligneTheory.weil _ ((h.mem_weil_iff deg).2 mem)).trans ?_
  rw [show x⁻¹⁻¹ * (x⁻¹ * φ * x) * x⁻¹ = φ by group, nrm_eq deg, Complex.cpow_neg, inv_pow, pow_mul', div_eq_mul_one_div, Complex.cpow_nat_mul,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  simp

theorem exists_hasDegree (h : Carries p x v) {g : CharactersWithLocalConditions.G} (mem : g ∈ (WeilDeligneTheory.ptV F v).W) {d : ℕ} (deg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g = -d) :
    ∃ φ : (chosen p).group, HasDegree (residueDegree v * d) φ ∧ x⁻¹ * φ * x = g := by
  have weil : x * g * x⁻¹ ∈ (pointAt p).W := by simpa using (h.lies_over_of_carries.memW WeilDeligneTheory.weil).1 (h.lies_over_of_carries.leW WeilDeligneTheory.weil mem)
  exact ⟨⟨_, ((WeilDeligneTheory.weil.le _).2 weil).1⟩, hasDegree_iff_deg.2 ⟨weil, (h.deg_eq mem).trans (by simp [deg])⟩, by simp [mul_assoc]⟩

end Carries

theorem mem_galois_of_mem_weil {v : Place F} {g : CharactersWithLocalConditions.G} (mem : g ∈ (WeilDeligneTheory.ptV F v).W) : g ∈ galois F := (galois_eq F).ge ((WeilDeligneTheory.weil.le _).2 mem).2

theorem exists_carries (p : Nat.Primes) (y : CharactersWithLocalConditions.G ⧸ galois F) : ∃ (x : CharactersWithLocalConditions.G) (v : Place F), x = y ∧ Carries p x v := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have := (chosen p).isMaximal
  let z := WeilDeligneTheory.ptP F inferInstance (x⁻¹ • (chosen p).ideal) (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv CharactersWithLocalConditions.G CharactersWithLocalConditions.Zb x⁻¹))
  obtain ⟨mem, eq⟩ := WeilDeligneTheory.weil.mv (WeilDeligneTheory.ptV F z.v) z le_rfl z.ov
  exact ⟨x * _, z.v, QuotientGroup.mk_mul_of_mem x ((galois_eq F).ge mem), (inv_smul_eq_iff.1 eq).trans (mul_smul ..).symm⟩

theorem exists_carries_place (v : Place F) : ∃ x, Carries ⟨v.residueChar, v.residueChar_prime⟩ x v :=
  ⟨_, eq_inv_smul_iff.2 (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (liesOver_placeAt_iff (p := ⟨_, v.residueChar_prime⟩).2 rfl)).eq.symm⟩

theorem Carries.exists_degree {x : CharactersWithLocalConditions.G} {v : Place F} (h : Carries p x v) {g : CharactersWithLocalConditions.G} (mem : g ∈ (WeilDeligneTheory.ptV F v).W)
    (neg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0) : ∃ (j : ℕ) (φ : (chosen p).group), 0 < j ∧ HasDegree j φ ∧ x⁻¹ * φ * x = g ∧
      ((WeilDeligneTheory.ptV F v).q : ℝ) ^ (-WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g) = (p : ℕ) ^ j ∧
      ∀ w : ℕ, WeilDeligneTheory.nrm F (WeilDeligneTheory.ptV F v).P (w / 2) g = (((√(p : ℕ) : ℝ) : ℂ) ^ (j * w))⁻¹ := by
  obtain ⟨d, hd⟩ := Int.exists_eq_neg_ofNat neg.le
  obtain ⟨φ, deg, rfl⟩ := h.exists_hasDegree mem hd
  have q : (WeilDeligneTheory.ptV F v).q = (p : ℕ) ^ residueDegree v := (WeilDeligneTheory.weil.phi _).2.2.2.trans (h.residueChar_eq ▸ pow_residueDegree v).symm
  exact ⟨_, φ, Nat.mul_pos (residueDegree_pos v) (by omega), deg, rfl, by rw [hd, q, neg_neg, zpow_natCast, pow_mul, Nat.cast_pow],
    h.nrm_half deg (mem_galois_of_mem_weil mem)⟩

theorem Carries.eventually_parameterTrace_eq {x : CharactersWithLocalConditions.G} {v : Place F} (h : Carries p x v) (ψ : WeilDeligneTheory.Par (WeilDeligneTheory.ptV F v)) {j : ℕ} {φ : (chosen p).group}
    (deg : HasDegree j φ) : ∀ᶠ φ' : (chosen p).group in 𝓝 φ, HasDegree j φ' → WeilDeligneTheory.chP _ ψ (x⁻¹ * φ' * x) = WeilDeligneTheory.chP _ ψ (x⁻¹ * φ * x) := by
  obtain ⟨ρ, ⟨N, finite, smooth⟩, eq⟩ := LocalLanglandsCorrespondence.recs.isWeilChar_paramChar ψ
  have near (N : CharactersWithLocalConditions.Fld) (_ : FiniteDimensional ℚ N) : ∀ᶠ φ' : (chosen p).group in 𝓝 φ, x⁻¹ * (φ.val⁻¹ * φ') * x ∈ CharactersWithLocalConditions.Gal N :=
    (Continuous.tendsto' (by fun_prop) φ 1 (by simp)).eventually_mem (N.fixingSubgroup_isOpen.mem_nhds (one_mem _))
  filter_upwards [near N finite, near F inferInstance] with φ' small fixes deg'
  have inertia : x⁻¹ * (φ.val⁻¹ * φ') * x ∈ WeilDeligneTheory.LocalInertiaGroup (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P :=
    ⟨(h.lies_over_of_carries.memI.2 (by simpa [mul_assoc] using hasDegree_zero_iff.1 (deg.inv_mul (j := 0) deg'))).1, fixes⟩
  have weil := (WeilDeligneTheory.weil.le _).1 inertia
  rw [show x⁻¹ * φ' * x = x⁻¹ * φ * x * (x⁻¹ * (φ.val⁻¹ * φ') * x) by group]
  by_cases mem : x⁻¹ * φ * x ∈ (WeilDeligneTheory.ptV F v).W
  · rw [eq, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos mem, dif_pos (mul_mem mem weil)]
    exact congrArg Matrix.trace ((ρ.map_mul ⟨_, mem⟩ ⟨_, weil⟩).trans (by rw [smooth ⟨_, weil⟩ inertia small, mul_one]))
  · rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem ψ mem, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem ψ (mt (mul_mem_cancel_right weil).1 mem)]

theorem parameterTrace_induced_eq_finsum_mackey (ψ : ∀ v : Place F, WeilDeligneTheory.Par (WeilDeligneTheory.ptV F v)) {x : CharactersWithLocalConditions.G ⧸ galois F → CharactersWithLocalConditions.G} {v : CharactersWithLocalConditions.G ⧸ galois F → Place F}
    (lifts : ∀ y, x y = y) (carries : ∀ y, Carries p (x y) (v y)) {j : ℕ} {φ : (chosen p).group} (deg : HasDegree j φ) :
    WeilDeligneTheory.chP (pointAt p) (AutomorphicRepresentationsGL.indFin (show rationals ≤ F from bot_le) ψ (placeAt p)) φ.val = ∑ᶠ y, WeilDeligneTheory.chP _ (ψ (v y)) ((x y)⁻¹ * φ * x y) := by
  classical
  have : (galois F).FiniteIndex := galois_eq F ▸ WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional F
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  rw [AutomorphicRepresentationsGL.indFin, parameterTrace_finsetSum, finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun u hu => ?_).trans (Finset.sum_fiberwise_of_maps_to (g := v)
    (fun y _ => (Set.Finite.mem_toFinset _).2 (liesOver_placeAt_iff.2 (carries y).residueChar_eq)) _)
  have o := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := show rationals ≤ F from bot_le) (v := placeAt p) (w := u) ((AutomorphicRepresentationsGL.finite_placeLiesOver _ _).mem_toFinset.1 hu)
  generalize WeilDeligneTheory.mv _ _ = s at o ⊢
  obtain ⟨T, _, r, reps⟩ := o.reps WeilDeligneTheory.weil
  have moves (t) : Carries p (s⁻¹ * r t) u := by
    rw [Carries, mul_smul, show r t • (WeilDeligneTheory.ptV F u).P = (WeilDeligneTheory.ptV F u).P from ((WeilDeligneTheory.weil.le o.mid).2 (reps.mem t)).1, eq_inv_smul_iff]
    exact o.eq.symm
  have same (g : CharactersWithLocalConditions.G) : g⁻¹ * x g ∈ galois F := QuotientGroup.eq.1 (lifts g).symm
  rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced o, o.ind_eq WeilDeligneTheory.weil reps (WeilDeligneTheory.isWeilCharacter_iff.1 (LocalLanglandsCorrespondence.recs.isWeilChar_paramChar (ψ u)))]
  refine Finset.sum_bij (fun t _ => (s⁻¹ * r t : CharactersWithLocalConditions.G)) (fun t _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ((moves t).place_eq (carries _) (same _)).symm⟩)
    (fun t _ t' _ e => reps.inj t t' ((o.eqW WeilDeligneTheory.weil).ge ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (reps.mem t)) (reps.mem t'), (galois_eq F).le ?_⟩)) (fun y hy => ?_)
    fun t _ => (moves t).parameterTrace_congr (carries _) (same _) ψ _
  · convert QuotientGroup.eq.1 e using 1; group
  obtain rfl := (Finset.mem_filter.1 hy).2
  have fixed : (s * x y) • (WeilDeligneTheory.ptV F (v y)).P = (WeilDeligneTheory.ptV F (v y)).P := by rw [mul_smul, ← carries y]; exact o.eq.symm
  obtain ⟨g, weil, mem⟩ := WeilDeligneTheory.weil.dense o.mid F inferInstance (s * x y) ⟨fixed, mem_gal _⟩
  obtain ⟨t, ht⟩ := reps.ex g weil
  refine ⟨t, Finset.mem_univ _, (QuotientGroup.eq.2 ?_).trans (lifts y)⟩
  convert mul_mem (mem_galois_of_mem_weil ht) ((galois_eq F).ge mem) using 1; group

end FontaineMazurTheory.Automorphy.CMFields
