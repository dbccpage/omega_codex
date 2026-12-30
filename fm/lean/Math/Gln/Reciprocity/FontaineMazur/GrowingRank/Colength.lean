import Gln.Reciprocity.FontaineMazur.GrowingRank.Defs

noncomputable section

open NumberField IsDedekindDomain Matrix Submodule
open Fintype (card)

namespace FontaineMazurTheory.Format

variable {F ι κ J : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ] [Fintype J] {𝔭 : HeightOneSpectrum (𝓞 F)}
  {m n : ℕ} {L L' : Submodule (𝓞 F) (ι → 𝓞 F)} {x : ι → 𝓞 F}

theorem mem_smul_top {R : Type} [CommRing R] {I : Ideal R} {x : ι → R} : x ∈ I • (⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ I := by
  classical
  refine ⟨fun h i => smul_induction_on h (fun r hr y _ => I.mul_mem_right _ hr) fun _ _ => I.add_mem, fun h => ?_⟩
  rw [pi_eq_sum_univ x]
  exact sum_mem fun i _ => smul_mem_smul (h i) trivial

variable (𝔭 n L) in
abbrev Above : Prop := 𝔭.asIdeal ^ n • ⊤ ≤ L

omit [NumberField F] [Fintype ι] in
theorem Above.mono (h : Above 𝔭 m L) (le : m ≤ n) : Above 𝔭 n L := (smul_mono_left (Ideal.pow_le_pow_right le)).trans h

theorem mem_pow_iff_le_ord {a : 𝓞 F} (ne : a ≠ 0) : a ∈ 𝔭.asIdeal ^ n ↔ n ≤ 𝔭.ord (a : F) := by
  rw [𝔭.ord_algebraMap_eq_multiplicity ne, Nat.cast_le, ← Ideal.dvd_span_singleton]
  exact (FiniteMultiplicity.of_prime_left 𝔭.prime (by simpa)).pow_dvd_iff_le_multiplicity

omit [Fintype ι] in
theorem Above.mem_of_smul_mem (h : Above 𝔭 n L) {s : 𝓞 F} (unit : s ∉ 𝔭.asIdeal) (mem : s • x ∈ L) : x ∈ L := by
  obtain ⟨a, b, hb, eq⟩ := Ideal.IsMaximal.exists_inv_pow 𝔭.asIdeal unit n
  rw [← one_smul (𝓞 F) x, ← eq, _root_.add_smul, mul_smul]
  exact L.add_mem (L.smul_mem a mem) (h (smul_mem_smul hb trivial))

variable (𝔭) in
theorem length_quotient_pow (n : ℕ) : Module.length (𝓞 F) (𝓞 F ⧸ 𝔭.asIdeal ^ n) = n := by
  rw [Module.length_quotient]
  have anti := Ideal.pow_right_strictAnti 𝔭.asIdeal 𝔭.ne_bot 𝔭.isPrime.ne_top
  refine (Order.height_eq_of_strictMono (fun n : ℕ => OrderDual.toDual (𝔭.asIdeal ^ n)) anti (fun a I lt => ?_) n).symm.trans
    (Order.height_nat n)
  obtain ⟨i, -, eq⟩ := (dvd_prime_pow 𝔭.prime a).1 (Ideal.dvd_iff_le.2 lt.le)
  obtain rfl : I = OrderDual.toDual (𝔭.asIdeal ^ i) := (associated_iff_eq (M := Ideal (𝓞 F))).1 eq
  exact ⟨i, anti.lt_iff_gt.1 lt, rfl⟩

variable (𝔭) in
def conditions (t : Matrix ι ι (𝓞 F)) (e : ι → ℕ) : Submodule (𝓞 F) (ι → 𝓞 F) :=
  (pi .univ fun i => 𝔭.asIdeal ^ e i).comap t.mulVecLin

variable {t : Matrix ι ι (𝓞 F)} {e : ι → ℕ}

omit [NumberField F] in
theorem mem_conditions : x ∈ conditions 𝔭 t e ↔ ∀ i, (t *ᵥ x) i ∈ 𝔭.asIdeal ^ e i := by simp [conditions]

omit [NumberField F] in
theorem above_conditions (le : ∀ i, e i ≤ n) : Above 𝔭 n (conditions 𝔭 t e) := fun _ hx => mem_conditions.2 fun i =>
  Ideal.pow_le_pow_right (le i) (sum_mem fun j _ => Ideal.mul_mem_left _ _ (mem_smul_top.1 hx j))

theorem length_conditions [DecidableEq ι] (unit : t.det ∉ 𝔭.asIdeal) :
    Module.length (𝓞 F) ((ι → 𝓞 F) ⧸ conditions 𝔭 t e) = (∑ i, e i : ℕ) := by
  let N : Submodule (𝓞 F) (ι → 𝓞 F) := pi .univ fun i => 𝔭.asIdeal ^ e i
  have above : Above 𝔭 (Finset.univ.sup e) (N ⊔ LinearMap.range t.mulVecLin) := fun x hx =>
    mem_sup_left fun i _ => Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)) (mem_smul_top.1 hx i)
  have onto : Function.Surjective (N.mkQ ∘ₗ t.mulVecLin) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, map_mkQ_eq_top]
    exact eq_top_iff'.2 fun x => above.mem_of_smul_mem unit (mem_sup_right ⟨_, mulVec_cramer t x⟩)
  have := ((LinearMap.quotKerEquivOfSurjective _ onto).trans (quotientPi _)).length_eq
  rw [LinearMap.ker_comp, ker_mkQ] at this
  exact this.trans (by simp [length_quotient_pow])

theorem colength_conditions [DecidableEq ι] (unit : t.det ∉ 𝔭.asIdeal) : colength (conditions 𝔭 t e) = ∑ i, e i := by
  rw [colength, length_conditions unit]; rfl

theorem Above.exists_conditions [DecidableEq ι] (h : Above 𝔭 n L) :
    ∃ t e, t.det ∉ 𝔭.asIdeal ∧ (∀ i, e i ≤ n) ∧ conditions 𝔭 t e = L := by
  let R := Localization.AtPrime 𝔭.asIdeal
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) 𝔭.ne_bot R
  let f : (ι → 𝓞 F) →ₗ[𝓞 F] ι → R := .pi fun i => Algebra.linearMap (𝓞 F) R ∘ₗ .proj i
  let N := L.localized' R 𝔭.asIdeal.primeCompl f
  have back (x) : f x ∈ N ↔ x ∈ L := by
    refine ⟨fun ⟨y, hy, s, eq⟩ => h.mem_of_smul_mem s.2 ?_, fun hx => ⟨x, hx, 1, by simp⟩⟩
    rw [IsLocalizedModule.mk'_eq_iff, Submonoid.smul_def, ← _root_.map_smul] at eq
    exact (funext fun i => FaithfulSMul.algebraMap_injective (𝓞 F) R (congrFun eq i) : y = s.1 • x) ▸ hy
  obtain ⟨b, I, hb⟩ : ∃ (b : Module.Basis ι R (ι → R)) (I : ι → Ideal R), ∀ y, y ∈ N ↔ ∀ i, b.repr y i ∈ I i := by
    obtain ⟨r, S⟩ := N.smithNormalForm (Pi.basisFun R ι)
    refine ⟨S.bM, fun i => N.comap (.toSpanSingleton R _ (S.bM i)), fun y =>
      ⟨fun hy i => show S.bM.repr y i • S.bM i ∈ N from ?_, fun hy => S.bM.sum_repr y ▸ sum_mem fun i _ => hy i⟩⟩
    by_cases mem : i ∈ Set.range S.f
    · obtain ⟨k, rfl⟩ := mem
      have := S.repr_apply_embedding_eq_repr_smul ⟨y, hy⟩ (i := k)
      rw [_root_.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm] at this
      change S.bM.repr y _ • _ ∈ N
      rw [this, mul_smul, ← S.snf]
      exact N.smul_mem _ (S.bN k).2
    · simp [S.repr_eq_zero_of_notMem_range ⟨y, hy⟩ mem]
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔭.asIdeal.primeCompl
    fun p : ι × ι => b.equivFun.toLinearMap.toMatrix' p.1 p.2
  choose t ht using hs
  obtain ⟨t, ht⟩ : ∃ t : Matrix ι ι (𝓞 F), t.map (algebraMap _ R) = algebraMap _ R s.1 • b.equivFun.toLinearMap.toMatrix' :=
    ⟨.of fun i j => t (i, j), Matrix.ext fun i j => (ht (i, j)).trans (Algebra.smul_def ..)⟩
  have unit : t.det ∉ 𝔭.asIdeal := (IsLocalization.AtPrime.isUnit_to_map_iff R 𝔭.asIdeal _).1 <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ht, det_smul, LinearMap.det_toMatrix']
    exact ((IsLocalization.map_units R s).pow _).mul b.equivFun.isUnit_det'
  have mem (x) : x ∈ L ↔ ∀ i, algebraMap _ R ((t *ᵥ x) i) ∈ I i := by
    simp only [← back, hb, RingHom.map_mulVec, ht, smul_mulVec, LinearMap.toMatrix'_mulVec, Pi.smul_apply, smul_eq_mul,
      Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R s)]
    rfl
  have le (i) : 𝔭.asIdeal ^ n ≤ Ideal.comap (algebraMap _ R) (I i) := fun a ha => by
    have := (mem _).1 (h (smul_mem_smul ha (mem_top (x := t.cramer 1)))) i
    rw [mulVec_smul, mulVec_cramer] at this
    exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units R (⟨_, unit⟩ : 𝔭.asIdeal.primeCompl))).1 (by simpa using this)
  choose e he eq using fun i => (dvd_prime_pow 𝔭.prime n).1 (Ideal.dvd_iff_le.2 (le i))
  exact ⟨t, e, unit, he, Submodule.ext fun x => by simp only [mem_conditions, mem, ← associated_iff_eq.1 (eq _), Ideal.mem_comap]⟩

theorem Above.length_eq (h : Above 𝔭 n L) : Module.length (𝓞 F) ((ι → 𝓞 F) ⧸ L) = colength L := by
  classical
  obtain ⟨t, e, unit, -, rfl⟩ := h.exists_conditions
  rw [length_conditions unit, colength_conditions unit]

theorem Above.colength_le (h : Above 𝔭 n L) : colength L ≤ n * card ι := by
  classical
  obtain ⟨t, e, unit, le, rfl⟩ := h.exists_conditions
  simpa [colength_conditions unit, mul_comm] using Finset.sum_le_sum (s := .univ) fun i _ => le i

theorem Above.colength_lt (h : Above 𝔭 n L) (lt : L < L') : colength L' < colength L := by
  have := Order.coheight_add_one_le lt
  rw [← Module.length_quotient, ← Module.length_quotient, h.length_eq, Above.length_eq (h.trans lt.le)] at this
  exact_mod_cast this

theorem Above.colength_anti (h : Above 𝔭 n L) (le : L ≤ L') : colength L' ≤ colength L :=
  le.eq_or_lt.elim (fun eq => eq ▸ le_rfl) fun lt => (h.colength_lt lt).le

omit [NumberField F] [Fintype ι] in
@[simp] theorem colength_top : colength (⊤ : Submodule (𝓞 F) (ι → 𝓞 F)) = 0 := by simp [colength]

theorem Above.colength_sup_add_inf (h : Above 𝔭 n L) (h' : Above 𝔭 n L') :
    colength (L ⊔ L') + colength (L ⊓ L') = colength L + colength L' := by
  have := Module.length_eq_add_of_exact ((factor (inf_le_left (a := L) (b := L'))).prod (factor inf_le_right))
    ((factor (le_sup_left (a := L) (b := L'))).coprod (-factor le_sup_right)) ?_ ?_ ?_
  · rw [Module.length_prod, h.length_eq, h'.length_eq, Above.length_eq (le_inf h h'), Above.length_eq (h.trans le_sup_left)] at this
    exact (add_comm ..).trans (mod_cast this.symm)
  · exact (injective_iff_map_eq_zero _).2 ((mkQ_surjective _).forall.2 fun x => by simp)
  · exact (mkQ_surjective _).forall.2 fun x => ⟨(L.mkQ x, 0), by simp⟩
  refine Prod.forall.2 ((mkQ_surjective _).forall.2 fun x => (mkQ_surjective _).forall.2 fun y => ⟨fun eq => ?_, ?_⟩)
  · obtain ⟨a, ha, b, hb, eq⟩ := mem_sup.1 (show x - y ∈ L ⊔ L' from (Submodule.Quotient.eq _).1 (add_neg_eq_zero.1 eq))
    exact ⟨mkQ _ (x - a), Prod.ext ((Submodule.Quotient.eq _).2 (by simpa))
      ((Submodule.Quotient.eq _).2 (show x - a - y ∈ L' by rwa [sub_right_comm, ← eq, add_sub_cancel_left]))⟩
  · rintro ⟨z, eq⟩
    obtain ⟨z, rfl⟩ := mkQ_surjective _ z
    simp [← eq, -mkQ_apply]

theorem Above.colength_smul (h : Above 𝔭 n L) (m : ℕ) : colength (𝔭.asIdeal ^ m • L) = colength L + m * card ι := by
  classical
  have above : Above 𝔭 (m + n) (𝔭.asIdeal ^ m • L) := by rw [Above, pow_add, mul_smul]; exact smul_mono_right _ h
  obtain ⟨t, e, unit, -, rfl⟩ := h.exists_conditions
  suffices 𝔭.asIdeal ^ m • conditions 𝔭 t e = conditions 𝔭 t (m + e ·) by
    simp [this, colength_conditions unit, Finset.sum_add_distrib, add_comm, mul_comm]
  refine le_antisymm (smul_le.2 fun a ha x hx => mem_conditions.2 fun i => ?_) fun x hx => above.mem_of_smul_mem unit ?_
  · rw [mulVec_smul, pow_add]; exact Ideal.mul_mem_mul ha (mem_conditions.1 hx i)
  rw [show t.det • x = t.cramer (t *ᵥ x) by simp [cramer_eq_adjugate_mulVec, adjugate_mul, smul_mulVec],
    pi_eq_sum_univ (t *ᵥ x), map_sum]
  refine sum_mem fun i _ => ?_
  rw [_root_.map_smul]
  have mem := mem_conditions.1 hx i
  rw [pow_add] at mem
  generalize (t *ᵥ x) i = z at mem
  refine Submodule.mul_induction_on mem (fun a ha b hb => ?_)
    fun a b ha hb => by rw [_root_.add_smul]; exact add_mem ha hb
  rw [mul_smul]
  refine smul_mem_smul ha (mem_conditions.2 fun j => ?_)
  rw [mulVec_smul, mulVec_cramer]
  by_cases c : i = j
  · exact Ideal.mul_mem_right _ _ (c ▸ hb)
  · simp [c]

theorem colength_pow : colength (𝔭.asIdeal ^ n • ⊤ : Submodule (𝓞 F) (ι → 𝓞 F)) = n * card ι := by
  simpa using Above.colength_smul (𝔭 := 𝔭) (ι := ι) (n := 0) le_top n

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem colength_copies (e : J × ι ≃ κ) : colength (copies e L) = card J * colength L := by
  let f : (κ → 𝓞 F) →ₗ[𝓞 F] J → (ι → 𝓞 F) ⧸ L := .pi fun j => L.mkQ ∘ₗ .funLeft _ _ fun i => e (j, i)
  have onto : Function.Surjective f := fun y => by
    choose x hx using fun j => L.mkQ_surjective (y j)
    exact ⟨fun k => x (e.symm k).1 (e.symm k).2, funext fun j => (congrArg L.mkQ (funext fun i => by simp)).trans (hx j)⟩
  have ker : copies e L = LinearMap.ker f := by simp only [f, LinearMap.ker_pi, LinearMap.ker_comp, ker_mkQ, copies]
  rw [colength, ker, (f.quotKerEquivOfSurjective onto).length_eq]
  simp [colength]

omit [NumberField F] [Fintype ι] in
theorem mem_points {U : Submodule F (ι → F)} : x ∈ points U ↔ algebraMap (𝓞 F) F ∘ x ∈ U := .rfl

omit [NumberField F] [Fintype ι] in
theorem above_reduce {U : Submodule F (ι → F)} : Above 𝔭 n (reduce 𝔭 n U) := le_sup_right

end FontaineMazurTheory.Format
