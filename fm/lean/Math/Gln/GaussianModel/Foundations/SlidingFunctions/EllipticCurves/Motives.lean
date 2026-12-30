import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Invariants
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic
import Gln.GaussianModel.Foundations.Statement.SatoTate
import Gln.GaussianModel.Foundations.Statement.RiemannHypothesisMotives

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Systems
open Consequences (poles)
open scoped Classical

variable [Calculus] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : System k ℓ}

theorem dense_frobenius {Q : HeightOneSpectrum (𝓞 k) → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) :
    Dense {σ | ∃ 𝔭, Q 𝔭 ∧ (normOf 𝔭).Prime ∧ IsFrobAt 𝔭 σ} := by
  have o := k.fixingSubgroup_isOpen
  have big := ((eventually_cofinite.1 h).image primeOf).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at big
  refine ((Densities.chebotarev ((usual_of_eventually (inertia_le_of_isOpen o)).and (usual_le_atTop big))).preimage o.isOpenMap_subtype_val).mono ?_
  rintro σ ⟨p, hp, ⟨l, n⟩, f⟩
  obtain ⟨𝔭, e, s, -⟩ := Ideals.exists_selects hp f l
  replace e := (e _).2 ⟨1, rfl⟩
  have d : degOf (𝔭 1) = 1 := Nat.dvd_one.1 ((s 1).pow_mem.1 (by simp only [inv_one, one_mul, mul_one, pow_one]; exact σ.2))
  exact ⟨𝔭 1, by_contra fun q => n ⟨_, q, e⟩, by simpa [Ideals.normOf_eq, d, e], by simpa [d] using (s 1).isFrobAt⟩

theorem infinite_primes : Infinite (HeightOneSpectrum (𝓞 k)) :=
  ⟨fun _ => by simpa using (dense_frobenius (k := k) (Q := fun _ => False) (by simp)).nonempty⟩

theorem poles_eq (c : Consequences.Choices) :
    poles S ι = (pieces k.fixingSubgroup (S.char ι)).countP fun u => ∃ j, u = unit k.fixingSubgroup * ⇑(cycloPow ι j) := by
  have s : Consequences.Splits (fun σ => ι (S.ρ σ).trace) ((pieces k.fixingSubgroup (S.char ι)).map fun u σ => u σ.1) := by
    refine ⟨funext fun σ => ?_, Multiset.forall_mem_map_iff.2 fun u m => ?_⟩
    · simpa [Pi.multiset_sum_apply, System.char, S.f_eq_char] using congrFun (S.isChar ι).sum_pieces σ
    obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
    exact ⟨d, ρ, i, by simp⟩
  have u := c.splits _ _ (S.hom ι)
  rw [show (fun σ => (S.hom ι σ).trace) = fun σ => ι (S.ρ σ).trace from funext fun _ => (map_sum ι ..).symm] at u
  rw [poles, Consequences.occurrences, u.unique (Classical.epsilon_spec ⟨_, s⟩) s, Multiset.countP_map, Multiset.countP_eq_card_filter]
  refine congrArg _ (Multiset.filter_congr fun u m => exists_congr fun j => ⟨fun e => funext fun σ => ?_, fun e => funext fun σ => by simp [e]⟩)
  by_cases h : σ ∈ k.fixingSubgroup
  · simpa [unit_of_mem h] using (congrFun e ⟨σ, h⟩).symm
  · simp [unit_of_notMem h, (isIrr_of_mem m).isChar.eq_zero h]

theorem hasMult {H : Subgroup GalQ} {f} (h : IsChar H f) (χ : GalQ →* ℂ) : HasMult (fun σ : H => f σ) (fun σ => χ σ) (mult H f (unit H * ⇑χ)) := by
  obtain ⟨d, ρ, i, e⟩ := isIrr_hom (H := H) χ
  obtain ⟨c, sub, a, b⟩ := Characters.separate 1 (parts H f) i
  simp only [mul_one, e] at a b
  let I : (H → ℂ) →ₗ[ℂ] ℂ := ∑ g : c.support, c g • .proj ⟨g, sub g.2⟩
  have key (u : GalQ → ℂ) (σ) : I (fun g => u (g * σ)) = convolve c u σ := by
    simpa [I, convolve, Finsupp.sum] using c.support.sum_attach fun g => c g * u (g * σ)
  refine ⟨I, .trans (congrArg I (by simp)) ((key (unit H * ⇑χ) 1).trans (by rw [a]; simp)), fun σ => (key f σ).trans ?_⟩
  have : convolve c f σ = ∑ u ∈ parts H f, mult H f u * convolve c u σ := by
    conv_lhs => rw [← h.sum_parts]
    simp only [convolve, Finsupp.sum, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, nsmul_eq_mul (α := ℂ), mul_left_comm (c _)]
    exact Finset.sum_comm
  rw [this, Finset.sum_eq_single (unit H * ⇑χ) (fun u m n => by simp [b u m (isIrr_of_mem (mem_parts.1 m)) n])
    fun n => by simp [mult_eq_zero.2 (mem_parts.not.1 n)], a]
  simp

variable (S ι) in
def IsPure (w : ℤ) : Prop := ∀ᶠ 𝔭 in cofinite, ∀ z ∈ ((S.ρ (frobAt 𝔭)).charpoly.map ι).roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)

variable {w : ℤ} (h : IsPure ι S w)
include h

theorem IsPure.weight_eq {u} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) {v : ℤ}
    (e : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, ∀ z ∈ eigen u (frobAt 𝔭).1, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((v : ℝ) / 2)) : v = w := by
  have := infinite_primes (k := k)
  obtain ⟨𝔭, a, b⟩ := (e.and h).exists
  have i := isIrr_of_mem m
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (i.dim_pos.trans_eq (i.isChar.card_eigen (frobAt 𝔭).2).symm)
  rw [← S.eigen_char, (S.isChar ι).eigen_eq_bind (frobAt 𝔭).2] at b
  have one : (1 : ℝ) < normOf 𝔭 := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  simpa [Real.rpow_right_inj (one_pos.trans one) one.ne'] using (a z hz).symm.trans (b z (Multiset.mem_bind.2 ⟨u, m, hz⟩))

theorem IsPure.power {j} (m : unit k.fixingSubgroup * ⇑(cycloPow ι j) ∈ pieces k.fixingSubgroup (S.char ι)) : 2 * j = w :=
  h.weight_eq m <| S.eventually_goodAt.mono fun 𝔭 g => by
    rw [System.goodAt_iff] at g
    rw [eigen_eq (s := {cycloPow ι j (frobAt 𝔭).1}) fun n => by rw [Pi.mul_apply, unit_of_mem (pow_mem (frobAt 𝔭).2 n), map_pow]; simp]
    simp [cyclo_frobAt (Ideals.isFrobAt_frobAt 𝔭) g.inertia_le g.ne]

theorem IsPure.poles_odd (c : Consequences.Choices) (o : Odd w) : poles S ι = 0 := by
  rw [poles_eq c, Multiset.countP_eq_zero]
  rintro _ m ⟨j, rfl⟩
  have := h.power m
  grind

theorem IsPure.poles_even (c : Consequences.Choices) {j} (e : w = 2 * j) :
    HasMult (fun σ => ι (S.ρ σ).trace) (fun σ => cyclo ι σ ^ j) (poles S ι) := by
  convert hasMult (S.isChar ι) (cycloPow ι j) using 2
  · simp [System.char, S.f_eq_char]
  · rfl
  rw [poles_eq c]
  refine Multiset.countP_congr rfl fun u m => propext ⟨?_, fun e => ⟨j, e.symm⟩⟩
  rintro ⟨i, rfl⟩
  rw [show i = j by have := h.power m; omega]

omit h in
theorem mean_motive (law : SatoTate.Orthogonality) {U : Motive S ι} (hU : U.HasWeight w) :
    SatoTate.HasMean (fun 𝔭 : HeightOneSpectrum (𝓞 k) => U.char (frobAt 𝔭) / SatoTate.size w 𝔭)
      (if ∃ j, U.char = unit k.fixingSubgroup * ⇑(cycloPow ι j) then 1 else 0) := by
  obtain ⟨S', e⟩ := (IsSystem.unit (ι := ι) k.fixingSubgroup_isOpen).exists_system rfl
  obtain ⟨V, hV⟩ := (Links.mem_pieces (S := S') (ι := ι) (u := unit k.fixingSubgroup)).1 (by simp [e, isIrr_unit.pieces_eq])
  have one (σ) : (V.ρ σ).trace = 1 := by simpa using congrFun hV σ.1
  have zero : V.HasWeight 0 := fun 𝔭 σ _ _ => by
    rw [← Systems.eigen_char, eigen_eq (s := {1}) fun n => by simpa [one, -SubmonoidClass.coe_pow, -map_pow] using char_coe V.ρ (σ ^ n)]
    simp
  have twist : U.IsTwist V ↔ ∃ j, U.char = unit k.fixingSubgroup * ⇑(cycloPow ι j) := by
    rw [U.isTwist_iff, hV, neg_surjective.exists]
    refine exists_congr fun j => funext_iff.trans (.trans (forall_congr' fun σ => ?_) funext_iff.symm)
    simp only [Pi.mul_apply, cycloPow_apply, zpow_neg]
    rw [eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ cyclo_ne_zero), mul_comm, eq_comm]
  have := law k ℓ S S' ι U V w 0 hU zero frobAt (.of_forall Ideals.isFrobAt_frobAt)
  have size (𝔭 : HeightOneSpectrum (𝓞 k)) : SatoTate.size 0 𝔭 = 1 := by simp [SatoTate.size]
  rw [if_congr twist rfl rfl] at this
  simpa only [one, size, div_one, map_one, mul_one, char_coe] using this

theorem IsPure.mean (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality) :
    Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, ι (S.ρ (frobAt 𝔭)).trace / SatoTate.size w 𝔭) /
      {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 (poles S ι)) := by
  choose T hT using fun x => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) x).preimage (f := HeightOneSpectrum.asIdeal)
    fun _ _ _ _ => HeightOneSpectrum.ext).exists_finset_coe
  replace hT (x) : {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x} = T x := (hT x).symm
  have sum (σ : k.fixingSubgroup) : ι (S.ρ σ).trace = (pieces k.fixingSubgroup (S.char ι)).sum σ := by
    simp [(S.isChar ι).sum_pieces, System.char, S.f_eq_char]
  simp only [poles_eq c, sum]
  obtain ⟨s, e, sub⟩ : ∃ s, pieces k.fixingSubgroup (S.char ι) = s ∧ s ⊆ pieces k.fixingSubgroup (S.char ι) := ⟨_, rfl, fun _ => id⟩
  rw [e]
  clear e
  induction s using Multiset.induction with | empty => simp | cons u s ih => ?_
  obtain ⟨m, rest⟩ := Multiset.cons_subset.1 sub
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  obtain ⟨v, hv, -⟩ := purity k ℓ S ι U
  obtain rfl : v = w := h.weight_eq m (S.eventually_goodAt.mono fun 𝔭 g => Systems.eigen_char U.ρ _ ▸ hv 𝔭 _ g (Ideals.isFrobAt_frobAt 𝔭))
  simpa only [Multiset.countP_cons, hT, finsum_mem_coe_finset, Multiset.sum_cons, Pi.add_apply, add_div, Finset.sum_add_distrib, Nat.add_comm _ (ite ..),
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using (mean_motive law hv).natural.add (ih rest)

end GaussianFoundations.SlidingFunctions.Elliptic
