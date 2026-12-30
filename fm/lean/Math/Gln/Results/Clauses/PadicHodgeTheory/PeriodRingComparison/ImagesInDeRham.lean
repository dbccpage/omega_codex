import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.GaussRing

set_option autoImplicit false

noncomputable section

open WittVector PeriodRingTheory Filter Topology FontaineMazurTheory.Local.Periods ReciprocityAllWeights.LocalGlobalCompatibility.Ring
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => PadicComplexCompletion ℓ
local notation "𝐁" => Bmax ℓ
local notation "ι" => ιb ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "㏒" => lg ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "𝐃" => PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)
local notation "𝐅" => PeriodRingTheory.fil ℓ (FontaineMazurTheory.DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ)

namespace RingImages

open GaussRingLogarithms Polynomial

theorem mem_of_mul {A S : Type} [CommRing A] [CommRing S] {f : A →+* S} {u : A} (unit : IsUnit u) {x : S} (h : f u * x ∈ f.range) : x ∈ f.range := by
  obtain ⟨w, e⟩ := unit.exists_left_inv
  have := mul_mem (f.mem_range_self w) h
  rwa [← mul_assoc, ← map_mul, e, map_one, one_mul] at this

theorem poly_mem {A S : Type} [CommRing A] [CommRing S] (f : A[X] →+* S) {T : Subring S} (c : ∀ a, f (C a) ∈ T) (x : f X ∈ T) (P) : f P ∈ T := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add]; exact add_mem a b
  | monomial n a => rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; exact mul_mem (c a) (pow_mem x n)

theorem isUnit_logT (b : Laws ℓ) {e : PadicHodge.Fl ℓ} (he : e.untilt = 1) (ne : e ≠ 1) : IsUnit (algebraMap _ (PadicHodge.Bcris ℓ) (PadicHodge.logT e)) := by
  obtain ⟨a, ha⟩ := PadicHodge.exists_padicInt_untilt_rt_eq_ep_pow e he
  have a0 : a ≠ 0 := by
    rintro rfl
    have := PadicHodge.tilt_isAdicComplete_span_pb (p := ℓ)
    exact ne (sub_eq_zero.1 (PadicHodge.haus_dvd (PadicHodge.pb ℓ) fun k => by simpa using PadicHodge.pFlat_pow_dvd_sub_of_untilt_root_eq (ha k)))
  have := b.away.1
  rw [PadicHodge.logTeichmuller_eq_padicInt_mul_t a ha, PadicInt.unitCoeff_spec a0]
  simp only [map_mul, map_pow, map_natCast]
  exact (((((Units.isUnit _).map _).map _).map _).mul (b.away.2.pow _)).mul (IsLocalization.Away.algebraMap_isUnit _)

variable {v : PadicHodge.Fl ℓ →+* PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ} {F : PadicHodge.BdRPlus ℓ ≃+* PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)} (h : IsPlus v F)
include h

theorem mem_pdEnv {y} : y ∈ pdEnv ℓ 𝒪 ↔ ∃ s, F (crisPlus ℓ (PadicHodge.cc ℓ s)) = y := by
  obtain ⟨Q, hQ⟩ : ∃ Q : PadicHodge.Acris0 ℓ →+* 𝐃, ∀ s, F (crisPlus ℓ (PadicHodge.cc ℓ s)) = Q s := ⟨F.toRingHom.comp ((crisPlus ℓ).comp (PadicHodge.cc ℓ)), fun _ => rfl⟩
  have base (a) : Q (PadicHodge.ac ℓ a) = iota ℓ 𝒪 (WittVector.map v a) := (hQ _).symm.trans ((congrArg F (cris_base a)).trans (h.value a))
  simp only [hQ]
  refine ⟨fun hy => (Subring.closure_le (t := Q.range)).2 ?_ hy, ?_⟩
  · rintro y (⟨a, rfl⟩ | ⟨a, ker, n, e⟩) <;> obtain ⟨a, rfl⟩ := WittVector.map_surjective v h.tilt.bij.2 a
    · exact ⟨_, base a⟩
    obtain ⟨s, hs⟩ := PadicHodge.ex_γ ((h.tilt.ker a).1 ker) n
    have unit : IsUnit (n ! : 𝐃) := by
      simpa using (show (n ! : ℚ_[ℓ]) ≠ 0 from mod_cast n.factorial_ne_zero).isUnit.map (qp ℓ 𝒪)
    exact ⟨s, unit.mul_left_cancel (by rw [e, ← base, ← map_pow, ← hs, map_mul, map_natCast])⟩
  rintro ⟨⟨s, hs⟩, rfl⟩
  induction hs using Algebra.adjoin_induction with
  | algebraMap a => exact Subring.subset_closure (.inl ⟨_, (base a).symm⟩)
  | add x y hx hy a b => exact (map_add Q ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem a b
  | mul x y hx hy a b => exact (map_mul Q ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem a b
  | mem y hy =>
    obtain ⟨x, hx, n, e⟩ := id hy
    refine Subring.subset_closure (.inr ⟨_, (h.tilt.ker x).2 hx, n, ?_⟩)
    rw [← base, ← map_pow, ← map_natCast Q, ← map_mul]
    exact congrArg Q (Subtype.ext e)

variable (b : Base ℓ)
include b

theorem limit {z : PadicHodge.Acris ℓ} {s : ℕ → PadicHodge.Acris ℓ} (hs : ∀ k, (ℓ : PadicHodge.Acris ℓ) ^ k ∣ z - s k) (m N : ℕ) :
    ∀ᶠ k in atTop, ∃ a, F (crisPlus ℓ z) - F (crisPlus ℓ (s k)) - ℓ ^ N * iota ℓ 𝒪 a ∈ 𝐅 m :=
  (eventually_ge_atTop (N + m)).mono fun k le => by
    obtain ⟨w, e⟩ := hs k
    rw [← map_sub, ← map_sub, e, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    exact (h.integral_max b.cris.base.2 _).near le

theorem mem_Acris {y} : y ∈ PeriodRingTheory.Acris ℓ 𝒪 ↔ ∃ z, F (crisPlus ℓ z) = y := by
  constructor
  · rintro ⟨d, mem, step, lim⟩
    choose s hs using fun k => (mem_pdEnv h).1 (mem k)
    have := PadicHodge.acris_isAdicComplete_span_p (p := ℓ)
    obtain ⟨z, hz⟩ := PadicHodge.prec_dvd (ℓ : PadicHodge.Acris ℓ) (fun k => PadicHodge.cc ℓ (s k)) fun k => by
      obtain ⟨e, he, eq⟩ := step k
      obtain ⟨e, rfl⟩ := (mem_pdEnv h).1 he
      exact ⟨PadicHodge.cc ℓ e, b.cris.injective.1 (F.injective (by simpa only [map_sub, map_mul, map_pow, map_natCast, hs] using eq))⟩
    refine ⟨z, sub_eq_zero.1 (eq_zero_of_mem_fil fun m => mem_fil_of_forall 𝐂 fun N => ?_)⟩
    obtain ⟨k, ⟨a, ha⟩, a', ha'⟩ := ((limit h b hz m N).and (lim m N)).exists
    refine ⟨a - a', ?_⟩
    convert sub_mem ha ha' using 1
    rw [hs, map_sub]; ring
  rintro ⟨z, rfl⟩
  choose s hs using fun k => (PadicHodge.isCpl_cc_span_p.dense z k).imp fun _ => PadicHodge.mem_span_singleton_pow_iff_pow_dvd.1
  refine ⟨fun k => F (crisPlus ℓ (PadicHodge.cc ℓ (s k))), fun k => (mem_pdEnv h).2 ⟨_, rfl⟩, fun k => ?_, limit h b (by simpa only [map_natCast] using hs)⟩
  obtain ⟨e, he⟩ := PadicHodge.mem_span_singleton_pow_iff_pow_dvd.1 (PadicHodge.isCpl_cc_span_p.mem (s (k + 1) - s k) k (PadicHodge.mem_span_singleton_pow_iff_pow_dvd.2 (by
    convert dvd_sub (hs k) ((pow_dvd_pow _ k.le_succ).trans (hs (k + 1))) using 1
    rw [map_sub]; ring)))
  refine ⟨_, (mem_pdEnv h).2 ⟨e, rfl⟩, ?_⟩
  simpa only [map_sub, map_mul, map_pow, map_natCast] using congrArg (fun s => F (crisPlus ℓ (PadicHodge.cc ℓ s))) he

variable {f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ} (hf : ∀ x, f (algebraMap _ _ x) = toB ℓ (PadicAlgClosureIntegers₄ ℓ) (F x))
include hf

theorem range_cris : (f.toRingHom.comp (crisToDeRham ℓ).toRingHom).range = PeriodRingTheory.Bcris ℓ 𝒪 := by
  obtain ⟨c, hc⟩ : ∃ c, c = f.toRingHom.comp (crisToDeRham ℓ).toRingHom := ⟨_, rfl⟩
  have base (z) : c (algebraMap _ _ z) = toB ℓ 𝒪 (F (crisPlus ℓ z)) := hc ▸ (congrArg f (b.laws.toDeRham_cris.1 z)).trans (hf _)
  rw [← hc]
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    have := b.laws.away.1
    obtain ⟨n, z, e⟩ := IsLocalization.Away.surj (PadicHodge.tC ℓ) x
    obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := PadicHodge.Bcris ℓ) (PadicHodge.tC ℓ)).exists_left_inv
    have : x = algebraMap _ _ z * w ^ n := by rw [← e, mul_assoc, ← mul_pow, mul_comm _ w, hw, one_pow, mul_one]
    rw [this, map_mul, map_pow, base]
    refine mul_mem (Subring.subset_closure (.inl ⟨_, (mem_Acris h b).2 ⟨z, rfl⟩, rfl⟩)) (pow_mem (Subring.subset_closure (.inr
      ⟨_, ⟨_, fun one => PadicHodge.eps_ne (sub_eq_zero.2 (h.tilt.bij.1 (one.trans (map_one v).symm))), h.isLog_logT PadicHodge.untilt_epsilonRoot_pow_eq_one_and_ne_one.1⟩, ?_⟩)) n)
    rw [← base, ← map_mul]
    exact (congrArg c hw).trans (map_one c)
  · rintro s (⟨y, hy, rfl⟩ | ⟨t, ⟨e, ne, log⟩, one⟩)
    · obtain ⟨z, rfl⟩ := (mem_Acris h b).1 hy
      exact ⟨_, base z⟩
    obtain ⟨e, rfl⟩ := h.tilt.bij.2 e
    have he := h.tilt.sharp_iff.1 ((teichmuller_mem_fil 𝐂).1 (log_mem log))
    refine mem_of_mul (isUnit_logT b.laws he fun one => ne (by rw [one, map_one])) ?_
    rw [base, ← log_unique log (h.isLog_logT he), mul_comm, one]
    exact one_mem _

theorem range_st : (f.toRingHom.comp (semistableRingToDeRhamRing ℓ).toRingHom).range = PeriodRingTheory.Bst ℓ 𝒪 := by
  obtain ⟨c, hc⟩ : ∃ c, c = f.toRingHom.comp (semistableRingToDeRhamRing ℓ).toRingHom := ⟨_, rfl⟩
  have base (x) : c (C x) = f (crisToDeRham ℓ x) := hc ▸ congrArg f (eval₂_C _ _)
  have var {ϖ e} (he : e.untilt = 1) (eq : v (PadicHodge.pb ℓ) = ϖ * v e) :
      c (X - C (algebraMap _ _ (PadicHodge.logT e))) = toB ℓ 𝒪 (F (logPFlatDivP ℓ - crisPlus ℓ (PadicHodge.logT e))) := by
    rw [map_sub, base, b.laws.toDeRham_cris.1, hf, map_sub, map_sub, ← hf (logPFlatDivP ℓ), hc]
    exact congrArg (fun y => f y - _) (eval₂_X _ _)
  rw [← hc]
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    refine poly_mem c (fun a => Subring.subset_closure (.inl ((range_cris h b hf).le ⟨a, (base a).symm⟩))) ?_ x
    have eq : v (PadicHodge.pb ℓ) = v (PadicHodge.pb ℓ) * v 1 := by rw [map_one, mul_one]
    refine Subring.subset_closure (.inr ⟨_, ⟨_, h.isLog_div (map_one _) eq⟩, ?_⟩)
    rw [← var (map_one _) eq, PadicHodge.logTeichmuller_one, map_zero, map_zero, sub_zero]
  · rintro s (hs | ⟨u, ⟨ϖ, log⟩, rfl⟩)
    · obtain ⟨x, rfl⟩ := (range_cris h b hf).ge hs
      exact ⟨_, base x⟩
    obtain ⟨e, he, eq⟩ := h.exists_ratio ((inv_mul_mem_fil 𝐂).1 (log_mem log))
    exact ⟨_, (var he eq).trans (congrArg _ (log_unique (h.isLog_div he eq) log))⟩

theorem images : Images f := by
  refine ⟨Set.ext fun y => ⟨?_, ?_⟩, congrArg SetLike.coe (range_cris h b hf), congrArg SetLike.coe (range_st h b hf)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, (mem_Acris h b).2 ⟨z, rfl⟩, (hf _).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_Acris h b).1 hy
    exact ⟨z, hf _⟩

end RingImages

end MainClauses.ArithmeticGeometry.Ring
