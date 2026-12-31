import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.AffineSections
import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.AdicCompletion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases

noncomputable section

namespace RamanujanBound.Formal.Example

open TopologicalSpace Variety

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {I : Ideal X.A} [X.Homog I] {s : X.Form} {a : X.A} {m N : ℕ} {U : Opens (Pt I)}
  (w : X.G ≃+ ℤ) {n : ℤ}

include w in
omit [X.Projective] [X.Homog I] in
theorem isUnit_toSec (l : U ≤ opens I s) : IsUnit (toSec U s.val) := (exists_inv w l).elim fun _ h => .of_mul_eq_one _ h.2

variable (I s) in
def chart : s.Chart →ₐ[k] piece w (opens I s) 0 :=
  let φ := (X.ratios (Sec (opens I s))).val.comp (s.chartTo (isUnit_toSec w le_rfl))
  { toFun z := ⟨φ z, by
      obtain ⟨m, a, ha, rfl⟩ := s.exists_frac z
      obtain ⟨v, hv, e⟩ := exists_inv w (le_refl (opens I s))
      have c : φ (s.frac m a) * toSec _ s.val ^ m = toSec _ a := s.chartTo_spec (isUnit_toSec w le_rfl) ha
      simpa [← c, mul_assoc, ← mul_pow, e] using SetLike.mul_mem_graded (toSec_mem w ha) (SetLike.pow_mem_graded m hv)⟩
    map_one' := Subtype.ext φ.map_one
    map_mul' a b := Subtype.ext (φ.map_mul a b)
    map_zero' := Subtype.ext φ.map_zero
    map_add' a b := Subtype.ext (φ.map_add a b)
    commutes' c := Subtype.ext (φ.commutes c) }

omit [X.Projective] in
theorem chart_frac (ha : a ∈ X.deg (m • s.deg)) : toSec (opens I s) s.val ^ m * (chart I s w (s.frac m a)).1 = toSec _ a :=
  (mul_comm ..).trans (s.chartTo_spec (isUnit_toSec w le_rfl) ha)

variable (I) in
theorem map_chartIdeal (c : s.IsChart) : (s.chartIdeal I).map (algebraMap _ s.Away) = I.map (algebraMap _ _) := by
  refine Ideal.map_comap_le.antisymm (Ideal.map_le_iff_le_comap.2 (le_of_forms fun t h => ?_))
  obtain ⟨χ, d⟩ := c.exists_char
  have : χ (-t.deg) * algebraMap X.A _ t.val ∈ _ := Ideal.mem_map_of_mem (algebraMap s.Chart s.Away) (I := s.chartIdeal I)
    (x := ⟨_, Form.hasDeg_zero.1 (neg_add_cancel t.deg ▸ (d _).mul (Form.hasDeg_algebraMap t.mem))⟩) (Ideal.mul_mem_left (I.map _) _ (Ideal.mem_map_of_mem _ h))
  simpa [Form.chartIdeal, ← mul_assoc, ← χ.map_add_eq_mul] using Ideal.mul_mem_left _ (χ t.deg) this

theorem chartIdeal_pow (c : s.IsChart) : s.chartIdeal (I ^ N) = s.chartIdeal I ^ N := by
  cases subsingleton_or_nontrivial s.Away
  · exact Subsingleton.elim ..
  have := c.free
  rw [Form.chartIdeal, Ideal.map_pow, ← map_chartIdeal I c, ← Ideal.map_pow, Ideal.comap_map_eq_self_of_faithfullyFlat]

variable (I) in
theorem isCompletion (c : s.IsChart) :
    IsCompletion (chart I s w).toRingHom (s.chartIdeal I) fun N => (fil (opens I s) N).comap (algebraMap (piece w (opens I s) 0) _) := by
  have u (m N f) := Ideal.unit_mul_mem_iff_mem (x := f) (fil _ N) ((isUnit_toSec w (le_refl (opens I s))).pow m)
  refine ⟨fun _ _ l => Ideal.comap_mono (fil_anti l), fun N z => ?_, fun N f => ?_,
    fun f h => Subtype.ext (Sec.ext fun x m => eq_zero_of_small fun N => mem_fil.1 (h N) x m),
    fun f h => (exists_limit_deg (fun N => (f N).2) h).elim fun g h => ⟨⟨g, h.1⟩, h.2⟩⟩
  · obtain ⟨m, a, ha, rfl⟩ := s.exists_frac z
    refine (u m N (chart I s w _).1).symm.trans ?_
    rw [← chartIdeal_pow c, s.frac_mem_chartIdeal ha, chart_frac w ha]
    exact ⟨exists_pow_mul_mem (Ideal.le_radical c.mem_irr), fun ⟨m, h⟩ => (u m _ _).1 (by simpa using toSec_mem_fil h)⟩
  · obtain ⟨m, a, ha, e⟩ := exists_fraction (Ideal.le_radical c.mem_irr) le_rfl f.2 N
    refine ⟨s.frac m a, (u m N ((chart I s w _).1 - f)).1 ?_⟩
    rwa [mul_sub, chart_frac w (by simpa using ha), sub_mem_comm_iff]

omit [X.Projective] [X.Homog I] in
variable (I) in
theorem exists_units (c : s.IsChart) (n : ℤ) : ∃ u ∈ piece w (opens I s) n, IsUnit u := by
  obtain ⟨m, a, ha, l, d⟩ := c.unit (w.symm n)
  obtain ⟨v, hv, e⟩ := exists_inv w (le_refl (opens I s))
  exact ⟨_, by simpa using SetLike.mul_mem_graded (toSec_mem w ha) (SetLike.pow_mem_graded m hv),
    (isUnit_of_dvd_unit (map_dvd (toSec _) d) (by rw [map_pow]; exact (isUnit_toSec w le_rfl).pow l)).mul ((IsUnit.of_mul_eq_one_right _ e).pow m)⟩

variable {w} in
theorem mem_pow_of_fil (c : s.IsChart) {f : Sec (opens I s)} (m : f ∈ piece w _ n) (h : f ∈ fil _ N) : f ∈ I.map (toSec _) ^ N := by
  obtain ⟨u, hu, unit⟩ := exists_units I w c (-n)
  have l : ((s.chartIdeal I).map (chart I s w).toRingHom).map (algebraMap _ (Sec (opens I s))) = I.map (toSec _) := by
    have := congrArg (Ideal.map (IsLocalization.Away.lift s.val (g := algebraMap X.A (Sec (opens I s))) (isUnit_toSec w le_rfl))) (map_chartIdeal I c)
    simp only [Ideal.map_map] at this ⊢
    exact this.trans (congrArg (Ideal.map · I) (IsLocalization.Away.lift_comp ..))
  rw [← Ideal.unit_mul_mem_iff_mem _ unit, ← l, ← Ideal.map_pow, ← (isCompletion I w c).eq_pow]
  let g : piece w (opens I s) 0 := ⟨u * f, by simpa using SetLike.mul_mem_graded hu m⟩
  exact Ideal.subset_span ⟨g, Ideal.mul_mem_left (fil _ N) u h, rfl⟩

abbrev ideal₀ (U : Opens (Pt I)) : Ideal (piece w U 0) := (I.map (toSec U)).comap (algebraMap (piece w U 0) (Sec U))

theorem ideal₀_eq (c : s.IsChart) : ideal₀ w (opens I s) = (s.chartIdeal I).map (chart I s w).toRingHom := by
  rw [← pow_one (Ideal.map _ (s.chartIdeal I)), ← (isCompletion I w c).eq_pow]
  exact le_antisymm (fun f h => pow_le_fil (by simpa using h)) fun f h => by simpa using mem_pow_of_fil c f.2 h

theorem exists_chart_sub (c : s.IsChart) (f : piece w (opens I s) 0) : ∃ z, chart I s w z - f ∈ ideal₀ w _ :=
  ((isCompletion I w c).dense 1 f).imp fun z h => by simpa using mem_pow_of_fil c (chart I s w z - f).2 h

theorem finiteType (c : s.IsChart) : Algebra.FiniteType k (piece w (opens I s) 0 ⧸ ideal₀ w (opens I s)) :=
  .of_surjective ((Ideal.Quotient.mkₐ k _).comp (chart I s w)) <| Ideal.Quotient.mk_surjective.forall.2 fun f =>
    (exists_chart_sub w c f).imp fun _ => Ideal.Quotient.eq.2

variable (I) in
theorem exists_basis {p d : ℕ} [Fact p.Prime] [CharP k p] (c : s.IsChart) (B : X.PBasis p d) (h : B.s.val ∣ s.val) :
    ∃ z : Fin d → s.Chart, Formal.IsPBasis p fun i => chart I s w (z i) := by
  obtain ⟨z, -, b⟩ := B.isPBasis p d (.powers s.val) s.Away (s.isUnit_away_iff.2 ⟨1, by simpa⟩)
  have : CharDvd s.Chart p := .map p (algebraMap k _)
  have : CharDvd (piece w (opens I s) 0) p := .map p (algebraMap k _)
  have := (isCompletion I w c).isFrobBasis b
  simp only [map_smallMonomial] at this
  exact ⟨z, this⟩

variable [IsAlgClosed k]

omit [X.Homog I] in
theorem ev_of_fil {x : Pt I} (h : x ∈ U) {f g : Sec U} (m : f - g ∈ fil U (N + 1)) : ev h f = ev h g := by
  simpa [sub_eq_zero] using ev_eq_zero h (mem_fil.1 (fil_anti (Nat.le_add_left 1 N) m) x h)

theorem exists_point (c : s.IsChart) (φ : piece w (opens I s) 0 →ₐ[k] k) (z : ∀ f ∈ ideal₀ w _, φ f = 0) :
    ∃ x, ∃ h : x ∈ opens I s, ∀ f : piece w (opens I s) 0, ev h f = φ f := by
  obtain ⟨ξ, hξ, e⟩ := Form.exists_prime_eq (Ideal.le_radical c.mem_irr) ⟨_, RingHom.ker_isPrime (φ.comp (chart I s w))⟩
  have e : s.chartIdeal ξ.ideal = RingHom.ker (φ.comp (chart I s w)) := congrArg PrimeSpectrum.asIdeal e
  have l : I ≤ ξ.ideal := (c.isAffine.chartIdeal_le_iff hξ).1 (e ▸ fun a h => z _ ((ideal₀_eq w c).ge (Ideal.mem_map_of_mem _ h)))
  obtain ⟨y, le, max, h⟩ := Point.exists_isMax_notMem hξ
  let x : Pt I := ⟨y, l.trans le, max⟩
  have h : x ∈ opens I s := h
  have key (b) (m : φ (chart I s w b) = 0) : ev h (chart I s w b) = 0 := by
    obtain ⟨n, a, ha, rfl⟩ := s.exists_frac b
    simpa [value_ne_zero.2 h, value_of_mem (x := x) (le ((Form.frac_mem_point hξ ha).1 (e.ge m)))] using congrArg (ev h) (chart_frac w ha)
  refine ⟨x, h, fun f => ?_⟩
  obtain ⟨b, m⟩ := exists_chart_sub w c f
  rw [← ev_of_fil h (N := 0) (f := chart I s w b) (g := f) (pow_le_fil (by simpa using m))]
  simpa [sub_eq_zero] using key (b - algebraMap k _ (φ f)) (by simpa using z _ m)

end RamanujanBound.Formal.Example
