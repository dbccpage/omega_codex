import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Ratios

noncomputable section
namespace RamanujanBound.Variety.Form
variable {k : Type} [CommRing k] {X : Variety k} {s t : X.Form} {x y : X.Point} {a : X.A} {n : ℕ}

structure IsAffine (s : X.Form) : Prop where
  mem_irr : s.val ∈ X.irr.radical
  cone {x : X.Point} (g : X.G) : s.val ∉ x.ideal → ∃ n : ℕ, g + n • s.deg ∈ x.cone

theorem pow_notMem_point (h : s.val ∉ x.ideal) (n : ℕ) : s.val ^ n ∉ x.ideal := mt (x.isPrime.mem_of_pow_mem n) h

theorem IsChart.isAffine (h : s.IsChart) : s.IsAffine := by
  refine ⟨Ideal.le_radical h.mem_irr, fun g hx => ?_⟩
  obtain ⟨n, a, ha, m, d⟩ := h.unit g
  exact ⟨n, a, ha, fun e => pow_notMem_point hx m (Ideal.mem_of_dvd _ d e)⟩

theorem irr_not_le_prime (hs : s.val ∈ X.irr.radical) {q : Ideal X.A} [i : q.IsPrime] (h : s.val ∉ q) : ¬ X.irr ≤ q := fun l => h (i.radical_le_iff.2 l hs)

theorem isAffine_of_ample {h : X.G} (hh : X.Ample h) (hs : s.val ∈ X.irr.radical) : s.IsAffine := by
  refine ⟨hs, fun {x} g hx => ?_⟩
  obtain ⟨J, l, hJ⟩ := zorn_le_nonempty₀ {J : Ideal X.A | X.Homog J ∧ ∀ n, s.val ^ n ∉ J} (fun c hc ch J m =>
    ⟨sSup c, ⟨⟨.sSup fun I m => (hc m).1.out⟩, fun n e => by
      obtain ⟨I, m, e⟩ := (Submodule.mem_sSup_of_directed ⟨J, m⟩ ch.directedOn).1 e
      exact (hc m).2 n e⟩, fun _ => le_sSup⟩) x.ideal ⟨inferInstance, pow_notMem_point hx⟩
  have := hJ.1.1
  obtain ⟨q, _, l', d⟩ := J.exists_le_prime_disjoint (.powers s.val) (Set.disjoint_right.2 (by rintro _ ⟨n, rfl⟩; exact hJ.1.2 n))
  let z := Point.of q (irr_not_le_prime hs (Set.disjoint_right.1 d (Submonoid.mem_powers _)))
  obtain ⟨m, ⟨a, ha, na⟩, b, hb, nb⟩ := ((hh z g).and (hh z 0)).exists
  obtain ⟨n, e⟩ : ∃ n, s.val ^ n ∈ Ideal.span {b} ⊔ J := by
    by_contra! e
    have : X.Homog (.span {b}) := X.homog_span fun _ h => ⟨_, h ▸ hb⟩
    exact nb (le_core.2 l' (hJ.2 ⟨inferInstance, e⟩ le_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self b))))
  obtain ⟨c, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 e
  have e := congrArg (X.O.proj (n • s.deg)) e
  rw [map_add, X.O.proj_of_mem (X.pow_mem s.mem n), ← smul_eq_mul, X.O.proj_smul_right hb] at e
  refine ⟨n, a * X.O.proj (n • s.deg - (0 + m • h)) c, X.mul_mem ha (X.O.proj_mem _ c), fun i => ?_⟩
  refine Set.disjoint_right.1 d ⟨n, e.symm⟩ (add_mem (q.mul_mem_right _ ?_) (l' (X.O.proj_mem_of_mem (S := J) hj _)))
  exact (Ideal.IsPrime.mem_or_mem ‹_› (l' (l i))).resolve_left (mt (mem_core ha).2 na)

theorem isAffine [X.Projective] (hs : s.val ∈ X.irr.radical) : s.IsAffine :=
  isAffine_of_ample (Projective.exists_polarises (X := X)).choose_spec.ample hs

theorem IsAffine.mul (h : s.IsAffine) (t : X.Form) : (s * t).IsAffine := by
  refine ⟨Ideal.mul_mem_right _ _ h.mem_irr, fun {x} g hx => ?_⟩
  obtain ⟨n, a, ha, na⟩ := h.cone g (mt (x.ideal.mul_mem_right _) hx)
  exact ⟨n, _, X.mul_mem ha (X.pow_mem t.mem n) (by simp [add_assoc]), x.isPrime.mul_notMem na (pow_notMem_point (mt (x.ideal.mul_mem_left _) hx) n)⟩

theorem IsAffine.exists_mul (h : s.IsAffine) (hx : s.val ∉ x.ideal) (b : X.Form) : ∃ n : ℕ, ∃ c ∉ x.ideal, c * b.val ∈ X.deg (n • s.deg) := by
  obtain ⟨n, c, hc, nc⟩ := h.cone (-b.deg) hx
  exact ⟨n, c, nc, X.mul_mem hc b.mem⟩

theorem frac_mem_point (hx : s.val ∉ x.ideal) (ha : a ∈ X.deg (n • s.deg)) : s.frac n a ∈ s.chartIdeal x.ideal ↔ a ∈ x.ideal := by
  simp [s.frac_mem_chartIdeal ha, x.isPrime.mul_mem_iff_mem_or_mem, pow_notMem_point hx]

theorem isUnit_germ (hx : s.val ∉ x.ideal) {z : s.Chart} : IsUnit (x.germ hx z) ↔ z ∉ s.chartIdeal x.ideal := by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  rw [s.isUnit_chartTo _ ha, x.isUnit_ring_iff, frac_mem_point hx ha]

theorem comap_germ (hx : s.val ∉ x.ideal) : (IsLocalRing.maximalIdeal x.Local).comap (x.germ hx) = s.chartIdeal x.ideal :=
  Ideal.ext fun _ => (isUnit_germ hx).not_left

def prime (hx : s.val ∉ x.ideal) : PrimeSpectrum s.Chart := ⟨s.chartIdeal x.ideal, comap_germ hx ▸ inferInstance⟩

theorem frac_mem_prime (hx : s.val ∉ x.ideal) (ha : a ∈ X.deg (n • s.deg)) : s.frac n a ∈ (prime hx).asIdeal ↔ a ∈ x.ideal := frac_mem_point hx ha

theorem IsAffine.chartIdeal_le_iff (h : s.IsAffine) {I : Ideal X.A} [X.Homog I] (hx : s.val ∉ x.ideal) :
    s.chartIdeal I ≤ s.chartIdeal x.ideal ↔ I ≤ x.ideal := by
  refine ⟨fun l => le_of_forms fun b hb => ?_, s.chartIdeal_mono⟩
  obtain ⟨n, c, nc, m⟩ := h.exists_mul hx b
  exact (x.isPrime.mem_or_mem ((frac_mem_point hx m).1 (l ((s.frac_mem_chartIdeal m).2 ⟨0, I.mul_mem_left _ (I.mul_mem_left _ hb)⟩)))).resolve_left nc

theorem exists_prime_eq (hs : s.val ∈ X.irr.radical) (p : PrimeSpectrum s.Chart) : ∃ (x : X.Point) (hx : s.val ∉ x.ideal), prime hx = p := by
  let I : Ideal X.A :=
    { carrier := {b | ∀ c n, s.frac n (c * b) ∈ p.asIdeal}
      zero_mem' := by simp
      add_mem' := fun h h' c n => by rw [mul_add, map_add]; exact add_mem (h c n) (h' c n)
      smul_mem' := fun a b h c n => by rw [smul_eq_mul, ← mul_assoc]; exact h _ n }
  let S : Submonoid X.A :=
    { carrier := {a | ∃ n : ℕ, a ∈ X.deg (n • s.deg) ∧ s.frac n a ∉ p.asIdeal}
      one_mem' := pow_zero s.val ▸ ⟨0, X.pow_mem s.mem 0, s.frac_self 0 ▸ p.asIdeal.one_notMem⟩
      mul_mem' := fun ⟨m, ha, na⟩ ⟨n, hb, nb⟩ => ⟨m + n, X.mul_mem ha hb (add_smul ..).symm, s.frac_mul ha .. ▸ p.isPrime.mul_notMem na nb⟩ }
  obtain ⟨q, _, l, d⟩ := I.exists_le_prime_disjoint S (Set.disjoint_right.2 fun a ⟨n, _, na⟩ h => na (by simpa using h 1 n))
  have hq : s.val ∉ q := Set.disjoint_right.1 d (pow_one s.val ▸ ⟨1, X.pow_mem s.mem 1, s.frac_self 1 ▸ p.asIdeal.one_notMem⟩)
  refine ⟨.of q (irr_not_le_prime hs hq), fun h => hq (core_le h), PrimeSpectrum.ext (Ideal.ext fun z => ?_)⟩
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  rw [frac_mem_prime _ ha, Point.of_ideal, mem_core ha]
  refine ⟨fun h => by_contra fun e => Set.disjoint_left.1 d h ⟨n, ha, e⟩, fun h => l fun c m => ?_⟩
  rw [← s.frac_cancel n, show s.val ^ n * (c * a) = a * (s.val ^ n * c) by ring, ← s.frac_mul ha]
  exact Ideal.mul_mem_right _ _ h

def IsAffine.primes (h : s.IsAffine) : {x : X.Point // s.val ∉ x.ideal} ≃o PrimeSpectrum s.Chart :=
  .ofSurjective (.ofMapLEIff (fun x => prime x.2) fun _ y => h.chartIdeal_le_iff y.2) fun p =>
    have ⟨x, hx, e⟩ := exists_prime_eq h.mem_irr p
    ⟨⟨x, hx⟩, e⟩

@[simp] theorem IsAffine.primes_apply (h : s.IsAffine) (x : {x : X.Point // s.val ∉ x.ideal}) : h.primes x = prime x.2 := rfl

theorem comap_prime {k' : Type} [CommRing k'] {Y : Variety k'} (f : Map Y X) {y : Y.Point} (hy : (f.form s).val ∉ y.ideal) :
    (prime hy).comap (f.onChart s) = prime (mt (f.mem_pt s.mem).1 hy) := by
  refine PrimeSpectrum.ext (Ideal.ext fun z => ?_)
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, f.onChart_frac s ha, frac_mem_prime _ ha, frac_mem_prime _ (by simpa using f.map_mem ha), f.mem_pt ha]

theorem isLocalization_ratios {B : Type} [CommRing B] [Algebra X.A B] [Algebra k B] [IsScalarTower k X.A B] (u : IsUnit (algebraMap X.A B s.val))
    (N : Submonoid s.Chart) (unit : ∀ z ∈ N, IsUnit (s.chartTo u z))
    (den : ∀ b : X.Form, IsUnit (algebraMap X.A B b.val) → ∃ (n : ℕ) (c : X.A), c * b.val ∈ X.deg (n • s.deg) ∧ s.frac n (c * b.val) ∈ N)
    (zero : ∀ a : X.Form, algebraMap X.A B a.val = 0 → ∃ b : X.Form, IsUnit (algebraMap X.A B b.val) ∧ b.val * a.val = 0) :
    letI := (s.chartTo u).toAlgebra; IsLocalization N (X.ratios B) := by
  let := (s.chartTo u).toAlgebra
  refine (isLocalization_iff ..).2 ⟨fun z => unit _ z.2, fun z => ?_, fun {z w} e => ?_⟩
  · obtain ⟨g, a, ha, b, hb, v, e⟩ := z.2
    obtain ⟨n, c, m, hN⟩ := den ⟨g, b, hb⟩ v
    obtain ⟨d, hd, e'⟩ := exists_cofactor hb m (dvd_mul_left ..)
    refine ⟨⟨s.frac n (a * d), _, hN⟩, Subtype.ext ((u.pow n).mul_right_cancel ?_)⟩
    change z.1 * (s.chartTo u _).1 * _ = (s.chartTo u _).1 * _
    rw [mul_assoc, s.chartTo_spec u m, s.chartTo_spec u (X.mul_mem ha hd), ← e', map_mul, map_mul, ← mul_assoc, e]
  · obtain ⟨m, a, ha, e'⟩ := s.exists_frac (z - w)
    obtain ⟨b, v, o⟩ := zero ⟨_, a, ha⟩ ((s.chartTo_eq_zero u ha).1 (by rw [← e', map_sub]; exact sub_eq_zero.2 e))
    obtain ⟨n, c, m, hN⟩ := den b v
    exact ⟨⟨_, hN⟩, by rw [← sub_eq_zero, ← mul_sub, e', s.frac_mul m, mul_assoc, o, mul_zero, map_zero]⟩

theorem IsAffine.isLocalization (h : s.IsAffine) (hx : s.val ∉ x.ideal) :
    letI := (x.germ hx).toAlgebra; IsLocalization.AtPrime x.Local (prime hx).asIdeal := by
  refine isLocalization_ratios _ _ (fun _ => (isUnit_germ hx).2) (fun b u => ?_) fun a e => ?_
  · obtain ⟨n, c, nc, m⟩ := h.exists_mul hx b
    exact ⟨n, c, m, mt (frac_mem_prime hx m).1 (x.isPrime.mul_notMem nc (x.isUnit_ring_iff.1 u))⟩
  · simpa only [x.isUnit_ring_iff] using (x.algebraMap_ring_eq_zero a.mem).1 e

theorem isLocalization_chartRes (h : ∃ m, s.val ∣ t.val ^ m) (ha : a ∈ X.deg (n • s.deg)) (d : ∃ m, a ∣ t.val ^ m) (d' : ∃ m, t.val ∣ (s.val * a) ^ m) :
    letI := (s.chartRes h).toAlgebra; IsLocalization.Away (s.frac n a) t.Chart := by
  refine isLocalization_ratios _ _ ?_ (fun b u => ?_) fun b e => ?_
  · rintro _ ⟨m, rfl⟩
    rw [map_pow]
    exact ((s.isUnit_chartTo _ ha).2 (t.isUnit_away_iff.2 d)).pow m
  · obtain ⟨i, u⟩ := t.isUnit_away_iff.1 u
    obtain ⟨j, d'⟩ := d'
    obtain ⟨c, e⟩ := u.trans (pow_dvd_pow_of_dvd d' i)
    have m : s.val * a ∈ X.deg ((1 + n) • s.deg) := X.mul_mem s.mem ha (by module)
    refine ⟨(1 + n) * (j * i), c, ?_⟩
    rw [mul_comm c, ← e, ← pow_mul, ← s.frac_pow m]
    exact ⟨by rw [mul_comm (1 + n), mul_smul]; exact X.pow_mem m _, j * i, by rw [← s.frac_cancel 1 n, pow_one]⟩
  · obtain ⟨⟨_, m, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (.powers t.val) ..).1 e
    exact ⟨t ^ m, t.isUnit_away_pow m, e⟩

theorem isLocalization_mul (ht : t.val ∈ X.deg (n • s.deg)) : IsLocalization.Away (s.frac n t.val) (s * t).Chart :=
  isLocalization_chartRes ⟨1, by simp⟩ ht ⟨1, by simp⟩ ⟨1, by simp⟩

theorem IsChart.isLocalization_mul (h : s.IsChart) (t : X.Form) : ∃ z : s.Chart, IsLocalization.Away z (s * t).Chart := by
  obtain ⟨n, a, ha, m, d⟩ := h.unit (-t.deg)
  refine ⟨_, isLocalization_chartRes (n := n) ⟨1, by simp⟩ (X.mul_mem ha t.mem) ⟨m + 1, ?_⟩ ⟨1, a, by rw [val_mul]; ring⟩⟩
  rw [val_mul, pow_succ, mul_pow]
  exact mul_dvd_mul (d.mul_right _) (dvd_mul_left ..)

theorem exists_isLocalization (z : s.Chart) : ∃ t : X.Form, IsLocalization.Away z (s * t).Chart ∧
    ∀ (x : X.Point) (hx : s.val ∉ x.ideal), t.val ∈ x.ideal ↔ z ∈ (prime hx).asIdeal := by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  exact ⟨⟨_, a, ha⟩, isLocalization_mul (t := ⟨_, a, ha⟩) ha, fun x hx => (frac_mem_prime hx ha).symm⟩

theorem chartRes_bijective (h : ∃ m, s.val ∣ t.val ^ m) (h' : ∃ m, t.val ∣ s.val ^ m) : Function.Bijective (s.chartRes h) := by
  let := (s.chartRes h).toAlgebra
  have := isLocalization_chartRes h (X.pow_mem s.mem 0) ⟨0, by simp⟩ (by simpa)
  rw [frac_self] at this
  exact (IsLocalization.atOne s.Chart t.Chart).bijective

end RamanujanBound.Variety.Form
