import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n N : ℕ} {c : Chain n} {a r r' t t' z z' : ℝ} {v : Fin n → ℤ} {x y : Fin n → 𝔸} {g h : GL (Fin n) 𝔸} {A : Matrix (Fin n) (Fin n) ℤ}

structure Fixes (c : Chain n) (g : GL (Fin n) 𝔸) (z z' : ℝ) : Prop where
  G (φ : Test (Fin n) ℝ) : c.G (g⁻¹ • φ) = c.G φ + φ 0 * z - (∫ x, φ x) * z'
  det : absDet g = 1
  nonneg : 0 ≤ z
  nonneg' : 0 ≤ z'

def Inside (H : AddSubgroup (Fin n → 𝔸)) (g : GL (Fin n) 𝔸) : Prop := ∀ x ∈ H, real x = 0 → finite x ∈ lattice (Fin n) 1 → x ∈ win g

theorem Inside.hour (k : Inside (c.fwd.stab r) g) (i : IsInt g A) (s : c.z = 0) (R : c.Atomic r) : hour c g r = c.time 1 r :=
  ((hour_le s R fun _ _ _ m => mem_adelicLattice_one_iff.2 (i.le m)).antisymm (hour_le s R fun x a b m => k x a b (mem_adelicLattice_one_iff.1 m))).trans hour_one

namespace Fixes
variable (p : Fixes c g z z')
include p

theorem G' (φ : Test (Fin n) ℝ) : c.G (g • φ) = c.G φ - φ 0 * z + (∫ x, φ x) * z' := by
  have := p.G (g • φ)
  rw [inv_smul_smul, integral_act, p.det, act_zero] at this
  linarith

theorem origin : c.G (g • origin n) = -z := by simp [p.G', integral_origin c.dim_ne_zero]
theorem same : Same (g⁻¹ • c) c := ⟨by ext φ; simp [smul_G, p.G', integral_origin c.dim_ne_zero]; ring⟩

protected theorem mirror : Fixes c.mirror (dualGL g⁻¹) z' z := by
  refine ⟨fun φ => ?_, by simp [p.det], p.nonneg', p.nonneg⟩
  simp [mirror_G, Test.mirror_act, p.det, p.G']; ring

theorem conj (h) : Fixes (h⁻¹ • c) (h⁻¹ * g * h) z (absDet h * z') := by
  refine ⟨fun φ => ?_, by simp [p.det, (absDet_pos h).ne'], p.nonneg, mul_nonneg (absDet_pos h).le p.nonneg'⟩
  have e : h • (h⁻¹ * g * h)⁻¹ • φ = g⁻¹ • h • φ := by simp [mul_smul]
  have d : absDet (h⁻¹ * g * h)⁻¹ = 1 := by simp [p.det, (absDet_pos h).ne']
  simp only [smul_G, inv_inv, e, p.G, integral_act, act_zero, d]; ring

theorem exists_next (R : c.Atomic r) : ∃ r', Match (g⁻¹ • c) r c r' := exists_match p.same (atomic_smul.2 R)

theorem next_mirror (m : Match (g⁻¹ • c) r c r') : Match ((dualGL g⁻¹)⁻¹ • c.mirror) (-r') c.mirror (-r) := by
  simpa [smul_mirror p.det] using (m.smul g).symm.mirror

variable (m : Match (g⁻¹ • c) r c r') (R : c.Atomic r) in
include m R in
theorem time_next : c.time 1 r' = hour c g r + z := by rw [← m.time (atomic_smul.2 R), hour, p.origin]; ring

variable (i : IsInt g A)
include i

theorem time_le (s : c.z = 0) (m : Match (g⁻¹ • c) r c r') (R : c.Atomic r) : c.time 1 r' ≤ c.time 1 r + z := by
  simpa [p.time_next m R] using hour_le s R fun _ _ _ m => mem_adelicLattice_one_iff.2 (i.le m)

end Fixes

theorem Match.atomic' (m : Match (g⁻¹ • c) r c r') : c.Atomic r' ↔ c.Atomic r := by rw [← m.atomic, atomic_smul]
theorem Match.mem (m : Match (g⁻¹ • c) r c r') : x ∈ c.fwd.stab r' ↔ g.1 *ᵥ x ∈ c.fwd.stab r := by rw [← m.stab, mem_stab_inv]

theorem Match.kernel (m : Match (g⁻¹ • c) r c r') (i : IsInt g A) (R : c.Atomic r) (l : points c (c.time 1 r') ≤ grid n) (k : x ∈ c.fwd.stab r)
    (e : real x = ι v) (w : x ∈ win g) : ∃ u, A *ᵥ u = v := by
  obtain ⟨u, o⟩ := l ⟨g⁻¹.1 *ᵥ x, by rwa [(m.atomic'.2 R).group_time 1, m.mem, mulVec_inv], rfl, w⟩
  exact ⟨u, ι_injective (by rw [← i.real.2 o.symm, mulVec_inv, e])⟩

theorem Match.inside (m : Match (g⁻¹ • c) r c r') (i : IsInt g A) (R : c.Atomic r) (s : Stays c) (k : start c ≤ c.time 1 r) (l : c.time 1 r' < stop c) :
    Inside (c.fwd.stab r) g := by
  let H := LinearMap.range A.mulVecLin
  have : Finite (_ ⧸ H) := H.finiteQuotientOfFreeOfRankEq (LinearMap.finrank_range_of_inj i.injective)
  choose σ hσ using H.mkQ_surjective
  choose x hx rx ix using fun q => s.grid_le_iff.2 k (ι_mem (σ q))
  rw [R.group_time 1] at hx
  choose f hf using fun q => i.dense (ix q)
  have near {q y v} (e : H.mkQ (f q) = H.mkQ v) (w : y - diag v ∈ win g) : x q - y ∈ win g := by
    obtain ⟨u, e : A *ᵥ u = _⟩ := (Submodule.Quotient.eq H).1 e
    simpa [e] using sub_mem (add_mem (hf q) (i.diag_mem u)) w
  have ker {q y v} (k : y ∈ c.fwd.stab r) (e : real y = ι v) (w : x q - y ∈ win g) : q = H.mkQ v :=
    (hσ q).symm.trans ((Submodule.Quotient.eq H).2 (m.kernel i R (s.points_le l) (sub_mem (hx q) k) (by simp [rx, e]) w))
  have onto := Finite.surjective_of_injective (f := fun q => H.mkQ (f q)) fun q q' e => (ker (hx q') (rx q') (near e (hf q'))).trans (hσ q')
  have key (y) (k : y ∈ c.fwd.stab r) (e : real y = 0) (w : finite y ∈ lattice (Fin n) 1) : x 0 - y ∈ win g := by
    obtain ⟨v, w⟩ := i.dense w
    obtain ⟨q, o⟩ := onto (H.mkQ v)
    simpa [ker (v := 0) k (by simpa) (near o w)] using near o w
  exact fun y k e w => by simpa using sub_mem (key 0 (zero_mem _) (by simp) (by simp)) (key y k e w)

theorem Stays.flip_time (s : Stays c) (R : c.Atomic r) (m : c.time 1 r ∈ Ioo (start c) (stop c)) :
    c.mirror.Atomic (-r) ∧ c.mirror.time 1 (-r) + c.time 1 r = stop c + start c.mirror ∧ c.mirror.time 1 (-r) + c.time 1 r = start c + stop c.mirror := by
  refine ⟨?_, c.flip_time 1 R ▸ s.flip_eq m⟩
  obtain ⟨a, i, e⟩ := (c.mem_fullTimes 1).1 (s.full (R.time_mem 1) m.1)
  exact ((c.beginsSharp s.sharp).timed 1).mono.injOn i.1 R e ▸ i.mirror.1.1

theorem orthogonal (l : a < -r) (m : x ∈ c.fwd.stab r) (k : y ∈ c.mirror.fwd.stab a) : psi (y ⬝ᵥ x) = 1 :=
  c.support_subset_perp le_rfl (c.mirror.mem_support_green k l) x m

theorem Stays.orthogonal (s : Stays c) (l : t < stop c) (m : x ∈ c.group 1 t) (k : y ∈ c.mirror.group 1 (start c.mirror)) : psi (y ⬝ᵥ x) = 1 := by
  obtain ⟨a, i, j⟩ := exists_between (max_lt l s.start_lt)
  obtain ⟨r, R, rfl⟩ := c.exists_time (s.mem_times j)
  obtain ⟨a, S, e⟩ := c.mirror.exists_time s.mirror.start_mem.1
  obtain ⟨R', f, -⟩ := s.flip_time R ⟨(max_lt_iff.1 i).2, j⟩
  rw [← e, S.group_time 1] at k
  exact Tube.orthogonal ((((c.mirror.beginsSharp s.mirror.sharp).timed 1).mono.lt_iff_lt S R').1 (by linarith))
    (R.group_time 1 ▸ c.group_mono 1 (max_lt_iff.1 i).1.le m) k

namespace Fixes
variable (p : Fixes c g z z') (i : IsInt g A) (s : Stays c) (l : z < duration c)
include p i s l

theorem inside (k : t < stop c - z) : Inside (c.group 1 t) g := by
  have k := max_lt k (lt_sub_comm.1 l)
  obtain ⟨r, R, e⟩ := c.exists_time (s.mem_times (k.trans_le (sub_le_self _ p.nonneg)))
  obtain ⟨r', m⟩ := p.exists_next R
  refine fun x h => m.inside i R s (by simp [e]) (by linarith [p.time_le i s.sharp m R]) x ?_
  exact R.group_time 1 ▸ c.group_mono 1 (by simp [e]) h

theorem exists_period (k : t < stop c - z) : ∃ r r', c.Atomic r ∧ Match (g⁻¹ • c) r c r' ∧ c.time 1 r = t ∧ c.time 1 r' = t + z := by
  obtain ⟨r, R, rfl⟩ := c.exists_time (s.mem_times (k.trans_le (sub_le_self _ p.nonneg)))
  obtain ⟨r', m⟩ := p.exists_next R
  exact ⟨r, r', R, m, rfl, by rw [p.time_next m R, Inside.hour (R.group_time 1 ▸ p.inside i s l k) i s.sharp R]⟩

theorem mem_group (k : t < stop c - z) : x ∈ c.group 1 (t + z) ↔ g.1 *ᵥ x ∈ c.group 1 t := by
  obtain ⟨r, r', R, m, rfl, e⟩ := p.exists_period i s l k
  rw [← e, R.group_time 1, (m.atomic'.2 R).group_time 1, m.mem]

theorem mem_points (k : t < stop c - z) : ι v ∈ points c (t + z) ↔ ι (A *ᵥ v) ∈ points c t := by
  refine ⟨fun ⟨x, a, b, d⟩ => ⟨_, (p.mem_group i s l k).1 a, i.real.2 b, i.mem d⟩, fun ⟨x, a, b, d⟩ => ?_⟩
  obtain ⟨y, a', b', d'⟩ := s.grid_le_iff.2 (le_add_of_nonneg_right p.nonneg) (ι_mem v)
  have j := lt_sub_comm.1 l
  have w := p.inside i s l (max_lt k j) _ (sub_mem (c.group_mono 1 (le_max_left ..) a) (c.group_mono 1 (le_max_right ..) ((p.mem_group i s l j).1 a')))
    (by simp [b, i.real.2 b']) (by rw [map_sub]; exact sub_mem d (i.mem d'))
  exact ⟨g⁻¹.1 *ᵥ x, by rwa [p.mem_group i s l k, mulVec_inv], by rwa [← i.real, mulVec_inv], mem_window_iff_mem_lattice.1 (by simpa using add_mem w (mulVec_mem_adelicLattice_iff.2 d'))⟩

theorem age (o : v ≠ 0) : age c (A *ᵥ v) = age c v + z := by
  have e {t} (k : t ≤ start c) := p.mem_points (v := v) i s l (k.trans_lt (lt_sub_comm.1 l))
  simp only [s.mem_points o, s.mem_points (i.ne_zero o)] at e
  have a := (e (sub_le_self _ (s.age_nonneg (A *ᵥ v)))).2 le_rfl
  have b := (e (sub_le_self _ (add_nonneg (s.age_nonneg v) p.nonneg))).1 (by linarith)
  linarith

theorem eq_of_lt : z' = z := by
  obtain ⟨t, j, k⟩ := exists_between (lt_sub_comm.1 l)
  obtain ⟨r, r', R, m, rfl, e⟩ := p.exists_period i s l k
  have := p.nonneg
  obtain ⟨-, a, b⟩ := s.flip_time R ⟨j, by linarith⟩
  obtain ⟨S, d, -⟩ := s.flip_time (m.atomic'.2 R) ⟨by linarith, by linarith⟩
  have f := p.mirror.time_next (p.next_mirror m) S
  rw [((p.next_mirror m).inside i.transpose S s.mirror (by linarith) (by linarith)).hour i.transpose s.mirror.sharp S] at f
  linarith

omit l in
theorem eq (l : min z z' < duration c) : z' = z :=
  (min_lt_iff.1 l).elim (p.eq_of_lt i s) fun l => (p.mirror.eq_of_lt i.transpose s.mirror (s.duration_mirror ▸ l)).symm

end Fixes

def natScalarGL (o : N ≠ 0) : GL (Fin n) 𝔸 := scalarGL (Nat.cast_ne_zero.2 o : (N : ℚ) ≠ 0)

theorem val_natScalarGL (o : N ≠ 0) : (natScalarGL o : GL (Fin n) 𝔸).1 = N := by rw [natScalarGL, coe_scalarGL, Nat.cast_smul_eq_nsmul, nsmul_one]
theorem isInt_nat (o : N ≠ 0) : IsInt (n := n) (natScalarGL o) N := (val_natScalarGL o).trans (map_natCast (Int.castRingHom 𝔸).mapMatrix N).symm

theorem mem_adelicLattice_natGL_iff (o : N ≠ 0) : x ∈ win (natScalarGL o) ↔ finite x ∈ lattice (Fin n) N := by
  have q : (N : ℚ) ≠ 0 := by simpa
  rw [← mulVec_inv (natScalarGL o) x, mulVec_mem_adelicLattice_iff, natScalarGL, scalarGL_mulVec, map_smul, smul_mem_lattice_iff q, inv_mul_cancel₀ q]

theorem anomaly_eq (s : c.z = 0) (o : N ≠ 0) : c.anomaly N = c.zp N := by simp [c.anomaly_nat o, s]

namespace Stays
variable (s : Stays c)
include s

theorem fixes (o : N ≠ 0) : Fixes c (natScalarGL o) (c.zp N) (c.mirror.zp N) :=
  ⟨fun φ => by rw [natScalarGL, scalarGL_smul, c.G_shrink (by simpa), anomaly_eq s.sharp o, anomaly_eq s.mirror.sharp o], absDet_rationalGL _, fibreWeight_nonneg .., fibreWeight_nonneg ..⟩

theorem mirror_zp_eq_of_min_lt_duration (z : N ≠ 0) (l : min (c.zp N) (c.mirror.zp N) < duration c) : c.mirror.zp N = c.zp N := (s.fixes z).eq (isInt_nat z) s l

theorem age_nsmul (z : N ≠ 0) (l : c.zp N < duration c) (hv : v ≠ 0) : age c (N • v) = age c v + c.zp N := by
  rw [← (s.fixes z).age (isInt_nat z) s l hv, natCast_mulVec, Nat.cast_smul_eq_nsmul]

theorem mem_lattice (z : N ≠ 0) (l : c.zp N < duration c) (ht : t < stop c - c.zp N) (m : x ∈ c.group 1 t) (r : real x = 0)
    (i : finite x ∈ lattice (Fin n) 1) : finite x ∈ lattice (Fin n) N := (mem_adelicLattice_natGL_iff z).1 ((s.fixes z).inside (isInt_nat z) s l ht x m r i)

theorem clock_one_eq_self [NeZero N] (l : c.zp N < duration c) (ht : t ≤ stop c - c.zp N) (m : t ∈ c.times 1) : c.modulusChangeTime 1 N t = t := by
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[<] t) (g := id)
    ((((c.beginsSharp s.sharp).timed N).continuousAt (c.atomic_radius m)).comp (c.continuousAt_radius 1 m)).continuousWithinAt
    (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun a (k : a < t) => ?_)
  have i := c.isLowerSet_times 1 k.le m
  refine .trans (le_antisymm ?_ ?_) (c.time_radius i) <;> refine (latticeParameter_box_zero s.sharp _).le (latticeParameter_box_zero s.sharp _) (c.atomic_radius i) fun x g => ?_ <;>
    simp only [mem_box_zero, Nat.cast_one]
  · exact fun b => ⟨b.1, lattice_le_one b.2⟩
  · exact fun b => ⟨b.1, s.mem_lattice (NeZero.ne N) l (k.trans_le ht) (c.group_of_mem i ▸ g) b.1 b.2⟩

end Stays
end FormsAsCovers.Tube
