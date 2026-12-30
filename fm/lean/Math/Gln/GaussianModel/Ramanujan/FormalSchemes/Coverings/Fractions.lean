import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Basic
import Gln.GaussianModel.Ramanujan.FormalSchemes.Germs
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

namespace RamanujanBound.Formal.Cover

open Filter Topology TopologicalSpace Variety Space

variable {k : Type} [Field k] {p : ℕ} {𝔛 : Space k p} (M : 𝔛.Model) {ξ : M.X.Point} {x : 𝔛.Z} {g : M.X.G} {a : M.X.A} {N : ℕ}

theorem pt_mem (x : 𝔛.Z) : M.pt x ∈ M.X.zeros M.I := (M.range_pt.le ⟨x, rfl⟩).1

theorem exists_le_pt (z : ξ ∈ M.X.zeros M.I) : ∃ x, ξ ≤ M.pt x := by
  obtain ⟨η, l, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ => True) ξ trivial
  obtain ⟨x, rfl⟩ := M.range_pt.ge ⟨mem_zeros_of_le z l, maximal_true.1 m⟩
  exact ⟨x, l⟩

theorem exists_form (z : ξ ∈ M.X.zeros M.I) {P : 𝔛.Z → Prop} (h : ∀ᶠ y in comap M.pt (𝓝 ξ), P y) :
    ∃ s : M.X.Form, s.val ∉ ξ.ideal ∧ 0 < M.weight s.deg ∧ 𝔛.IsChart (M.opens s) ∧ ∀ y ∈ M.opens s, P y := by
  obtain ⟨x, l⟩ := exists_le_pt M z
  have c : ∀ᶠ y in 𝓝 x, y ∈ 𝔛.chart x := (𝔛.chart x).isOpen.mem_nhds (𝔛.mem_chart x)
  rw [M.isEmbedding.nhds_eq_comap] at c
  obtain ⟨U, ⟨m, o⟩, H⟩ := ((nhds_basis_opens ξ).comap M.pt).eventually_iff.1 (h.and (c.filter_mono (comap_mono (Point.le_iff_specializes.1 l))))
  obtain ⟨g, pos⟩ := M.exists_pos
  obtain ⟨n, hn, s, d, -, hs, u⟩ :=
    ((eventually_gt_atTop 0).and ((M.polarises pos).ample.exists_chart (Set.finite_singleton ξ) o (Set.singleton_subset_iff.2 m))).exists
  replace H (y) (h : y ∈ M.opens s) := H (u (M.mem_opens.1 h))
  exact ⟨s, hs rfl, by rw [d, map_nsmul]; positivity, M.isChart_opens (𝔛.isChart_chart x) fun y h => (H y h).2, fun y h => (H y h).1⟩

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem le_order {φ : 𝔛.Series} (h : φ ∈ 𝔛.idealAt x ^ N) : N ≤ φ.order := by
  refine MvPowerSeries.nat_le_order (mem_maximalIdeal_pow.1 (Ideal.pow_right_mono ?_ N h))
  rw [← 𝔛.map_ideal_series (𝔛.isChart_chart x) (𝔛.mem_chart x), Ideal.map_le_iff_le_comap]
  exact fun f m => by simpa [MvPowerSeries.isUnit_iff_constantCoeff] using 𝔛.ev_eq_zero (𝔛.isChart_chart x) (𝔛.mem_chart x) m

theorem exists_fraction {f : 𝔛.Z → 𝔛.Series} (h : 𝔛.IsGerm (M.weight g) x f) (N : ℕ) : ∃ s : M.X.Form, s.val ∉ (M.pt x).ideal ∧
    ∃ a ∈ M.X.deg (g + s.deg), ∀ y ∈ M.opens s, M.taylor y s.val * f y - M.taylor y a ∈ 𝔛.idealAt y ^ N := by
  obtain ⟨U, hx, f, hf, e⟩ := h
  obtain ⟨s, hs, pos, c, l⟩ := exists_form M (pt_mem M x) (P := (· ∈ U)) (M.isEmbedding.nhds_eq_comap x ▸ U.isOpen.mem_nhds hx)
  obtain ⟨m, a, ha, h⟩ := M.fraction N c pos (M.isBasic s) (𝔛.res_mem l hf)
  refine ⟨s * s ^ m, (M.pt x).isPrime.mul_notMem hs (mt ((M.pt x).isPrime.mem_of_pow_mem m) hs), s.val * a,
    M.X.mul_mem s.mem ha (add_left_comm ..), fun y hy => ?_⟩
  replace hy : y ∈ M.opens s := M.mem_opens.2 (mt (Ideal.mul_mem_right _ _) (M.mem_opens.1 hy))
  replace h := Ideal.mem_map_of_mem (𝔛.series hy) h
  rw [Ideal.map_pow, 𝔛.map_ideal_series c] at h
  simpa [e, mul_sub, mul_assoc] using Ideal.mul_mem_left _ (M.taylor y s.val) h

theorem mem_near (z : ξ ∈ M.X.zeros M.I) (ha : a ∈ M.X.deg g) (h : ∀ᶠ y in comap M.pt (𝓝 ξ), M.taylor y a ∈ 𝔛.idealAt y ^ N) :
    a ∈ ξ.near (M.I ^ N) := by
  obtain ⟨s, hs, pos, c, h⟩ := exists_form M z h
  obtain ⟨m, e⟩ := M.kernel (a := ⟨g, a, ha⟩) N c pos (M.isBasic s) ((𝔛.mem_ideal_pow c (M.on_mem _ ha)).2 fun y m => by simpa using h y m)
  exact ⟨s ^ m, mt (ξ.isPrime.mem_of_pow_mem m) hs, e⟩

theorem taylor_mem (h : a ∈ (M.pt x).near (M.I ^ N)) : M.taylor x a ∈ 𝔛.idealAt x ^ N := by
  obtain ⟨s, hs, h⟩ := h
  replace h := Ideal.mem_map_of_mem (𝔛.series (𝔛.mem_chart x)) (Ideal.mem_map_of_mem (M.on _) h)
  rw [Ideal.map_pow, Ideal.map_pow, M.map_ideal (𝔛.isChart_chart x), 𝔛.map_ideal_series (𝔛.isChart_chart x), M.series_on, smul_eq_mul, map_mul] at h
  exact (Ideal.unit_mul_mem_iff_mem _ (M.isUnit_taylor hs)).1 h

theorem eventually_near (N : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ ξ ∈ M.X.zeros M.I, ∀ g, ∀ a ∈ M.X.deg g,
    (∀ᶠ y in comap M.pt (𝓝 ξ), m ≤ (M.taylor y a).order) → a ∈ ξ.near (M.I ^ N) := by
  obtain ⟨m, H⟩ := 𝔛.exists_order N
  filter_upwards [eventually_ge_atTop m] with n l ξ z g a ha h
  obtain ⟨U, ⟨u, o⟩, h⟩ := ((nhds_basis_opens ξ).comap M.pt).eventually_iff.1 h
  exact mem_near M z ha <| mem_of_superset (preimage_mem_comap (o.mem_nhds u)) fun y hy => H _ y _ (.taylor (M.ring_mem ha)) <|
    mem_of_superset ((o.preimage M.continuous_pt).mem_nhds hy) fun _ hw => (Nat.cast_le.2 l).trans (h hw)

theorem exists_algebraic (w : M.X.WeakLefschetz₃ M.I) {c : 𝔛.O ⊤} (hc : c ∈ 𝔛.deg ⊤ (M.weight g)) (x : 𝔛.Z) :
    ∃ s : M.X.Form, s.val ∉ (M.pt x).ideal ∧ ∃ a ∈ M.X.deg (s.deg + g), M.ring s.val * c = M.ring a := by
  have mem {h a b} (ha : a ∈ M.X.deg h) (hb : b ∈ M.X.deg (h + g)) : M.ring a * c - M.ring b ∈ 𝔛.deg ⊤ (M.weight (h + g)) :=
    sub_mem (by rw [map_add]; exact SetLike.mul_mem_graded (M.ring_mem ha) hc) (M.ring_mem hb)
  let R (n : ℕ) (a b : M.X.A) := (∃ h, a ∈ M.X.deg h ∧ b ∈ M.X.deg (h + g)) ∧ ∀ y, 𝔛.taylor y (M.ring a * c - M.ring b) ∈ 𝔛.idealAt y ^ n
  have cover (n ξ) (z : ξ ∈ M.X.zeros M.I) : ∃ s : M.X.Form, s.val ∉ ξ.ideal ∧ ∃ b ∈ M.X.deg (s.deg + g), R n s.val b := by
    obtain ⟨x, l⟩ := exists_le_pt M z
    obtain ⟨s, hs, a, ha, h⟩ := exists_fraction M (x := x) (.taylor hc) n
    rw [add_comm] at ha
    obtain ⟨m, h⟩ := (𝔛.eventually_taylor_mul_mem (M.ring_mem s.mem) (mem s.mem ha) (N := n) fun y m => by simpa using h y m).exists
    have hb : s.val ^ m * a ∈ M.X.deg ((s ^ m * s).deg + g) := M.X.mul_mem (s ^ m).mem ha (add_assoc ..).symm
    exact ⟨s ^ m * s, mt (@l _) ((M.pt x).isPrime.mul_notMem (mt ((M.pt x).isPrime.mem_of_pow_mem m) hs) hs), _, hb, ⟨_, Form.mem _, hb⟩,
      fun y => by simpa [mul_sub, mul_assoc] using h y⟩
  obtain ⟨F, hF⟩ := exists_formal (I := M.I) R (fun n ξ z => (cover n ξ z).imp fun _ => .imp_right (.imp fun _ => And.right)) <| by
    rintro n n' a b m m' l ⟨⟨h, ha, hm⟩, e⟩ ⟨⟨h', hb, hm'⟩, e'⟩ ξ z
    rw [smul_eq_mul (M.I ^ n), Ideal.mul_top]
    refine mem_near M z (g := h + h' + g) (sub_mem (M.X.mul_mem hb hm) (M.X.mul_mem ha hm')) (.of_forall fun y => ?_)
    convert sub_mem (Ideal.mul_mem_left _ (M.taylor y a) (Ideal.pow_le_pow_right l (e' y))) (Ideal.mul_mem_left _ (M.taylor y b) (e y)) using 1
    simp; ring
  have d : F ∈ M.X.O.formalDeg M.I g := Mod.mem_formalDeg fun n ξ z => (cover n ξ z).imp fun _ => .imp_right (.imp fun _ => .imp_right (hF _ _ _))
  obtain ⟨s, hs, h⟩ := w.out g _ (pt_mem M x)
  obtain ⟨a, ha, e⟩ := Mod.exists_numerator d s.mem (h F d)
  refine ⟨s, hs, a, ha, sub_eq_zero.1 <| 𝔛.eq_zero_of_taylor x (mem s.mem ha) <| MvPowerSeries.order_eq_top_iff.1 <|
    ENat.eq_top_iff_forall_ge.2 fun n => le_order (x := x) ?_⟩
  obtain ⟨t, ht, b, -, r⟩ := cover n _ (pt_mem M x)
  have := (hF _ _ _ r).compat (smul_eq_toFormal.1 e n) (M.pt x)
  rw [smul_eq_mul (M.I ^ n), Ideal.mul_top] at this
  rw [← Ideal.unit_mul_mem_iff_mem _ (M.isUnit_taylor ht)]
  convert add_mem (taylor_mem M this) (Ideal.mul_mem_left _ (M.taylor x s.val) (r.2 x)) using 1
  simp; ring

end RamanujanBound.Formal.Cover
