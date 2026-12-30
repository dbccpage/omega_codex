import Gln.GaussianModel.Ramanujan.Averaging.Poles.FunctionPoles
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.GraphEquations

namespace RamanujanBound.Average.Poles

open Variety Filter Submodule Stage

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra K F] {P : Variety k} {T : Set P.Point} {g h : P.G} {n : ℕ}

variable (n) in
noncomputable def bidegree₂ (g : P.G) (r : ℕ) : (P.prod (space k (Fin n))).G := (P.fst _).deg g + r • (P.snd (space k (Fin n))).deg (1 : ℤ)

theorem coord_mem (j : Fin n) : (coord P j).val ∈ (P.prod _).deg ((P.snd (space k (Fin n))).deg (1 : ℤ)) := (coord P j).mem

theorem mem_bidegree₂ {a : P.A} (ha : a ∈ P.deg g) (j : Fin n) (r : ℕ) : (P.fst _).ring a * (coord P j).val ^ r ∈ (P.prod _).deg (bidegree₂ n g r) :=
  Variety.mul_mem _ ((P.fst _).map_mem ha) (Variety.pow_mem _ (coord_mem j) r) rfl

theorem smul_bidegree₂ (m : ℕ) : m • bidegree₂ n g 1 = bidegree₂ n (m • g) m := by simp only [bidegree₂, map_nsmul]; module

theorem values_le (ρ : P.A →+* F) (x : Fin n → F) : ∀ r, values K ρ g * span K (.range x) ^ r ≤ values K (ev ρ x) (bidegree₂ n g r)
  | 0 => by
    rw [pow_zero, mul_one, bidegree₂, zero_smul, add_zero]
    exact span_mono fun _ ⟨a, m, e⟩ => ⟨_, (P.fst _).map_mem m, (ev_fst ..).trans e⟩
  | r + 1 => by
    grw [pow_succ, ← mul_assoc, values_le ρ x r, bidegree₂, bidegree₂, succ_nsmul, ← add_assoc]
    exact (mul_le_mul_right (span_mono (Set.range_subset_iff.2 fun j => by exact ⟨_, coord_mem j, ev_coord ..⟩)) _).trans values_mul

theorem exists_coord (w : (P.prod (space k (Fin n))).Point) : ∃ j, (coord P j).val ∉ w.ideal := by
  by_contra! H
  refine ((P.snd _).pt w).relevant (Ideal.le_radical.trans ((ordinary_space k (Fin n)).irr.trans_le ((Point.isPrime _).radical_le_iff.2 ?_)))
  exact Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ((P.snd _).mem_pt ((ordinary_space k _).mem j)).2 (H j))

theorem exists_filler (hh : P.Ample h) (z : P.Point) (g : P.G) : ∃ m : ℕ, ∃ u ∈ P.deg (-g + (m + 1) • h), u ∉ z.ideal :=
  ((tendsto_add_atTop_nat 1).eventually (hh z (-g))).exists

namespace Functions

variable [Algebra k K] (Φ : Functions K F T) (x : Fin n → F)

def Tame (h : P.G) (L : ℕ) (ε : ℝ) (w : (P.prod (space k (Fin n))).Point) (D : ℕ) (c : P.Form) : Prop :=
  ∃ m > 0, ∃ σ ∈ (P.prod _).deg (m • bidegree₂ n h 1), σ ∉ w.ideal ∧ ∃ C : ℕ, ∀ b j : ℕ, ε * b + C ≤ j * (m : ℕ) →
    ∀ f, Φ.ρ c.val * f ∈ Φ.sec (c.deg + b • (h + L • h) - D • (h + L • h)) →
      ev Φ.ρ x σ ^ j * f ∈ values K (ev Φ.ρ x) ((b + j * m) • bidegree₂ n h 1 - D • bidegree₂ n h 1)

variable {Φ x} {L M D : ℕ} {ε : ℝ} {w : (P.prod (space k (Fin n))).Point} {c : P.Form} {s : P.A} {j : Fin n}

theorem tame_off (hh : P.Ample h) (pos : 0 < ε) (hx : ∀ j, x j ∈ Φ.sec (L • h)) (hw : (P.fst _).pt w ∈ T) (hs : s ∈ P.deg h)
    (ns : s ∉ ((P.fst _).pt w).ideal) (e : x j = Φ.ρ s ^ L) (off : (coord P j).val ∈ w.ideal) : Φ.Tame x h L ε w D c := by
  obtain ⟨i, ni⟩ := exists_coord w
  obtain ⟨t, nt, a, ha, eq⟩ := Φ.mem_sec.1 (hx i) _ hw
  obtain ⟨m, u, hu, nu⟩ := exists_filler hh ((P.fst _).pt w) (t.deg + L • h)
  have d := P.mul_mem (P.mul_mem t.mem (P.pow_mem hs L) rfl) hu (add_neg_cancel_left ..)
  refine ⟨m + 1, m.succ_pos, (P.fst _).ring (t.val * s ^ L * u) * (coord P i).val ^ (m + 1) -
    (P.fst _).ring (a * u) * (coord P i).val ^ m * (coord P j).val, ?_, ?_, 1, fun b l le f _ => ?_⟩
  · rw [smul_bidegree₂]
    exact sub_mem (mem_bidegree₂ d i _) (Variety.mul_mem _ (mem_bidegree₂ (P.mul_mem ha hu (add_neg_cancel_left ..)) i m) (coord_mem j)
      (by simp only [bidegree₂]; module))
  · rw [sub_mem_iff_left _ (w.ideal.mul_mem_left _ off)]
    refine w.isPrime.mul_notMem (((P.fst _).mem_pt d).not.1 ?_) (mt (w.isPrime.mem_of_pow_mem _) ni)
    exact (Point.isPrime _).mul_notMem ((Point.isPrime _).mul_notMem nt (mt ((Point.isPrime _).mem_of_pow_mem _) ns)) nu
  · have : l ≠ 0 := by rintro rfl; exact le.not_gt (by simp only [Nat.cast_zero, zero_mul]; positivity)
    refine (mul_eq_zero_of_left ((pow_eq_zero_iff this).2 ?_) f).symm ▸ zero_mem _
    simp only [map_sub, map_mul, map_pow, ev_fst, ev_coord, e, eq]; ring

theorem tame_on (hh : P.Ample h) (pos : 0 < M) (acc : 5 ≤ ε * M) (le : M ≤ L) (nc : c.val ∉ ((P.fst _).pt w).ideal) (hs : s ∈ P.deg h)
    (e : x j = Φ.ρ s ^ L) (on : (coord P j).val ∉ w.ideal) {t : P.Form} (nt : t.val ∉ ((P.fst _).pt w).ideal)
    (H : ∀ a B r : ℕ, a + B = r * L → 2 * (B / M + 1) ≤ a → ∀ f ∈ Φ.sec (B • h),
      Φ.ρ t.val * (Φ.ρ s ^ a * f) ∈ values K Φ.ρ t.deg * span K (.range x) ^ r) : Φ.Tame x h L ε w D c := by
  obtain ⟨m₁, u, hu, nu⟩ := exists_filler hh ((P.fst _).pt w) (c.deg - D • (h + L • h))
  obtain ⟨m₂, v, hv, nv⟩ := exists_filler hh ((P.fst _).pt w) t.deg
  generalize m₁ + 1 = m₁ at hu
  obtain ⟨m, hm⟩ : ∃ m, m = m₁ + D * (1 + L) + m₂ + 1 := ⟨_, rfl⟩
  have d : c.val * u * (t.val * v) ∈ P.deg (m • h) := P.mul_mem (P.mul_mem c.mem hu rfl) (P.mul_mem t.mem hv rfl) (by rw [hm]; module)
  refine ⟨m, by omega, (P.fst _).ring (c.val * u * (t.val * v)) * (coord P j).val ^ m, by rw [smul_bidegree₂]; exact mem_bidegree₂ d j m,
    w.isPrime.mul_notMem (((P.fst _).mem_pt d).not.1 ?_) (mt (w.isPrime.mem_of_pow_mem _) on),
    D + 3 * m₁ + 2, fun b i big f hf => ?_⟩
  · exact (Point.isPrime _).mul_notMem ((Point.isPrime _).mul_notMem nc nu) ((Point.isPrime _).mul_notMem nt nv)
  replace big : 5 * b + (D + 3 * m₁ + 2) * M ≤ i * m * M := by
    rify; push_cast at big
    linarith [mul_le_mul_of_nonneg_right big M.cast_nonneg, mul_le_mul_of_nonneg_right acc b.cast_nonneg]
  obtain _ | i := i
  · exact (big.not_gt (by simp only [zero_mul]; positivity)).elim
  have key : 2 * ((m₁ + b * (1 + L)) / M + 1) + (b + m₁ + D * L) ≤ (i + 1) * m * L := Nat.le_of_mul_le_mul_right (by
    have l : 1 ≤ L := pos.trans_le le
    linarith [Nat.mul_le_mul_right L big, Nat.div_mul_le_self (m₁ + b * (1 + L)) M, Nat.mul_le_mul_left b le, Nat.mul_le_mul_left b l,
      Nat.mul_le_mul_left M l, Nat.mul_le_mul_left (m₁ * M) l, Nat.le_mul_of_pos_right m₁ pos]) pos
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right key)
  have y := H a (m₁ + b * (1 + L)) (i * m + (b + m₁ + D * L) + m₂ + 1) (by linarith [congr($hm * L)]) (by omega) _ (Φ.mul_mem (Φ.mem hu) hf (by module))
  convert mul_mem_values (mem_values ((P.fst _).map_mem (P.mul_mem (P.mul_mem (P.pow_mem d i) hv rfl) (P.pow_mem hs (b + m₁ + D * L)) rfl)))
    (values_le Φ.ρ x _ y) (l := (b + (i + 1) * m) • bidegree₂ n h 1 - D • bidegree₂ n h 1) ?_ using 1
  · have := congr(Φ.ρ s ^ $ha)
    simp only [map_mul, map_pow, ev_fst, ev_coord, e]
    linear_combination (Φ.ρ c.val * Φ.ρ u * (Φ.ρ t.val * Φ.ρ v)) ^ (i + 1) * f * this
  · simp only [bidegree₂, map_add, map_neg, map_nsmul, hm]; module

theorem exists_graph (hx : ∀ j, x j ∈ Φ.sec g) (unit : ∀ z ∈ T, ∃ j, ∃ s ∈ P.deg g, s ∉ z.ideal ∧ x j = Φ.ρ s) :
    ∃ G : Graph T n, G.deg = g ∧ ∀ j, Φ.ρ (G.num j) = Φ.ρ G.den.val * x j := by
  obtain ⟨d, nd, H⟩ : ∃ d : P.Form, Φ.ρ d.val ≠ 0 ∧ ∀ j, ∃ a ∈ P.deg (d.deg + g), Φ.ρ a = Φ.ρ d.val * x j := by
    obtain ⟨z, hz⟩ := Φ.nonempty
    choose s ns a ha c using fun j => Φ.mem_sec.1 (hx j) z hz
    refine ⟨∏ j, s j, Φ.ne_zero (z := z) (by simpa [Ideal.IsPrime.prod_mem_iff]), fun j => ?_⟩
    obtain ⟨t, e⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ j)
    exact e ▸ ⟨_, P.mul_mem (ha j) t.mem (add_right_comm ..), by simp [c, mul_right_comm]⟩
  choose a ha e using H
  have near {z : P.Point} {J : Ideal P.A} {l} {s : P.Form} {a b} (ns : s.val ∉ z.ideal) (ha : a ∈ P.deg l) (hb : b ∈ P.deg (s.deg + l))
      (e : Φ.ρ s.val * Φ.ρ a = Φ.ρ b) (m : b ∈ J) : a ∈ z.near J :=
    let ⟨u, nu, o⟩ := mem_torsion_iff_forms.1 ((Φ.ker (sub_mem (P.mul_mem s.mem ha rfl) hb)).1 (by simp [e])) z
    Point.near_of_smul ns ⟨u, nu, (sub_mem_iff_left J (J.smul_mem u.val m)).1 (by rw [← smul_sub]; exact o ▸ zero_mem J)⟩
  refine ⟨⟨g, d, a, (Φ.ker d.mem).not.1 nd, ha, fun j z hz => ?_, fun z hz => ?_⟩, rfl, e⟩
  · obtain ⟨s, ns, b, hb, c⟩ := Φ.mem_sec.1 (hx j) z hz
    exact near ns (ha j) (P.mul_mem hb d.mem) (by simp [c, e]; ring) (Ideal.mem_span_singleton'.2 ⟨b, rfl⟩)
  · obtain ⟨j, s, hs, ns, c⟩ := unit z hz
    exact near (s := ⟨g, s, hs⟩) ns d.mem (add_comm d.deg g ▸ ha j) (by simp [c, e, mul_comm]) (subset_span ⟨j, rfl⟩)

variable (Φ) in
theorem exists_tame (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [P.Projective] [Infinite K] [FinTrdeg K F]
    (reg : ∀ z ∈ T, IsRegularLocalRing z.Ring) : ∃ n h, P.Polarises h ∧ ∀ ε > 0, ∃ (L : ℕ) (x : Fin n → F) (G : Graph T n), G.deg = L • h ∧
      (∀ j, Φ.ρ (G.num j) = Φ.ρ G.den.val * x j) ∧
        ∀ w, (P.fst _).pt w ∈ T → ∀ D (c : P.Form), c.val ∉ ((P.fst _).pt w).ideal → Φ.Tame x h L ε w D c := by
  obtain ⟨n, h, hh, H⟩ := Φ.exists_coords p reg
  refine ⟨n, h, hh, fun ε pos => ?_⟩
  have hM : 0 < ⌈5 / ε⌉₊ := by positivity
  obtain ⟨L, le, x, hx, H⟩ := H _ hM
  obtain ⟨G, d, e⟩ := exists_graph hx fun z hz => let ⟨j, s, hs, ns, e, _⟩ := H z hz
    ⟨j, _, P.pow_mem hs L, mt (z.isPrime.mem_of_pow_mem _) ns, by simpa⟩
  refine ⟨L, x, G, d, e, fun w hw D c nc => ?_⟩
  obtain ⟨j, s, hs, ns, e, t, nt, H⟩ := H _ hw
  exact (em _).elim (tame_off hh.ample pos hx hw hs ns e) (tame_on hh.ample hM ((div_le_iff₀' pos).1 (Nat.le_ceil _)) le nc hs e · nt H)

end Functions

end RamanujanBound.Average.Poles
