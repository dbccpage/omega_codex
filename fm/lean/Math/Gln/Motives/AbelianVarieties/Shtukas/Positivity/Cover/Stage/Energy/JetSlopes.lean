import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Energy.GaloisColourProfiles
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Energy.PolesAndSlopes
import Gln.Motives.AbelianVarieties.Covers.Curve.Twist

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable {Λ : CompositumGroupData G₀ Γ} {π : Onto 𝒵 (Z.flow Λ.G)} {p : Nat.Primes} {a b e h r u w A δ η ξ : ℝ} {U V : Set (Z Λ.G)} {P : Z Λ.G → ℝ}

theorem half_le_logPrime (p : Nat.Primes) : 1 / 2 ≤ logPrime p :=
  le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast p.2.two_le))

theorem liouville_excess_mul_le {X Y : L.Sub Unit} {J : L.Place → ℝ} (i : Integrable J) (n : 0 ≤ᵐ[volume] J) (x : Bdl X) (y : Bdl Y) :
    exc X Y * (∫ v, J v) - excMod J X Y ≤ ht X + ht Y := by
  have e := ht_add_le_height i (Sheaf.sheaf X ⊔ Sheaf.sheaf Y)
  rw [Sheaf.height_sheaf_sup x y, Hom.map_sup, Sheaf.sat_sheaf x, Sheaf.sat_sheaf y] at e
  rw [excMod_eq i n x y, exc]
  linarith [ht_nonneg (Bdl.inf x y), ht_nonneg (Bdl.sup x y)]

variable [Arith c]

theorem ceiling (d : Drawn c p) {B : 𝒵 → ℝ} {Y : L.Sub Unit} (hB : InPeriod p a h B) (h0 : 0 ≤ h) (hw : 2 * (h * logPrime p) < w)
    (w1 : w ≤ 1) (y : Bdl Y) (le : kf c p B w ≤ Y) :
    (w - 2 * (h * logPrime p)) * Real.exp a * (w - rk Y) ≤ ht Y := by
  have u0 := mul_nonneg h0 (logPrime_pos p).le
  have m : mass B ≤ h * logPrime p := hB.mass_le
  have d0 := mul_pos (sub_pos.2 hw) (Real.exp_pos a)
  have v : ∀ᵐ v ∂above c p, excessUpToDepth (fil c p (h * logPrime p)) (kf c p B w) v
      ((w - 2 * (h * logPrime p)) * Real.exp a * c.ord p v) = 0 :=
    (ae_vanish d).mono fun v k => k a h B _ w _ hB u0 w1 d0 (le_of_eq (by rw [logPrime]; ring))
  generalize h * logPrime p = u at *
  generalize (w - 2 * u) * Real.exp a = Δ at *
  have n := neutral_fil (c := c) p u
  have e := liouville_excess_mul_le ((integrable_ord c p).const_mul Δ) (.of_forall fun v => mul_nonneg d0.le (ord_nonneg c p v)) n.1 y
  have z : excMod (fun v => Δ * c.ord p v) (fil c p u) Y = 0 := by
    refine integral_eq_zero_of_ae ((ae_above_iff.1 v).mono fun v k => ?_)
    obtain o | o := (ord_nonneg c p v).eq_or_lt
    · simp [← o]
    · exact ((excTo_mono le_rfl le).trans (k o).le).antisymm (excessUpToDepth_nonneg ..)
  rw [z, integral_const_mul, integral_ord, n.2, exc] at e
  have span : w ≤ rk (fil c p u ⊔ Y) := by
    have g := rk_sup_add_inf (fil c p u) (kf c p B w)
    have l : fil c p u ≤ fil c p w := fil_mono p (by linarith)
    rw [show fil c p u ⊓ kf c p B w = kf c p B u by rw [kf, kf, inf_left_comm, inf_of_le_left l], rk_fil ⟨u0, by linarith⟩,
      rk_kf hB.profile ⟨u0, by linarith⟩, rk_kf hB.profile ⟨by linarith, w1⟩, min_eq_right m, min_eq_right (by linarith)] at g
    exact le_trans (by linarith) (rk_mono (sup_le_sup_left le _))
  linear_combination e + Δ * span

theorem slope_short (d : Drawn c p) (S : Seed c Λ π δ A) (o : Λ.Over a (a + δ) U) (plain : Λ.Plain U)
    (ha : a ∈ Icc (ξ - 1) (ξ - δ)) (hr : r ∈ Ioc 0 1) (hη : η ∈ Ioc 0 1)
    (hδ : 6 * δ ≤ η * r) (h0 : 0 ≤ h) (h₁ : h * logPrime p ≤ δ) (h₂ : h * A ^ 2 ≤ δ ^ 3) (hw : w ∈ Icc r 1) :
    ∃ K, Flat (fil c p w) (Real.exp ξ * (w + 100 * r)) K ∧ kf c p (lift π h (Λ.thick r U)) w ≤ K ∧
      exc K (kf c p (lift π h U) w) ≤ δ * (η * Λ.unit * h) := by
  have δ0 := S.pos
  have r0 := hr.1
  have δr : 6 * δ ≤ r := hδ.trans (mul_le_of_le_one_left r0.le hη.2)
  have half := half_le_logPrime p
  have u0 := unit_nonneg (Λ := Λ)
  have w0 := r0.le.trans hw.1
  obtain ⟨P, B⟩ := S.plain (b := ξ) (fun z m => Icc_subset_Icc ha.1 (by linarith [ha.2]) (o.mem z m)) plain (by linarith [hr.2])
  obtain ⟨bdl, tall⟩ := B.low (p := p) h0 ⟨w0, hw.2⟩
  have pro := (B.fin h0).profile
  have m := B.mass_le o.mem plain (by linarith) δ0.le h0
  have mem (z) (pos : 0 < (h • P ∘ π) z) : 𝒵.pos z ∈ Icc (a - δ) (a + δ + δ) :=
    π.pos_hom z ▸ thick_mem o.mem (π z) (B.near (lt_of_not_ge fun n => pos.not_ge (mul_nonpos_of_nonneg_of_nonpos h0 n)))
  have top (z) : (h • P ∘ π) z ≤ h := mul_le_of_le_one_right h0 (B.le _)
  have ge := B.ge h0
  have le_thick := B.le_thick h0
  generalize h • P ∘ π = Q at *
  obtain ⟨K, flat, le, up⟩ := exists_flat (neutral_fil p w).1 bdl inf_le_right (Real.exp ξ * (w + 100 * r))
  refine ⟨K, flat, (kf_anti pro (profile_lift (isOpen_thick r U).measurableSet (thick_mem o.mem) h0)
    (le_thick.trans (lift_mono (thick_mono (by linarith) subset_rfl) h0 le_rfl)) w).trans le,
    (excess_mono₃ le_rfl (kf_anti (profile_lift o.measurable o.mem h0) pro ge w)).trans ?_⟩
  have down := ceiling (a := a - δ) d ⟨pro, top, fun {z} n => Icc_subset_Icc_right
    (show _ ≤ a - δ + logPrime p by linarith [hr.2]) (mem z ((pro.nonneg z).lt_of_ne' n))⟩ h0 (by linarith [hw.1]) hw.2 flat.isBundleFlat le
  have rank := rk_kf (c := c) (p := p) pro ⟨w0, hw.2⟩
  rw [min_eq_right (m.trans (by grw [unit_le_one, show h ≤ 1 by nlinarith [hr.2]] <;> linarith [hw.1]))] at rank
  have y0 := sub_nonneg.2 (rk_mono le)
  have μ0 := mass_nonneg pro
  have ν : comass Q ≤ Real.exp (a - δ) * (1 + 6 * δ) * mass Q := by
    refine (comass_le pro mem le_rfl).trans ?_
    rw [show a + δ + δ = a - δ + 3 * δ by ring, Real.exp_add]
    have e := Real.abs_exp_sub_one_le (x := 3 * δ) (by rw [abs_of_pos (by positivity)]; linarith [hr.2])
    rw [abs_of_pos (a := 3 * δ) (by positivity)] at e
    gcongr
    linarith [le_abs_self (Real.exp (3 * δ) - 1)]
  have ex : Real.exp (a - δ) ≤ Real.exp ξ := Real.exp_le_exp.2 (by linarith [ha.2])
  have l0 := logPrime_pos p
  have k : (w - 2 * (h * logPrime p)) * Real.exp (a - δ) * (rk K - rk (kf c p Q w)) ≤
      w * Real.exp ξ * (rk K - rk (kf c p Q w)) := by gcongr; exact sub_le_self _ (by positivity)
  rw [excess_of_ge₂ le]
  refine le_of_mul_le_mul_left ?_ (show 0 < 100 * r * Real.exp ξ by positivity)
  calc _ ≤ Real.exp (a - δ) * mass Q * (6 * δ * w + 2 * (h * logPrime p)) + Real.exp ξ * Λ.unit * h * (5 / δ) * (h * A ^ 2) := by
        rw [rank] at up k ⊢
        linear_combination up + down + tall + k + w * ν
    _ ≤ Real.exp ξ * (3 * δ * Λ.unit * h) * (6 * δ * 2 + 2 * δ) + Real.exp ξ * Λ.unit * h * (5 / δ) * δ ^ 3 := by
        gcongr
        exacts [by linarith, hw.2.trans one_le_two]
    _ = Real.exp ξ * Λ.unit * h * δ * (47 * δ) := by field_simp; ring
    _ ≤ Real.exp ξ * Λ.unit * h * δ * (100 * (η * r)) := by gcongr _ * ?_; linarith
    _ = _ := by ring

theorem slope_long {n : ℕ} (d : Drawn c p) (S : Seed c Λ π δ A) (hn : (n + 1) * δ = 1) (o : Λ.Over (ξ - 1) ξ U) (plain : Λ.Plain U)
    (hr : r ∈ Ioc 0 1) (hη : η ∈ Ioc 0 1)
    (hδ : 6 * δ ≤ η * r) (h0 : 0 ≤ h) (h₁ : h * logPrime p ≤ δ) (h₂ : h * A ^ 2 ≤ δ ^ 3) (hw : w ∈ Icc r 1) :
    ∃ K, Flat (fil c p w) (Real.exp ξ * (w + 100 * r)) K ∧ kf c p (lift π h (Λ.thick r U)) w ≤ K ∧
      exc K (kf c p (lift π h U) w) ≤ η * Λ.unit * h := by
  have δ0 := S.pos
  let Good (V : Set (Z Λ.G)) (t : ℝ) := ∃ K, Flat (fil c p w) (Real.exp ξ * (w + 100 * r)) K ∧
    kf c p (lift π h (Λ.thick r U)) w ≤ K ∧ exc K (kf c p (lift π h V) w) ≤ t * (η * Λ.unit * h)
  have part (a b : ℝ) : Λ.Over a b (U ∩ Z.t ⁻¹' Icc a b) := ⟨o.measurable.inter (Z.measurable_t measurableSet_Icc), fun _ m => m.2⟩
  have split {V V' : Set (Z Λ.G)} {a b a' b'} (v : Λ.Over a b V) (v' : Λ.Over a' b' V') :
      kf c p (lift π h (V ∪ V' : Set (Z Λ.G))) w = kf c p (lift π h V) w ⊓ kf c p (lift π h V') w :=
    (congrArg (kf c p · w) (lift_union (π := π) h0)).trans
      (kf_sup (profile_lift v.measurable v.mem h0) (profile_lift v'.measurable v'.mem h0) w)
  have piece (j : ℕ) (le : j ≤ n) : Good (U ∩ Z.t ⁻¹' Icc (ξ - 1 + j * δ) (ξ - 1 + j * δ + δ)) δ := by
    obtain ⟨K, a, b, e⟩ := slope_short (ξ := ξ) d S (part (ξ - 1 + j * δ) _) (fun z m y n => plain z m.1 y n.1)
      ⟨le_add_of_nonneg_right (by positivity), by grw [le]; linarith⟩ hr hη hδ h0 h₁ h₂ hw
    exact ⟨K, a, (kf_anti (profile_lift (isOpen_thick r _).measurableSet (thick_mem (part ..).mem) h0)
      (profile_lift (isOpen_thick r U).measurableSet (thick_mem o.mem) h0)
      (lift_mono (thick_mono le_rfl inter_subset_left) h0 le_rfl) w).trans b, e⟩
  have all (j : ℕ) (le : j ≤ n) : Good (U ∩ Z.t ⁻¹' Icc (ξ - 1) (ξ - 1 + (j + 1) * δ)) ((j + 1) * δ) := by
    induction j with
    | zero => simpa using piece 0 le
    | succ j ih =>
      obtain ⟨K, a, b, e⟩ := ih (by omega)
      obtain ⟨K', a', b', e'⟩ := piece _ le
      refine ⟨_, a.inf a', le_inf b b', ?_⟩
      push_cast at e' ⊢
      rw [add_one_mul (j + 1 : ℝ), ← add_assoc, ← Icc_union_Icc_eq_Icc (b := ξ - 1 + (j + 1) * δ) (le_add_of_nonneg_right (by positivity))
        (by linarith), preimage_union, inter_union_distrib_left, split (part ..) (part ..)]
      exact (excess_inf_inf ..).trans (by linarith)
  simpa only [Good, hn, sub_add_cancel, one_mul, inter_eq_left.2 (show U ⊆ Z.t ⁻¹' Icc (ξ - 1) ξ from o.mem)] using all n le_rfl

theorem Poly.slope {m k : ℕ} (H : Poly c Λ π p m) (d : Drawn c p) (hk : 4 * m + 3 ≤ k) (o : Λ.Over (ξ - 1) ξ U) (plain : Λ.Plain U)
    (hr : r ∈ Ioc 0 1) (hη : η ∈ Ioc 0 1) (hh : h ∈ Ioc 0 ((η * r / Λ.E) ^ k)) (hw : w ∈ Icc r 1) :
    ∃ K, Flat (fil c p w) (Real.exp ξ * (w + 100 * r)) K ∧ kf c p (lift π h (Λ.thick r U)) w ≤ K ∧
      exc K (kf c p (lift π h U) w) ≤ η * Λ.unit * h := by
  have small := H.prime
  have large := H.large
  have t0 := mul_pos hη.1 hr.1
  have t1 : η * r ≤ 1 := (mul_le_of_le_one_left hr.1.le hη.2).trans hr.2
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n ≤ 6 / (η * r) ∧ 6 / (η * r) < n + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rw [le_div_iff₀ t0] at lo
  rw [div_lt_iff₀ t0] at hi
  have nx : n + 1 ≤ Λ.E / (η * r) := (le_div_iff₀ t0).2 (by linarith)
  have ex : Λ.E ≤ Λ.E / (η * r) := le_div_self (by linarith) t0 t1
  have le {j} (hj : j ≤ k) : h ≤ ((Λ.E / (η * r)) ^ j)⁻¹ := by
    rw [← inv_pow, inv_div]
    exact hh.2.trans (pow_le_pow_of_le_one (a := η * r / Λ.E) (by positivity) ((div_le_one (by linarith)).2 (by linarith)) hj)
  generalize Λ.E / (η * r) = x at *
  have x0 : 0 < x := by linarith
  have l0 := logPrime_pos p
  obtain ⟨S⟩ := H.seed (n + 1)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  exact slope_long (n := n) d S (mul_inv_cancel₀ (by positivity)) o plain hr hη
    ((mul_inv_le_iff₀' (by positivity)).2 hi.le) hh.1.le
    (calc _ ≤ (x ^ 2)⁻¹ * x := by gcongr; exacts [le (by omega), small.trans ex]
      _ = x⁻¹ := by field_simp
      _ ≤ _ := by gcongr)
    (calc _ ≤ (x ^ (4 * m + 3))⁻¹ * ((x * x) ^ m) ^ 2 := by rw [div_inv_eq_mul]; gcongr; exact le hk
      _ = x⁻¹ ^ 3 := by field_simp; ring
      _ ≤ _ := by gcongr) hw

end AbelianMotives.Cloth
