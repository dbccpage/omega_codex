import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic
import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Transfer

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Places Graphs Rules GaussianFoundations.Crossings
open Motives (Onto constIndicatorProfile FullCurve)
open Integers (placesOver)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {p : Nat.Primes} {v : L.Place}

theorem ae_excAt_K (C : FullCurve D Z) (p) : ∀ᵐ v ∂placesOver D p, ∀ {w : ℕ} {φ α}, IsOpenProfile φ → IsOpenProfile α → mass φ < w → mass α < w →
    excessAtDepth (C.K w φ) (C.K w α) v 0 = exc (val v (C.K w φ)) (val v (C.K w α)) := by
  classical
  refine ae_all_iff.2 fun w => (Integers.placesOver_ac D p).ae_le ?_
  refine (ae_excAt_val (K := fun ψ => if IsOpenProfile ψ ∧ mass ψ < w then C.K w ψ else ⊤)
    (((Motives.GaloisCurveConstruction.isSeparable_K C w).union (countable_singleton ⊤).isSeparable).mono (image_subset_iff.2 fun ψ _ => ?_))).mono
      fun v h φ α o o' m m' => by simpa only [o, o', m, m', and_self, ite_true] using h φ α o.profile o'.profile
  rw [mem_preimage]; split
  exacts [.inl ⟨⟨ψ, ‹_›⟩, rfl⟩, .inr rfl]

variable {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c]

theorem crossTo_single (o : Over c p v) {B C : Z → ℝ} {m : ℝ} (b : IsOpenProfile B) (q : IsOpenProfile C) (cb : Continuous B) (cc : Continuous C)
    (s : ∀ z ∈ tsupport B, ∀ u ∈ c.stab v, z * u ∈ tsupport C → Z.pos u = Real.log p) (n : 0 ≤ m)
    (l : ∀ z ∈ tsupport B, ∀ y, Z.exp z * (B z + C y) < m) : crossTo c C B v (m * Real.log p * c.ord p v) = ∫ z in level Z (Real.log p), Zeros.corr B C z ∂c.κ v := by
  have P := log_pos p
  have zero : c.crossTail B C v (m * Real.log p * c.ord p v) = 0 := by
    obtain ⟨U, op, sub, cl, k⟩ := exists_open_between_and_isCompact_closure (IsCompact.mul (IsCompact.inv b.compact) q.compact)
      ((c.isClosed_stab v).inter (isClosed_le (continuous_const (y := Real.log p)) (Z.continuous_pos.sub (continuous_const (y := Real.log p))).abs)).isOpen_compl
      (mul_subset_iff.2 fun x i y j h => P.not_ge (by simpa [-Flow.pos_mul, s _ i _ h.1 (by simpa using j)] using h.2))
    have pos {u} (i : u ∈ closure U) (j : u ∈ c.stab v) : Z.pos u = Real.log p := by
      obtain ⟨θ, t, e⟩ := o.length.mem
      simpa [e, ← sub_eq_add_neg, sub_eq_zero] using o.length.short _ (mul_mem j (inv_mem t)) (by simpa [e, j, ← sub_eq_add_neg] using cl i)
    have pr := IsProfile.const op.measurableSet (k.isBounded.subset subset_closure) n
    obtain ⟨B₁, C₁, b₁, c₁, l₁, l₂, -, -, z⟩ := Inside.bound (c := c) (P := constIndicatorProfile m U) (B := Z.adj B) (C := C)
      ⟨⟨pr.1, op.lowerSemicontinuous_indicator n, ⟨m, forall_mem_range.2 (indicator_le_self' fun _ _ => n)⟩, pr.3⟩,
        ⟨IsCompact.inv b.compact, continuous_adj cb, b.adj.nonneg⟩, ⟨q.compact, cc, q.nonneg⟩, fun x i y j =>
        (binomial c).below (b.adj.nonneg x) (div_nonneg (q.nonneg y) (Z.exp_pos x).le) (by
          rw [constIndicatorProfile, indicator_of_mem (sub (mul_mem_mul i j))]; simpa [Flow.adj, mul_add, div_eq_inv_mul] using l _ i y)⟩
      fun i => P.ne (by simpa using pos (closure_mono support_indicator_subset i) (one_mem _))
    refine crossTail_of_le b.profile q.profile (((crossTail_mono b.profile q.profile b₁.self.profile c₁.self.profile (fun x => ?_) fun x => ?_).trans
      (z v _ o.1.1).le).antisymm (crossTail_nonneg b.profile q.profile)) ?_
    · by_cases i : x ∈ tsupport B
      · simpa [Flow.adj, Z.exp_pos] using (l₁ x⁻¹ (inv_mem_inv.2 i)).le
      · exact (image_eq_zero_of_notMem_tsupport i).trans_le (b₁.nonneg x)
    · by_cases i : x ∈ tsupport C
      exacts [(l₂ x i).le, (image_eq_zero_of_notMem_tsupport i).trans_le (c₁.nonneg x)]
    rw [constIndicatorProfile, integral_indicator_const _ op.measurableSet, mul_assoc, log_mul_ord, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (o.radon.level P.ne') (measure_mono_ae (o.ae_mem.mono fun u j i => pos (subset_closure i) j))) n
  rw [← crossLen_eq q.profile b.profile (crossTail_comm b.profile q.profile (c := c) ▸ zero), crossLen_comm q.profile b.profile,
    o.len ⟨cb, b.compact, b.nonneg, subset_univ _⟩ ⟨cc, q.compact, q.nonneg, fun z j i => P.ne (by simpa using s z i 1 (one_mem _) (by simpa using j))⟩]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero (o.ae_mem.mono fun u j => not_imp_comm.1 fun ne => ?_)).symm
  obtain ⟨z, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  simp only [mul_ne_zero_iff] at ne
  exact s z (subset_tsupport _ ne.1.2) u j (subset_tsupport _ ne.2)

theorem sharp_quotient (q : Onto Z Z') (e : ∀ p, D.ord p =ᵐ[volume] c.ord p) (M : FullCurve D Z') (K : ∀ w ψ, M.K w ψ = c.kernel w (ψ ∘ q))
    (per : ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, q '' c.stab v = Subgroup.zpowers (M.frob (p, v))) : M.Sharp := by
  refine ⟨fun p good => ?_⟩
  filter_upwards [per p good, Integers.ae_order_pos D p, ae_excAt_K M p, (Integers.placesOver_ac D p).ae_le ((e p).and ((ae_over c p).and
    (ae_all_iff.2 fun j => ae_all_iff.2 (level_eq (j := j) c p))))] with v per pos zero ⟨(e : D.ord p v = _), ov, lev⟩
  replace ov := ov (e ▸ pos)
  have P := log_pos p
  have pow {u} (m : u ∈ c.stab v) : ∃ k : ℤ, q u = M.frob (p, v) ^ k ∧ Z.pos u = k * Real.log p :=
    (Subgroup.mem_zpowers_iff.1 (per.subset ⟨u, m, rfl⟩)).imp fun k h => ⟨h.symm, by simp [← q.pos_hom, ← h, M.pos_frob]⟩
  have pow' {u} (k : ℤ) (m : u ∈ c.stab v) (h : Z.pos u = k * Real.log p) : q u = M.frob (p, v) ^ k := by
    obtain ⟨j, a, b⟩ := pow m
    rwa [Int.cast_injective (mul_right_cancel₀ P.ne' (h.symm.trans b))]
  have op {ψ : Z' → ℝ} (o : IsOpenProfile ψ) := q.isOpenProfile o
  have ms {ψ} (o : IsOpenProfile ψ) := q.mass_comp o.2.measurable
  have wd {x : ℝ} {w : ℕ} (n : 0 ≤ x) (m : x < w) := c.width_factor (w := w) (mod_cast n.trans_lt m)
  refine ⟨pos, fun {w ψ} k o m => ?_, fun {w ψ α h} k o o' m n l => ?_, zero, fun {w w' χ φ α} x o o' m m' a => ?_, fun {w φ α d} o o' co co' m s n l => ?_⟩
  · obtain ⟨u, i, h⟩ := per.superset (Subgroup.zpow_mem_zpowers _ k)
    rw [K, K, ← (show val v (c.tr u (c.kernel w (ψ ∘ q))) = val v (c.kernel w (ψ ∘ q)) from i _ ((c.factor w).alg_K _)),
      show c.tr u _ = _ from (c.factor w).tr_K (op o).profile u]
    congr 2; ext; simp [Flow.shift, ← h]
  · have le : α ≤ Z'.shift (M.frob (p, v) ^ k) ψ := fun z => (le_or_gt (α z) 0).elim (·.trans (o.1 _)) fun a => by
      simpa [Flow.shift] using le_of_add_le_of_nonneg_left (l (z * (M.frob (p, v) ^ k)⁻¹) (by simpa using a)) (div_pos n (Z'.exp_pos _)).le
    rw [K, K]
    refine redLE_of_excTo (mul_pos (mul_pos n P) pos) (GaussianFoundations.Curve.Vanishes.excessUpToDepth_kernel_eq_zero ?_ (op o').profile (op o).profile
      ((ms o').trans_lt ((mass_mono o'.profile (o.shift _).profile le).trans_lt (by simpa))))
    obtain rfl | nz := eq_or_ne k 0
    · exact .refl (op o').profile (op o).profile fun z => by simpa using le (q z)
    refine (ov.crosses (t := k * Real.log p) (h := h * Real.exp (k * Real.log p)) (op o') (op o) (by positivity) (by positivity) fun u i t z a => ?_).of_le
      (by simp [lev k nz, e, mul_assoc])
    have := l (q z * (M.frob (p, v) ^ k)⁻¹) (by simpa using a)
    simpa [pow' k i t, Flow.exp, q.pos_hom, M.pos_frob, ← sub_eq_add_neg, Real.exp_sub, div_div_eq_mul_div] using this
  · have a₁ := wd (add_nonneg (mass_nonneg x.profile) (mass_nonneg (o.sup o').profile)) m
    have a₂ := wd (mass_nonneg (o.sup o').profile) m'
    have s : mass (φ ∘ q ⊔ α ∘ q) = _ := ms (o.sup o')
    have := excAt_factors (c.factor w) (c.factor w') (op x).profile IsOpenProfile.zero.profile (op o).profile (op o').profile
      (by rw [a₁, s, ms x]; exact m.le) (by simpa [a₂, s] using m'.le) v a
    rw [a₁, a₂, zero_add, zero_add] at this
    simp only [K]; exact this
  have a₁ := wd (mass_nonneg (o.sup o').profile) m
  have sub (ψ : Z' → ℝ) := tsupport_comp_subset_preimage ψ q.hom.continuous
  have := crossTo_single ov (op o) (op o') (co.comp q.hom.continuous) (co'.comp q.hom.continuous) (fun z i u j k => by
    obtain ⟨r, a, b⟩ := pow j
    simpa [not_imp_not.1 (s r · _ (sub φ i)) (by simpa [a] using sub α k)] using b) n fun z i y => by simpa using l _ (sub φ i) (q y)
  rw [crossTo_eq (c.factor w) (op o').profile (op o).profile (by rw [a₁, sup_comm]; exact (ms (o.sup o')).trans_le m.le)
    (mul_nonneg (mul_nonneg n P.le) (ord_nonneg ..)), a₁, ms o'] at this
  rw [K, K, e, this, log_mul_ord, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_congr_ae (measurableSet_level _) (ov.ae_mem.mono fun u i t => ?_)
  rw [← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable (by fun_prop)]
  simp [Zeros.corr, pow' 1 i (by simpa using t)]

end GaussianFoundations.SlidingFunctions.Curves
