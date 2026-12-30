import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SublatticeCores
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SublatticeChain
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SublatticeFrames

noncomputable section
namespace FormsAsCovers.Tests.Global
open Filter Topology Space Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField
open MvPolynomial (X)
variable {n N j : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]
  [NeZero n] [NeZero N] {ϖ : 𝓞 (Fld n)} {z : S → ℝ} {ℓ σ : ℝ}

variable (c τ N) in
structure IsGood (ϖ : 𝓞 (Fld n)) (z : S → ℝ) (ℓ : ℝ) : Prop where
  prime : Prime ϖ
  norm : Real.log |(Algebra.norm ℤ ϖ : ℝ)| = ℓ
  two : Real.log 2 ≤ ℓ
  fixed (p : S) : (c p).IsFixed
  val : ∃ b : (Fld n)ˣ, b.1 = ϖ ∧ ∀ p : S, (c p).fieldAnomaly b = z p
  nonneg : 0 ≤ z
  flat : z ∈ (space S).Convex ∧ -z ∈ (space S).Convex
  level (p : S) : 0 < z p → (c p).zp N = 0
  graph (p : S) : 0 < z p → ∀ x ∈ frames n, ∀ y ∈ frames n, Stays (look (view (c p) 1) x) → z p < duration (look (view (c p) 1) x) →
    Stays (look (view (c p) 1) y) → spot (span N y) < spot (span N x) → τ p (spot (span N y)) = z p ∧ duration (look (view (c p) 1) y) ≤ z p

namespace Charts
variable (K : Charts S c τ N) (O : IsGood N c τ ϖ z ℓ) (L : Sublattices ϖ (frank n) j) {y : L.ι → Frame n} {g v ψ : Lattices n N → ℝ} {Z B : S → ℝ} {C : ℝ}
include O

theorem exists_sub {o o' p} (pos : j ≠ 0) (q : 0 < z p) (e : 0 < (K.patch o).e p) (e' : 0 < (K.patch o').e p)
    (d : |spot (K.point o p) - spot (K.point o' p) - j * ℓ| < Real.log 2) : spot (K.point o' p) < spot (K.point o p) ∧
      ∃ x M g u, ∑ i, L.c x i = j ∧ L.sub x = (Matrix.mulVecLin M).range ∧ g.1 = (toInt (coords n).vec M).map Int.cast ∧
        K.sees o' p = (Chain.join g u)⁻¹ • K.sees o p := by
  obtain ⟨b, eb, val⟩ := O.val
  have lp := (Real.log_pos one_lt_two).trans_le O.two
  replace d := abs_lt.1 (d.trans_le O.two)
  have lt : spot (K.point o' p) < spot (K.point o p) := by nlinarith [show (1 : ℝ) ≤ j from Nat.one_le_cast_iff_ne_zero.2 pos]
  have m : K.basis o p ∈ frames n := mul_mem o.2 ((K.isChart o).linear e)
  have m' : K.basis o' p ∈ frames n := mul_mem o'.2 ((K.isChart o').linear e')
  have eq := look_eq (c := view (c p) 1) (K.basis o p) (K.basis o' p)
  have s : spot (K.point o' p) = spot (K.point o p) + -Real.log |((K.basis o p)⁻¹ * K.basis o' p).1.1.det| := by
    rw [← spot_span (N := N), point, point, ← spot_mul, mul_inv_cancel_left]
  obtain ⟨M, i, real, a, det⟩ := Stays.exists_index (c := c p) (h := Frame.toGL (K.basis o p)) (g := ((K.basis o p)⁻¹ * K.basis o' p).1)
    (u := ((K.basis o p)⁻¹ * K.basis o' p).2) (by rw [view_toGL]; exact (K.isChart o).stays e) (O.fixed p) m (mul_mem (inv_mem m) m' : _ ∈ frames n)
    (by rw [view_toGL, ← eq]; exact (K.isChart o').stays e') ((Real.log_pos_iff (abs_nonneg _)).1 (by linarith)).le eb O.prime (val p ▸ q)
  rw [det, Real.log_pow, O.norm] at s
  obtain rfl : i = j := by
    have a : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith) lp.le
    have b : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (by linarith) lp.le
    norm_cast at a b; omega
  obtain ⟨x, a, b⟩ := L.all a
  exact ⟨lt, x, M, _, _, a, b, real, eq⟩

theorem ages {o p} {α : L.ι → ℝ} (l : z p < (K.patch o).e p)
    (least : ∀ x, IsLeast (.range fun i => age (K.sees o p) ((coords n).vec (L.col x i)) + L.c x i * z p) (α x)) :
    L.Ages (K.sees o p) (coords n).vec (z p) α ∧ α ⊤ = 0 := by
  obtain ⟨b, eb, val⟩ := O.val
  have e := (O.nonneg p).trans_lt l
  have m : K.basis o p ∈ frames n := mul_mem o.2 ((K.isChart o).linear e)
  have s : Stays (K.sees o p) := (K.isChart o).stays e
  have d : (c p).fieldAnomaly b < duration (K.sees o p) := by linarith [val p, (K.isChart o).le e, (view (c p) 1).fibreWeight_nonneg N]
  rw [sees, ← view_toGL] at s d least ⊢
  have h : L.Ages _ _ (z p) α := ⟨O.prime, s.acts (O.fixed p) m, s, fun n => val p ▸ s.age_smul (O.fixed p) m eb d n, least⟩
  obtain ⟨i, a⟩ := s.exists_left (O.fixed p) m
  obtain ⟨_, b⟩ := (h.top ⊤).1
  exact ⟨h, ((h.top_le (by simp)).trans a.le).antisymm ((s.age_nonneg _).trans b.le)⟩

set_option maxHeartbeats 800000 in
theorem eventually_crosses (pos : j ≠ 0) (sub : ∀ x, ∑ i, L.c x i = j → IsSub N (smith ϖ (L.γ x) (L.c x)) (y x))
    (b : K.atlas.Admits {x | |spot x - (σ - j * ℓ)| ≤ 1 / 5} Z C) (lip : IsLipschitz g) (supp : g.support ⊆ {x | |spot x - (σ - j * ℓ)| ≤ 1 / 5})
    (le : Z ≤ z) {Ω} (big : Below z Ω) (small : B ∈ (space S).small .univ Ω) (sψ : ψ ∈ K.atlas.smooth) (sv : v ∈ K.atlas.smooth)
    (band : ∀ o p, 0 < z p → z p < (K.patch o).e p → |spot (K.point o p) - σ| ≤ 2 / 5 → B p = ψ (K.point o p) * z p)
    (sum : ∀ h ∈ frames n, v (span N h) = ∑ x with ∑ i, L.c x i = j, L.ν x * g (span N (h * y x))) (o x₀) :
    ∀ᶠ U in (𝓝 x₀).smallSets, ∀ w i i', ∀ F ∈ (space S).Div, F ≤ Z ⊓ (K.patch o).piece i i' →
      (∀ p, 0 < F p → z p < (K.patch o).e p ∧ (K.patch o).label p ∈ U) → (∃ p, 0 < F p ∧ |spot (K.point o p) - σ| ≤ 1 / 5) →
      (K.patch o).Crosses (K.net.test · g Z) (K.atlas.weight o v) w Z Ω B F i i' := by
  classical
  have close : ∀ᶠ u : GL (Fin n) ℝ in 𝓝 1, |-Real.log (|u.1.det|)| ≤ 1 / 5 :=
    (Units.continuous_val.matrix_det.abs.continuousAt.log (by simp)).neg.abs.eventually_le_const (by simp)
  filter_upwards [K.eventually_close o x₀ close, eventually_all.2 fun x => eventually_all.2 fun m => K.eventually_meets o b lip supp (sub x m).mem x₀,
    eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun s => K.eventually_flat o (C := fun _ => True)
      (u := fun c => age c ((coords n).vec (L.col x s)) - left c i) x₀ fun _ U =>
      (U.flat_age (t := (coords n).vec (L.col x s)) (t' := (coords n).vec (Pi.single i 1)) (by simp [L.col_ne]) (by simp)).mono fun _ h Z g n _ => h Z g n]
    with U close meets flat w i i' F d below deep ⟨p₀, q₀, s₀⟩
  have on {p} (q : 0 < F p) : 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ U := (deep p q).imp_left (O.nonneg p).trans_lt
  have zpos {p} (q : 0 < F p) : 0 < z p := q.trans_le (((below p).trans inf_le_left).trans (le p))
  have near {p} (q : 0 < F p) : |spot (K.point o p) - σ| ≤ 2 / 5 := by
    have := close p₀ p (on q₀) (on q)
    rw [show K.point o p = span N (K.basis o p₀ * ((Flat.frame ((K.patch o).label p₀))⁻¹ * Flat.frame ((K.patch o).label p), 1)) by
      simp [point, basis, move, mul_assoc], spot_mul, add_sub_right_comm]
    exact (abs_add_le ..).trans ((add_le_add s₀ this).trans (by norm_num))
  have dz := mem_div O.flat.1
  have nz (D) : (space S).cls D z = 0 := cls_flat ⟨⟨_, O.flat.1, fun _ _ => rfl⟩, _, O.flat.2, fun _ _ => rfl⟩ dz
  choose a da flat using flat i
  replace flat (x s) := flat x s F fun p q => ⟨(on q).1, (on q).2, trivial⟩
  have da' (x s) : a x s + (L.c x s : ℝ) • z ∈ (space S).Div := add_mem (da x s) (Submodule.smul_mem _ _ dz)
  have na (x s) : X (a x s + (L.c x s : ℝ) • z) ∈ (space S).null F := by
    rw [← cls_eq_zero, cls_add (da x s) (Submodule.smul_mem _ _ dz), cls_smul _ dz, nz, cls_eq_zero.2 (flat x s).1]; simp
  choose r dr min using fun x => exists_min (da' x) ⟨i, Finset.mem_univ i⟩
  have ages {p} (q : 0 < F p) := K.ages O L (α := fun x => r x p + left (K.sees o p) i) (deep p q).1 fun x => by
    have := min x p
    simp only [Finset.mem_univ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (flat _ _).2 p q, forall_const, true_and] at this
    exact ⟨this.2.imp fun _ e => by linear_combination e, by rintro _ ⟨s, rfl⟩; linear_combination this.1 s⟩
  obtain ⟨β, dβ, next⟩ : ∃ β : L.ι → S → ℝ, (∀ x, β x ∈ (space S).Div) ∧ ∀ x, ∑ i, L.c x i = j → ∀ p, IsGreatest ((r · p) '' .Ioi x) (β x p) := by
    have ne (x) (m : ∑ i, L.c x i = j) : (Finset.Ioi x).Nonempty :=
      (L.exists_gt (L.exists_notMem O.prime (m.trans_ne pos)).choose_spec).imp fun _ h => Finset.mem_Ioi.2 h.1
    refine ⟨fun x => if m : _ then (Finset.Ioi x).sup' (ne x m) r else 0, fun x => ?_, fun x m p => ?_⟩
    · dsimp only; split_ifs
      exacts [Finset.sup'_induction _ _ (fun _ a _ => sup_div a) fun x _ => dr x, zero_mem _]
    · simp only [m, ↓reduceDIte, Finset.sup'_apply]
      obtain ⟨y, l, e⟩ := Finset.exists_mem_eq_sup' (ne x m) (r · p)
      exact ⟨⟨y, Finset.mem_Ioi.1 l, e.symm⟩, by rintro _ ⟨y, l, rfl⟩; exact Finset.le_sup' (r · p) (Finset.mem_Ioi.2 l)⟩
  have next' (x) (m : ∑ i, L.c x i = j) (p) : IsGreatest ((fun x => r x p + left (K.sees o p) i) '' .Ioi x) (β x p + left (K.sees o p) i) := by
    simpa only [Set.image_image] using (add_left_mono (a := left (K.sees o p) i)).map_isGreatest (next x m p)
  choose! u eu meets using fun x m => meets x m ⟨p₀, on q₀⟩
  refine ((K.patch o).crosses_of_sublattices _ (ψ := K.atlas.weight o ψ) (r := r) (β := β) (ν := L.ν) (J := {x | ∑ i, L.c x i = j}) (v := u) big d below dz O.nonneg
    (cls_eq_zero.1 (nz F)) small (fun p q => ⟨(deep p q).1.le, ?_⟩) (fun p q x y => ?_) (fun x => ⟨a x, L.c x, L.sum x, ⟨dr ⊤, da x, fun s _ => (flat x s).1,
    fun p q s _ => ?_, fun p q => ?_⟩, dr x, da' x, fun s _ => na x s, fun p _ => (min x p).1, fun p _ => (min x p).2⟩) dβ
    (fun x m p _ => next x (Finset.mem_filter.1 m).2 p) ?_ (fun x m => ?_) fun D dD k hk l => ?_).congr d (below.trans inf_le_left) small fun p q => ?_
  · exact (band o p (zpos q) (deep p q).1 (near q)).trans (congrArg (· * _) (Atlas.weight_eq sψ (on q).1).symm)
  · simpa only [min_add_add_right, add_left_inj] using (ages q).1.sup x y
  · linear_combination ((ages q).1.top x).2 ⟨s, rfl⟩ - (flat x s).2 p q
  · exact ((ages q).1.top x).1.imp fun s e => ⟨Finset.mem_univ s, by linear_combination e + (flat x s).2 p q⟩
  · rw [Space.mem_null, map_add, mk_X, mk_X, ← cls_add ((K.patch o).left.div i) (dr ⊤), ← cls_zero]
    refine cls_congr (fun p q => ?_) (add_mem ((K.patch o).left.div i) (dr ⊤)) (zero_mem _)
    have min {a b c : ℝ} (e : a = Min.min b c) (l : a < b) : a = c := by clear * - e l; grind
    rw [Pi.add_apply, min ((K.isChart o).a (on q).1 i) ((K.patch o).piece_pos.1 (q.trans_le ((below p).trans inf_le_right))).1, add_comm]
    exact (ages q).2
  · replace m := (Finset.mem_filter.1 m).2
    have tube {p} (q : 0 < F p) := (ages q).1.tube (u := (y x).2) (next' x m p) (L.sub_eq x) (sub x m).real
    simp only [add_lt_add_iff_right, add_sub_add_right_eq_sub] at tube
    refine meets x m _ _ _ j (inf_div d (sub_mem (dr x) (dβ x))) (dr x) (dβ x) (inf_le_inf_right _ (below.trans inf_le_left)) (fun p q => ?_)
      fun s => ⟨_, da' x s, null_inf (na x s), fun p q => ?_⟩ <;> obtain ⟨q, l⟩ := (lt_min_iff.1 q).imp_right sub_pos.1
    · have s := (ages q).1.stays
      have zero := O.level p (zpos q)
      refine ⟨on q, (tube q).1.2 l, (s.accurate_iff ((tube q).1.2 l) ((K.isChart o).accurate (on q).1) (NeZero.ne N)
        (by simpa [sees, ← view_toGL, zero] using s.duration_pos) (sub x m).real).2 (sub x m).finite, zero, ((tube q).2 l).1, ?_, fun t h => ?_⟩
      · obtain ⟨s, e⟩ := ((ages q).1.top x).1
        have : L.c x s * z p ≤ j * (K.patch o).e p := mul_le_mul (Nat.cast_le.2 ((Finset.single_le_sum (by simp) (Finset.mem_univ s)).trans m.le))
          (deep p q).1.le (O.nonneg p) j.cast_nonneg
        linear_combination this + e + ((ages q).1.least x).2 ⟨s, rfl⟩ + ((ages q).1.next_mem (next' x m p)).1
      · rw [spot_mul, (sub x m).spot (det_smith.trans (.of_eq (congrArg _ m))), O.norm, ← point, abs_lt]
        constructor <;> linarith [abs_le.1 h, abs_le.1 (near q), Real.log_two_gt_d9]
    · refine (((tube q).2 l).2 _ (by simp)).trans ?_
      rw [L.smith_single, (ages q).1.age_pow, Pi.add_apply, (flat x s).2 p q, Pi.smul_apply]; ring
  · refine K.net.vanishes b (K.smooth lip) supp dD hk fun o' p q e _ ne => (l p q).2.trans (mul_le_mul_of_nonneg_left ?_ hk)
    replace q := (l p q).1
    obtain ⟨lt, x, M, g, u, m, range, real, eq⟩ := K.exists_sub O L pos (zpos q) (on q).1 e <| by
      have : |spot (K.point o' p) - (σ - j * ℓ)| ≤ 1 / 5 := supp ne
      rw [abs_lt]; constructor <;> linarith [abs_le.1 this, abs_le.1 (near q), Real.log_two_gt_d9]
    have tube := (ages q).1.tube (u := u) (next' x m p) range real
    rw [← eq] at tube
    have l := tube.1.1 ((K.isChart o').stays e)
    obtain ⟨graph, le⟩ := O.graph p (zpos q) (K.basis o p) (mul_mem o.2 ((K.isChart o).linear (on q).1)) (K.basis o' p) (mul_mem o'.2 ((K.isChart o').linear e))
      (ages q).1.stays (by linarith [(deep p q).1, (K.isChart o).le (on q).1, (view (c p) 1).fibreWeight_nonneg N]) ((K.isChart o').stays e) lt
    rw [Finset.sum_eq_single_of_mem x (by simpa) fun x' m' n => ?_, ← add_sub_add_right_eq_sub (r x p), ← (tube.2 l).1, abs_of_nonneg (sub_nonneg.2 le), ← graph]
    · exact ((K.isChart o').main e).ge
    replace m' := (Finset.mem_filter.1 m').2
    linarith [((ages q).1.next_mem (next' x' m' p)).2, not_lt.1 fun l' => n ((ages q).1.disjoint (next' x' m' p) (next' x m p) (m'.trans m.symm) l' l)]
  · refine Eq.trans ?_ ((Atlas.weight_eq sv (on q).1).trans (sum (K.basis o p) (mul_mem o.2 ((K.isChart o).linear (on q).1)))).symm
    rw [Weight.sum_apply]
    exact Finset.sum_congr rfl fun x m => congrArg (_ * ·) (eu x (Finset.mem_filter.1 m).2 p (on q))

end Charts
end FormsAsCovers.Tests.Global
