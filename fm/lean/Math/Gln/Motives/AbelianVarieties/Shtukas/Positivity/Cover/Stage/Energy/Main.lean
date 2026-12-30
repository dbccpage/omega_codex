import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Energy.JetSlopes
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Energy.BumpFunction
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable {Λ : CompositumGroupData G₀ Γ} {π : Onto 𝒵 (Z.flow Λ.G)} {p : Nat.Primes} {a b e h r u w A δ η ξ : ℝ} {U V : Set (Z Λ.G)} {P : Z Λ.G → ℝ}

private theorem logPrime_le (p : Nat.Primes) : logPrime p ≤ p := Real.log_le_self (Nat.cast_nonneg _)

private theorem eht_le_ofReal {X : L.Sub Unit} (x : Bdl X) (le : ht X ≤ a) : extendedHeight X ≤ .ofReal a := by
  rw [extendedHeight, ite_eq_left x]
  exact ENNReal.ofReal_le_ofReal le

theorem poles_pair {K K' X X' : L.Sub Unit} (k : Bdl K) (k' : Bdl K') (le : K ≤ X) (le' : K' ≤ X') (span : X ⊔ X' ≤ K ⊔ K') :
    ∀ᵐ v, ∀ a ≥ 0, a * exc X X' - excessUpToDepth X X' v a ≤ locLen (Sheaf.sheaf K ⊔ Sheaf.sheaf K') v := by
  filter_upwards [ae_integrableOn_tail (Sheaf.sheaf K ⊔ Sheaf.sheaf K')] with v i a n
  have s := excessUpToDepth_le K K' X X' v n
  have x : exc X X' + exc X' K' = exc K K' := by
    rw [excess_of_ge₂ le', exc, exc, span.antisymm (sup_le_sup le le')]; ring
  have t : excessUpToDepth K K' v a = a * exc K K' -
      ∫ b in Ioc 0 a, (tail (Sheaf.sheaf K ⊔ Sheaf.sheaf K') v b - sheafCorank (Sheaf.sheaf K ⊔ Sheaf.sheaf K')) := by
    simp only [excessUpToDepth, excAt_eq_sub k k']
    rw [integral_sub (integrable_const _) (i.mono_set Ioc_subset_Ioi_self)]
    simp [n.le]
  have l : ∫ b in Ioc 0 a, _ ≤ _ := setIntegral_mono_set (s := Ioc 0 a) i (.of_forall fun b => sub_nonneg.2 (corank_le_tail _ v b))
    (show Ioc 0 a ⊆ Ioi 0 from Ioc_subset_Ioi_self).eventuallyLE
  rw [excess_eq_zero₂.2 le] at s
  rw [locLen]
  linear_combination s + l - t + a * x

theorem integral_pair {K K' : L.Sub Unit} (k : Bdl K) (k' : Bdl K') :
    ∫ v, locLen (Sheaf.sheaf K ⊔ Sheaf.sheaf K') v ≤ ht K + ht K' - ht (K ⊓ K') := by
  rw [integral_locLen, Sheaf.height_sheaf_sup k k']
  exact sub_le_self _ (hiddenDegree_nonneg _)

private theorem kf_zero (p w) : kf c p 0 w = fil c p w := by simp [kf]

theorem Between.mem (B : Between c Λ π r U P e) (o : ∀ z ∈ U, z.t ∈ Icc a b) (n : 0 ≤ u) (z) (pos : 0 < (u • P ∘ π) z) :
    𝒵.pos z ∈ Icc (a - r) (b + r) :=
  π.pos_hom z ▸ thick_mem o _ (B.near (pos_of_mul_pos_right pos n))

variable [Arith c]

theorem height_period {π : Onto 𝒵 𝒵'} (bd : c.square.E (intervalSlab 𝒵 1 0 (Real.log p)) ≤ e) (h0 : 0 ≤ h) (w1 : w ≤ 1) :
    Bdl (kf c p (lift π h (𝒵'.pos ⁻¹' Ico ξ (ξ + logPrime p))) w) ∧
      ht (kf c p (lift π h (𝒵'.pos ⁻¹' Ico ξ (ξ + logPrime p))) w) ≤ Real.exp ξ * h * (p ^ 2 + h * e) := by
  have l0 := logPrime_pos p
  have b := isProfile_band (Z := 𝒵) (a := ξ) (b := ξ + logPrime p) h0
  have same : c.kernel 1 (lift π h (𝒵'.pos ⁻¹' Ico ξ (ξ + logPrime p))) = c.kernel 1 (intervalSlab 𝒵 h ξ (ξ + logPrime p)) := by
    refine kernel_congr (profile_lift (𝒵'.measurable_pos measurableSet_Ico) (fun _ m => Ico_subset_Icc_self m) h0) b ?_
    filter_upwards [𝒵.measurePreserving_pos.quasiMeasurePreserving.ae (Measure.ae_ne volume ξ)] with z ne
    simp [lift, constIndicatorProfile, intervalSlab_apply, indicator, π.pos_hom, ne.symm.le_iff_lt]
  have f := (square_finite_band c (a := 0) (b := Real.log p) zero_le_one).shift (𝒵.real ξ)
  have g := f.1.smul h0
  have eq : h • 𝒵.shift (𝒵.real ξ) (intervalSlab 𝒵 1 0 (Real.log p)) = intervalSlab 𝒵 h ξ (ξ + logPrime p) := by
    ext; simp [shift_band_eq, intervalSlab_apply, add_comm, logPrime]
  rw [eq, f.2, Flow.exp, 𝒵.pos_real] at g
  have ν := comass_le b (fun z pos => Ioo_subset_Icc_self (pos_mem_Ioo_of_band_ne_zero pos.ne')) (mass_intervalSlab (by linarith)).le
  grw [Real.exp_add, exp_logPrime, add_sub_cancel_left, logPrime_le p] at ν
  rw [kf, same]
  refine (ht_kf (p := p) g.1 w1).imp_right fun le => le.trans ?_
  have := comass_nonneg b
  have m : max (w - mass (intervalSlab 𝒵 h ξ (ξ + logPrime p))) 0 ≤ 1 := max_le (by linarith [mass_nonneg b]) zero_le_one
  grw [m, ν, g.2, bd]
  exact le_of_eq (by ring)

theorem poles_family {π : Onto 𝒵 𝒵'} {ι : Type} {s : Finset ι} {P : ι → 𝒵 → ℝ} {U : ι → Set 𝒵'} (h0 : 0 ≤ h) (hw : w ∈ Icc 0 1)
    (o : ∀ i ∈ s, MeasurableSet (U i) ∧ ∀ z ∈ U i, 𝒵'.pos z ∈ Icc a b) (pr : ∀ i ∈ s, IsProfile (P i))
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z, 0 < P i z → P j z = 0) (reg : ∀ i ∈ s, Bdl (kf c p (P i) w)) (le : ∀ i ∈ s, lift π h (U i) ≤ P i)
    (m : mass (∑ i ∈ s, P i) ≤ w) : Bdl (kf c p (∑ i ∈ s, P i) w) ∧ lift π h (⋃ i ∈ s, U i) ≤ ∑ i ∈ s, P i ∧
    ∃ e : L.Place → ℝ, Measurable e ∧ 0 ≤ e ∧ Integrable e ∧ ∫ v, e v ≤ ∑ i ∈ s, ht (kf c p (P i) w) - ht (kf c p (∑ i ∈ s, P i) w) ∧
      ∀ᵐ v, ∀ a > 0, ∀ (R : Type) [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] (f : GaussianFoundations.Flag.Map (L.Sub Unit) R), IsRed v a f →
        a * GaussianFoundations.exc (f (fil c p w) ⊓ s.inf fun i => f (kf c p (lift π h (U i)) w)) (f (kf c p (lift π h (⋃ i ∈ s, U i)) w)) ≤ e v := by
  classical
  have n := neutral_fil (c := c) p w
  induction s using Finset.induction with
  | empty =>
    have z : lift π h (⋃ i ∈ (∅ : Finset ι), U i) = 0 := by ext; simp [lift, constIndicatorProfile]
    rw [z, Finset.sum_empty, kf_zero]
    exact ⟨n.1, le_rfl, 0, measurable_const, le_rfl, integrable_zero .., by simp [show ht (fil c p w) = 0 from n.2], by simp⟩
  | insert i s hi ih =>
    have d₁ (z) (pos : 0 < P i z) : (∑ j ∈ s, P j) z = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j m => d i (by simp) j (by simp [m]) (fun e => hi (e ▸ m)) z pos
    replace d := fun j m k m' => d j (Finset.mem_insert_of_mem m) k (Finset.mem_insert_of_mem m')
    rw [Finset.forall_mem_insert] at o pr reg le
    rw [Finset.sum_insert hi] at m
    have ps := IsProfile.sum pr.2
    have qi := profile_lift (π := π) o.1.1 o.1.2 h0
    have qs : IsProfile (lift π h (⋃ j ∈ s, U j)) := profile_lift (s.measurableSet_biUnion fun j m => (o.2 j m).1)
      (fun z m => let ⟨j, m, m'⟩ := mem_iUnion₂.1 m; (o.2 j m).2 z m') h0
    have sum := mass_add pr.1 ps
    have m₁ : mass (P i) ≤ w := by linarith [mass_nonneg ps]
    have m₂ : mass (∑ j ∈ s, P j) ≤ w := by linarith [mass_nonneg pr.1]
    obtain ⟨r, l, e, me, e0, ie, ih, k⟩ := ih o.2 pr.2 d reg.2 le.2 m₂
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.set_biUnion_insert, lift_union h0, kf_sup qi qs]
    generalize ∑ j ∈ s, P j = S at *
    have sup : P i + S = P i ⊔ S := funext fun z => by
      obtain z₀ | pos := (pr.1.1 z).eq_or_lt
      · simp [← z₀, ps.1 z]
      · simp [d₁ z pos, pos.le]
    have span : kf c p (P i) w ⊔ kf c p S w = fil c p w := by
      refine eq_of_le_of_rk_le (sup_le inf_le_right inf_le_right) ?_
      have v := rk_sup_add_inf (kf c p (P i) w) (kf c p S w)
      rw [← kf_sup pr.1 ps, ← sup, rk_kf (pr.1.add ps) hw, rk_kf pr.1 hw, rk_kf ps hw, min_eq_right m, min_eq_right m₁, min_eq_right m₂] at v
      rw [rk_fil hw]
      linarith
    rw [sup, kf_sup pr.1 ps]
    refine ⟨Bdl.inf reg.1 r, sup_le_sup le.1 l, e + locLen (Sheaf.sheaf (kf c p (P i) w) ⊔ Sheaf.sheaf (kf c p S w)),
      me.add (measurable_locLen _), add_nonneg e0 (locLen_nonneg _), ie.add (integrable_locLen _), ?_, ?_⟩
    · rw [integral_add' ie (integrable_locLen _)]
      linarith [integral_pair reg.1 r]
    filter_upwards [k, poles_pair reg.1 r (kf_anti qi pr.1 le.1 w) (kf_anti qs ps l w) (span ▸ sup_le inf_le_right inf_le_right)]
      with v k k' a pos R _ _ _ f red
    rw [Finset.inf_insert, inf_left_comm, Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left ((GaussianFoundations.excess_triangle₄ _ _ _).trans (add_le_add (FiniteCoverTheory.Flags.exc_inf_inf_le _ _ _) le_rfl)) pos.le).trans
      ((mul_add ..).trans_le (add_le_add (k a pos R f red) ((red.gap_inf pos _ _).trans_le (k' a pos.le))))

namespace Poly
variable {m k : ℕ} (H : Poly c Λ π p m) (hk : 4 * m + 3 ≤ k)
include H hk

omit [Arith c] in
theorem absorb (hr : r ∈ Ioc 0 1) : 18 + 5 / r * ((Λ.E / r) ^ m) ^ 2 ≤ (Λ.E / r) ^ k := by
  obtain ⟨r0, r1⟩ := hr
  have := H.large
  have x : 1 ≤ Λ.E / r := (one_le_div r0).2 (by linarith)
  have one : 1 ≤ 1 / r * ((Λ.E / r) ^ m) ^ 2 := one_le_mul_of_one_le_of_one_le ((one_le_div r0).2 r1) (one_le_pow₀ (one_le_pow₀ x))
  calc _ ≤ 23 / r * ((Λ.E / r) ^ m) ^ 2 := by linear_combination 18 * one
    _ ≤ Λ.E / r * ((Λ.E / r) ^ m) ^ 2 := by gcongr
    _ = (Λ.E / r) ^ (2 * m + 1) := by rw [← pow_mul', pow_succ']
    _ ≤ _ := pow_le_pow_right₀ x (by omega)

theorem exists_subspaces_rank_ge_height_le (o : Λ.Over (ξ - 1) ξ U) (plain : Λ.Plain U) (hr : r ∈ Ioc 0 1) : ∃ K : ℝ → L.Sub Unit, Antitone K ∧
    (∀ u ≥ 0, 1 - (kappa Λ.G).real (Λ.thick r U) * u ≤ rk (K u)) ∧ (∀ u, extendedHeight (K u) ≤ .ofReal (Real.exp ξ * Λ.unit * (Λ.E / r) ^ k)) ∧
    ∀ u ∈ Icc 0 1, K u ≤ c.kernel 1 (lift π u U) := by
  obtain ⟨S⟩ := H.seed r hr
  obtain ⟨P, B⟩ := S.plain o.2 plain hr.2
  have pr {u} (n : 0 ≤ u) := (B.fin n).1.profile
  have t0 (u : ℝ) : 0 ≤ max (min u 1) 0 := le_max_right ..
  have th := (isOpen_thick (Λ := Λ) r U).measurableSet
  refine ⟨fun u => kf c p (max (min u 1) 0 • P ∘ π) 1, fun u u' l => kf_anti (pr (t0 u)) (pr (t0 u'))
    (fun z => mul_le_mul_of_nonneg_right (by gcongr) (B.bd.isOpen.1 _)) 1, fun u n => ?_, fun u => ?_, fun u n => ?_⟩
  · have := mass_mono (pr (t0 u)) (profile_lift (π := π) th (thick_mem o.2) (t0 u)) (B.le_thick (t0 u))
    rw [mass_lift (π := π) th] at this
    rw [rk_kf (pr (t0 u)) (right_mem_Icc.2 zero_le_one), kappa_eq_volume, mul_comm]
    exact sub_le_sub_left (min_le_of_right_le (this.trans
      (mul_le_mul_of_nonneg_right (max_le (min_le_left ..) n) measureReal_nonneg))) 1
  · have u0 := t0 u
    have u1 : max (min u 1) 0 ≤ 1 := max_le (min_le_right ..) zero_le_one
    beta_reduce
    generalize max (min u 1) 0 = u at *
    have := unit_nonneg (Λ := Λ)
    have r0 := hr.1
    have ν := comass_le (pr u0) (B.mem o.2 u0) (B.mass_le o.2 plain (by linarith) r0.le u0)
    rw [Real.exp_add, sub_sub_cancel] at ν
    have low := B.low (p := p) u0 (right_mem_Icc.2 zero_le_one)
    refine eht_le_ofReal low.1 (low.2.trans ?_)
    grw [ν, ← H.absorb hk hr, u1, (Real.exp_le_exp.2 hr.2).trans Real.exp_one_lt_three.le, show 1 + 2 * r ≤ 6 by linarith [hr.2]]
    exact le_of_eq (by ring)
  · beta_reduce
    rw [min_eq_left n.2, max_eq_left n.1]
    exact (kf_anti (profile_lift (π := π) o.1 o.2 n.1) (pr n.1) (B.ge n.1) 1).trans inf_le_left

theorem height (hh : h ∈ Ioc 0 1) (hw : w ∈ Icc (h * logPrime p) 1) :
    extendedHeight (kf c p (lift π h (Λ.period p ξ)) w) ≤ .ofReal (Real.exp ξ * h * (p * Λ.E) ^ k) := by
  have large := H.large
  have h0 := hh.1.le
  have p1 : (1 : ℝ) ≤ p := mod_cast p.2.one_le
  have low := height_period (π := π) (ξ := ξ) H.strip h0 hw.2
  refine eht_le_ofReal low.1 (low.2.trans ?_)
  have p2 : (1 : ℝ) ≤ p ^ 2 := one_le_pow₀ p1
  calc _ ≤ Real.exp ξ * h * (p ^ 2 * (1 + Λ.E)) := by gcongr; nlinarith [hh.2]
    _ ≤ Real.exp ξ * h * (p ^ 2 * Λ.E ^ 2) := by gcongr; nlinarith
    _ = Real.exp ξ * h * (p * Λ.E) ^ 2 := by ring
    _ ≤ Real.exp ξ * h * (p * Λ.E) ^ k := by gcongr; exacts [by nlinarith, by omega]

theorem poles {ι : Type} {s : Finset ι} {U : ι → Set (Z Λ.G)} (o : ∀ i ∈ s, Λ.Over ξ (ξ + logPrime p) (U i))
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Λ.thick r (U i)) (Λ.thick r (U j)))
    (hr : r ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1) (hw : w ∈ Icc (h * (logPrime p + 2)) 1) :
    ∃ e : L.Place → ℝ, Measurable e ∧ ∫⁻ v, .ofReal (e v) ∂above c p ≤ .ofReal (Real.exp ξ * h ^ 2 * (p * Λ.E / r) ^ k) ∧
      ∀ᵐ v ∂above c p, ∀ Δ > 0, ∀ (R : Type) [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] (f : GaussianFoundations.Flag.Map (L.Sub Unit) R), IsRed v (Δ * c.ord p v) f →
        Δ * GaussianFoundations.exc (f (fil c p w) ⊓ s.inf fun i => f (kf c p (lift π h (U i)) w)) (f (kf c p (lift π h (⋃ i ∈ s, U i)) w)) ≤ e v := by
  obtain ⟨S⟩ := H.seed r hr
  have l0 := logPrime_pos p
  have h0 := hh.1.le
  have r0 := hr.1
  have p2 : (2 : ℝ) ≤ p := mod_cast p.2.two_le
  have w' : w ∈ Icc 0 1 := ⟨hw.1.trans' (by positivity), hw.2⟩
  obtain ⟨ε, sum, B⟩ := S.family (s := s) (U := U) (fun i m => (o i m).2) (by linarith) d
  choose! P B using B
  have op (i m) := ((B i m).fin h0).1
  have low (i m) := (B i m).low (p := p) h0 w'
  have ge (i m) := (B i m).ge h0
  have mem₁ (i m) := (B i m).mem (o i m).2 h0
  have le₁ (i) (m : i ∈ s) (z) : (h • P i ∘ π) z ≤ h := mul_le_of_le_one_right h0 ((B i m).le _)
  have disj (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ne : i ≠ j) (z) (pos : 0 < (h • P i ∘ π) z) : (h • P j ∘ π) z = 0 :=
    (not_lt.1 fun pos' => disjoint_left.1 (d i hi j hj ne) ((B i hi).near (pos_of_mul_pos_right pos h0))
      ((B j hj).near (pos_of_mul_pos_right pos' h0))).antisymm ((op j hj).1 z)
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → 𝒵 → ℝ, ∀ i, h • P i ∘ π = Q i := ⟨_, fun _ => rfl⟩
  simp only [hQ] at op low ge mem₁ le₁ disj
  have ops : IsOpenProfile (∑ i ∈ s, Q i) := Finset.sum_induction Q IsOpenProfile (fun _ _ => .add) .zero op
  have one (z) (pos : 0 < (∑ i ∈ s, Q i) z) : ∃ i ∈ s, (∑ i ∈ s, Q i) z = Q i z := by
    rw [Finset.sum_apply] at pos ⊢
    obtain ⟨i, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
    exact ⟨i, m, Finset.sum_eq_single_of_mem i m fun j m' n => disj i m j m' n.symm z (((op i m).profile.1 z).lt_of_ne' ne)⟩
  have mem (z) (pos : 0 < (∑ i ∈ s, Q i) z) : 𝒵.pos z ∈ Icc (ξ - 1) (ξ + logPrime p + 1) := by
    obtain ⟨i, m, e⟩ := one z pos
    exact Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2]) (mem₁ i m z (pos.trans_eq e))
  have μ := mass_le_strip (h := h) ops.profile (by linarith) (fun z => (le_or_gt _ 0).elim (·.trans h0) fun pos =>
    let ⟨i, m, e⟩ := one z pos; e.trans_le (le₁ i m z)) mem
  obtain ⟨reg, -, e, me, e0, ie, int, ae⟩ := poles_family (π := π) (U := U) h0 w' (fun i m => ⟨(o i m).1, (o i m).2⟩)
    (fun i m => (op i m).profile) disj (fun i m => (low i m).1) ge (by linarith [hw.1])
  have mo := Crossings.measurable_ord c p
  refine ⟨fun v => e v / c.ord p v, me.div mo, ?_, ae_above_iff.2 (ae.mono fun v k pos Δ n R _ _ _ f red =>
    (le_div_iff₀ pos).2 ((mul_right_comm ..).trans_le (k _ (mul_pos n pos) R f red)))⟩
  refine (lintegral_withDensity_eq_lintegral_mul _ mo.ennreal_ofReal (me.div mo).ennreal_ofReal).trans_le
    ((lintegral_mono (g := fun v => .ofReal (e v)) fun v => ?_).trans ?_)
  · rw [Pi.mul_apply, Pi.div_apply, ← ENNReal.ofReal_mul (Crossings.ord_nonneg c p v)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain z | ne := eq_or_ne (c.ord p v) 0
    exacts [by simpa [z] using e0 v, (mul_div_cancel₀ _ ne).le]
  rw [← ofReal_integral_eq_lintegral_ofReal ie (.of_forall e0)]
  refine ENNReal.ofReal_le_ofReal (int.trans ?_)
  have up := s.sum_le_sum fun i m => (low i m).2
  have co : comass (∑ i ∈ s, Q i) = ∑ i ∈ s, comass (Q i) := by
    simp only [comass, Finset.sum_apply, Finset.mul_sum]
    exact integral_finsetSum _ fun i m => (op i m).profile.integrable_mul 𝒵.continuous_exp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← co] at up
  replace μ : mass (∑ i ∈ s, Q i) ≤ 2 * p * h := μ.trans (by gcongr; linarith [logPrime_le p])
  have ν := comass_le ops.profile mem μ
  grw [Real.exp_add, Real.exp_add, exp_logPrime, Real.exp_one_lt_three.le] at ν
  have count : 4 * logPrime p / r + 1 ≤ 5 * p ^ 2 / r := by
    rw [div_add_one r0.ne']; gcongr; nlinarith [logPrime_le p, hr.2]
  grw [Real.exp_add, exp_logPrime, add_sub_cancel_left, count] at sum
  calc _ ≤ Real.exp ξ * h ^ 2 * (p ^ 3 * (12 + 5 / r * ((Λ.E / r) ^ m) ^ 2)) := by
        linear_combination up + le_ht_kf ops reg w' + h ^ 2 * sum + mul_le_mul μ ν (comass_nonneg ops.profile) (by positivity)
    _ ≤ _ := by
        rw [mul_div_assoc, mul_pow]
        gcongr
        exacts [by linarith, by omega, by linarith [H.absorb hk hr]]

end Poly

theorem Poly.price_level_energy_bounds {m k : ℕ} (H : Poly c Λ π p m) (d : Drawn c p) (hk : 4 * m + 3 ≤ k) : CurveSquareRulesPrice c Λ π p k where
  slope := H.slope d hk
  existsAntitoneFamily := H.exists_subspaces_rank_ge_height_le hk
  height := H.height hk
  poles := H.poles hk

theorem exists_poly {γ : 𝒵 →ₜ* GalQ} (M : Motives.Conductors.Matches γ c) {ρ : URep G₀} (emb : Embeds ρ) {π₀ : Onto 𝒵 (Z.flow G₀)}
    (real : ∀ t, π₀ (𝒵.real t) = Z.tau t) : ∃ m : ℕ, ∀ p : Nat.Primes, ∃ C ≥ (0 : ℝ), ∀ {Γ : Type} [Group Γ]
      (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G)),
      IsLevel γ π₀ E Λ π → C * Motives.genus E ≤ Λ.E → Poly c Λ π p m := by
  obtain ⟨n, bump⟩ := exists_bump (c := c) emb real
  obtain ⟨C, C0, seed⟩ := exists_seed M
  refine ⟨2 * n + 1, fun q => ?_⟩
  obtain ⟨x, bump, large, prime, strip, cost⟩ := (bump.and ((eventually_ge_atTop 23).and ((eventually_ge_atTop (logPrime q)).and
    ((eventually_ge_atTop (c.square.E (intervalSlab 𝒵 1 0 (Real.log q)))).and (eventually_ge_atTop C))))).exists
  refine ⟨2 * x, by linarith, fun E _ _ Λ π lev le => ?_⟩
  have E1 := Motives.Arithmetic.one_le_genus E
  have big : 2 * x ≤ Λ.E := by nlinarith
  have big' : C * Motives.genus E + 4 ≤ Λ.E := by nlinarith
  have g0 : 0 ≤ C * Motives.genus E := by positivity
  refine ⟨by linarith, by linarith, fun r hr => ?_, by linarith⟩
  have r0 := hr.1
  obtain ⟨B⟩ := bump (r / 2) ⟨by positivity, by linarith [hr.2]⟩
  refine seed π₀ E Λ π lev r hr _ _ B ?_
  have ey : Λ.E ≤ Λ.E / r := le_div_self (by linarith) r0 hr.2
  have : x / (r / 2) ≤ Λ.E / r := by rw [div_div_eq_mul_div]; gcongr; linarith
  have x0 : 0 ≤ x / (r / 2) := by positivity
  generalize Λ.E / r = y at *
  have one : 1 ≤ y ^ n := one_le_pow₀ (by linarith)
  calc _ ≤ y ^ n * (y ^ n + C * Motives.genus E + 3) := by gcongr
    _ ≤ y ^ n * (y ^ n * y) := by gcongr; nlinarith
    _ = _ := by ring

end AbelianMotives.Cloth
