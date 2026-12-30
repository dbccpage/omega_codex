import Gln.Motives.AbelianVarieties.Covers.Curve.Basic
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Hensel
import Gln.GaussianModel.Foundations.Moduli.Integers.Copies

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

namespace Twist
open Topology
open FiniteCoverTheory.DivisibilityMarkings.Surf (ex FiniteAt Near)
variable {p : Nat.Primes} {v : L.Place} {A B C : 𝒵 → ℝ} {a b h u w ξ ε : ℝ} {j k : ℕ}

variable (𝒵) in
def whole (p : Nat.Primes) (a ξ : ℝ) : 𝒵 → ℝ := intervalSlab 𝒵 (a / Real.log p) ξ (ξ + Real.log p)

theorem profile_whole (n : 0 ≤ a) : IsProfile (whole 𝒵 p a ξ) := isProfile_band (div_nonneg n (log_pos p).le)

theorem mass_whole : mass (whole 𝒵 p a ξ) = a := by
  have := log_pos p
  rw [whole, mass_intervalSlab (by linarith), add_sub_cancel_left, mul_div_cancel₀ _ this.ne']

theorem whole_add : whole 𝒵 p (a + b) ξ = whole 𝒵 p a ξ + whole 𝒵 p b ξ := by
  ext z; simp only [whole, intervalSlab_apply, Pi.add_apply]; split_ifs <;> simp [add_div]

theorem rk_kernel (b : IsProfile B) : rk (c.kernel 1 B) = max (1 - mass B) 0 := by
  simpa [c.width_factor one_pos] using (c.factor 1).rk_K b

theorem excTo_swap {ι : Type} [Finite ι] (X Y : L.Sub ι) (n : 0 ≤ a) : excessUpToDepth Y X v a = excessUpToDepth X Y v a + a * (rk Y - rk X) := by
  simp only [excessUpToDepth, excessAtDepth_swap X Y, add_sub_assoc]
  rw [integral_add (integrableOn_excessAtDepth ..) (integrable_const _)]; simp [n]

theorem excTo_kernel_le (b : IsProfile B) (q : IsProfile C) (m : mass B < j) (l : j ≤ k) :
    j * excessUpToDepth (c.kernel j C) (c.kernel j B) v a ≤ excessUpToDepth (c.K k C) (c.K k B) v a := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq (w := j) (mod_cast (mass_nonneg b).trans_lt m)
  have := excTo_widen (c := c) (v := v) (a := a) l b m (c.K k C)
  rw [c.comap_widen_K] at this
  refine le_of_eq_of_le ?_ this
  simp only [excessUpToDepth, ← integral_const_mul, Curve.kernel, e, excAt_frame f q b]

theorem excTo_add (n : IsProfile A) (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ k) :
    excessUpToDepth (c.K k (A + C)) (c.K k (A + B)) v a = excessUpToDepth (c.K k C) (c.K k B) v a := by
  have e x := excAt_curve (c := c) (k := k) .zero b q (by simpa using (le_add_of_nonneg_left (mass_nonneg n)).trans m) v x
  simp only [zero_add] at e
  simp only [excessUpToDepth, excAt_curve n b q m, e]

theorem vanishes_add (z : c.Vanishes C B v a) (n : IsProfile A) (b : IsProfile B) (q : IsProfile C) : c.Vanishes (A + C) (A + B) v a := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass A + mass (B ⊔ C))
  rw [vanishes_iff F (n.add b) (n.add q) (by rwa [← add_sup, mass_add n (b.sup q)])]
  exact excTo_eq_zero.2 fun x m => (mul_eq_zero.1 (by rw [excAt_add F n b q l, z x m, sub_self])).resolve_left F.width_pos.ne'

theorem tendsto_excTo {X Y : L.Sub Unit} {x y : ℝ → L.Sub Unit} (r : Motives.RegularPlace v) (s : Near v x X) (t : Near v y Y) (a) :
    Tendsto (fun ξ => excessUpToDepth (x ξ) (y ξ) v a) atTop (𝓝 (excessUpToDepth X Y v a)) := by
  obtain l | l := le_or_gt a 0
  · simp only [excessUpToDepth_of_nonpos _ _ _ l]; exact tendsto_const_nhds
  · simp only [FiniteCoverTheory.DivisibilityMarkings.Surf.excTo_eq_ex r l]; exact (s.tendsto_ex t a).const_mul a

variable (c p v) in
structure At : Prop where
  regular : Motives.RegularPlace v
  pos : 0 < c.ord p v
  kills (a h ξ b : ℝ) : 0 ≤ h → h * Real.log p < a → b ≤ ξ + Real.log p →
    Kills c (a • c.ord p) (intervalSlab 𝒵 h ξ b) v ((a - h * Real.log p) * Real.exp ξ * c.ord p v)
  finite (w : ℝ) (B : 𝒵 → ℝ) : IsProfile B → FiniteAt v (fil c p w) (c.kernel 1 B)

theorem At.kills_whole (o : At c p v) (n : 0 ≤ a) (e : 0 < ε) (d : ℝ) :
    ∀ᶠ ξ in atTop, Kills c ((a + ε) • c.ord p) (whole 𝒵 p a ξ) v d := by
  have P := log_pos p
  filter_upwards [((Real.tendsto_exp_atTop.const_mul_atTop e).atTop_mul_const o.pos).eventually_ge_atTop d] with ξ l k m
  have := o.kills (a + ε) (a / Real.log p) ξ _ (div_nonneg n P.le) (by rw [div_mul_cancel₀ _ P.ne']; linarith) le_rfl k m
  rw [div_mul_cancel₀ _ P.ne', add_sub_cancel_left] at this
  exact ((monotone_excessUpToDepth _ _ v l).trans this.le).antisymm (excessUpToDepth_nonneg ..)

variable [Arith c]

theorem ae_at (d : Drawn c p) : ∀ᵐ v ∂above c p, At c p v := by
  have s := (Moduli.SpecZ.isSeparable_chain (.inl (fil_mono (c := c) p))).union (c.factor 1).isSeparable_K
  filter_upwards [d.ae_regular, ae_ord_pos, ae_above_iff.2 (ae_kills c p),
    ae_above_iff.2 ((FiniteCoverTheory.DivisibilityMarkings.Surf.ae_finiteAt s).mono fun _ f _ => f)] with v r pos kills f
  exact ⟨r, pos, kills, fun w B b => f _ (.inl ⟨w, rfl⟩) _ (.inr ⟨B, b, rfl⟩)⟩

namespace At
variable (o : At c p v)
include o

theorem near_whole (m : w ∈ Icc 0 1) : Near v (fun ξ => c.kernel 1 (whole 𝒵 p (1 - w) ξ)) (fil c p w) := by
  have n := sub_nonneg.2 m.2
  have r ξ : rk (c.kernel 1 (whole 𝒵 p (1 - w) ξ)) = w := by
    rw [rk_kernel (profile_whole n), mass_whole, sub_sub_cancel, max_eq_left m.1]
  refine .of_le o.regular (fun ξ => (r ξ).trans (rk_fil m).symm) fun d pos ε e => ?_
  obtain l | l := le_total w ε
  · exact .of_forall fun ξ => (FiniteCoverTheory.DivisibilityMarkings.Surf.ex_le_excess ..).trans ((excess_le_rk₂ ..).trans ((r ξ).trans_le l))
  filter_upwards [o.kills_whole n e d] with ξ kills
  have z : excessUpToDepth (fil c p (w - ε)) (c.kernel 1 (whole 𝒵 p (1 - w) ξ)) v d = 0 :=
    excTo_of_kills (profile_whole n) (by rw [mass_whole]; linarith) (by
      rwa [show 1 - w + ε = max (1 - (w - ε)) 0 by rw [max_eq_left] <;> linarith] at kills)
  refine le_of_mul_le_mul_left ?_ pos
  rw [← FiniteCoverTheory.DivisibilityMarkings.Surf.excTo_eq_ex o.regular pos]
  refine (excTo_mono le_rfl (fil_mono p (sub_le_self w e.le))).trans_eq ?_
  rw [excTo_swap _ _ pos.le, z, r, rk_fil ⟨by linarith, by linarith [m.2]⟩]; ring

theorem near_add (m : w ∈ Icc 0 1) (b : IsProfile B) : Near v (fun ξ => c.kernel 1 (whole 𝒵 p (1 - w) ξ + B)) (kf c p B w) := by
  have n {ξ} : IsProfile (whole 𝒵 p (1 - w) ξ) := profile_whole (sub_nonneg.2 m.2)
  have r := rk_kf (c := c) (p := p) b m
  rw [kf, inf_comm] at r ⊢
  refine (o.near_whole m).inf o.regular (o.finite w B b) (fun ξ => ?_) fun ξ => le_inf
    (Factor.K_anti _ n (n.add b) fun z => le_add_of_nonneg_right (b.1 z)) (Factor.K_anti _ b (n.add b) fun z => le_add_of_nonneg_left (n.1 z))
  rw [r, rk_kernel (n.add b), mass_add n b, mass_whole]; grind

theorem twist (b : IsProfile B) (q : IsProfile C) (m : w ∈ Icc (mass (B ⊔ C)) 1) (a) :
    excessAtDepth (kf c p C w) (kf c p B w) v a = mass B - c.crossTail B C v a := by
  have m' : w ∈ Icc 0 1 := ⟨(mass_nonneg (b.sup q)).trans m.1, m.2⟩
  have e {A} (n : IsProfile A) (l : mass A + mass (B ⊔ C) ≤ 1) a : excessAtDepth (c.kernel 1 (A + C)) (c.kernel 1 (A + B)) v a = mass B - c.crossTail B C v a := by
    simpa [c.width_factor one_pos] using excAt_add (c.factor 1) n b q (by simpa [c.width_factor one_pos]) v a
  have e' ξ := e (profile_whole (p := p) (ξ := ξ) (sub_nonneg.2 m.2)) (by rw [mass_whole]; linarith [m.1])
  rw [← e' 0, ← one_mul (excessAtDepth (kf ..) ..), ← one_mul (excessAtDepth (c.kernel ..) ..)]
  refine excAt_of_excTo (fun a => congrArg _ (tendsto_nhds_unique (tendsto_excTo o.regular (o.near_add m' q) (o.near_add m' b) a) ?_)) a
  simp only [excessUpToDepth, e']; exact tendsto_const_nhds

theorem cut (b : IsProfile B) (q : IsProfile C) (m : w ∈ Ioc (mass B) 1) (z : c.Vanishes C B v a) : excessUpToDepth (kf c p C w) (kf c p B w) v a = 0 := by
  have m' : w ∈ Icc 0 1 := ⟨(mass_nonneg b).trans m.1.le, m.2⟩
  have n {ξ} : IsProfile (whole 𝒵 p (1 - w) ξ) := profile_whole (sub_nonneg.2 m.2)
  refine tendsto_nhds_unique (tendsto_excTo o.regular (o.near_add m' q) (o.near_add m' b) a) (tendsto_const_nhds.congr fun ξ => ?_)
  exact ((vanishes_add z n b q).excessUpToDepth_kernel_eq_zero (n.add b) (n.add q) (by rw [mass_add n b, mass_whole]; push_cast; linarith [m.1])).symm

theorem excTo_whole_le (n : 0 ≤ h) (lt : h * Real.log p < a) (l : a < k) (e : 0 < ε) (nb : 0 ≤ b)
    (le : b ≤ (a - h * Real.log p) * Real.exp ξ * c.ord p v) :
    ∀ᶠ ξ' in atTop, excessUpToDepth (c.K k (whole 𝒵 p a ξ')) (c.K k (intervalSlab 𝒵 h ξ (ξ + Real.log p))) v b ≤ b * ε := by
  have P := log_pos p
  have na : 0 ≤ a := (mul_nonneg n P.le).trans lt.le
  filter_upwards [o.kills_whole na e b] with ξ' kills
  have z := o.kills (a + ε) h ξ _ n (by linarith) le_rfl k (by rw [mass_intervalSlab (by linarith)]; linarith)
  have z' := (monotone_excessUpToDepth _ _ v (le.trans (by have := o.pos; gcongr; linarith))).trans z.le
  have r : rk (c.K k (whole 𝒵 p a ξ')) - rk (c.σ.van k ((a + ε) • c.ord p)) ≤ ε := by
    rw [c.rk_K (profile_whole na), ← mass, mass_whole, c.σ.vanLaws.rk_eq (regular_ord c p (by linarith))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_ord]; grind
  grw [excTo_triangle _ (c.σ.van k ((a + ε) • c.ord p)), z', excTo_swap _ _ nb, kills k (mass_whole.trans_lt l), r]; simp

theorem excessTo_band_eq_zero (n : 0 ≤ h) (nu : 0 ≤ u) (l : w ≤ 1) (lt : h * Real.log p < w - u) (nb : 0 < b)
    (le : b ≤ (w - u - h * Real.log p) * Real.exp ξ * c.ord p v) : excessUpToDepth (fil c p u) (kf c p (intervalSlab 𝒵 h ξ (ξ + Real.log p)) w) v b = 0 := by
  have P := log_pos p
  have na := mul_nonneg n P.le
  have q : IsProfile (intervalSlab 𝒵 h ξ (ξ + Real.log p)) := isProfile_band n
  have ms : mass (intervalSlab 𝒵 h ξ (ξ + Real.log p)) = h * Real.log p := by rw [mass_intervalSlab (by linarith)]; ring
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => le_of_tendsto
    (tendsto_excTo o.regular (o.near_whole ⟨nu, by linarith⟩) (o.near_add ⟨by linarith, l⟩ q) b) ?_) (excessUpToDepth_nonneg ..)
  filter_upwards [o.excTo_whole_le (k := 2) n lt (by push_cast; linarith) (div_pos e nb) nb.le le] with ξ' near
  have s : IsProfile (whole 𝒵 p (1 - w) ξ') := profile_whole (by linarith)
  have t : IsProfile (whole 𝒵 p (w - u) ξ') := profile_whole (by linarith)
  have := excTo_kernel_le (c := c) (v := v) (a := b) (s.add q) (s.add t) (by rw [mass_add s q, mass_whole, ms]; push_cast; linarith) one_le_two
  rw [excTo_add s q t (by
    have := mass_sup_add_inf q t; have := mass_nonneg (q.inf t)
    simp only [mass_whole, ms] at *; push_cast; linarith), ← whole_add, sub_add_sub_cancel, Nat.cast_one, one_mul] at this
  rw [mul_div_cancel₀ _ nb.ne'] at near
  linarith

theorem vanish {Δ : ℝ} (i : InPeriod p ξ h B) (nu : 0 ≤ u) (l : w ≤ 1) (pos : 0 < Δ) (le : Δ ≤ (w - u - h * Real.log p) * Real.exp ξ) :
    excessUpToDepth (fil c p u) (kf c p B w) v (Δ * c.ord p v) = 0 := by
  have n : 0 ≤ h := (i.profile.1 1).trans (i.le 1)
  have q : IsProfile (intervalSlab 𝒵 h ξ (ξ + Real.log p)) := isProfile_band n
  have ne (a : ℝ) : ∀ᵐ z, 𝒵.pos z ≠ a := (measure_eq_zero_iff_ae_notMem (s := 𝒵.pos ⁻¹' {a})).1 (by simp [𝒵.volume_preimage_pos])
  have e : intervalSlab 𝒵 h ξ (ξ + Real.log p) =ᵐ[volume] B ⊔ intervalSlab 𝒵 h ξ (ξ + Real.log p) := by
    filter_upwards [ne ξ, ne (ξ + Real.log p)] with z s t
    refine (sup_eq_right.2 ?_).symm
    by_cases z0 : B z = 0
    · exact z0.trans_le (q.1 z)
    · rw [intervalSlab_apply, ite_eq_left ⟨(i.mem z0).1.lt_of_ne' s, (i.mem z0).2.lt_of_ne t⟩]; exact i.le z
  have l' : kf c p (intervalSlab 𝒵 h ξ (ξ + Real.log p)) w ≤ kf c p B w := inf_le_inf_right _
    ((kernel_congr q (i.profile.sup q) e).trans_le (Factor.K_anti _ i.profile (i.profile.sup q) le_sup_left))
  exact ((excTo_mono le_rfl l').trans (o.excessTo_band_eq_zero n nu l (sub_pos.1 ((mul_pos_iff_of_pos_right (Real.exp_pos ξ)).1 (pos.trans_le le)))
    (mul_pos pos o.pos) (mul_le_mul_of_nonneg_right le o.pos.le)).le).antisymm (excessUpToDepth_nonneg ..)

end At
end Twist

variable [Arith c] {p : Nat.Primes} (d : Drawn c p)
include d

theorem ae_twist : ∀ᵐ v ∂above c p, ∀ B C w, IsProfile B → IsProfile C → w ∈ Icc (mass (B ⊔ C)) 1 → ∀ a,
    excessAtDepth (kf c p C w) (kf c p B w) v a = mass B - c.crossTail B C v a := (Twist.ae_at d).mono fun _ o _ _ _ => o.twist

theorem ae_cut : ∀ᵐ v ∂above c p, ∀ B C w a, IsProfile B → IsProfile C → w ∈ Ioc (mass B) 1 → c.Vanishes C B v a →
    excessUpToDepth (kf c p C w) (kf c p B w) v a = 0 := (Twist.ae_at d).mono fun _ o _ _ _ _ => o.cut

theorem ae_vanish : ∀ᵐ v ∂above c p, ∀ ξ h B u w Δ, InPeriod p ξ h B → 0 ≤ u → w ≤ 1 → 0 < Δ →
    Δ ≤ (w - u - h * Real.log p) * Real.exp ξ → excessUpToDepth (fil c p u) (kf c p B w) v (Δ * c.ord p v) = 0 :=
  (Twist.ae_at d).mono fun _ o _ _ _ _ _ _ => o.vanish

end AbelianMotives.Cloth
