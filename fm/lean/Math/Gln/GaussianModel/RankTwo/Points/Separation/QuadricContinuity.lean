import Gln.GaussianModel.RankTwo.Points.Separation.CommonKernels
import Gln.GaussianModel.RankTwo.Points.Separation.Defs
import Gln.GaussianModel.RankTwo.Points.Balance.Exponents
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Translation
import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues

noncomputable section
namespace RankTwoForms.Points.Separate
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory
open ValuedField (red)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Coordinate W) (F : Far W) (m : Member) (C : F.K.Res.Sub Unit)

def pointOver (B : G) (a : (F.I → ℕ) × (F.I → ℕ)) : F.Pt := fun i => (B * ofInt (.upper (a.1 i) * .fricke), intEmb (F.p i).gen / (intEmb auxMu * (a.1 i - a.2 i)))

def share (z : F.Pt) : ℝ := exc C (red (F.value Y.toRules z m))

@[fun_prop] theorem bdd_share {α : Type} (z : α → F.Pt) : Bdd fun a => share Y F m C (z a) := by unfold share; fun_prop

theorem measurable_share : Measurable (share Y F m C) := by
  simpa only [inf_comm _ C, ← excess_eq_rank_sub_rank_inf₂] using! ((definable_value (Y := Y) (F := F) m).measurable_rk_red_inf C).const_sub (rk C)

theorem translate_over (g B a) : F.translate g (pointOver F B a) = pointOver F (g * B) a := funext fun _ => by simp [Far.translate, pointOver, mul_assoc]

theorem ae_over : ∀ᶠ l in F.lattice.ae, ∃ B, Tendsto (fun i => basis (l i)) F.𝒰 (𝓝 B) ∧ ↑B = limUnder F.𝒰 l ∧
    ∀ y x, F.value Y.toRules (F.point l y x) = F.value Y.toRules (pointOver F B (y, x)) := F.ae_tendsto_basis.mono fun l ⟨B, t⟩ =>
  ⟨B, t, (Tendsto.limUnder_eq (by simpa [Function.comp_def] using ((QuotientGroup.continuous_mk (N := Γ)).tendsto B).comp t)).symm, fun y x =>
    congrArg Prod.snd (F.data_eq_of_tendsto Y.toRules (z := pointOver F B (y, x)) (z' := F.point l y x)
      (by simpa [crossing, rowBasis, pointOver, mul_assoc] using t.mul_const B⁻¹) fun _ => rfl).symm⟩

theorem plane_point (l y x) : F.plane (F.point l y x) = limUnder F.𝒰 l := by simp [Far.plane, crossing]

theorem equicontinuous_share : Equicontinuous fun a B => share Y F m C (pointOver F B a) := fun B => Metric.equicontinuousAt_iff_right.2 fun ε e => by
  have c : Continuous fun g : G => m * .translate g := continuous_induced_rng.2 <|
    ((continuous_const_mul m.g).prodMk (continuous_const (y := m.leg))).congr fun g => by simp [funext_iff]
  filter_upwards [(c.tendsto B).eventually
    (Metric.equicontinuousAt_iff_right.1 (F.equicontinuous_value Y.toRules _) ε e)] with g h a
  have l := (red.dist_le _ _).trans_lt (h (pointOver F 1 a))
  simp only [← F.value_translate, translate_over, mul_one] at l
  refine lt_of_le_of_lt ?_ l
  unfold share; generalize red (F.value _ (pointOver F B a) m) = X, red (F.value _ (pointOver F g a) m) = Z
  rw [Real.dist_eq, abs_sub_le_iff, dist_eq_excess_add_excess]; constructor <;> linarith [excess_triangle₄ C X Z, excess_triangle₄ C Z X, exc_nonneg X Z, exc_nonneg Z X]

structure IsShare (φ : Lattices.Lat → ℝ) : Prop where
  continuous : Continuous φ
  tendsto (B : G) : Tendsto (fun a => share Y F m C (pointOver F B a)) (F.slope.prod F.slope).ae (𝓝 (φ B))

variable {Y F m C} {φ : Lattices.Lat → ℝ}

theorem continuous_mean {P T : Type} [TopologicalSpace T] (w : Weight P) [w.IsMean] {f : P → T → ℝ} (h : Equicontinuous f) (b : ∀ t, Bdd (f · t)) :
    Continuous fun t => w (f · t) := Metric.continuous_iff'.2 fun t _ e => (Metric.equicontinuousAt_iff_right.1 (h t) _ (half_pos e)).mono fun s h =>
  have := b s; have := b t; (w.abs_sub_le_const fun a => ((dist_comm (f a s) (f a t)).trans_lt (h a)).le).trans_lt (half_lt_self e)

theorem tendsto_of_mean {P : Type} {w : Weight P} {f : P → ℝ} (p : ∀ z, 0 ≤ f z) (h : w f ≤ 0) (b : Bdd f := by fun_prop) : Tendsto f w.ae (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun z => l.trans_le (p z), fun ε e => (w.ae_iff).2 <| le_antisymm
    (nonpos_of_mul_nonpos_left ((w.markov p fun _ m => not_lt.1 m).trans h) e) (by simp)⟩

theorem share_translate (inv : F.Invariant Y.toRules) (meas : Measurable φ) (bdd : Bdd φ) (zero : (F.w fun z => |share Y F m C z - φ (F.plane z)|) = 0) (g : G) :
    (F.w fun z => |share Y F m C (F.translate g z) - φ (g • F.plane z)|) ≤ 0 := by
  have i (j k : ℕ) : (F.w fun z => share Y F m C (F.translate g z) ^ j * φ (g • F.plane z) ^ k) = F.w fun z => share Y F m C z ^ j * φ (F.plane z) ^ k :=
    inv g (Φ := fun a => exc C (red (a m)) ^ j) ((continuous_excess₃ continuous_const (red.continuous.comp (continuous_apply m))).pow j)
      ((measurable_share Y F m C).pow_const j) (by fun_prop) (meas.pow_const k) (bdd.pow k)
  have s (a b : ℝ) : (a - b) ^ 2 = a ^ 2 * b ^ 0 - 2 * (a ^ 1 * b ^ 1) + a ^ 0 * b ^ 2 := by ring
  have mean {f : F.Pt → ℝ} (t : Tendsto f F.w.ae (𝓝 0)) (b : Bdd f) : F.w f ≤ 0 :=
    le_of_forall_gt_imp_ge_of_dense fun ε e => (F.w.mono_ae (t.eventually_le_const e)).trans (by simp)
  have z := mean (f := fun z => (share Y F m C z - φ (F.plane z)) ^ 2) (by simpa using (tendsto_of_mean (fun _ => abs_nonneg _) zero.le).pow 2) (by fun_prop)
  exact mean (by simpa [Real.sqrt_sq_eq_abs] using (tendsto_of_mean (w := F.w) (f := fun z => (share Y F m C (F.translate g z) - φ (g • F.plane z)) ^ 2)
    (fun _ => sq_nonneg _) (by simpa only [s, Weight.map_add, Weight.map_sub, Weight.const_mul, i] using z)).sqrt) (by fun_prop)

theorem exists_isShare (inv : F.Invariant Y.toRules) (h : F.IsPlanar (share Y F m C)) : ∃ φ, IsShare Y F m C φ := by
  obtain ⟨χ, meas, bdd, zero⟩ := h
  let u := F.slope.prod F.slope
  let f (B a) := share Y F m C (pointOver F B a)
  let ψ (B) := u (f B)
  let D (B) := u fun a => |f B a - ψ B|
  have b (B) : Bdd (f B) := bdd_share ..
  have c : Continuous ψ := continuous_mean u (equicontinuous_share Y F m C) b
  have d : Continuous D := continuous_mean u (fun B => Metric.equicontinuousAt_iff_right.2 fun ε e => by
    filter_upwards [Metric.equicontinuousAt_iff_right.1 (equicontinuous_share Y F m C B) _ (half_pos e), Metric.continuous_iff'.1 c B _ (half_pos e)] with g x y a
    exact (abs_abs_sub_abs_le ..).trans_lt ((dist_sub_sub_le ..).trans_lt (add_halves ε ▸ add_lt_add (x a) (dist_comm (ψ g) _ ▸ y)))) (by fun_prop)
  let E (B : G) (t) := D B + |ψ B - t|
  have bψ : Bdd ψ := Weight.bdd_apply _ (bdd_share ..)
  have bD : Bdd D := Weight.bdd_apply _ ((bdd_share ..).sub (bψ.comp _)).abs
  have d0 (B) : 0 ≤ D B := u.nonneg fun _ => abs_nonneg _
  have le (B t) : E B t ≤ 3 * u fun a => |f B a - t| := by
    have x := u.abs_sub_le (f := f B) (g := fun _ => t); have y := u.mono fun a => abs_sub_le (f B a) t (ψ B)
    simp only [Weight.map_add, Weight.const, Weight.IsMean.mass_eq, one_mul, abs_sub_comm t] at x y; simp only [E, D, ψ] at y ⊢; linarith
  have mE : Measurable fun B => E B (χ B) := d.measurable.add (c.measurable.sub (meas.comp measurable_mk)).abs
  have ae (g : G) : ∀ᵐ Λ, E (g * basis Λ) (χ ↑(g * basis Λ)) = 0 := by
    have k : Measurable fun Λ => E (g * basis Λ) (χ ↑(g * basis Λ)) := mE.comp (measurable_basis.const_mul g)
    have b : Bdd fun Λ => E (g * basis Λ) (χ ↑(g * basis Λ)) := (bD.comp _).add ((bψ.comp _).sub (bdd.comp _)).abs
    have p (Λ) : 0 ≤ E (g * basis Λ) (χ ↑(g * basis Λ)) := add_nonneg (d0 _) (abs_nonneg _)
    refine (integral_eq_zero_iff_of_nonneg p (b.integrable k.aestronglyMeasurable)).1 (le_antisymm ?_ (integral_nonneg p))
    have law := Weight.ulim_ultrafilterLimitMean_comm (𝒰 := F.𝒰) (fun _ => .ofMeasure volume) (.of_forall fun _ => b.choose_spec)
    rw [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.ofMeasure_apply (b.integrable k.aestronglyMeasurable)] at law
    refine le_trans ?_ (add_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_three (share_translate inv meas bdd zero g))
      (F.lusin (φ := fun Λ => χ (g • Λ)) (by fun_prop) (bdd.comp _)))
    rw [← law, F.w_apply, ← Weight.const_mul, ← Weight.map_add]
    refine F.lattice.mono_ae ?_ (Weight.bdd_apply _ (b.comp _))
    filter_upwards [ae_over Y F] with l ⟨B, t, _, e⟩
    have mk (Λ) : ((g * basis Λ : G) : Lattices.Lat) = g • Λ := congrArg (g • ·) (mk_basis Λ)
    have eq (y x) : share Y F m C (F.translate g (F.point l y x)) = f (g * B) (y, x) := by simp only [f, share, ← translate_over, F.value_translate, e]
    simp only [mk, eq, plane_point]
    refine (ultrafilterLimitMean_eq (((d.tendsto _).comp (t.const_mul g)).add
      (((c.tendsto _).comp (t.const_mul g)).sub (tendsto_ultrafilterLimitMean F.𝒰 (fun i => χ (g • l i)) (bdd.comp _))).abs)).trans_le ?_
    grw [abs_sub_le (ψ _) (χ (g • limUnder F.𝒰 l)), ← add_assoc, abs_sub_comm (χ _)]
    exact add_le_add_left (le ..) _
  obtain ⟨Λ, ae⟩ := ((Measure.ae_ae_comm (μ := volume) (p := fun g Λ => E (g * basis Λ) (χ ↑(g * basis Λ)) = 0)
    ((mE.comp (by fun_prop : Measurable fun x : G × Lattices.Lat => x.1 * basis x.2)) (measurableSet_singleton 0))).1 (.of_forall ae)).exists
  replace ae : ∀ᵐ B : G, D B = 0 ∧ ψ B = χ B := ((measurePreserving_mul_right volume (basis Λ)⁻¹).quasiMeasurePreserving.ae ae).mono fun B h => by
    simpa [E, add_eq_zero_iff_of_nonneg, d0, sub_eq_zero] using h
  have same (B B' : G) (e : (B : Lattices.Lat) = B') : ψ B = ψ B' := by
    obtain ⟨γ, rfl⟩ := mk_eq_mk.1 e
    refine congrFun ((c.ae_eq_iff_eq volume (c.comp (continuous_mul_const (ofInt γ)))).1 ?_) B
    filter_upwards [ae, (measurePreserving_mul_right volume (ofInt γ)).quasiMeasurePreserving.ae ae] with g x y; simp [x, y]
  refine ⟨Quotient.lift ψ fun _ _ e => same _ _ (Quotient.sound e), c.quotient_lift _, fun B => tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact tendsto_of_mean (f := fun a => |f B a - ψ B|) (fun _ => abs_nonneg _) (congrFun ((d.ae_eq_iff_eq volume continuous_const).1 (ae.mono fun _ => And.left)) B).le

namespace IsShare
variable (h : IsShare Y F m C φ)
include h

theorem translate (g : G) : IsShare Y F (m * .translate g) C fun Λ => φ (g • Λ) :=
  ⟨h.1.comp (continuous_const_smul g), fun B => by simpa only [share, ← F.value_translate, translate_over] using! h.2 (g * B)⟩

theorem hasShare : HasShare Y F m C φ := ⟨h.1, fun ε e => by
  rw [Far.w, Weight.ae_map, eventually_map]
  refine Fixed.ae_prod ((ae_over Y F).mono fun l ⟨B, _, p, q⟩ => (Metric.tendsto_nhds.1 (h.2 B) ε e).mono fun a l => ?_)
  simpa only [q, plane_point, p] using! l.le⟩

theorem apart {g : G} {Λ Λ'} (l : φ (g • Λ') < φ (g • Λ)) : ∃ U V, IsOpen U ∧ IsOpen V ∧ Λ ∈ U ∧ Λ' ∈ V ∧ Apart Y F U V := (h.translate g).hasShare.apart l

end IsShare

theorem overlap_eq (X) (z : F.Pt) : overlap Y.toRules X F (fun i => m.problem (far (F.p i) (z i))) =
    rk (red (F.limit.lim fun _ => X)) - share Y F m (red (F.limit.lim fun _ => X)) z := by
  rw [share, excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, inf_comm]; rfl

theorem exists_follows (B : G) {s w : Leg} (l : (w : ℝ) ≤ s) : ∃ P, Follows W B s w P ∧ ∀ F : Far W, ∀ᶠ a in (F.slope.prod F.slope).ae,
    ∀ᶠ i in F.𝒰, P (F.p i) (a.1 i, a.2 i) = (Member.ofLegs s w).problem (far (F.p i) (pointOver F B a i)) := by
  refine ⟨fun p a => if a.1 % p ≠ a.2 % p then Blocks.farAt false (s, w) p (B, a.swap) else ⟨B, s, w, (a.2 % p : ℕ)⟩,
    fun h e => ⟨h / 2 * w, by positivity, ?_⟩, fun F => Fixed.ae_prod (.of_forall fun y => ?_)⟩
  · filter_upwards [Blocks.congruent_nearAt (W := W) (l := (s, w)) false l (half_pos e).le] with r c a
    split_ifs with n
    · replace c := c (B, a.swap) n
      have := (Near.upper_nat (B := B) (α := 0) l (a.2 % r)).symm
      simp only [zero_add, add_halves] at this c
      exact c.congr this .refl
    · exact .near (Near.refl.mono e.le)
  filter_upwards [F.ae_slope_ne y] with x a; filter_upwards [a] with i a
  rw [Ne, ZMod.natCast_eq_natCast_iff'] at a
  rw [ite_eq_left a]; ext : 1 <;> simp [Blocks.farAt, pointOver]

theorem Tells.exists_lt {X B B'} : Tells Y.toRules X B B' → ∃ m, ∃ᶠ F in typicalFar W, ∀ φ, IsShare Y F m (red (F.limit.lim fun _ => X)) φ → φ B < φ B' := by
  rintro ⟨s, w, lo, hi, l, lt, h⟩
  obtain ⟨⟨P, a, b⟩, P', a', b'⟩ := And.intro (exists_follows (W := W) B l) (exists_follows (W := W) B' l)
  refine ⟨.ofLegs s w, (h P P' a a').mono fun F ⟨x, y⟩ φ h => ?_⟩
  have key {B P T} (o : Often Y.toRules X F P T) (c : IsClosed T) (e : ∀ᶠ a in (F.slope.prod F.slope).ae,
      ∀ᶠ i in F.𝒰, P (F.p i) (a.1 i, a.2 i) = (Member.ofLegs s w).problem (far (F.p i) (pointOver F B a i))) : rk (red (F.limit.lim fun _ => X)) - φ B ∈ T :=
    c.mem_of_frequently_of_tendsto o (((h.2 B).const_sub _).congr' (e.mono fun a e => by
      simp only [← overlap_eq, overlap]; rw [F.limit.lim_congr (e.mono fun _ => congrArg Y.val)]))
  linarith [Set.mem_Ici.1 (key x isClosed_Ici (b F)), Set.mem_Iic.1 (key y isClosed_Iic (b' F))]

end RankTwoForms.Points.Separate
