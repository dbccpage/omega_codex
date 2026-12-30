import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Defs
import Gln.GaussianModel.RankTwo.Points.Grid.RandomRowsColumns
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology MeasureTheory Finset
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

def Meets (p : RayPrime) (b : G) (y : ZMod p) (x : Qbar) (z : G × Qbar) : Prop := ∃ (γ : IntMat) (k : Qbar), z = (b * ofInt γ, intEmb p.gen * k) ∧
  p.residue (γ 0 0) = y * p.residue (γ 1 0) ∧ (intEmb (γ 1 0) * k + intEmb (γ 1 1)) * x = intEmb (γ 0 0) * k + intEmb (γ 0 1)

theorem Meets.equivalent {p : RayPrime} [p.Principal] {b y x z z'} : Meets p b y x z → Meets p b y x z' → Equivalent p z z' := by
  rintro ⟨γ, k, rfl, r, c⟩ ⟨γ', k', rfl, r', c'⟩
  have n := IntMat.residue_ne p (γ'⁻¹.carry_dvd γ)
  have e : p.residue ((γ'⁻¹ * γ) 1 0) = 0 := mul_left_cancel₀ n <| by
    rw [← map_mul, IntMat.mul_entry]; simp [r, r']; ring
  have d : (intEmb ((γ'⁻¹ * γ) 1 0) * k + intEmb ((γ'⁻¹ * γ) 1 1)) * k' = intEmb ((γ'⁻¹ * γ) 0 0) * k + intEmb ((γ'⁻¹ * γ) 0 1) := by
    refine mul_left_cancel₀ (a := intEmb (γ'⁻¹.carry γ)) (by simpa [intEmb] using ne_zero_of_map n) ?_
    simp only [← mul_assoc, mul_add, ← map_mul, IntMat.mul_entry]; simp
    linear_combination (intEmb (γ' 1 0) * k' + intEmb (γ' 1 1)) * c - (intEmb (γ 1 0) * k + intEmb (γ 1 1)) * c'
  obtain ⟨δ, rfl⟩ : ∃ δ, γ = γ' * δ := ⟨γ'⁻¹ * γ, by simp⟩
  rw [inv_mul_cancel_left] at e d
  obtain ⟨δ', t, e, u, h⟩ := δ.exists_far e
  refine ⟨δ', by simp only [far_B, map_mul, mul_assoc, h], ?_⟩
  rw [e, map_mul] at d; simp [u]; linear_combination intEmb p.gen * d

theorem meets_slopes (p : RayPrime) (b : G) {y : ℕ} {x : Qbar} (h : y ≠ x) :
    Meets p b y x (b * ofInt (.upper (y : FldInt) * .fricke), intEmb p.gen / (intEmb auxMu * (y - x))) :=
  have : intEmb auxMu ≠ 0 := by simp [intEmb]
  ⟨_, (intEmb auxMu * (y - x))⁻¹, rfl, by simp, by simp; field_simp [sub_ne_zero.2 h]; ring⟩

theorem emb_coe (a : FldInt) : datum.emb a = intEmb a := rfl

theorem intEmb_inj {a b : FldInt} : intEmb a = intEmb b ↔ a = b := (datum.emb.injective.comp NumberField.RingOfIntegers.coe_injective).eq_iff

theorem intEmb_ne {a : FldInt} (h : a ≠ 0) : intEmb a ≠ 0 := by rwa [← map_zero intEmb, Ne, intEmb_inj]

theorem emb_rowOf (g : G) : datum.emb (rowOf g) = intEmb (coord g 0 1) / intEmb (coord g 1 1) := map_div₀ ..

theorem emb_columnOf (g : G) (k : ℕ) :
    datum.emb (columnOf g k) = (intEmb (coord g 0 0) + intEmb auxMu * k * intEmb (coord g 0 1)) / (intEmb (coord g 1 0) + intEmb auxMu * k * intEmb (coord g 1 1)) := by
  simp only [columnOf, map_div₀, map_add, map_mul, map_natCast, emb_coe]

theorem HasResidue.eq {p z r} (h : HasResidue p z r) : residue p z = r := by
  obtain ⟨a, b, n, e, k⟩ : HasResidue p z (residue p z) := Classical.epsilon_spec ⟨r, h⟩
  obtain ⟨a', b', n', e', k'⟩ := h
  have := congrArg p.residue (intEmb_inj (a := a * b') (b := a' * b) |>.1 (by rw [map_mul, map_mul, ← e, ← e']; ring))
  rw [map_mul, map_mul, ← k, ← k'] at this
  exact mul_right_cancel₀ (mul_ne_zero n n') (by linear_combination this)

theorem residue_rowOf {p : RayPrime} {g : G} (h : p.residue (coord g 1 1) ≠ 0) : residue p (datum.emb (rowOf g)) * p.residue (coord g 1 1) = p.residue (coord g 0 1) := by
  rw [rowOf, (hasResidue_div _ h).eq, div_mul_cancel₀ _ h]

@[simp] theorem residue_natCast (p : RayPrime) (n : ℕ) : residue p (n : Qbar) = n := HasResidue.eq ⟨n, 1, by simp⟩

theorem meets_long {p : RayPrime} {g : G} {k x : Qbar} (h : p.residue (coord g 1 1) ≠ 0)
    (e : (intEmb (coord g 1 0) + intEmb auxMu * k * intEmb (coord g 1 1)) * x = intEmb (coord g 0 0) + intEmb auxMu * k * intEmb (coord g 0 1)) :
    Meets p (basis g) (residue p (datum.emb (rowOf g))) x (g * fricke, -(intEmb p.gen * k)) := by
  have n := IntMat.residue_ne p ((coord g).carry_dvd .fricke)
  refine ⟨coord g * .fricke, -k, by simp [← mul_assoc], mul_left_cancel₀ n ?_, mul_left_cancel₀ (intEmb_ne (ne_zero_of_map n)) ?_⟩
  · rw [mul_left_comm]; simp only [← map_mul, IntMat.mul_entry]; simp [← mul_assoc, residue_rowOf h]
  · simp only [← mul_assoc, mul_add, ← map_mul, IntMat.mul_entry]; simp; linear_combination -e

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {α : Type} {x y : Slope F}

variable (F) in
theorem eventually_cast_ne {n : ℤ} (h : n ≠ 0) : ∀ᶠ i in F.𝒰, (n : ZMod (F.p i)) ≠ 0 := (F.tendsto.eventually_gt_atTop n.natAbs).mono fun i l => by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]; exact Nat.not_dvd_of_pos_of_lt (by omega) l

namespace Slope

@[simp] theorem res_ofNat (y : F.I → ℕ) (i) : (ofNat y).res i = y i := by simp [res]

theorem Apart.symm (h : x.Apart y) : y.Apart x := h.mono fun _ => Ne.symm

theorem Apart.ne (h : x.Apart y) : x ≠ y := fun e => let ⟨_, n⟩ := h.exists; n (e ▸ rfl)

theorem Apart.cast_ne (h : x.Apart y) : ∀ᶠ i in F.𝒰, ∀ n : ℕ, n = y.res i → (n : Qbar) ≠ x.val i := h.mono fun i h n e k => h <| by
  rw [← e, res, ← k, residue_natCast]

theorem hasResidue (x : Slope F) : ∀ᶠ i in F.𝒰, HasResidue (F.p i) (x.val i) (x.res i) := x.integral.mono fun _ => Classical.epsilon_spec

theorem apart_ofRat {a c : Fld} (h : a ≠ c) : Apart (F := F) (ofRat a) (ofRat c) := by
  obtain ⟨⟨a, b, m, rfl⟩, c, d, n, rfl⟩ := And.intro (IsFractionRing.div_surjective FldInt a) (IsFractionRing.div_surjective FldInt c)
  rw [mem_nonZeroDivisors_iff_ne_zero] at m n
  rw [Ne, div_eq_div_iff (by simpa) (by simpa), ← map_mul, ← map_mul] at h
  filter_upwards [eventually_residue_ne F m, eventually_residue_ne F n, eventually_residue_ne F (sub_ne_zero.2 (ne_of_apply_ne _ h))] with i p q r
  rwa [res, res, ofRat_val, ofRat_val, (hasResidue_div a p).eq, (hasResidue_div c q).eq, Ne, div_eq_div_iff p q, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]

theorem ae_apart (y : Slope F) : ∀ᶠ x in F.slope.ae, (ofNat x).Apart y := by
  have nz (i : F.I) : NeZero (F.p i : ℕ) := ⟨(F.p i).2.ne_zero⟩
  simpa [Apart] using Grid.ae_ne F fun i => (y.res i).val

end Slope

structure Spread {n} (S : Finset (Slope F)) (y : Fin n → F.I → ℕ) : Prop where
  distinct : Pairwise fun j k => (Slope.ofNat (y j)).Apart (.ofNat (y k))
  apart (j) : ∀ c ∈ S, (Slope.ofNat (y j)).Apart c

theorem ae_spread (S : Finset (Slope F)) (n) : ∀ᶠ y in (F.slope.pow n).ae, Spread S y := by
  filter_upwards [Grid.ae_distinct F n, F.slope.ae_pow ((eventually_all_finset S).2 fun c _ => c.ae_apart)] with y a b
  exact ⟨by simpa [Slope.Apart, Grid.Distinct] using a, b⟩

@[simp] theorem mem_sampled {n} {y : Fin n → F.I → ℕ} : x ∈ sampled y ↔ ∃ j, .ofNat (y j) = x := by simp [sampled]

namespace Spread
variable {n : ℕ} {S : Finset (Slope F)} {y : Fin n → F.I → ℕ} (h : Spread S y)
include h

theorem injective : Function.Injective fun j => Slope.ofNat (y j) := Function.injective_iff_pairwise_ne.2 fun _ _ n => (h.distinct n).ne

theorem sum (f : Slope F → ℝ) : ∑ c ∈ sampled y, f c = ∑ j, f (.ofNat (y j)) := by classical exact sum_image h.injective.injOn

theorem card : #(sampled y) = n := by classical exact (card_image_of_injective _ h.injective).trans (by simp)

theorem pairwise : (sampled y : Set (Slope F)).Pairwise Slope.Apart := by
  simpa [Set.Pairwise] using fun j k (n : Slope.ofNat (y j) ≠ .ofNat (y k)) => h.distinct (i := j) (j := k) (by grind)

theorem forall_apart : ∀ x ∈ sampled y, ∀ c ∈ S, x.Apart c := by simpa using h.apart

theorem comp {m} {e : Fin m → Fin n} (i : Function.Injective e) : Spread S fun j => y (e j) := ⟨fun _ _ n => h.distinct (i.ne n), fun _ => h.apart _⟩

end Spread

theorem countable_levels (Λ : Levels W) : Λ.sites.Countable := Λ.sites_frame 0 ▸ Finset.countable_toSet _

theorem isKernel_value [F.Principal] (Y : Rules W) (m : Member) : IsKernel (F.value Y · m) := by
  have C := Y.one_le
  have near {z z' : F.Pt} {η} (o : 0 ≤ η) (h : ∀ᶠ i in F.𝒰, Near (η ^ 2 / Y.C) (m.problem (far (F.p i) (z i))) (m.problem (far (F.p i) (z' i)))) :
      dist (F.value Y z m) (F.value Y z' m) ≤ η :=
    F.limit.dist_lim_le (h.mono fun i h => le_of_sq_le_sq ((Y.dist_near h).trans_eq (by field_simp)) o)
  refine ⟨fun {z z'} h => dist_le_zero.1 (near le_rfl ?_), fun η e => ?_⟩
  · filter_upwards [h, ((tendsto_natCast_atTop_atTop.comp F.tendsto).const_mul_atTop (m.leg 0).pos).eventually_ge_atTop (m.leg 1 : ℝ)] with i ⟨γ, a, b⟩ l
    have := Near.basis (B := m.g * (far (F.p i) (z' i)).B) (s := m.leg 0 * (F.p i).leg) (w := m.leg 1 * 1) γ (by simpa only [mul_one, Leg.coe_mul, RayPrime.coe_leg] using! l) b
    rw [mul_assoc, ← a] at this
    simp only [far_eq] at this ⊢
    exact this.mono (by simp)
  · have := size_pos m.g
    refine ⟨η ^ 2 / Y.C / size m.g ^ 2, by positivity, fun v z h => near e.le (h.mono fun i h => .symm ?_)⟩
    convert Near.close (v := m.g * v i * m.g⁻¹) (h := η ^ 2 / Y.C) (P := m.problem (far (F.p i) (z i))) (a := 1) (b := 1) (by simp; positivity) (by simp; positivity)
      (by grw [move_conj_le, h]; field_simp; rfl) using 1
    ext1 <;> simp [Member.problem, mul_assoc]

namespace IsKernel
variable {A B : F.Pt → F.K.Sub Unit} {b g : G}

protected theorem const (X : F.K.Sub Unit) : IsKernel fun _ => X := ⟨fun _ => rfl, fun η e => ⟨1, one_pos, by simp [e.le]⟩⟩

theorem map₂ (h : IsKernel A) (k : IsKernel B) {f : F.K.Sub Unit → F.K.Sub Unit → F.K.Sub Unit}
    (l : ∀ X Y X' Y', dist (f X Y) (f X' Y') ≤ dist X X' + dist Y Y') : IsKernel fun z => f (A z) (B z) where
  congr e := by rw [h.congr e, k.congr e]
  near η e := by
    obtain ⟨δ, d, a⟩ := h.near _ (half_pos e)
    obtain ⟨δ', d', b⟩ := k.near _ (half_pos e)
    refine ⟨min δ δ', by positivity, fun v z m => ?_⟩
    simp only [le_min_iff, eventually_and] at m
    grw [l, a v z m.1, b v z m.2]; simp

theorem map (h : IsKernel A) {f : F.K.Sub Unit → F.K.Sub Unit} (l : ∀ X Y, dist (f X) (f Y) ≤ dist X Y) : IsKernel fun z => f (A z) :=
  h.map₂ h (f := fun X _ => f X) fun _ _ _ _ => le_add_of_le_of_nonneg (l ..) dist_nonneg

protected theorem plain [F.Principal] (Y : Rules W) [Fintype α] (p : α → Equiv.Perm Site) (m : α → Member) : IsKernel (plain F Y p m) := by
  unfold plain
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => exact .const _
  | cons a s _ h =>
    simp only [sup_cons]
    exact ((isKernel_value Y (m a)).map (f := fun X => perm (p a) X) (by simp)).map₂ h (f := (· ⊔ ·)) fun _ _ _ _ => dist_sup_sup ..

variable (h : IsKernel A)
include h

theorem eq_cross [F.Principal] {z : F.Pt} (d : x.Apart y) (m : ∀ᶠ i in F.𝒰, Meets (F.p i) b (y.res i) (x.val i) (z i)) : A z = A (cross b y x) := h.congr <| by
  filter_upwards [m, d.cast_ne] with i m n
  exact m.equivalent (by simpa only [ZMod.natCast_zmod_val, cross] using meets_slopes (F.p i) b (n (y.res i).val (by simp)))

theorem dir_eq_cross [F.Principal] {k : F.I → Qbar} (n : coord g 1 1 ≠ 0) (d : x.Apart (.ofRat (rowOf g)))
    (e : ∀ᶠ i in F.𝒰, (intEmb (coord g 1 0) + intEmb auxMu * k i * intEmb (coord g 1 1)) * x.val i = intEmb (coord g 0 0) + intEmb auxMu * k i * intEmb (coord g 0 1)) :
    (A fun i => (g * fricke, -(intEmb (F.p i).gen * k i))) = A (cross (basis g) (.ofRat (rowOf g)) x) :=
  h.eq_cross d (by filter_upwards [eventually_residue_ne F n, e] with i using meets_long)

theorem eq_of_tendsto {B : F.I → G} (t : Tendsto B F.𝒰 (𝓝 b)) (z : F.Pt) : (A fun i => (B i * (z i).1, (z i).2)) = A fun i => (b * (z i).1, (z i).2) := by
  refine eq_of_forall_dist_le fun η e => ?_
  obtain ⟨δ, d, k⟩ := h.near η e
  simpa [mul_assoc] using k (fun i => B i * b⁻¹) (fun i => (b * (z i).1, (z i).2))
    ((continuous_move.tendsto _ |>.comp (t.mul_const b⁻¹)).eventually_le_const (by simpa))

theorem point_eq_cross [F.Principal] {l : F.I → Lattices.Lat} {y x} (t : Tendsto (fun i => basis (l i)) F.𝒰 (𝓝 b)) (d : (Slope.ofNat x).Apart (.ofNat y)) :
    A (F.point l y x) = A (cross b (.ofNat y) (.ofNat x)) :=
  (h.eq_of_tendsto t fun i => (_, _)).trans <| h.eq_cross d <| d.cast_ne.mono fun i n => by
    simpa only [Slope.res_ofNat, Slope.ofNat_val, Rat.cast_natCast] using meets_slopes (F.p i) b (n (y i) (by simp))

theorem eventually_near (b : G) {η : ℝ} (e : 0 < η) : ∀ᶠ c in 𝓝 b, ∀ y x, dist (A (cross c y x)) (A (cross b y x)) ≤ η := by
  obtain ⟨δ, d, k⟩ := h.near η e
  filter_upwards [(continuous_move.tendsto _ |>.comp (tendsto_id.mul_const b⁻¹)).eventually_le_const (u := δ) (by simpa)] with c l y x
  simpa only [cross, mul_assoc, inv_mul_cancel_left] using! k (fun _ => c * b⁻¹) (cross b y x) (.of_forall fun _ => l)

end IsKernel

theorem columnOf_ne_rowOf {g : G} {k : ℕ} (n : coord g 1 1 ≠ 0) (n' : coord g 1 0 + auxMu * k * coord g 1 1 ≠ 0) : columnOf g k ≠ rowOf g := by
  have := congrArg (algebraMap _ Fld) (coord g).det_eq
  rw [Ne, columnOf, rowOf, div_eq_div_iff (by simpa using NumberField.RingOfIntegers.coe_ne_zero_iff.2 n') (by simpa using n)]
  simp only [map_sub, map_mul] at this
  exact fun e => NumberField.RingOfIntegers.coe_ne_zero_iff.2 (coord g).det_ne_zero (by linear_combination e - this)

theorem columnOf_injOn (g : G) : Set.InjOn (columnOf g) {k | coord g 1 0 + auxMu * k * coord g 1 1 ≠ 0} := fun j (a : _ ≠ _) k (b : _ ≠ _) e => by
  have := congrArg (algebraMap _ Fld) (coord g).det_eq
  rw [columnOf, columnOf, div_eq_div_iff (by simpa using NumberField.RingOfIntegers.coe_ne_zero_iff.2 a) (by simpa using NumberField.RingOfIntegers.coe_ne_zero_iff.2 b)] at e
  simp only [map_sub, map_mul] at this
  exact Nat.cast_injective (mul_left_cancel₀ (a := (auxMu * (coord g).det : Fld)) (by simp) (by linear_combination auxMu * (k - j) * this - e))

theorem lattice_eq_integral {Φ : (F.I → Lattices.Lat) → ℝ} {Ψ : G → ℝ} (c : Continuous Ψ) (b : Bdd Φ) (b' : Bdd Ψ)
    (e : ∀ l b, Tendsto (fun i => basis (l i)) F.𝒰 (𝓝 b) → Φ l = Ψ b) : F.lattice Φ = ∫ l, Ψ (basis l) := by
  have mean {f : Lattices.Lat → ℝ} (m : Measurable f) (b : Bdd f) : (F.lattice fun l => ultrafilterLimitMean F.𝒰 fun i => f (l i)) = ∫ l, f l := by
    obtain ⟨C, k⟩ := b
    rw [Weight.ulim_ultrafilterLimitMean_comm (f := fun _ => f) (C := C) _ (.of_forall fun _ => k)]
    exact (ultrafilterLimitMean_eq tendsto_const_nhds).trans (Weight.ofMeasure_apply (.of_bound (μ := volume) m.aestronglyMeasurable C (.of_forall k)))
  obtain ⟨C, p, k⟩ := b.exists_pos
  obtain ⟨C', p', k'⟩ := b'.exists_pos
  obtain ⟨D, -, a⟩ := volume_altitude
  rw [← mean (by fun_prop) (by fun_prop), ← sub_eq_zero, ← abs_nonpos_iff]
  refine ge_of_tendsto (x := atTop) (f := fun t : ℝ => (C + C') * D / t ^ 2) (tendsto_const_nhds.div_atTop (by simp)) ?_
  filter_upwards [eventually_gt_atTop 0] with t o
  have m : MeasurableSet {l | t ≤ altitude l} := measurableSet_le measurable_const (continuous_size.measurable.comp measurable_basis)
  have u : Bdd ({l | t ≤ altitude l}.indicator 1) := ⟨1, fun l => by by_cases h : t ≤ altitude l <;> simp [h]⟩
  grw [mul_div_assoc, ← a t o, ← integral_indicator_one m, ← mean (measurable_one.indicator m) u, ← Weight.const_mul, Weight.abs_sub_le _ b]
  refine Weight.mono _ fun l => ?_
  by_cases h : ∀ᶠ i in F.𝒰, t ≤ altitude (l i)
  · grw [abs_sub, k, Weight.abs_le_const _ fun _ => k' _, ultrafilterLimitMean_congr (g := fun _ => 1) (h.mono fun i h => by simp [h])]; simp
  · obtain ⟨b, -, n⟩ := (isCompact_size_le t).ultrafilter_le_nhds (F.𝒰.map fun i => basis (l i))
      (le_principal_iff.2 ((Ultrafilter.eventually_not.2 h).mono fun _ => le_of_not_ge))
    rw [e l b n, ultrafilterLimitMean_eq (f := fun i => Ψ (basis (l i))) ((c.tendsto b).comp n), sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Weight.nonneg _ fun _ => Set.indicator_nonneg (by simp) _)

end RankTwoForms.Integers.Dense
