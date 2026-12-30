import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.Proportional
import Gln.GaussianModel.SteinbergForms.Sheets.Reduction
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology
variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [ValuedField Ω] [Tensor Ω'] [ValuedField Ω'] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {ι κ : Type} [Finite ι] [Finite κ] {x : PartialFieldEmb N.field Ω} {x' : PartialFieldEmb N.field Ω'} {e : Maass.PPoint N.field Ω'} {φ g u : Z} {X Y C : L.Sub ι} {θ c : ℝ}

variable (N x φ) in
def ScalesOrdersByNorm : Prop := ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X : L.Sub ι⦄, N.field X →
  test (θ * Z.exp φ) f (x (N.act φ X)) = test θ f (x X)

variable (Θ) in
def Contracts (t : ℝ) : Prop := ∀ ⦃Z : GaussianFoundations.Flow⦄ ⦃N : GaussianFoundations.Integers.Cover Θ Z⦄ ⦃Ω : Lin⦄ [Tensor Ω] [ValuedField Ω] ⦃x : PartialFieldEmb N.field Ω⦄ ⦃φ : Z⦄,
  HasFrobenius N x.toPPoint φ → Z.pos φ = t → ScalesOrdersByNorm N x φ

namespace ScalesOrdersByNorm
variable (d : ScalesOrdersByNorm N x φ)
include d

protected theorem zpow (n : ℤ) : ScalesOrdersByNorm N x (φ ^ n) :=
  let H : Subgroup Z :=
    { carrier := {u | ScalesOrdersByNorm N x u}
      one_mem' := fun _ _ _ _ _ _ _ _ m => by simp [N.act.one_apply m]
      mul_mem' := fun {a b} h k θ p _ _ _ _ f X m => by
        rw [Z.exp_mul, ← mul_assoc, N.act.mul_apply _ _ m, k (mul_pos p (Z.exp_pos a)) f (N.act.mem a m), h p f m]
      inv_mem' := fun {a} h θ p _ _ _ _ f X m => by
        simpa [m, N.act.one_apply, (Z.exp_pos a).ne'] using (h (mul_pos p (Z.exp_pos a⁻¹)) f (N.act.mem a⁻¹ m)).symm }
  H.zpow_mem d n

protected theorem pow (n : ℕ) : ScalesOrdersByNorm N x (φ ^ n) := by simpa using d.zpow n

theorem excMod_eq (a : N.field X) (b : N.field Y) (p : 0 < θ) : excMod (θ * Z.exp φ) (x (N.act φ X)) (x (N.act φ Y)) = excMod θ (x X) (x Y) := by
  have := d p (.fst + .snd) (N.field.prod a b)
  rw [(N.act φ).map_prod a b, x.map_prod a b, x.map_prod (N.act.mem φ a) (N.act.mem φ b)] at this
  rw [excMod_eq_test _ _ (mul_pos p (Z.exp_pos φ)), excMod_eq_test _ _ p, this, x.rk_eq b, x.rk_eq (N.act.mem φ b), (N.act φ).rk_eq b]

theorem distMod_eq (a : N.field X) (b : N.field Y) (p : 0 < θ) : distMod (θ * Z.exp φ) (x (N.act φ X)) (x (N.act φ Y)) = distMod θ (x X) (x Y) := by
  rw [distMod, distMod, d.excMod_eq a b p, d.excMod_eq b a p]

theorem tendsto (pos : 0 < Z.pos φ) (a : N.field X) (b : N.field Y) (p : 0 < θ) :
    Tendsto (fun j : ℕ => distMod θ (x (N.act (φ ^ j) X)) (x (N.act (φ ^ j) Y))) atTop (𝓝 (dist (red (x X)) (red (x Y)))) := by
  have q (j : ℕ) := div_pos p (Z.exp_pos (φ ^ j))
  have : Tendsto (fun j : ℕ => Z.exp (φ ^ j)) atTop atTop := by
    simpa [Flow.exp] using tendsto_natCast_atTop_atTop.atTop_mul_const pos
  refine ((tendsto_distMod_zero _ _).comp (tendsto_nhdsWithin_iff.2 ⟨this.const_div_atTop θ, .of_forall q⟩)).congr fun j => ?_
  simpa [(Z.exp_pos _).ne'] using ((d.pow j).distMod_eq a b (q j)).symm
end ScalesOrdersByNorm

theorem HasFrobenius.tendsto_distMod (h : HasFrobenius N x.toPPoint φ) (k : Contracts Θ (Z.pos φ)) (a : N.field X) (n : Neutral C)
    (r : red (x X) = red (x C)) (p : 0 < θ) : Tendsto (fun j : ℕ => distMod θ (x (N.act (φ ^ j) X)) (x C)) atTop (𝓝 0) := by
  simpa [r, N.act.const _ n] using (k h rfl).tendsto h.length.pos a (N.act.constants_le n) p

variable (x e g c) in
structure Translates : Prop where
  pos : 0 < c
  test_eq {θ : ℝ} {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : N.field X → 0 < θ → test θ f (e X) = test (θ * c) f (x (N.act g X))

namespace Translates
variable (t : Translates x e g c)
include t

theorem rk_map (f : Mat ι κ) (a : N.field X) : rk ((e X).map f) = rk (X.map f) := by
  rw [← (N.act g).rk_eq (N.field.map a), ← x.rk_eq (N.act.mem g (N.field.map a)), (N.act g).map_map f a, x.map_map f (N.act.mem g a)]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop ..) ((tendsto_test_atTop ..).comp (tendsto_id.atTop_mul_const t.pos))
    ((eventually_gt_atTop 0).mono fun _ => t.test_eq f a)

theorem rk_red (f : Mat ι κ) (a : N.field X) : rk ((red (e X)).map f) = rk ((red (x (N.act g X))).map f) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_test_zero ..) ((tendsto_test_zero ..).comp (tendsto_nhdsWithin_iff.2
    ⟨((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ p => mul_pos p t.pos⟩))
    (eventually_nhdsWithin_of_forall fun _ => t.test_eq f a)

theorem red_eq_iff (a : N.field X) (b : N.field Y) : red (e X) = red (e Y) ↔ red (x (N.act g X)) = red (x (N.act g Y)) := by
  have {X Y : L.Sub ι} (a : N.field X) (b : N.field Y) : exc (red (e X)) (red (e Y)) = exc (red (x (N.act g X))) (red (x (N.act g Y))) := by
    have := t.rk_red (.fst + .snd) (N.field.prod a b)
    rw [e.map_prod a b, (N.act g).map_prod a b, x.map_prod (N.act.mem g a) (N.act.mem g b)] at this
    simpa only [Lax.map_prod, ← Lin.Sub.sup_eq_map, Lin.Sub.map_one, exc] using congr($this - $(t.rk_red (1 : Mat ι ι) b))
  rw [← dist_eq_zero, dist_eq_excess_add_excess, this a b, this b a, ← dist_eq_excess_add_excess, dist_eq_zero]

theorem flat (h : Flat N x.toPPoint) : Flat N e := fun _ _ _ _ f _ n => by
  rw [t.rk_red f (N.act.constants_le n), N.act.const g n]; exact h f n

theorem mem_periods (h : Flat N x.toPPoint) : g * u * g⁻¹ ∈ (t.flat h).reduce.periods ↔ u ∈ h.reduce.periods := by
  have {ι : Type} [Finite ι] {X : L.Sub ι} (a : N.field X) := t.red_eq_iff (N.act.mem (g * u * g⁻¹) a) a
  refine ⟨fun k _ _ X a => ?_, fun k _ _ X a => (this a).2 (by simpa [a] using k _ _ (N.act.mem g a))⟩
  simpa [a, N.act.mem, N.act.one_apply, mul_assoc] using (this (N.act.mem g⁻¹ a)).1 (k _ _ (N.act.mem g⁻¹ a))

theorem hasFrobenius (h : HasFrobenius N x.toPPoint φ) : HasFrobenius N e (g * φ * g⁻¹) := by
  have m := (t.mem_periods h.flat).2 h.period
  have k {u} (m : u ∈ (t.flat h.flat).reduce.periods) := (t.mem_periods (u := g⁻¹ * u * g) h.flat).1 (by simpa [mul_assoc] using m)
  refine ⟨_, m, ⟨by simpa [Z.pos_mul] using h.length.pos, ⟨_, m, rfl⟩, fun u m => by simpa [Z.pos_mul] using h.length.dvd _ (k m)⟩, fun u m z => ?_⟩
  simpa [mul_assoc, inv_mul_eq_one] using h.unramified _ (k m) (by simp [Z.pos_mul, z])

theorem period_eq (h : HasFrobenius N x.toPPoint φ) (m : u ∈ (t.flat h.flat).reduce.periods) (p : Z.pos u = Z.pos φ) : u = g * φ * g⁻¹ :=
  have k := t.hasFrobenius h
  div_eq_one.1 (k.unramified _ (div_mem m k.period) (by simp [Z.pos_mul, p]))
end Translates

theorem HasFrobenius.exists_translates [GaussianFoundations.Integers.Large L] (h : HasFrobenius N x.toPPoint φ) (k : Flat N x'.toPPoint)
    (l : Z.HasLength k.reduce.periods (Z.pos φ)) : ∃ g c, Translates x x'.toPPoint g c := by
  obtain ⟨g, m⟩ := Legs.ConstantOrbits.meet _ _ h.length h.unramified l
  have r {Ω : Lin} [Tensor Ω] (y : Legs.CoverPoint N Ω) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {C} (n : Neutral C) :
    rk ((y C).map f) = rk (C.map f) := by rw [← y.map_map f n, y.rk_const (Class.map _ n)]
  obtain ⟨c, p, e⟩ := proportional (GaussianFoundations.Integers.hasPackings le_rfl) N.act.constants_le (x.comp (N.act g) fun _ _ _ => N.act.mem g) x'
    (fun _ _ _ _ f X n => by simpa [N.act.const g n] using h.flat f n) fun _ _ _ _ f X a => by
      obtain ⟨C, n, s, t⟩ := m _ X a
      exact (t ▸ r _ f n).trans (s ▸ r _ f n).symm
  exact ⟨g, c, p, fun f _ a z => e z f a⟩

end SteinbergForms.Sheets
