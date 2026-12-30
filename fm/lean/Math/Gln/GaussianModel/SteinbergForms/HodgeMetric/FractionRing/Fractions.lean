import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.RandomOperators
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SiegelOreCondition
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.FunctionRings

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (𝒰 : Ultrafilter ℕ) (v : ℕ → Y.Vertex) {a b c f : ℕ → Y.ring}

instance : MulSemiringAction Laurent.Sym Y.ring where
  smul g a := ⟨g • a.1, a.2.imp fun _ => Y.perm_mem g⟩
  one_smul _ := Subtype.ext (one_smul ..)
  mul_smul _ _ _ := Subtype.ext (mul_smul ..)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_one _ := Subtype.ext (smul_one _)
  smul_add _ _ _ := Subtype.ext (smul_add ..)
  smul_mul _ _ _ := Subtype.ext (smul_mul' ..)

@[simp] theorem coe_smul_ring (g : Laurent.Sym) (a : Y.ring) : (g • a).1 = g • a.1 := rfl

instance : Nominal Y.ring := ⟨fun ⟨_, _, m⟩ => have ⟨S, c, o⟩ := Y.exists_on m; ⟨S, by simp, c, fun _ h => Subtype.ext (funext fun y => (o y).fixed h)⟩⟩

theorem on_of_lies {S} {a : Y.ring} (h : Lies S a) (y) : (a.1 y).On S :=
  have ⟨T, l, c, h⟩ := h
  ⟨T, l, c, fun g f => by simpa [Hom.map_graph] using congr((Bop.val ($(h g f).1 y)).graph)⟩

def Rand.of : (ℕ → Y.ring) →+* Rand 𝒰 (fun i => (v i).mean) K := (Rand.mk ..).comp (Y.ring.subtype.compLeft ℕ)

theorem Rand.of_apply (a) : Rand.of 𝒰 v a = Rand.mk _ _ fun i => (a i).1 := rfl

theorem Rand.norm_of (a) : ‖Rand.of 𝒰 v a‖ = ultrafilterLimitMean 𝒰 fun i => Y.gauss.rank (a i).1 :=
  (Rand.norm_mk _).trans ((ultrafilterLimitMean 𝒰).congr fun i => (v i).rank_eq Y.gauss (a i).2.choose_spec)

@[fun_prop] theorem bdd_meanRank (v : Y.List) (a : ℕ → Y.Pt → Bop K) : Bdd fun i => v.rank (a i) := .of_mem fun _ => ⟨v.rank_nonneg _, v.rank_le_one _⟩

theorem Rand.of_congr (h : ∀ᶠ i in 𝒰, (a i).1 =ᶠ[Y.large] (b i).1) : Rand.of 𝒰 v a = Rand.of 𝒰 v b := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_of, ultrafilterLimitMean_congr (g := fun _ => 0)]; · simp
  exact h.mono fun _ e => (Y.gauss.rank_congr (b := 0) e.sub_eq).trans (by simp [Frames.List.rank])

variable [Unbounded (𝒰 : Filter ℕ)]

theorem Rand.ore (a) (u : IsUnit (Rand.of 𝒰 v c)) : ∃ e f, IsUnit (Rand.of 𝒰 v e) ∧ Rand.of 𝒰 v a * Rand.of 𝒰 v e = Rand.of 𝒰 v c * Rand.of 𝒰 v f := by
  obtain ⟨ε, p, bd, z⟩ := exists_null 𝒰
  choose e f q r using fun i => Y.exists_ore_near (a i).2 (c i).2 (p i)
  refine ⟨e, f, ?_, by simpa only [map_mul] using of_congr (a := a * e) (b := c * f) 𝒰 v (.of_forall q)⟩
  rw [isUnit_iff_norm, norm_of] at u ⊢
  exact u.trans (by simpa [z] using (ultrafilterLimitMean 𝒰).mono r)

variable (Y) in
def fractions : Subring (Rand 𝒰 (fun _ => Y.gauss.mean) K) where
  carrier := {x | ∃ c f, IsUnit (Rand.of 𝒰 (fun _ => Y.gauss) c) ∧ x * Rand.of 𝒰 (fun _ => Y.gauss) c = Rand.of 𝒰 (fun _ => Y.gauss) f}
  zero_mem' := ⟨1, 0, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨c, f, u, e⟩ => ⟨c, -f, u, by simp [e]⟩
  add_mem' := fun ⟨c, f, u, e⟩ ⟨_, f', u', e'⟩ => have ⟨d, g, w, q⟩ := Rand.ore 𝒰 _ c u'
    ⟨c * d, f * d + f' * g, by simpa using u.mul w, by simp [← e, ← e', mul_assoc, add_mul, q]⟩
  mul_mem' := fun ⟨_, f', u', e'⟩ ⟨c, f, u, e⟩ => have ⟨d, g, w, q⟩ := Rand.ore 𝒰 _ f u'
    ⟨c * d, f' * g, by simpa using u.mul w, by simp [← e, ← e', mul_assoc, ← q]⟩

variable (Y) in
def Frac : Type := fractions Y 𝒰

namespace Frac
variable {𝒰} {x y : Frac Y 𝒰} {B : Type*} [Ring B]

instance instRing : Ring (Frac Y 𝒰) := inferInstanceAs (Ring (fractions Y 𝒰))

def val : Frac Y 𝒰 →+* Rand 𝒰 (fun _ => Y.gauss.mean) K := (fractions Y 𝒰).subtype

theorem val_injective : Function.Injective (val : Frac Y 𝒰 → _) := Subtype.val_injective

instance : Norm (Frac Y 𝒰) := ⟨(‖val ·‖)⟩

instance : NormedAddCommGroup (Frac Y 𝒰) :=
  let N := NormedAddCommGroup.induced (Frac Y 𝒰) _ val val_injective
  { toNorm := inferInstance, toAddCommGroup := inferInstance, toMetricSpace := N.toMetricSpace, dist_eq := N.dist_eq }

theorem norm_def (x : Frac Y 𝒰) : ‖x‖ = ‖val x‖ := rfl

instance : NormOneClass (Frac Y 𝒰) := ⟨by simp [norm_def]⟩

theorem norm_mul_le_left (x y : Frac Y 𝒰) : ‖x * y‖ ≤ ‖x‖ := Rand.norm_mul_le_left (val x) (val y)
theorem norm_mul_le_right (x y : Frac Y 𝒰) : ‖x * y‖ ≤ ‖y‖ := Rand.norm_mul_le_right (val x) (val y)
theorem norm_le_one (x : Frac Y 𝒰) : ‖x‖ ≤ 1 := Rand.norm_le_one (val x)
theorem sylvester (x y : Frac Y 𝒰) : ‖x‖ + ‖y‖ ≤ 1 + ‖x * y‖ := Rand.sylvester (val x) (val y)

variable (𝒰) in
def of : (ℕ → Y.ring) →+* Frac Y 𝒰 := (Rand.of 𝒰 fun _ => Y.gauss).codRestrict (fractions Y 𝒰) fun a => ⟨1, a, by simp⟩

@[simp] theorem val_of (a) : val (of 𝒰 a) = Rand.of 𝒰 (fun _ => Y.gauss) a := rfl

theorem norm_of (a : ℕ → Y.ring) : ‖of 𝒰 a‖ = ultrafilterLimitMean 𝒰 fun i => Y.gauss.rank (a i).1 := Rand.norm_of 𝒰 (fun _ => Y.gauss) a

variable (𝒰) in
theorem tendsto_rank (a : ℕ → Y.ring) : Tendsto (fun i => Y.gauss.rank (a i).1) 𝒰 (𝓝 ‖of 𝒰 a‖) := by rw [norm_of]; exact tendsto_ultrafilterLimitMean 𝒰 _

theorem of_congr (h : ∀ᶠ i in 𝒰, (a i).1 =ᶠ[Y.large] (b i).1) : of 𝒰 a = of 𝒰 b := val_injective (Rand.of_congr 𝒰 (fun _ => Y.gauss) h)

theorem isUnit_iff_norm : IsUnit x ↔ 1 ≤ ‖x‖ := by
  refine ⟨fun u => Rand.isUnit_iff_norm.1 (u.map val), fun h => ?_⟩
  obtain ⟨u, e⟩ := (Rand.isUnit_iff_norm (x := val x)).2 h
  obtain ⟨c, f, w, q⟩ : val x ∈ fractions Y 𝒰 := x.2
  rw [← e] at q
  obtain ⟨y, k⟩ : ∃ y : Frac Y 𝒰, val y = u⁻¹.1 := ⟨⟨_, f, c, q ▸ u.isUnit.mul w, by simp [← q]⟩, rfl⟩
  exact ⟨⟨x, y, val_injective (by simp [← e, k]), val_injective (by simp [← e, k])⟩, rfl⟩

theorem exists_denom (x : Frac Y 𝒰) : ∃ c f, IsUnit (of 𝒰 c) ∧ x * of 𝒰 c = of 𝒰 f :=
  have ⟨c, f, u, e⟩ := x.2
  ⟨c, f, isUnit_iff_norm.2 (Rand.isUnit_iff_norm.1 u), val_injective e⟩

theorem exists_denoms {J : Type*} (s : Finset J) (x : J → Frac Y 𝒰) : ∃ c, IsUnit (of 𝒰 c) ∧ ∀ j ∈ s, ∃ f, x j * of 𝒰 c = of 𝒰 f := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simp⟩
  | cons j s _ ih =>
    obtain ⟨c, u, h⟩ := ih
    obtain ⟨d, f, w, e⟩ := (x j * of 𝒰 c).exists_denom
    exact ⟨c * d, by simpa using u.mul w, (Finset.forall_mem_cons ..).2 ⟨⟨f, by simpa [mul_assoc] using e⟩,
      fun k m => have ⟨f, e⟩ := h k m; ⟨f * d, by simp [← mul_assoc, e]⟩⟩⟩

theorem norm_mul_unit (x) (u : IsUnit y) : ‖x * y‖ = ‖x‖ := by linarith [sylvester x y, norm_mul_le_left x y, isUnit_iff_norm.1 u]
theorem norm_unit_mul (y) (u : IsUnit x) : ‖x * y‖ = ‖y‖ := by linarith [sylvester x y, norm_mul_le_right x y, isUnit_iff_norm.1 u]

theorem hom_ext {φ ψ : Frac Y 𝒰 →+* B} (h : ∀ a, φ (of 𝒰 a) = ψ (of 𝒰 a)) (x) : φ x = ψ x := by
  obtain ⟨c, f, u, e⟩ := x.exists_denom
  exact (u.map φ).mul_right_cancel (by rw [← map_mul, h, ← map_mul, e, h])

theorem exists_lift (φ : (ℕ → Y.ring) →+* B) (unit : ∀ c, IsUnit (of 𝒰 c) → IsUnit (φ c)) (zero : ∀ a, of 𝒰 a = 0 → φ a = 0) :
    ∃ ψ : Frac Y 𝒰 →+* B, ∀ a, ψ (of 𝒰 a) = φ a := by
  have eq (a b) (h : of 𝒰 a = of 𝒰 b) : φ a = φ b := by simpa [sub_eq_zero, h] using zero (a - b)
  have (x : Frac Y 𝒰) : ∃ z, ∀ c f, x * of 𝒰 c = of 𝒰 f → z * φ c = φ f := by
    obtain ⟨c, f, u, e⟩ := x.exists_denom
    refine ⟨φ f * Ring.inverse (φ c), fun c' f' e' => ?_⟩
    obtain ⟨d, g, w, q⟩ := (Ring.inverse (of 𝒰 c) * of 𝒰 c').exists_denom
    rw [mul_assoc, Ring.inverse_mul_eq_iff_eq_mul _ _ _ u] at q
    refine (unit d w).mul_right_cancel ?_
    rw [mul_assoc, ← map_mul, eq (c' * d) (c * g) (by simpa), map_mul, mul_assoc, Ring.inverse_mul_cancel_left _ _ (unit c u), ← map_mul, ← map_mul]
    exact eq _ _ (by simp [← e, ← e', mul_assoc, q])
  choose ψ h using this
  have k (a) : ψ (of 𝒰 a) = φ a := by simpa using h (of 𝒰 a) 1 a
  refine ⟨.mk' ⟨⟨ψ, by simpa using k 1⟩, fun x y => ?_⟩ fun x y => ?_, k⟩
  · obtain ⟨c, u, e⟩ := exists_denoms .univ ![y, x * y]
    obtain ⟨⟨f, e⟩, g, e'⟩ := And.intro (e 0 (by simp)) (e 1 (by simp))
    exact (unit c u).mul_right_cancel (show ψ (x * y) * _ = ψ x * ψ y * _ by
      rw [h (x * y) c g e', mul_assoc, h y c f e, h x f g (by rw [← e, ← e']; exact (mul_assoc ..).symm)])
  · obtain ⟨c, u, e⟩ := exists_denoms .univ ![x, y]
    obtain ⟨⟨f, e⟩, g, e'⟩ := And.intro (e 0 (by simp)) (e 1 (by simp))
    exact (unit c u).mul_right_cancel (show ψ (x + y) * _ = (ψ x + ψ y) * _ by
      rw [h (x + y) c (f + g) (by simp [add_mul, ← e, ← e']), add_mul, h x c f e, h y c g e', map_add])

theorem exists_on : ∃ ψ : Frac Y 𝒰 →+* _, ∀ a, ψ (of 𝒰 a) = Rand.of 𝒰 v a :=
  exists_lift _ (by simp [isUnit_iff_norm, Rand.isUnit_iff_norm, norm_of, Rand.norm_of]) fun _ h => by rw [← norm_eq_zero, Rand.norm_of, ← norm_of, h, norm_zero]

def on : Frac Y 𝒰 →+* Rand 𝒰 (fun i => (v i).mean) K := (exists_on v).choose

@[simp] theorem on_of (a) : on v (of 𝒰 a) = Rand.of 𝒰 v a := (exists_on v).choose_spec a

theorem on_gauss (x : Frac Y 𝒰) : on (fun _ => Y.gauss) x = val x := hom_ext (on_of _) x

@[simp] theorem norm_on (x : Frac Y 𝒰) : ‖on v x‖ = ‖x‖ := by
  obtain ⟨c, f, u, e⟩ := x.exists_denom
  have : ‖on v x * on v (of 𝒰 c)‖ = ‖x‖ := by rw [← map_mul, e, on_of, Rand.norm_of, ← norm_of, ← e, norm_mul_unit _ u]
  linarith [(on v x).sylvester (on v (of 𝒰 c)), (on v x).norm_mul_le_left (on v (of 𝒰 c)), Rand.isUnit_iff_norm.1 (u.map (on v))]

section
variable (φ : ℕ → Y.ring →+* Y.ring) (h : ∀ i a, Y.gauss.rank (φ i a).1 = Y.gauss.rank a.1)

include h in
theorem exists_map : ∃ ψ : Frac Y 𝒰 →+* _, ∀ a, ψ (of 𝒰 a) = of 𝒰 fun i => φ i (a i) :=
  exists_lift ((of 𝒰).comp (RingHom.pi fun i => (φ i).comp (Pi.evalRingHom _ i))) (by simp [isUnit_iff_norm, norm_of, h]) fun _ z => by
    rw [← norm_eq_zero] at z ⊢; simpa [-norm_eq_zero, norm_of, h] using z

def map : Frac Y 𝒰 →+* Frac Y 𝒰 := (exists_map φ h).choose

theorem map_of (a) : map φ h (of 𝒰 a) = of 𝒰 fun i => φ i (a i) := (exists_map φ h).choose_spec a

theorem norm_map (x : Frac Y 𝒰) : ‖map φ h x‖ = ‖x‖ := by
  obtain ⟨c, f, u, e⟩ := x.exists_denom
  rw [← norm_mul_unit _ (u.map (map φ h)), ← map_mul, ← norm_mul_unit x u, e, map_of]; simp only [norm_of, h]
end

def copy (g : Laurent.Sym) : Frac Y 𝒰 →+* Frac Y 𝒰 := map (fun _ => MulSemiringAction.toRingHom _ _ g) (by simp)

theorem copy_of (g) (a : ℕ → Y.ring) : copy g (of 𝒰 a) = of 𝒰 (g • a) := map_of ..

instance : MulSemiringAction Laurent.Sym (Frac Y 𝒰) where
  smul g := copy g
  one_smul := hom_ext (φ := copy 1) (ψ := .id _) (by simp [copy_of])
  mul_smul g h := hom_ext (φ := copy (g * h)) (ψ := (copy g).comp (copy h)) (by simp [copy_of, mul_smul])
  smul_zero g := map_zero (copy g)
  smul_one g := map_one (copy g)
  smul_add g := map_add (copy g)
  smul_mul g := map_mul (copy g)

theorem smul_of (g : Laurent.Sym) (a : ℕ → Y.ring) : g • of 𝒰 a = of 𝒰 (g • a) := copy_of g a

@[simp] theorem norm_perm (g : Laurent.Sym) (x : Frac Y 𝒰) : ‖g • x‖ = ‖x‖ := norm_map ..

@[simp] theorem isUnit_perm (g : Laurent.Sym) : IsUnit (g • x) ↔ IsUnit x := by simp [isUnit_iff_norm]

theorem exists_denom_apart {α : Type*} [MulAction Laurent.Sym α] {z : α} (h : x ⫫ z) : ∃ c f, (c, f) ⫫ z ∧ IsUnit (of 𝒰 c) ∧ x * of 𝒰 c = of 𝒰 f := by
  obtain ⟨c, f, u, e⟩ := x.exists_denom
  obtain ⟨g, k, d⟩ := h.exists_copy (c, f)
  exact ⟨g • c, g • f, d, by simpa [← smul_of], by rw [← smul_of, ← smul_of, ← e, smul_mul', k]⟩

instance : MeanField (Frac Y 𝒰) where
  norm_zero' := norm_zero
  norm_pos := norm_pos_iff.2
  norm_unit_mul := norm_unit_mul
  norm_smul := norm_perm
  norm_one' := norm_one
  norm_le_one := norm_le_one
  sylvester := sylvester
  lies x := have ⟨c, f, u, e⟩ := x.exists_denom
    (Nominal.lies (c, f)).of fun g h => u.mul_right_cancel (by
      simp only [Prod.smul_mk, Prod.mk.injEq] at h
      rw [e]; simpa only [smul_mul', smul_of, h] using congr(g • $e))
  commute {x y} h := by
    have k {x y : Frac Y 𝒰} {α : Type} [MulAction Laurent.Sym α] {z : α} (h : x ⫫ z) (k : ∀ a, a ⫫ z → Commute (of 𝒰 a) y) : Commute x y := by
      obtain ⟨c, f, d, u, e⟩ := exists_denom_apart h
      exact u.mul_right_cancel (by rw [← (k c (prod_apart.1 d).1).right_comm, mul_assoc y, e, (k f (prod_apart.1 d).2).eq])
    refine k h fun a h => (k h.symm fun b ⟨S, p, q⟩ => Commute.map (funext fun i => Subtype.ext (funext fun y => ?_)) _).symm
    exact (on_of_lies (p.apply i) y).commute (on_of_lies (q.apply i) y) disjoint_compl_right

variable (Y 𝒰) in
def const : (ℕ → Bop K) →+* Frac Y 𝒰 := (of 𝒰).comp (((Pi.constRingHom Y.Pt (Bop K)).codRestrict Y.ring fun c => by exact ⟨0, Y.const_mem c⟩).compLeft ℕ)

theorem on_const (c) : on v (const Y 𝒰 c) = Rand.mk _ _ fun i _ => c i := on_of ..

theorem val_const (c) : val (const Y 𝒰 c) = Rand.mk _ _ fun i _ => c i := rfl

theorem smul_const (g : Laurent.Sym) (c) : g • const Y 𝒰 c = const Y 𝒰 (g • c) := smul_of ..

open scoped MatrixGroups
variable {Γ : Type} [Group Γ] (T : Y.Toric Γ) (g h : ℕ → Γ × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ]))

def moveRing (g : Γ × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) : Y.ring →+* Y.ring :=
  (RingHom.pi fun y => Pi.evalRingHom (fun _ => Bop K) (T.move g y)).restrict _ _ fun _ ⟨_, h⟩ => ⟨_, T.move_mem g h⟩

@[simp] theorem coe_moveRing (g a) : (moveRing T g a).1 = a.1 ∘ T.move g := rfl

def move : Frac Y 𝒰 →+* Frac Y 𝒰 := map (fun i => moveRing T (g i)) fun _ a => T.rank_move a.2.choose_spec _

theorem move_of (a) : move T g (of 𝒰 a) = of 𝒰 fun i => moveRing T (g i) (a i) := map_of ..

@[simp] theorem norm_move (x : Frac Y 𝒰) : ‖move T g x‖ = ‖x‖ := norm_map ..

@[simp] theorem one_move (x : Frac Y 𝒰) : move T 1 x = x :=
  hom_ext (ψ := .id _) (fun _ => (move_of ..).trans (congrArg _ (funext fun _ => Subtype.ext (by simp [T.move_one])))) x

theorem mul_move (x : Frac Y 𝒰) : move T (g * h) x = move T g (move T h x) :=
  hom_ext (ψ := (move T g).comp (move T h)) (fun _ => by
    simp only [RingHom.comp_apply, move_of]; exact congrArg _ (funext fun _ => Subtype.ext (funext fun _ => by simp [T.move_mul]))) x

theorem move_smul (s : Laurent.Sym) (x : Frac Y 𝒰) : move T g (s • x) = s • move T g x :=
  hom_ext (φ := (move T g).comp (copy s)) (ψ := (copy s).comp (move T g)) (fun _ => by simp only [RingHom.comp_apply, move_of, copy_of]; rfl) x

theorem move_injective : Function.Injective (move (𝒰 := 𝒰) T g) := Function.LeftInverse.injective (g := move T g⁻¹) fun x => by simp [← mul_move]

end Frac
end SteinbergForms.Cover
