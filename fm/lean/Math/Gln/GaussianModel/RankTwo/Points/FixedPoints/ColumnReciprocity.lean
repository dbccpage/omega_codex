import Gln.GaussianModel.RankTwo.Points.FixedPoints.DiscCoordinate
import Gln.GaussianModel.RankTwo.Points.Levels.JointBlocks
import Gln.GaussianModel.RankTwo.Points.Levels.TypicalPlace
import Gln.GaussianModel.RankTwo.Points.Levels.FixedColumn
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.RowBasisChange

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations Maass Planes Filter Topology Finset Lattices Points.Levels MeasureTheory Real
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Planes.Levels W) (Y : Rules W) {n : ℕ} {θ l : ℝ}

def node (k : FldInt) (a : Bool × Fin n) : FldInt := (bif a.1 then k else 0) + a.2.1

def Mirrored : Prop := ∀ M : ℕ, 0 < M → ∀ n > 0, ∀ θ > 0, ∀ m, letI c (k : F.I → ℕ) (a : Bool × Fin n) i := node (shortLift (F.p i) (k i)) a
  (F.slope fun k => excess F Λ (F.p · * M) θ (fun a i => intEmb (-c k a i)) fun a => F.value Y (fun i => (slide (c k a i : Adele), 0)) m) =
    F.slope fun k => excess F Λ (fun _ => M) θ (fun a i => intEmb (-c k a i)) fun a => F.value Y (fun i => (fricke, intEmb (F.p i).gen * intEmb (-c k a i))) m.mirror

variable {Λ Y}

theorem continuous_excess (d : Disjoint Λ.sites Y.sites) {Ω : Type} (w : Weight Ω) [w.IsMean] (l) (c : Ω → Bool × Fin n → _) (z : Ω → _ → _) :
    Continuous fun m => w fun ω => excess F Λ l θ (c ω) fun a => F.value Y (z ω a) m := Metric.continuous_iff'.2 fun m ε e =>
  have off (z m) : On Λ.sitesᶜ (F.value Y z m) := On.compl (F.on_member ..) d
  (Metric.equicontinuousAt_iff_right.1 (F.equicontinuous_value Y m) _ (half_pos e)).mono fun _ h => (half_lt_self e).trans_le' <|
    w.abs_sub_le_const fun _ => abs_sub_le_iff.2 <| by
      constructor <;> refine sub_le_iff_le_add'.2 (excess_le_add F Λ l (half_pos e).le (fun _ => off ..) (fun _ => off ..) fun _ => ?_)
      exacts [(h _).le, (dist_comm ..).trans_le (h _).le]

theorem near_column (g : G) (p : RayPrime) {s w : Leg} (le : (w : ℝ) ≤ s) (k : FldInt) :
    Near 0 (.on (-p.cls) (g * (slide k * fricke * dil p.leg⁻¹)) s w 0) (.on (-p.cls) (g * (fricke * dil p.leg⁻¹)) s w (intEmb p.gen * intEmb (-k))) := by
  simpa [show slide k * fricke = fricke * upper (-(k : Adele)) by rw [fricke_mul_upper, neg_neg], mul_assoc] using
    near_row p (g := g * fricke) (α := 0) (α' := intEmb p.gen * intEmb (-k)) (.upper (-k)) (by simp) le (by simp)

theorem value_mirror (k : F.I → FldInt) :
    F.member Y (fun i => .ofPoint (slide (k i : Adele) * fricke) (F.p i).leg 1) = F.value Y fun i => (fricke, intEmb (F.p i).gen * intEmb (-k i)) := funext fun m =>
  F.limit.lim_congr <| ((F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)).mono fun i h => Y.val_eq <| by
    simpa [Member.problem, ← far_zero] using near_column m.g (F.p i) (s := m.leg 0 * (F.p i).leg) (w := m.leg 1) (by rwa [Leg.coe_mul, RayPrime.coe_leg]) (k i)

variable [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Reciprocal Θ Y] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem rare {α β κ : Type} [Fintype α] [Finite β] [Finite κ] (D : Block Y Λ α β κ) (m T) (a : α → Bool × Fin n) (b : β → Bool × Fin n) (pos : 0 < l) :
    Blocks.Rare fun p => slopes p fun k => D.apart m T l p (fun j => slide (node (shortLift p k) (a j) : Adele)) fun j => -node (shortLift p k) (b j) := by
  have := D.rare_short m (n := 1) (fun j => slide ((a j).2.1 : Adele)) (fun j => bif (a j).1 then .inr 0 else .inl (slide ((a j).2.1 : Adele)))
    (fun k j => -node (k 0) (b j)) same pos (fun j => ⟨n, fun k R z h => by
      grw [map_neg, norm_neg, node, map_add, norm_add_le]; exact add_le_add (by cases (b j).1 <;> simp [h, z]) (by simp)⟩) isShort_shortLift T
  simp only [Weight.pow_succ_apply, Weight.pow, Weight.map_apply, Weight.prod_apply, Weight.dirac_apply, Fin.cons_zero] at this
  convert this using 5 with p k
  ext j : 1; obtain ⟨_ | _, _⟩ := a j <;> simp [node, ← slide_add, add_comm]

theorem typical_mirrored (d : Disjoint Λ.sites Y.sites) : ∀ᶠ F in typicalFar W, Mirrored F Λ Y := by
  refine eventually_countable_forall.2 fun M => eventually_imp_distrib_left.2 fun pos => eventually_countable_forall.2 fun n =>
    eventually_imp_distrib_left.2 fun n₀ => ?_
  have mirror : Continuous Member.mirror := continuous_induced_rng.2 <|
    Continuous.comp (g := fun x : G × (Fin 2 → Leg) => (x.1, fun i : Fin 2 => x.2 i.rev)) (f := fun m : Member => (m.g, m.leg)) (by fun_prop) continuous_induced_dom
  obtain ⟨u, dense⟩ := exists_dense_members
  let D : Block Y Λ (Bool × Fin n) (Bool × Bool × Fin n) Empty := ⟨1, ⊤, fun b => bif b.1 then ⟨1 / 2, 0, le_rfl, by norm_num, by norm_num⟩
    else ⟨1, ((2 * n : ℕ) : ℝ)⁻¹, by positivity, Nat.cast_inv_le_one _, le_rfl⟩, fun _ => by simpa using d.symm, Class.top _, Class.top _⟩
  let X (r : ℕ × ℕ × ℕ) (p : RayPrime) (k : ℕ) := (D.copies r.2.1 r.2.2).eval (fun _ => u r.1) (p * M)
    (fun j => .ofPoint (slide (node (shortLift p k) j.2 : Adele)) p.leg 1) fun j => intEmb (-node (shortLift p k) j.2.2)
  let X' (r : ℕ × ℕ × ℕ) (p : RayPrime) (k : ℕ) := (D.copies r.2.1 r.2.2).eval (fun _ => (u r.1).mirror) M
    (fun j => .ofPoint (slide (node (shortLift p k) j.2 : Adele) * fricke) p.leg 1) fun j => intEmb (-node (shortLift p k) j.2.2)
  filter_upwards [eventually_countable_forall.2 fun r => typical_alike_of_rare slopes (X r) (X' r)
    (fun T p => measurable_from_prod_countable_left fun k => T.measurable_gap W p (X r p k) (X' r p k))
    fun T => rare same (D.copies r.2.1 r.2.2) (fun _ => u r.1) T (·.2) (·.2.2) (Nat.cast_pos.2 pos)] with F h θ o m
  refine dense.induction_on m (isClosed_eq (continuous_excess F d ..) ((continuous_excess F d ..).comp' mirror)) fun r => ?_
  have lim := Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  replace h := lim.ae_forall (fun k => measurableSet_alike F (fun i => X (r, k) (F.p i)) fun i => X' (r, k) (F.p i)) fun k => h (r, k) _ lim
  refine F.slope.congr_ae (h.mono fun k h => ?_)
  have e (a b m) (l : F.I → ℝ) (P : F.I → Bool × Fin n → _) (y : F.I → Bool × Fin n → Qbar) :
      (F.limit.lim fun i => (D.copies a b).eval (fun _ => m) (l i) (P i ·.2) (y i ·.2.2)) =
        blocks a b (fun j => F.member Y (P · j) m) (⊤ : F.K.Sub Empty) fun b => F.limit.lim fun i => explicit Λ (l i) (D.s b) (y i b.2) :=
    (Block.lim_eval ..).trans (congrFun (congrArg₂ block (by simp [Block.copies, D]) (by simp [Block.copies, D])) _)
  have mem {V : Functions Bool} {A : _ → Bool × Fin n → _} {E : _ → Bool × Bool × Fin n → _} (h : V.Joint fun z => block (A z) (⊤ : F.K.Sub Empty) (E z)) :=
    have k := made_block A (⊤ : F.K.Sub Empty) E
    h.len_van (k.2.2 (true, true, ⟨0, n₀⟩)).lat (fun _ => ValuedField.lat_le_ball _) (fun a => (k.2.2 (false, a)).sup (k.1 a)) o.le univ
  replace h := (forall_congr fun j : ℕ × ℕ => congrArg₂ Levels.Alike
    (e j.1 j.2 (u r) (F.p · * M) (fun i a => .ofPoint (slide (node (shortLift (F.p i) (k i)) a : Adele)) (F.p i).leg 1) fun i a => intEmb (-node (shortLift (F.p i) (k i)) a))
    (e j.1 j.2 (u r).mirror (fun _ => M) (fun i a => .ofPoint (slide (node (shortLift (F.p i) (k i)) a : Adele) * fricke) (F.p i).leg 1) fun i a => intEmb (-node (shortLift (F.p i) (k i)) a))).mp h
  have := mem (sameBlocks h)
  have zero (l c) : (Λ.frame l).kernel Unit (1 / 2) c 0 = (Λ.frame l).polys Unit (1 / 2) := by simp [Acts.kernel, Acts.jet, Width.len, Lin.Map.ker, ← Lin.Map.image_le_iff]
  simp only [Functions.equal, D, Bool.cond_true, Bool.cond_false, explicit, zero, value_mirror] at this
  simp only [excess, rankOn_eq o, Grid.polys, Grid.zeros, van, ← this]
  simp only [Far.value, far_zero]

end RankTwoForms.Points.Fixed
