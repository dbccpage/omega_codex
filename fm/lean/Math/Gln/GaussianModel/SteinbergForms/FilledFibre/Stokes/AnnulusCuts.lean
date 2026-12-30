import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.IncidenceLattice
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusRing
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.Skoda

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {S : Set Site} {j : ℕ}
open Potential (lg)

variable (L) in
structure Colouring (lab : Set (Fin (m + 1) → ℚ_[ℓ]) → Set G) : Prop where
  measurable (Λ) : MeasurableSet (lab Λ)
  null (Λ) : volume (frontier (lab Λ)) = 0
  inv (γ Λ) : lab {s | Matrix.vecMul s (L.toSL γ).1 ∈ Λ} = L.toG γ • lab Λ

def side (lab : Set (Fin (m + 1) → ℚ_[ℓ]) → Set G) (j : ℕ) (p : Bool) : Set (G × Pt (m + 1)) := {y | y.1 ∈ lab (y.2.lattice j) ↔ p}

theorem std_mem (w) : .std _ w ∈ poles (coords m) := Divisor.std_apply (n := m + 1) w ▸ sum_mem fun _ _ => single_mem ..
theorem gap_mem (e : Poles (m + 1)) : e.gap ∈ poles (coords m) := sub_mem (std_mem _) (sum_mem fun _ _ => sum_mem fun _ _ => single_mem ..)

namespace Region
variable (X : Region L)

def Point := {y : G × Pt (m + 1) // ∃ c > 0, y.2 ∈ X.A.zone 0 (coords m) c}

variable {X}

theorem Point.log_ne (y : X.Point) : Roots.log y.1.2.base ≠ 0 := log_ne_of_mem y.2.choose_spec.2.1 le_rfl
theorem Point.pos (y : X.Point) (k i) : 0 < y.1.2.wall k (Pi.single i 1) := let ⟨_, p, h⟩ := y.2; p.trans_le (h.2 _ (coord_mem k i))

def Point.orders (y : X.Point) : Lifting.Val (m + 1) :=
  ⟨fun k i => ⟨_, neg_nonneg.2 (Potential.log_nonpos_of_le_one (wall_le_one y.log_ne k i))⟩, fun k =>
    (Finset.exists_mem_eq_sup .univ Finset.univ_nonempty (y.1.2.wall k <| Pi.single · 1)).imp fun i h => NNReal.eq (show -lg _ = 0 by
      simp [← h.2, Shtuka.sup_wall y.log_ne, lg])⟩

@[simp] theorem Point.coe_orders (y : X.Point) (k i) : (y.orders.1 k i : ℝ) = -lg (y.1.2.wall k (Pi.single i 1)) := rfl

theorem hodge_eq (w) (y : X.Point) : hodge Point.orders w y = low y.1.2 (.std _ (w ·)) := by simp [hodge, low, Divisor.std_apply, Wall.coord, add_comm]

theorem flat_eq (e) (y : X.Point) : flat Point.orders e y = low y.1.2 (Poles.gap e) := by
  rw [Poles.gap_apply, Divisor.std_apply]; simp only [Poles.deg_div]
  simp [flat, low, Poles.div, Poles.deg, Wall.coord, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

theorem flat_term (i) (y : X.Point) : flat Point.orders (fun k a => Lifting.Exp.term (ℓ ^ j) i k a) y = -lg (‖term j i y.1.2‖₊ / ‖term j 0 y.1.2‖₊) := by
  simp [flat, Lifting.Exp.term, Pi.single_apply, apply_ite (NNRat.cast : _ → ℝ), norm_term y.log_ne, lg, Real.logb_div, Real.logb_mul, Real.logb_pow, (y.pos ..).ne']; ring

variable (X)

def nefFunctions : Set (X.Point → ℝ) := (fun φ y => φ y.1.2) '' {φ | Nef X.A φ}

theorem isCone : IsCone X.nefFunctions := ⟨⟨_, .const 0, rfl⟩, by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, Nef.add a b, rfl⟩,
  by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, Nef.inf a b, rfl⟩, by rintro _ _ p ⟨_, a, rfl⟩; exact ⟨_, Nef.smul a p, rfl⟩⟩

theorem flat_mem (e) : flat Point.orders e ∈ X.nefFunctions := ⟨_, .low (gap_mem e) (Poles.deg_gap e).ge, funext fun _ => (flat_eq ..).symm⟩

theorem exists_point {Y} (h : Interior X.A (coords m) Y) {x : G × _} (i : x.2 ∈ Y) : ∃ y : X.Point, y.1 = x :=
  let ⟨_, p, _, c, q, l⟩ := h; ⟨⟨x, c, q, X.A.zone_mono p.le le_rfl (l i)⟩, rfl⟩

variable [m.AtLeastTwo] (c : S.Countable)

def part : Subalgebra ℚ X.B where
  carrier := {a | ∃ φ, a ∈ X.ge c φ}
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, add_mem (ge_anti inf_le_left a) (ge_anti inf_le_right b)⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, mul_mem_ge a b⟩
  algebraMap_mem' x := ⟨0, Algebra.algebraMap_eq_smul_one (A := X.B) x ▸ Submodule.smul_mem _ _ one_mem_ge⟩

variable {X c} in
theorem ge_point {φ ψ} (l : ∀ y : X.Point, ψ y.1 ≤ φ y.1) : X.ge c φ ≤ X.ge c ψ :=
  ge_mono le_rfl fun _ h _ i => let ⟨y, e⟩ := X.exists_point h i.2; e ▸ l y

def widen (φ : X.Point → ℝ) : G × Pt (m + 1) → ℝ := Function.extend (fun y : X.Point => y.1) φ 0

omit [m.AtLeastTwo] in
@[simp] theorem widen_val (φ) (y : X.Point) : X.widen φ y.1 = φ y := Subtype.val_injective.extend_apply ..

abbrev cousin : CousinData X.nefFunctions where
  B := X.part c
  ge φ := (X.ge c (X.widen φ)).comap (X.part c).val.toLinearMap
  anti _ _ l _ := (ge_point (c := c) (by simpa) ·)
  one_mem := ge_point (c := c) (by simp) one_mem_ge
  mul_mem a b := ge_point (c := c) (by simp) (mul_mem_ge a b)
  split := by
    classical
    rintro _ _ ⟨φ, u, rfl⟩ ⟨ψ, v, rfl⟩ ⟨χ, n, e⟩ a h
    replace e (y : X.Point) : χ y.1.2 = max (φ y.1.2) (ψ y.1.2) := congrFun e y
    obtain ⟨w, g, s⟩ := exists_add (lab := fun z => if φ z ≤ ψ z then univ else ∅) (Nef.inf u v) n ⟨fun γ _ o => by rw [u.inv _ o, v.inv _ o]; split <;> simp,
      fun {Y η} y p => by
        obtain ⟨U, near, int⟩ := y.around
        filter_upwards [fine_near ((u.map₂ v.1 continuous_sub).slow y) (half_pos p), Potential.fine_subset near] with V ⟨t, h⟩ sub
        refine ⟨if t ≤ 0 then univ else ∅, by split <;> simp, by split <;> simp, (le_or_gt |t| (η / 2)).imp (fun l z i => ?_) fun l z i =>
          if_congr (by have := h z i; grind) rfl rfl⟩
        obtain ⟨y, k⟩ := X.exists_point int (x := (1, z)) (sub i)
        have := k ▸ e y; have := h z i; simp only [Pi.sub_apply, Pi.inf_apply]; grind⟩ (ge_point (c := c) (by simp) h)
    exact Submodule.mem_sup.2 ⟨⟨_, _, g true⟩, ge_point (fun y => by simp [e]; grind) (g true), ⟨_, _, g false⟩,
      ge_point (fun y => by simp [e]; grind) (g false), by ext1; exact s⟩

theorem exists_char : ∃ u : AddChar (Poles (m + 1)) X.B, ∀ e, u e ∈ X.ge c (low ·.2 e.gap) := by
  let f := (Poles.gap (n := m + 1)).toRatLinearMap ∘ₗ (LinearEquiv.curry ℚ ℚ (Fin 2) (Fin (m + 1))).toLinearMap
  choose T t comm using exists_commute (X := X)
  have fresh {Z : Set X.B} (z : Z.Countable) := c.union (z.biUnion fun a _ => t a)
  have both {Z} (z : Set.Countable Z) {φ a} (h : a ∈ X.ge (fresh z) φ) : a ∈ X.ge c φ ∧ a ∈ Z.centralizer :=
    ⟨ge_mono subset_union_left (by simp) h, fun b i => comm b _ ((subset_biUnion_of_mem i).trans subset_union_right) _ _ _ h⟩
  have : Roomy fun D => (X.ge c (low ·.2 D)).toAddSubgroup := ⟨ge_anti (c := c) (fun _ => by simp) one_mem_ge, fun a b => ge_anti (c := c) (fun _ => by simp) (mul_mem_ge a b), fun k Z z => by
    obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin (k + 1)) ((L.countable.union X.countable).union (fresh z))
    have o {a : Bop K} (h : a.On (L.sites ∪ X.sites ∪ (S ∪ ⋃ a ∈ Z, T a))ᶜ) := h.mono (compl_subset_compl.2 subset_union_left)
    have mem {a} (h) (n : ‖a‖ ≤ 1) := both z (ge_anti (a := (low ·.2 0)) (fun _ => by simp) (const_mem (o h) (h.mono (compl_subset_compl.2 subset_union_right)) (deep_zero_iff.2 n)))
    refine ⟨_, _, fun i => mem (P.on_u i) (P.norm_u i), fun i => mem (P.on_w i) (P.norm_w i), fun l i j => ?_, ?_⟩
    · rw [← map_mul, ← map_mul, ← X.incl.map_zero, ← apply_ite]; congr 1; ext1; funext _ _
      split <;> simp [const, *, P.w_u, P.u_q, P.w_u_ne]
    · simp only [← map_mul, ← map_sum, ← X.incl.map_one]; congr 1; ext1; funext _ _; simpa [const] using P.sum⟩
  obtain ⟨φ, h⟩ := this.exists_char (fun i => f fun j => if i = j then 1 else 0) fun i q Z z => by
    rw [← map_smul]
    exact (X.exists_unit (fresh z) (gap_mem _) (Poles.deg_gap _)).imp fun _ h => ⟨(both z h.1).1, (both z h.2).1, (both z h.1).2⟩
  exact ⟨⟨fun D => φ (Function.uncurry D), φ.2, fun D E => φ.3 (Function.uncurry D) (Function.uncurry E)⟩, fun D => (f.pi_apply_eq_sum_univ D.uncurry ▸ h _ :)⟩

variable (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (kind : ∀ y ∈ X.A.set 0, Cover.Points.HasKind j y) {lab} (col : Colouring L lab)
include big kind col

theorem sides : (X.cousin c).Sides Point.orders (ℓ ^ j) (fun p => {y | y.1 ∈ side lab j p}) ((ℓ : ℝ)⁻¹ / 2) fun y => -lg (incidence j y.1.2 / ‖term j 0 y.1.2‖₊) := by
  classical
  have pos (y : X.Point) (i) := term_pos (j := j) y.2.choose_spec.1 y.2.choose_spec.2 i
  have inc (y : X.Point) := (mul_pos (negPower_pos _) (pos y 0)).trans_le (le_incidence ..)
  refine ⟨by ext; simp [side, em], ⟨_, nef_incidence kind, rfl⟩, fun i => funext fun y => eq_of_forall_le_iff fun t => ?_, ?_⟩
  · have (a) (p : 0 < a) : t ≤ -lg (a / ‖term j 0 y.1.2‖₊) ↔ a ≤ pw t * ‖term j 0 y.1.2‖₊ := by
      rw [le_neg, Potential.log_le_iff_le_powNeg (div_pos p (pos y 0)).ne', neg_neg, div_le_iff₀ (pos y 0)]
    simp only [Finset.inf'_apply, Finset.le_inf'_iff, Finset.mem_univ, forall_const, Function.forall_update_iff _ fun _ (f : X.Point → ℝ) => t ≤ f y, flat_term,
      this _ (pos y _), this _ (inc y), incidence_le]
  rintro _ s ⟨φ, u, rfl⟩ p a h
  let H (z : Pt (m + 1)) := low z (.std _ (![((ℓ ^ j : ℕ) : ℚ≥0), 1] ·))
  let ι z := -lg (incidence (m := m) j z / ‖term j 0 z‖₊)
  have nH : Nef X.A H := .low (std_mem _) (by simp [Pi.le_def])
  have eq (y : X.Point) : ι y.1.2 - H y.1.2 = -lg (incidence j y.1.2) := by
    simp only [ι, Potential.log_div₂ (inc y).ne' (pos y 0).ne']
    simp [H, low, Divisor.std_apply, Wall.coord, norm_term y.log_ne, lg, Real.logb_mul, Real.logb_pow, (y.pos ..).ne']
  obtain ⟨w, g, e⟩ := exists_add (lab := fun z => lab (z.lattice j)) (Nef.add u ((nef_incidence kind).smul p.le))
    ((Nef.add u (nH.smul p.le)).add (.const (s * ((ℓ : ℝ)⁻¹ / 2)))) ⟨fun γ z _ => by rw [← col.inv]; congr 1; ext; exact z.mem_lattice_sl_smul .., fun {Y η} y o => by
      obtain ⟨U, near, int⟩ := y.around
      filter_upwards [fine_near (((nef_incidence kind).map₂ nH.1 continuous_sub).slow y) (η := (ℓ : ℝ)⁻¹ / 4) (by have := Bop.one_lt; positivity),
        Potential.fine_subset near, eventually_lattice big y j] with V ⟨t, (h : ∀ z ∈ V, ι z - H z ∈ _)⟩ sub same
      by_cases! small : ∀ z ∈ V, (ℓ : ℝ)⁻¹ / 2 ≤ ι z - H z
      · exact ⟨∅, by simp, by simp, .inl fun z i => show _ ≤ φ z + s * ι z - (φ z + s * H z + _) by nlinarith [small z i]⟩
      obtain ⟨z, i, l⟩ := small
      have tube (x) (k : x ∈ V) : x ∈ Shtuka.tube _ _ j := by
        obtain ⟨y, e⟩ := X.exists_point int (x := (1, x)) (sub k)
        obtain rfl : y.1.2 = x := congrArg Prod.snd e
        exact mem_tube (kind _ y.2.choose_spec.2.1) (Potential.powNeg_neg_log (inc y).ne' ▸ powNeg_lt_powNeg_iff.2 (by linarith [eq y, (h _ k).2, (h z i).1]))
      exact ⟨_, col.measurable _, col.null _, .inr fun x k => congrArg lab ((same x k z i (tube z i)).antisymm (same z i x k (tube x k)))⟩⟩
    (a := a.1) (by refine ge_point (c := c) ?_ (Submodule.mem_comap.1 h); simp)
  have this (b) : (⟨_, _, g b⟩ : X.part c) ∈ (X.cousin c).ge ((φ ·.1.2) + s • hodge Point.orders ![(ℓ ^ j : ℕ), 1] +
      (s * ((ℓ : ℝ)⁻¹ / 2)) • {y : X.Point | y.1 ∈ side lab j !b}.indicator 1) := ge_point (fun y => by
    have : s * H y.1.2 ≤ s * ι y.1.2 := by gcongr; linarith [eq y, Potential.log_nonpos_of_le_one ((incidence_le (j := j) 0).2 (term_le_one y.log_ne)).1]
    have : 0 ≤ s * ((ℓ : ℝ)⁻¹ / 2) := by positivity
    simp only [widen_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hodge_eq, indicator, side, mem_ofPred, Pi.one_apply]
    change _ + s * H y.1.2 + _ ≤ if _ then min (_ + s * ι y.1.2) _ else _
    by_cases k : y.1.1 ∈ lab (y.1.2.lattice j) <;> cases b <;> simp [k] <;> exact ⟨by linarith, by linarith⟩) (g b)
  exact (Subtype.ext e : ⟨_, _, g true⟩ + ⟨_, _, g false⟩ = a) ▸ add_mem (Submodule.mem_iSup_of_mem _ (this true)) (Submodule.mem_iSup_of_mem _ (this false))

theorem exists_cut : ∃ (Y : Lifting.Scheme (m + 1)) (γ : Y.Cut (ℓ ^ j)) (φ : Y.B →+* X.B), ∃ δ > 0, φ γ.ϖ = X.ring.pw δ ∧ (∀ s, φ s ∈ X.part c) ∧
    (∀ p t w, ∀ s ∈ γ.ideal p t w, φ s ∈ X.ge c fun y => low y.2 (.std _ (w ·)) + t * δ * (side lab j p).indicator 1 y) ∧
    ∀ e, ∃ u : X.Bˣ, u = φ (Y.mono e) ∧ u.1 ∈ X.ge c (low ·.2 (Poles.gap (e · ·))) ∧ u⁻¹.1 ∈ X.ge c (low ·.2 (-Poles.gap (e · ·))) := by
  obtain ⟨u, mem⟩ := X.exists_char c
  choose T t comm using fun e => exists_commute (u e)
  have d := c.union (countable_iUnion t)
  have sub {φ} : X.ge d φ ≤ X.ge c φ := ge_mono subset_union_left (by simp)
  have := Bop.one_lt
  obtain ⟨δ, pos, le⟩ := exists_pos_mul_lt (show 0 < (ℓ : ℝ)⁻¹ / 2 by positivity) ((ℓ ^ j : ℕ) * (m + 1 : ℕ))
  have inv (S) : (Bop.power K δ)⁻¹.1.On S := ⟨∅, by simp, by simp, fun g _ => by
    rw [Hom.map_graph, ← Bop.val_perm, ← Units.inv_eq_of_mul_eq_one_right (a := g • (Bop.power K δ)⁻¹.1) (by
      rw [← (Bop.on_power ∅ δ).fixed (g := g) nofun, ← smul_mul']; simp)]⟩
  have a := const_mem (X := X) (c := d) (Bop.on_power _ δ) (Bop.on_power ..) (.power δ)
  have b := const_mem (X := X) (c := d) (inv _) (inv _) (.power_inv δ)
  let ϖ : (X.part d)ˣ := ⟨⟨_, _, a⟩, ⟨_, _, b⟩, Subtype.ext (map_mul_eq_one _ (Subtype.ext (funext₂ fun _ _ => Units.mul_inv _))),
    Subtype.ext (map_mul_eq_one _ (Subtype.ext (funext₂ fun _ _ => Units.inv_mul _)))⟩
  let φ : (X.cousin d).Laurent (m + 1) →+* X.B := AddMonoidAlgebra.liftNCRingHom (X.part d).val.toRingHom u.toMonoidHom fun (a : X.part d) e =>
    (comm e.toAdd _ ((subset_iUnion ..).trans subset_union_right) _ _ _ a.2.choose_spec).symm
  have single (e a) : φ (.single e a) = a.1 * u e := by simp [φ]
  refine ⟨_, (X.sides d big kind col).cut X.isCone X.flat_mem pos.le le.le ϖ (ge_point (by simp) a) (ge_point (by simp) b)
    (fun s => Subtype.ext (X.commute_const (Bop.on_power ..) (Bop.on_power ..) s.1)), φ, δ, pos, (single ..).trans (by simp [ϖ]), fun s => ?_, fun p t w s h => ?_,
    fun e => ⟨⟨u (e · ·), u (-fun k i => (e k i : ℚ)), by simp [← u.map_add_eq_mul], by simp [← u.map_add_eq_mul]⟩, 
      ((single _ 1).trans (one_mul _)).symm, by exact mem _, by rw [← map_neg]; exact mem _⟩⟩
  · induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simpa using add_mem a b
    | single e a => exact single e a ▸ ⟨_, mul_mem_ge (sub a.2.choose_spec) (mem e)⟩
  exact CousinData.lift_le (M := (X.ge c _).comap φ.toAddMonoidHom.toRatLinearMap) (fun e a h => show φ (.single e a) ∈ X.ge c _ from
    single e a ▸ ge_point (by simp [hodge_eq, flat_eq, indicator]) (mul_mem_ge (sub h) (mem e))) h

end Region
end SteinbergForms.Filling.Stokes
