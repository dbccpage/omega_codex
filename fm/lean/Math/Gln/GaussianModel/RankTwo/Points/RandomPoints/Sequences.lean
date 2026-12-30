import Gln.GaussianModel.RankTwo.Points.RandomPoints.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Definable
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReductionDistance

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory ValuedField
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Rules W) {X : Type} {θ : ℝ}

theorem eventually_near_member (m : Member) {h : ℝ} (k : 0 < h) : ∀ᶠ u in 𝓝 m, ∀ P : Problem, Near h (m.problem P) (u.problem P) := by
  have c : Continuous fun u : Member => (u.g, u.leg) := continuous_induced_dom
  have t i := ((((continuous_apply i).comp c.snd).tendsto m).div_const' (m.leg i)).norm'.eventually_le_const (u := h) (by simpa)
  filter_upwards [t 0, t 1, ((continuous_move.comp (c.fst.mul_const m.g⁻¹)).tendsto m).eventually_le_const (u := h) (by simpa)] with u a b g P
  convert Near.close (P := m.problem P) a b g
  simp [Member.problem, ← mul_assoc]

theorem exists_dense_members : ∃ D : ℕ → Member, DenseRange D :=
  have : SecondCountableTopology Member := TopologicalSpace.secondCountableTopology_induced ..
  TopologicalSpace.exists_dense_seq _

def gapAt (m : Member) (θ : ℝ) (p : RayPrime) (v : L.Place) (z z' : G × Qbar) : ℝ :=
  (testAt (power W p 1) v).dist θ (Y.member (far p z) m) (Y.member (far p z') m)

theorem gapAt_mem {m p v z z'} : gapAt Y m θ p v z z' ∈ Set.Icc 0 1 := ⟨testAt_dist_nonneg .., (testAt_dist_le ..).trans (Y.dist_le_one ..)⟩

omit [Sheaves L] [Places L] in
theorem member_fromLine {m : Member} {p : RayPrime} (l : m.scale 1 ≤ m.scale 0 * p) (B z) : Y.member (far p (fromLine p B z)) m = Y.member ⟨B, p.leg, 1, z⟩ m :=
  Y.val_eq (near_fromLine l B z)

namespace Far
variable (F : Far W) {P Q : F.I → Problem} {m u : Member} {z z' : F.Pt}

theorem isLim_member (P : F.I → X → Problem) (m) : F.limit.IsLim fun x : F.I → X => F.member Y (fun i => P i (x i)) m :=
  ⟨fun i x => Y.member (P i x) m, _, Y.countable, fun _ _ => Y.on _, rfl⟩

theorem definable_value (m) : F.limit.Definable (F.value Y · m) := (F.isLim_member Y (fun i => far (F.p i)) m).definable

theorem definable_value_pi {α : Type} (k : α) (m) : F.limit.Definable fun z : F.I → α → G × Qbar => F.value Y (z · k) m :=
  (F.definable_value Y m).comp fun _ (z : α → _) => z k

theorem dist_member_le {ε : ℝ} (e : 0 ≤ ε) (n : ∀ᶠ i in F.𝒰, Near (ε ^ 2 / Y.C) (m.problem (P i)) (u.problem (Q i))) : dist (F.member Y P m) (F.member Y Q u) ≤ ε :=
  F.limit.dist_lim_le (n.mono fun _ n => le_of_sq_le_sq ((Y.dist_near n).trans_eq (mul_div_cancel₀ _ Y.C_pos.ne')) e)

theorem equicontinuous_value : Equicontinuous (F.value Y) := fun m => Metric.equicontinuousAt_iff_right.2 fun ε e =>
  (eventually_near_member m (div_pos (pow_pos (half_pos e) 2) Y.C_pos)).mono fun _ n _ =>
    (F.dist_member_le Y (half_pos e).le (.of_forall fun _ => n _)).trans_lt (half_lt_self e)

theorem continuous_value (z) : Continuous (F.value Y z) := (F.equicontinuous_value Y).continuous z

def translate (g : G) (z : F.Pt) : F.Pt := fun i => (g * (z i).1, (z i).2)

@[simp] theorem translate_one (z) : F.translate 1 z = z := funext fun _ => by simp [translate]

theorem value_translate (g z m) : F.value Y (F.translate g z) m = F.value Y z (m * .translate g) := by
  simp [value, member, Rules.member, Member.problem, translate, mul_assoc]

theorem value_eq_of_near (n : ∀ m : Member, ∀ h > 0, ∀ᶠ i in F.𝒰, Near h (m.problem (far (F.p i) (z i))) (m.problem (far (F.p i) (z' i)))) :
    F.value Y z = F.value Y z' :=
  funext fun m => eq_of_forall_dist_le fun _ e => F.dist_member_le Y e.le (n m _ (div_pos (pow_pos e 2) Y.C_pos))

theorem value_fromLine (B : F.I → G) (z : F.I → Qbar) : (F.value Y fun i => fromLine (F.p i) (B i) (z i)) = F.member Y fun i => ⟨B i, (F.p i).leg, 1, z i⟩ :=
  funext fun m => eq_of_forall_dist_le fun _ e => F.dist_member_le Y e.le <| ((F.tendsto_real.const_mul_atTop (m.pos 0)).eventually_ge_atTop _).mono fun _ l =>
    (near_fromLine l ..).mono (div_pos (pow_pos e 2) Y.C_pos).le

theorem plane_congr (h : ∀ᶠ i in F.𝒰, ((z i).1 : Lattices.Lat) = (z' i).1) : F.plane z = F.plane z' := congrArg lim (map_congr h)

abbrev data (z : F.Pt) : Lattices.Lat × (Member → F.K.Sub Unit) := (F.plane z, F.value Y z)

theorem data_eq_of_tendsto (t : Tendsto (fun i => (z' i).1 * (z i).1⁻¹) F.𝒰 (𝓝 1)) (e : ∀ i, (z i).2 = (z' i).2) : F.data Y z = F.data Y z' := by
  refine Prod.ext (congrArg Classical.epsilon (funext fun Λ => propext ⟨fun h => ?_, fun h => ?_⟩)) (F.value_eq_of_near Y fun m h k => ?_)
  · exact show Tendsto .. by simpa using t.smul (show Tendsto .. from h)
  · exact show Tendsto .. by simpa using t.inv.smul (show Tendsto .. from h)
  filter_upwards [((continuous_move.tendsto _).comp ((t.const_mul m.g).mul_const m.g⁻¹)).eventually_le_const (u := h) (by simpa)] with i l
  simpa [Member.problem, mul_assoc, e] using (Near.of_move (P := m.problem (far (F.p i) (z i))) _).mono l

end Far

theorem typical_value_eq (μ : RayPrime → Weight X) (z z' : RayPrime → L.Place → X → G × Qbar)
    (h : ∀ m, ∀ θ > 0, ∀ᶠ F in typicalFar W, Tendsto (fun i => μ (F.p i) fun x => gapAt Y m θ (F.p i) (F.v i) (z (F.p i) (F.v i) x) (z' (F.p i) (F.v i) x)) F.𝒰 (𝓝 0)) :
    ∀ᶠ F in typicalFar W, ∀ w, Weight.IsLimit F.𝒰 (fun i => μ (F.p i)) w →
      ∀ᶠ x in w.ae, F.value Y (fun i => z (F.p i) (F.v i) (x i)) = F.value Y fun i => z' (F.p i) (F.v i) (x i) := by
  obtain ⟨D, d⟩ := exists_dense_members
  filter_upwards [eventually_countable_forall.2 fun a : ℕ × ℕ => h (D a.1) _ a.2.cast_add_one_pos] with F h w l
  refine (l.ae_forall (p := fun (a : (ℕ × ℕ) × ℕ) x => ∀ᶠ i in F.𝒰,
    gapAt Y (D a.1.1) (a.1.2 + 1) (F.p i) (F.v i) (z (F.p i) (F.v i) (x i)) (z' (F.p i) (F.v i) (x i)) ≤ 1 / (a.2 + 1)) (fun a => ?_) fun a => ?_).mono fun x k => ?_
  · exact Loeb.measurableSet F.𝒰 fun i x => gapAt Y _ _ (F.p i) (F.v i) (z (F.p i) (F.v i) x) (z' (F.p i) (F.v i) x) ≤ _
  · refine (l.ae_iff (p := fun i x => gapAt Y _ _ (F.p i) (F.v i) (z (F.p i) (F.v i) x) (z' (F.p i) (F.v i) x) ≤ _)).2 ?_
    simp only [not_le]
    exact squeeze_zero (by simp) (fun i => Weight.prob_gt_le _ (fun _ => (gapAt_mem Y).1) Nat.one_div_pos_of_nat (.of_mem fun _ => gapAt_mem Y))
      (zero_div (1 / (a.2 + 1) : ℝ) ▸ (h a.1).div_const _)
  refine d.equalizer (F.continuous_value Y _) (F.continuous_value Y _) (funext fun n => F.limit.lim_eq_iff.2 fun θ _ => (tendsto_zero_iff_le (by simp)).2 fun ε e => ?_)
  obtain ⟨N, small⟩ := exists_nat_one_div_lt e
  exact (k ((n, ⌊θ⌋₊), N)).mono fun i k => (monotone_testAt_dist _ _ _ _ (Nat.lt_floor_add_one θ).le).trans (k.trans small.le)

end RankTwoForms.Points
