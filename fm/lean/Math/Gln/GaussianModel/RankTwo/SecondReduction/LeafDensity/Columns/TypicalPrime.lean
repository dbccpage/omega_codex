import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.LongBasisIndependence
import Gln.GaussianModel.RankTwo.Points.Levels.FixedColumn
import Gln.GaussianModel.RankTwo.Points.Grid.Action.Main

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter MeasureTheory Finset
open ValuedField hiding move
open Points.Levels (Made Shape)
open scoped MatrixGroups Topology Classical

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} (Λ : Planes.Levels W) (Y : Coordinate W) {α β : Type}
  [Fintype α] [Fintype β] {θ ε : ℝ}

structure Placed (c : α → Equiv.Perm Site) : Prop where
  pairwise : Pairwise fun a b => Disjoint (c a '' Y.sites) (c b '' Y.sites)
  off (a) : Disjoint Λ.sites (c a '' Y.sites)

variable (F) in
theorem near_total (c : α → _) (m : α → Member) (N) (p : 0 < θ) (e : 0 < ε) : ∀ᶠ u in 𝓝 m, ∀ l n v (z : Slope F → F.Pt) S, #S ≤ N →
    |total Λ l n θ v (fun k => plain F Y.toRules c u (z k)) S - total Λ l n θ v (fun k => plain F Y.toRules c m (z k)) S| ≤ ε := by
  obtain ⟨η, o, k⟩ := exists_pos_mul_lt e (θ * N * Fintype.card α)
  filter_upwards [eventually_all.2 fun a => ((continuous_apply a).tendsto m).eventually
    (Metric.equicontinuousAt_iff_right.1 (F.equicontinuous_value Y.toRules (m a)) η o)] with u h l n v z S s
  refine (abs_total_sub (ε := ∑ _ : α, η) p fun _ => (dist_finsetSup ..).trans (sum_le_sum fun a _ => by simpa [dist_comm] using (h a _).le)).trans ?_
  grw [s, ← k]; simp [mul_assoc]

variable {Λ Y} {c : α → Equiv.Perm Site} (h : Placed Λ Y c)
include h

theorem Placed.total_eq {c' : β → _} (k : Placed Λ Y c') (e : β ≃ α) (p : 0 < θ) (m l n v S) (z : Slope F → F.Pt) :
    total Λ l n θ v (fun k => plain F Y.toRules c m (z k)) S = total Λ l n θ v (fun k => plain F Y.toRules c' (m ∘ e) (z k)) S := by
  have := Y.countable.to_subtype; have := Λ.finite.to_subtype
  have key {c : β → _} (h : Placed Λ Y c) : Function.Injective (Sum.elim ((↑) : Λ.sites → _) fun x : β × Y.sites => c x.1 x.2) := by
    refine Subtype.val_injective.sumElim (fun ⟨a, s⟩ ⟨b, t⟩ e => ?_) fun s x => (h.off _).ne_of_mem s.2 ⟨_, x.2.2, rfl⟩
    obtain rfl : a = b := by_contra fun n => (h.pairwise n).ne_of_mem ⟨_, s.2, rfl⟩ ⟨_, t.2, rfl⟩ e
    simpa [Subtype.ext_iff] using e
  obtain ⟨g, f⟩ := Site.exists_perm (α := Λ.sites ⊕ β × Y.sites) fun a b =>
    ((key k).eq_iff (a := a) (b := b)).trans (key (c := (c <| e ·)) ⟨h.pairwise.comp_of_injective e.injective, fun _ => h.off _⟩).eq_iff.symm
  have fix {X : F.K.Sub Unit} (o : On Λ.sites X) : perm g X = X := On.fixed o fun s m => f (.inl ⟨s, m⟩)
  have move (a z m) : perm g (perm (c' a) (F.value Y.toRules z m)) = perm (c (e a)) (F.value Y.toRules z m) :=
    (perm_mul ..).symm.trans (On.congr (F.on_member ..) fun s m => f (.inr (a, ⟨s, m⟩)))
  replace move (z) : perm g (plain F Y.toRules c' (m ∘ e) z) = plain F Y.toRules c m z := by
    rw [plain, plain, ← univ_map_equiv_to_embedding e, sup_map]; simp [move, Function.comp_def]
  refine .trans ?_ (lenAt_perm p g ..)
  simp only [Hom.map_sup, fix (Grid.on_polys ..), fix (Grid.on_zeros ..), move]; rfl

variable [ValuedLimits] [HasCopies L] {Θ : Theta L} (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem Placed.typical_same [Points.Levels.Reciprocal Θ Y.toRules] (m : α → Member) (M n : ℕ+) {v} (hv : v ∈ Set.Icc 0 1) (K r) : ∀ᶠ F in typicalFar W, ∀ θ > 0,
    (F.slope.pow r fun y => total Λ (high F M) n θ v (onColumn (plain F Y.toRules c m) 1) (points K y)) =
      F.slope.pow r fun y => total Λ (low F M) n θ v (onRow (plain F Y.toRules c (Member.mirror ∘ m)) 1) (points K y) := by
  let D : Points.Levels.Block Y.toRules Λ ((Fin r ⊕ Fin K) × α) (Option (Fin r ⊕ Fin K)) Unit := ⟨(c ·.2), ⊤,
    (·.elim ⟨v, 0, le_rfl, hv.1, hv.2⟩ fun _ => ⟨1, (n : ℕ)⁻¹, by positivity, Nat.cast_inv_le_one _, le_rfl⟩), fun _ => (h.off _).symm, Class.top _, Class.top _⟩
  filter_upwards [D.typical_fixed (m ·.2) 1 (·.1.elim .inr fun k => .inl (slide (k.1 : Adele))) (·.elim (.inl 0) (·.elim .inr (.inl ·.1))) same
    (l := (M : ℕ)) (by simp)] with F k θ p
  refine Weight.congr_ae _ (k.mono fun y k => ?_) (bdd_total p ..) (bdd_total p ..)
  have := Points.Levels.Functions.Joint.len_van k ((Points.Levels.made_block ..).2.2 none).lat (fun _ => inf_le_right) (fun j =>
    ((Points.Levels.made_block ..).2.2 (some j)).sup ((Made.sigma fun a => (Points.Levels.made_block ..).1 (j, a)).map (Stable.sumMat α))) p.le univ
  have z (l) : (Λ.frame l).kernel Unit v 0 0 = (Λ.frame l).polys Unit v := inf_eq_left.2 fun x _ => by simpa using (Λ.frame l).jet_mem_polys .zero 0 x
  simp only [points, lifted, firsts, sampled, image_union_image, total_image, Grid.lenAt]
  change len _ _ = len _ _ at this
  convert this using 4
  all_goals try cases ‹Fin r ⊕ Fin K›
  all_goals simp [D, Grid.polys, Grid.zeros, Points.Levels.explicit, z, ← Stable.sup_eq_map_sum, onColumn, onRow, plain, Far.value, Points.far, Problem.ofPoint,
    show Points.Levels.shortLift = short from rfl]

variable (Q : Square Θ) [Q.Crossings] [Q.Pointwise] [Q.Taylor] [Q.HasMembers Y]
include Q

theorem Placed.typical_forget (m : α → Member) (M n K δ) : ∀ᶠ F in typicalFar W, ∀ θ > 0,
    letI u (g) := total Λ (low F M) n θ 1 (onRow (plain F Y.toRules c m) g) (firsts F K)
    Tendsto (fun R => ∫ g, u (g * ofInt δ) ∂boxLaw 0 R 1 - ∫ g, u g ∂boxLaw 0 R 1) atTop (𝓝 0) := by
  obtain ⟨f, f', e⟩ := exists_length_eq_sub_tests α (Fin K)
  let Z (j : Option (Fin K)) := j.elim ((Λ.frame M).polys Unit 1) fun j => (Λ.frame M).kernel Unit 1 j.1 (n : ℝ)⁻¹
  let γ (j : Fin K) : IntMat := .slide (j.1 : FldInt) * .fricke
  filter_upwards [typical_tendsto Y c m Z f γ Q same δ, typical_tendsto Y c m Z f' γ Q same δ] with F a b θ p
  replace e (g) : total Λ (low F M) n θ 1 (onRow (plain F Y.toRules c m) g) (firsts F K) =
      θ * (test θ f (block Y c m Z γ F fun _ => g) - test θ f' (block Y c m Z γ F fun _ => g)) := by
    refine .trans ?_ (e _ _ _ p (fun j => ⟨_, Grid.on_zeros F Λ (low F M) _ n, Class.finsetSup _ fun a _ =>
      On.mono (On.image (F.on_member ..) _) (h.off a).subset_compl_left⟩) fun j a b n => 
      On.indep (On.image (F.on_member ..) _) (On.image (F.on_member ..) _) (h.pairwise n))
    simp [firsts, sampled, total_image, onRow, plain, γ, Z, Grid.zeros, Grid.polys, mul_assoc]
  have i (f : Mat _ (Σ _ : Fin K, Unit)) {u : G → G} (k : Continuous u) (R) : Integrable (fun g => test θ f (block Y c m Z γ F fun _ => u g)) (boxLaw 0 R 1) :=
    (Bdd.of_le (fun _ => test_nonneg f _ p.le) fun _ => test_le_rk f _ p).integrable
      (continuous_test f p ((continuous_block ..).comp k)).aestronglyMeasurable
  convert ((a θ p).sub (b θ p)).const_mul θ using 2 with R
  · simp only [e, integral_const_mul, integral_sub (i f continuous_id' R) (i f' continuous_id' R),
      integral_sub (i f (continuous_mul_const _) R) (i f' (continuous_mul_const _) R)]; ring
  simp

variable [Points.Levels.Reciprocal Θ Y.toRules]

theorem Placed.typical : ∀ᶠ F in typicalFar W, ∀ [Far.Principal F] m, Mirrors Λ (plain F Y.toRules c m) (plain F Y.toRules c (Member.mirror ∘ m)) := by
  obtain ⟨D, d⟩ := exists_dense_members
  replace d := DenseRange.piMap fun _ : α => d
  have a (m : α → ℕ) (M n) (v : ℚ) (K r) (hv : (v : ℝ) ∈ Set.Icc 0 1) := h.typical_same same (D ∘ m) M n hv K r
  have b (m : α → ℕ) := h.typical_forget same Q (D ∘ m)
  simp only [← eventually_countable_forall] at a b
  filter_upwards [a, b] with F a b _ m
  refine ⟨fun M n v K r B hv θ p => ?_, fun M n K δ θ p => ?_⟩
  · have k (l) (z : Slope F → F.Pt) : Continuous fun m => F.slope.pow r fun y => total Λ l n θ v (fun k => plain F Y.toRules c m (z k)) (points K y) :=
      Metric.continuous_iff'.2 fun m ε e => (near_total F Λ Y c m (r + K) p (half_pos e)).mono fun u h =>
        (Weight.abs_sub_le_const _ fun y => h _ _ _ _ _ (card_points y)).trans_lt (half_lt_self e)
    have mirror : Continuous Member.mirror := continuous_induced_rng.2 <|
      (show Continuous fun x : G × (Fin 2 → Leg) => (x.1, fun i : Fin 2 => x.2 i.rev) by fun_prop).comp (continuous_induced_dom (f := fun m : Member => (m.g, m.leg)))
    have := congrFun (d.equalizer (k _ _) ((k _ _).comp (.piMap fun _ => mirror)) (funext fun m => a m M n v K r hv θ p)) fun a => m a * .translate B
    unfold onColumn onRow
    simpa [plain, show Member.mirror (.translate B) = .translate B from rfl, ← Far.value_translate, Far.translate.eq_unfold, mul_assoc] using this
  refine d.induction_on (Member.mirror ∘ m) (Equicontinuous.isClosed_setOfPred_tendsto (fun m => Metric.equicontinuousAt_iff_right.2 fun ε e => ?_) continuous_const)
    fun m => b m M n K δ θ p
  filter_upwards [near_total F Λ Y c m K p (show 0 < ε / 3 by positivity)] with u l R
  let U (m g) := total Λ (low F M) n θ 1 (onRow (plain F Y.toRules c m) g) (firsts F K)
  have k {f : G → G} (k : Continuous f) : |∫ g, U u (f g) ∂boxLaw 0 R 1 - ∫ g, U m (f g) ∂boxLaw 0 R 1| ≤ ε / 3 := by
    have i (m) : Integrable (fun g => U m (f g)) (boxLaw 0 R 1) := (bdd_total p ..).integrable ((continuous_total (.plain ..) p).comp k).aestronglyMeasurable
    rw [← integral_sub (i u) (i m)]
    exact (norm_integral_le_of_norm_le_const (f := fun g => U u (f g) - U m (f g)) (.of_forall fun _ => l _ _ _ _ _ card_firsts)).trans
      (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have x := abs_le.1 (k continuous_id'); have y := abs_le.1 (k (continuous_mul_const (ofInt δ)))
  exact abs_lt.2 ⟨by linarith [x.1, y.2], by linarith [x.2, y.1]⟩

omit h in
variable (Λ Y) in
theorem typical_mirrors : ∀ᶠ F in typicalFar W, ∀ [Far.Principal F] {α : Type} [Fintype α] {c : α → _}, Placed Λ Y c → ∀ m,
    Mirrors Λ (plain F Y.toRules c m) (plain F Y.toRules c (Member.mirror ∘ m)) := by
  choose c k o using fun n => exists_copies (Fin n) Set.countable_empty Y.countable Λ.finite.countable (by simp)
  replace k (n) : Placed Λ Y (c n) := ⟨(k n).pairwise, o n⟩
  filter_upwards [eventually_countable_forall.2 fun n => (k n).typical same Q] with F a _ α _ c' h m
  have e {θ} := h.total_eq (F := F) (θ := θ) (k _) (Fintype.equivFin α).symm
  obtain ⟨a, b⟩ := a _ (m ∘ (Fintype.equivFin α).symm)
  refine ⟨fun M n v K r B hv θ p => ?_, fun M n K δ θ p => ?_⟩
  · unfold onColumn onRow; simp only [e p]; exact a M n v K r B hv θ p
  · unfold onRow; simp only [e p]; exact b M n K δ θ p

end RankTwoForms.Integers.Dense.Columns
