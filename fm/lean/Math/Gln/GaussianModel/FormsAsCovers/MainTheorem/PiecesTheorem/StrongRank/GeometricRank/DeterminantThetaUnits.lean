import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Factor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequenceAndBoundaryBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main
open Grand (Chain)
open Grand.Limit (Divisors)
open Infinity.True (IsBasic)

local notation "Cvx" => Grand.Limit.IsConvex

variable {P : Type} [Divisors P] {k : ℕ} {c : P → Chain k} {u : P → ℝ} {G : Given}

theorem exists_le_of {v w m : P → ℝ} (le : ∀ p, |w p| ≤ |u p| + |v p|) : (∃ t, ∀ p, |u p| ≤ t * m p) → (∃ t, ∀ p, |v p| ≤ t * m p) → ∃ t, ∀ p, |w p| ≤ t * m p
  | ⟨s, a⟩, ⟨t, b⟩ => ⟨s + t, fun p => by grw [le, a, b, add_mul]⟩

variable (c) in
def basics (m : P → ℝ) : Cone P where
  cone.carrier := {u | IsBasic c 0 u ∧ Cvx u ∧ ∃ t, ∀ p, |u p| ≤ t * m p}
  cone.zero_mem' := ⟨.zero, .zero, 0, by simp⟩
  cone.add_mem' a b := ⟨a.1.add b.1, a.2.1.add b.2.1, exists_le_of (fun _ => abs_add_le ..) a.2.2 b.2.2⟩
  cone.smul_mem' t _ a := ⟨a.1.smul t.2, a.2.1.const_mul t.2, a.2.2.elim fun s l => ⟨|t.1| * s, fun p => (abs_mul t.1 _).trans_le (by grw [l, mul_assoc])⟩⟩
  nef _ a := a.2.1
  sup _ _ a b := ⟨a.1.sup b.1, Divisors.sup_mem a.2.1 b.2.1, exists_le_of (fun _ => abs_max_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))) a.2.2 b.2.2⟩

def Cone.pull {Q : Type} [Divisors Q] (𝒞 : Cone P) {π : Q → P} (pulls : Summit.Exact.Pulls π) : Cone Q :=
  ⟨𝒞.1.map (.funLeft ℝ ℝ π), by rintro _ ⟨_, m, rfl⟩; exact pulls (𝒞.nef m), by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, 𝒞.sup a b, rfl⟩⟩

theorem basic_mono {b : P → Chain k} (h : IsBasic b 0 u) (each : ∀ f, ∃ g, ∀ p, (b p).G f = (c p).G g) : IsBasic c 0 u := by
  induction h with
  | unit f => exact (each f).elim fun g => (IsBasic.unit g).congr
  | line t => exact .line t
  | add _ _ a b => exact a.add b
  | smul z _ a => exact a.smul z
  | sup _ _ a b => exact a.sup b
  | limit v _ near a => exact .limit v a near

theorem basic_of_smul [NeZero k] (g : GL (Fin k) Grand.𝔸) (h : IsBasic (g • c ·) 0 u) : IsBasic c 0 u := basic_mono h fun f => (Cancel.exists_moved g f).imp fun _ e _ => e _

theorem basic_z [NeZero k] : IsBasic c 0 (c · |>.z) :=
  have anomaly : IsBasic c 0 fun p => -(c p).anomaly 2 := (IsBasic.unit _).congr fun p => (map_neg (c p).G _).symm
  ((anomaly.smul (t := (Real.log 2)⁻¹) (by positivity)).sup .zero).congr fun _ => by simp [Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (show 0 ≤ (Real.log 2)⁻¹ by positivity)]

theorem basic_mirror [NeZero k] : IsBasic c 0 (c · |>.mirror.z) := basic_mono basic_z fun _ => ⟨_, fun _ => Chain.mirror_G ..⟩

theorem basic_place {C : Choices G} {s u} (h : IsBasic (fun p => (Summit.Exact.scale s (C.pr p)).det) 0 u) : IsBasic (C.pr · |>.det) 0 u :=
  (Far.exists_scale (G := G) s).elim fun g e => basic_of_smul g (by simpa only [e] using h)

open Grand in
theorem gauge_moved [NeZero k] {o} {m : P → ℝ} (order : k < o) (m0 : 0 ≤ m) (gauge : ∀ f p, |(c p).G f| ≤ f.gauge o * m p) (g : GL (Fin k) 𝔸) :
    ∃ C ≥ 0, ∀ f p, |(g • c p).G f| ≤ f.gauge o * (C * m p) := by
  obtain ⟨⟨D, A, moved⟩, I, I0, int⟩ := And.intro (Test.LevelSeminormBound.of_unit g⁻¹⁻¹) (Test.norm_integral_le (ι := Fin k) (E := ℝ))
  let x := g⁻¹ • Chain.origin k; let y := g⁻¹ • Test.mirror (Chain.origin k)
  have := x.gauge_nonneg o; have := y.gauge_nonneg o
  refine ⟨|(D * A) ^ o| + x.gauge o + I * y.gauge o, by positivity, fun f p => ?_⟩
  have := f.gauge_nonneg o; have : 0 ≤ m p := m0 p
  replace int : |∫ x, f x| ≤ I * f.gauge o := (int f).trans (mul_le_mul_of_nonneg_left (f.gauge_mono (by simpa using order)) I0.le)
  grw [Chain.smul_G, abs_sub, abs_sub, abs_mul, abs_mul, gauge, gauge, gauge, (moved.gauge_le (Test.act_apply g⁻¹ f) o).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ‹_›),
    int, show |f 0| ≤ _ from f.norm_le_gauge o 0]
  exact le_of_eq (by ring)

structure IsMajor (C : Choices G) (m : C.T.P → ℝ) : Prop where
  basic : IsBasic (C.pr · |>.det) 0 m
  nonneg : 0 ≤ m
  le : ∃ t : ℝ, m ≤ t • (C.T.ballBase C.target.square.full).size
  moved (g : GL (Fin (Graph.base G.n)) Grand.𝔸) : ∃ t ≥ 0, ∀ f p, |(g • (C.pr p).det).G f| ≤ f.gauge C.o * (t * m p)

variable (G) in
theorem eventually_major : ∀ᶠ C : Choices G in choices G, ∃ m, IsMajor C m := by
  suffices ∀ᶠ C : Choices G in choices G, Graph.IsChains (C.pr · |>.det) → ∃ m, IsMajor C m from this.mono fun C k => k C.family.dets
  refine eventually_choices.2 fun X => .of_forall fun k => ?_
  by_cases chains : Graph.IsChains fun p => (X.T.place p).1.det; swap
  · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ => chains.elim
  obtain ⟨o, -, t, t0, size⟩ := (Total.eventually_isGauged X.target.square.full).exists
  obtain ⟨m, basic, m0, least, l, c, c0, bound⟩ := Summit.Exact.exists_least (υ := 0) chains o
  refine ((eventually_ge_atTop l).and (eventually_gt_atTop (Graph.base G.n))).mono fun o late => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ =>
    .of_forall fun _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ _ => ⟨c • m, basic.smul c0.le, smul_nonneg c0.le m0, ⟨c * t, fun p => ?_⟩,
      gauge_moved late.2 (smul_nonneg c0.le m0) fun f p => (bound f p).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (least p _ (mul_nonneg t0 ((X.T.isTame X.target.square.full).nonneg p)) (size · p)) c0.le).trans (mul_assoc ..).ge
  have : 0 ≤ m p := m0 p
  grw [f.gauge_mono late.1]; exact le_of_eq (by dsimp; ring)

theorem IsMajor.unit {C : Choices G} {m} (k : IsMajor C m) (φ) : ∃ t, ∀ p, |(C.pr p).det.G φ| ≤ t * m p :=
  (k.moved 1).elim fun t k => ⟨φ.gauge C.o * t, by simpa [mul_assoc] using k.2 φ⟩

theorem leg_le {m : P → ℝ} (h : ∀ φ, ∃ t, ∀ p, |(c p).G φ| ≤ t * m p) : ∃ t, ∀ p, |(c p).z| ≤ t * m p := (h (Chain.shrink 2 (Chain.origin _))).elim fun t l => ⟨t / Real.log 2, fun p => by
  rw [abs_of_nonneg (c p).z_nonneg, div_mul_eq_mul_div, Chain.z]; gcongr; exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (l p)⟩

theorem mem_basics {C : Choices G} {m u} (basic : IsBasic (C.pr · |>.det) 0 u) (le : ∃ t, ∀ p, |u p| ≤ t * m p) : u ∈ (basics (C.pr · |>.det) m).1 :=
  ⟨basic, basic.convex C.family.dets (zero_mem _), le⟩

variable (G) in
set_option maxHeartbeats 800000 in
theorem eventually_factor : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] {m} (_ : IsMajor C m) (Θ : Robustness.Polytopes.Thetas G.n) (s : ℚ) {P : Type} [Divisors P] {d} {X : Summit.Model P d} {π}
    (f : C.total.Hom X (· ∘ π)), letI pr p := C.pr (π p); ∀ z ∈ Choices.signs, Tests.Flat.IsUnits (pr · |>.chain) → Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp pr) →
      (Fibres.sharp pr).Nonempty → Nonempty (Factor X C.total pr (Fibres.weightOf C.N (z • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s) π (C.bandData.B s) C.fast
        (Θ.Q fun p => (C.pr p).chain) ((basics (C.pr · |>.det) m).pull (π := π) fun _ => f.isPull.convex)) := by
  filter_upwards [Far.Short.five G, Far.Short.points G] with C five sound _ m major Θ s P _ d X π f z sign units fading some
  obtain ⟨⟨short, -⟩, long, -⟩ := sound.1 ⟨z, sign⟩
  have place : Summit.Exact.Pulls (Summit.Exact.place (P := C.T.P) C.k (-s)) := Summit.Exact.pulls_place _
  have mid : Summit.Exact.Pulls fun p : C.T.P => (Summit.Exact.place C.k (-s) p, (0 : ℝ)) := fun _ k => place (convex_mid k)
  obtain ⟨g, moved⟩ := Far.exists_scale (G := G) (-s)
  obtain ⟨t, t0, gauge⟩ := major.moved g
  simp only [← moved] at gauge
  have eq := C.classes.class_params_eq.2.2.2 s; have m0 (p) : 0 ≤ m p := major.nonneg p
  obtain ⟨⟨M, band⟩, M', wall⟩ := And.intro C.classes.outer.own.le C.classes.far.base.le
  replace band (p) : |(-C.bandData.B s) p| ≤ |M| * t * m p := eq ▸ (band (Summit.Exact.place C.k (-s) p) _ (mul_nonneg t0 (m0 p)) (gauge · p)).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (le_abs_self M) (mul_nonneg t0 (m0 p)))
  have top := major.basic.smul (t := |M| * t) (by positivity)
  refine nonempty_factor short long (five.1 _) Θ s ⟨top.convex C.family.dets (zero_mem _), fun p => (max_le (neg_le_abs _ |>.trans_eq' (neg_neg _)) (abs_nonneg _)).trans (band p)⟩
    f sign units fading some ?_
  have mem {u} (basic le) : u ∘ π ∈ ((basics (C.pr · |>.det) m).pull (π := π) fun _ => f.isPull.convex).1 := ⟨u, mem_basics basic le, rfl⟩
  simp only [List.forall_mem_cons]
  exact ⟨mem (basic_place (mid.basic C.classes.far.base.basic)) ⟨M' * t, fun p => (wall (Summit.Exact.place C.k (-s) p, 0) _ (mul_nonneg t0 (m0 p)) (gauge · p)).trans (by simp [mul_assoc])⟩,
    mem (eq ▸ basic_place (place.basic C.classes.outer.own.basic)) ⟨_, band⟩, mem basic_z (leg_le major.unit),
    mem basic_mirror (leg_le fun φ => by simpa only [Chain.mirror_G] using major.unit _),
    mem top ⟨_, fun p => (abs_of_nonneg (mul_nonneg (by positivity) (m0 p))).le⟩, nofun⟩

end FormsAsCovers.Summit.Prime.Strong
