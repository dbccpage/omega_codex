import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.TranslateMeans
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.RegularForms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Graded.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {out : I → O} {y : O → Roots Cl}

variable (K 𝒰 Γ out y) in
structure Tower where
  scene : Scene K 𝒰 Γ
  stages : Stages n K 𝒰 (G × Shtuka Cl n) (SL(n, ℚ_[ℓ]) × (Fin 2 → Fin n → ℝ))
  eq : stages.toRegularFormGerms = scene.regulars
  unit_eq : stages.unit = 1
  mem_disc (i) : Roots.up (y (out i)) ∈ scene.disc i
  disc_subset {r : O → ℝ} : (∀ o, 0 < r o) → ∀ᶠ i in 𝒰, scene.disc i ⊆ Metric.ball (Roots.up (y (out i))) (r (out i))
  near {N} : N ∈ scene.near → ∃ (U : O → Set G) (r : O → ℝ), (∀ o, U o ∈ 𝓝 1 ∧ 0 < r o) ∧
    ∀ᶠ i in 𝒰, ∀ x z : G × Shtuka Cl n, x.1⁻¹ * z.1 ∈ U (out i) ∧ dist x.2.entry z.2.entry < r (out i) → (i, x, z) ∈ N
  height_smul (b r l) : stages.height (b, r) (.single (b • l) 1) = stages.height (1, r) (.single l 1)
  height_coord (r k j) : stages.height (1, r) (.single (.coord k j) 1) = r k j
  bounded (v) : ∃ R < 1, ∀ᶠ i in 𝒰, ∀ j, ‖(stages.pt v i j).2.entry‖ ≤ R
  incidence (j u) : Tendsto (fun i => ‖(stages.point (1, 0) u i).2.incidence j‖) 𝒰 (𝓝 1)

structure Tower.Twigs (Z : Tower K 𝒰 Γ out y) extends Z.stages.Twigs where
  alike_shift (g : G × SL(n, ℚ_[ℓ])) (b r) : Alike (b, r) (g.2 * b, r) fun _ => shift g
  alike_step (W : Walk O Γ) {g : I → G} (v) : (∀ i, g i ∈ W.steps (out i)) → Alike v v fun i => W.step (g i)

abbrev shifts (g : G × SL(n, ℚ_[ℓ])) (x : I → G × Shtuka Cl n) (i : I) := shift g (x i)

namespace Tower
variable (Z : Tower K 𝒰 Γ out y) (V : ValuedPow 𝒰 1 K) [IsScaled V] {D : Divisor n} {a : I → G × Shtuka Cl n → Bop K}

theorem pts_eq : Z.stages.pts = points 𝒰 Z.scene.disc := congrArg RegularFormGerms.pts Z.eq
theorem ord_eq : Z.stages.ord = limOrd 𝒰 := congrArg RegularFormGerms.ord Z.eq
theorem metric_eq : Z.stages.metric = limMetric 𝒰 := congrArg RegularFormGerms.metric Z.eq
theorem gauss_eq : Z.stages.gauss = (1, 0) := congrArg RegularFormGerms.gauss Z.eq
theorem regular_eq : Z.stages.regular = Z.scene.regular := congrArg RegularFormGerms.regular Z.eq

theorem mem_proper {s} : s ∈ Z.stages.proper ↔ ∃ W : Set (Wall n), W.Countable ∧ ∀ x, Proper 𝒰 Z.scene.disc x → Avoids 𝒰 W x → x ∈ s := by
  refine ⟨fun h => ?_, fun ⟨W, c, h⟩ => ?_⟩
  · obtain ⟨S, l, c, h⟩ := mem_countableGenerate_iff.1 h
    have := c.to_subtype
    choose W e using fun s : S => Z.pts_eq ▸ l s.2
    exact ⟨_, Set.countable_iUnion fun s => (W s).countable_toSet.union (Set.countable_range (Function.uncurry Wall.coord)), fun x p a =>
      h fun s m => (e ⟨s, m⟩).le ⟨p, fun l k => a l (Set.mem_iUnion.2 ⟨_, k⟩)⟩⟩
  · filter_upwards [Z.pts_eq ▸ Z.stages.pts_mem ∅, (eventually_countable_ball c).2 fun l _ => Z.pts_eq ▸ Z.stages.pts_mem {l}] with x p a
    exact h x p.1 fun l m => (a l m).2 l (by simp)

theorem proper {W : Set (Wall n)} (c : W.Countable) : ∀ᶠ x in Z.stages.large V, Proper 𝒰 Z.scene.disc x ∧ Avoids 𝒰 W x :=
  mem_inf_of_left (Z.mem_proper.2 ⟨W, c, fun _ => .intro⟩)

theorem shift_pts (g W) : ∃ W', ∀ x ∈ Z.stages.pts W', shifts g x ∈ Z.stages.pts W := by
  refine ⟨((W.finite_toSet.union (Set.finite_range (Function.uncurry Wall.coord))).image (g.2 • ·)).toFinset, ?_⟩
  rw [pts_eq]
  exact fun x m => ⟨m.1.shift g, (Z.scene.based.avoids_shift m.1 m.2 g).mono fun l m => .inl (by rw [Set.Finite.coe_toFinset]; exact ⟨l, m, rfl⟩)⟩

theorem shift_mem (h : a ∈ Z.stages.regular D) (g) : (fun i => a i ∘ shift g) ∈ Z.stages.regular (D.mapDomain (g.2 • ·)) := by
  rw [regular_eq] at h ⊢; exact Scene.shift_mem h g

theorem weight_eq (v x D) : Z.stages.weight v x D = D.sum fun l c => c * (limOrd 𝒰 x l + limMetric 𝒰 v l.side x) := by
  rw [RegularFormGerms.weight, ord_eq, metric_eq]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E h k => rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), ← h, ← k]; simp; ring
  | single l c => simp [-Fin.sum_univ_two, Pi.single_apply, mul_add]

def regular (D : Divisor n) : Set (I → G × Shtuka Cl n → Bop K) := {a | ∃ g : Equiv.Perm Site, ∃ b ∈ Z.stages.regular D, g • b = a}

namespace Twigs
variable {Z} (T : Z.Twigs)

theorem moves (g : G × SL(n, ℚ_[ℓ])) (b r) : T.Moves (b, r) (g.2 * b, r) fun _ => shift g := ⟨T.alike_shift g b r, Z.shift_pts g⟩

include T in
theorem tendsto_shifts (g) : Tendsto (shifts g) (Z.stages.large V) (Z.stages.large V) := by
  have t : Tendsto (shifts g) Z.stages.proper Z.stages.proper := le_countableGenerate_iff_of_countableInterFilter.2 <| Set.range_subset_iff.2 fun W =>
    let ⟨W, h⟩ := Z.shift_pts g W; mem_map.2 (mem_of_superset (Z.stages.pts_mem W) h)
  refine tendsto_inf.2 ⟨t.mono_left inf_le_left, le_countableGenerate_iff_of_countableInterFilter.2 (Set.image_subset_iff.2 fun p ⟨m, d, l⟩ => ?_)⟩
  refine Z.stages.unit_large V (p := fun i => p i ∘ shift g) ⟨Z.shift_mem m g, t.eventually d, fun (b, r) => ?_⟩
  rw [Stages.lenIn_value _ V _ (Z.stages.fine (Z.shift_mem m g)), ← mul_inv_cancel_left g.2 b]
  exact ((T.moves g _ r).mean_eq V m 0 1).trans ((Stages.lenIn_value _ V _ (Z.stages.fine m) ..).symm.trans (l _))

include T in
theorem isForm_shift {f} (h : Z.stages.IsForm V D f) (g) : Z.stages.IsForm V (D.mapDomain (g.2 • ·)) (f ∘ shifts g) :=
  let ⟨⟨S, s, o⟩, τ, _, m, e⟩ := h; ⟨⟨S, s, fun _ => o _⟩, τ, _, Z.shift_mem m g, e.comp_tendsto (T.tendsto_shifts V g)⟩

theorem lattice_le {v w} {c : ℝ} (h : ∀ᶠ x in (Z.stages.mean w).ae, Z.stages.weight v x D ≤ Z.stages.height w D + c) :
    ((T.all V).list v).lattice D ≤ twist (-c) (((T.all V).vertex w).lattice D) := by
  obtain ⟨u, h⟩ := (eventually_map.1 ((Weight.ae_map ..).ge h)).exists
  have e (j) : Z.stages.weight v (Z.stages.point w j) D =
      D.sum fun l c => c * ⨆ i, v.2 l.side i - Z.stages.height w (.single (v.1 • .coord l.side i) 1) + Z.stages.height w (.single l 1) := by
    simp only [← Z.stages.height_eq w j, weight_eq]
    congr! 3 with l
    rw [limMetric, add_ciSup (Finite.bddAbove_range _)]; congr! 2; simp [Wall.coord]; ring_nf
  rw [Frames.Vertex.twist_lattice, Source.frame_eq, Source.lattice_eq]
  exact le_inf ((Z.stages.toJets V).lattice_le v D) (act_le_iff.1 ((Z.stages.jet_le V v (fun j => ((e j).trans (e u).symm).trans_le h) D).trans
    (ball_le_ball (by dsimp only; linarith))))

theorem apartment (b) : Frames.Apartment (fun r => (T.all V).vertex (b, r)) fun k i => b • .coord k i :=
  ⟨fun _ _ => rfl, fun _ _ _ => by simp only [metric_eq, ord_eq, limMetric], fun _ _ _ => (Z.height_smul ..).trans (Z.height_coord ..), T.lattice_le V⟩

variable [n.AtLeastTwo]

abbrev fibre : Fibre n V.K where
  toFrames := (T.all V).frames
  gauss := (T.all V).vertex (1, 0)
  gauss_metric := congr($Z.metric_eq _).trans limMetric_gauss
  gauss_height := Z.height_coord 0
  gauss_lattice D := by rw [Source.frame_eq, ← Z.gauss_eq]; exact (Source.lattice_eq ..).trans ((T.all V).gauss_lattice D)
  graded := by simpa only [one_smul] using (T.apartment V 1).graded 0
  sections := Source.localise_sections _ (T.sections V _)
  limit := Source.localise_saturated _ (T.limits V _) (T.units V _)

abbrev toric : (T.fibre V).Toric G where
  size := sideSize Z.scene.slope
  size_pos k := by unfold sideSize; split; exacts [one_pos, Z.scene.based.pos]
  ord_smul {l _ _} s e := (Z.proper V (Set.countable_singleton l)).mono fun _ h => by simpa only [ord_eq] using Z.scene.based.ord_smul h.1 h.2 rfl s e
  ord_add {l l' l''} s s' e := (Z.proper V (W := {l, l', l''}) (by simp)).mono fun _ h => by
    simpa only [ord_eq] using Z.scene.based.ord_add h.1 h.2 (by simp) (by simp) (by simp) s s' e
  vertex b r := (T.all V).vertex (b, r)
  metric_eq _ _ _ _ := by simp only [metric_eq, ord_eq, limMetric]
  height_eq b r k i := (Z.height_smul ..).trans (Z.height_coord ..)
  vertex_zero := rfl
  graded b := (T.apartment V b).graded
  sections _ _ := Source.localise_sections _ (T.sections V _)
  limit _ _ := Source.localise_saturated _ (T.limits V _) (T.units V _)
  lattice_le := T.lattice_le V
  concave b := (T.apartment V b).concave
  move := shifts
  move_one := by ext1; simp [funext_iff, shifts]
  move_mul _ _ _ := funext fun _ => shift_mul ..
  tendsto_move := T.tendsto_shifts V
  ord_move g l := (Z.proper V ((Set.countable_range fun j : Fin n => g.2 • Wall.coord l.side j).insert (g.2 • l))).mono fun _ h => by
    simpa only [ord_eq, metric_eq] using Z.scene.based.ord_shift h.1 h.2 (.inl rfl) fun j => .inr ⟨j, rfl⟩
  move_mem := fun g ⟨⟨S, s, o⟩, _, u, _, m, e⟩ => ⟨⟨S, s, fun _ => o _⟩, _, ⟨T.isForm_shift V u.mem g, (T.tendsto_shifts V g).eventually u.unit⟩, _,
    T.isForm_shift V m g, e.comp_tendsto (T.tendsto_shifts V g)⟩
  length_move := fun {_ f} g b r s t ⟨_, _, u, _, ⟨_, τ, a, m, k⟩, e⟩ => by
    have : ∀ᶠ x in Z.stages.large V, (f x).lattice = ((τ • limFun V a) x).lattice := by filter_upwards [u.lattice_eq e, k] with _ e k using e.trans (congrArg _ k)
    rw [((T.all V).list _).length_eq_of_lattice this, ((T.all V).list _).length_eq_of_lattice (a := f ∘ shifts g) (b := τ • (limFun V a ∘ shifts g))
      ((T.tendsto_shifts V g).eventually this), Frames.List.length_perm, Frames.List.length_perm]
    exact (T.moves g b r).mean_eq V m s t

theorem mem_units {g : Equiv.Perm Site} (h : a ∈ Z.stages.regular 0) : ((T.fibre V).gauss.length 0 1 (limFun V (g • a)) = 1 ∧
    ∃ W : Set (Wall n), W.Countable ∧ ∀ x, Proper 𝒰 Z.scene.disc x → Avoids 𝒰 W x → ‖limFun V (g • a) x‖ ≤ 1) ↔ a ∈ Z.stages.units V := by
  have e := Z.stages.lenIn_value V (1, 0) (Z.stages.fine h) 0 1
  simp only [limFun_perm, (T.fibre V).gauss.length_perm, Pi.smul_apply, Bop.norm_perm, ← Bop.deep_zero_iff]
  exact ⟨fun ⟨l, b⟩ => ⟨h, Z.mem_proper.2 b, Z.stages.lenIn_unit V h (Z.mem_proper.2 b) (e.trans l)⟩, fun u => ⟨e.symm.trans (u.2.2 _), Z.mem_proper.1 u.2.1⟩⟩

def filled : Filled Γ V out y where
  toFibre := T.fibre V
  toric := T.toric V
  unit_eq := Z.unit_eq
  dim_eq _ := by simp [Stages.dim, Z.unit_eq]
  size_zero := rfl
  size_one := by simpa [sideSize] using Z.scene.based.size (.of_forall Z.mem_disc)
  disc := Z.scene.disc
  mem_disc := Z.mem_disc
  disc_subset := Z.disc_subset
  pt := .refl _
  pt_move _ _ _ := rfl
  tendsto_ord p a := by simpa only [ord_eq, Equiv.refl_apply] using Z.scene.based.tendsto_ord p a rfl
  incidence j := Z.stages.ae_mean _ (Z.incidence j)
  mean_eq b r := ⟨fun i => (Z.stages.mass (b, r) i).map (Z.stages.pt _ i), inferInstance, fun t B =>
    Weight.tendsto_ultralimit₃ (Z.stages.mass _) (fun j => t (Z.stages.point _ j)) (B.comp _)⟩
  regular := Z.regular
  regular_mem := fun ⟨g, a, m, e⟩ => by rw [← e, limFun_perm]; exact Forms.isFraction (Y := Z.stages.forms V) ((Z.stages.isForm V m).perm g)
  regular_limited := fun ⟨g, _, m, e⟩ => let ⟨W, h⟩ := (Scene.plain (Z.regular_eq ▸ m)).limited.exists
    ⟨(W.finite_toSet.union (Set.finite_range (Function.uncurry Wall.coord))).toFinset, fun x p q => e ▸ (h x ⟨p, by rwa [Set.Finite.coe_toFinset] at q⟩).perm g⟩
  regular_near := by
    rintro D _ ⟨g, a, m, rfl⟩
    replace m := Scene.plain (Z.regular_eq ▸ m)
    obtain ⟨N, k, h⟩ := m.near
    obtain ⟨⟨W, h, l⟩, U, r, p, k⟩ := And.intro (h.and m.limited).exists (Z.near k)
    refine ⟨(W.finite_toSet.union (Set.finite_range (Function.uncurry Wall.coord))).toFinset, U, r, p, fun x z p q p' q' γ m e => ?_⟩
    rw [Set.Finite.coe_toFinset] at q q'
    have := limitBoundedOperator_of_null V (h x ⟨p, q⟩ z ⟨p', q'⟩ γ m (by filter_upwards [k, e] with _ k using k (_, _) _))
    rw [limFun_perm]
    exact congrArg (g • ·) (sub_eq_zero.1 ((limitBoundedOperator_sub V (l z ⟨p', q'⟩) (l x ⟨p, q⟩)).symm.trans this))
  units := _
  mem_units := Set.mem_ofPred
  mem_large {s} := by
    constructor
    · rintro ⟨s, p, t, u, rfl⟩
      obtain ⟨⟨W, c, p⟩, S, l, k, u⟩ := And.intro (Z.mem_proper.1 p) (mem_countableGenerate_iff.1 u)
      have := k.to_subtype
      choose a m e using fun s : S => l s.2
      exact ⟨W, .range fun s => (1 : Equiv.Perm Site) • a s, c, Set.countable_range _, Set.range_subset_iff.2 fun s =>
        ⟨⟨1, _, (m s).1, rfl⟩, (T.mem_units V (m s).1).2 (m s)⟩, fun x b w h => ⟨p x b w, u fun s k => (e ⟨s, k⟩).le (by simpa using h _ ⟨⟨s, k⟩, rfl⟩)⟩⟩
    · rintro ⟨W, P, c, k, u, h⟩
      refine (Z.proper V c).mp (((eventually_countable_ball k).2 fun p k => ?_).mono fun x u p => h x p.1 p.2 u)
      obtain ⟨⟨g, a, m, rfl⟩, u⟩ := u k
      exact (Z.stages.unit_large V ((T.mem_units V m).1 u)).mono fun _ e => by simp [limFun_perm, e]
  fraction {D f} h := by
    obtain ⟨g, o⟩ := (T.all V).exists_off Z.stages.countable h
    obtain ⟨P, u, x, Q, m, z, e⟩ := Source.exists_fraction (T.ore V) Z.stages.countable (Forms.IsFraction.perm h g) o
    obtain ⟨⟨p, k, -, i, d⟩, q, m, -, j⟩ := And.intro (T.exists_rep V (u.integral ((T.source V).list (1, 0))) Z.stages.countable le_rfl x)
      (Stages.IsForm.exists_rep m Z.stages.countable le_rfl z)
    obtain ⟨w, U, s⟩ := T.exists_unit V (A := Unit) (fun _ => k) fun _ => d
    obtain ⟨s, F, r⟩ := s ()
    replace r := (i.mul .rfl).trans (r.filter_mono inf_le_left)
    refine ⟨_, ⟨⟨g⁻¹, s, T.mem F, rfl⟩, ?_, Z.mem_proper.1 ((T.deep_limFun V F).mono (q := fun x => ‖limFun V (g⁻¹ • s) x‖ ≤ 1)
      (by simp [limFun_perm, RegularFormGerms.weight, Bop.Deep]))⟩, _,
      ⟨g⁻¹, _, add_zero D ▸ Z.stages.mul_mem m U.1, rfl⟩, ?_⟩
    · rw [limFun_perm]
      exact (Frames.List.length_perm _ g⁻¹).trans ((((T.source V).list _).length_congr r).symm.trans ((u.mul (T.unital V U)).length _))
    filter_upwards [e, j, r, Z.stages.limFun_mul V (Z.stages.fine m) (Z.stages.fine U.1)] with x e j r l
    rw [Equiv.refl_apply, limFun_perm, limFun_perm, Pi.smul_apply, Pi.smul_apply, ← r, ← l, Pi.mul_apply, Pi.mul_apply, ← j, ← e]; simp [mul_assoc]

theorem stationary : (T.filled V).Stationary where
  bounded b r := (Z.bounded (b, r)).imp fun _ h => ⟨h.1, Z.stages.ae_mean _ fun j =>
    (h.2.mono fun _ h => h _).and (Z.scene.based.off (Z.pts_eq ▸ Z.stages.pt_mem _ j ∅).1)⟩
  limited := fun ⟨g, _, m, e⟩ => let ⟨W, h⟩ := (Z.stages.fine m).limited
    e ▸ Z.mem_proper.1 (eventually_of_mem (Z.stages.pts_mem W) fun x m => (h x m).perm g)
  length := by
    rintro W b r D _ s t ⟨τ, a, m, rfl⟩
    let f (i g j) := lenIn s t (a i (W.step g (Z.stages.pt (b, r) i j)))
    have M (g : ∀ i, W.steps (out i)) : T.Moves (b, r) (b, r) fun i => W.step (g i) := by
      obtain ⟨C, c, k⟩ := W.compact
      obtain ⟨B, l⟩ := (c.image (f := fun g (i j) => g.2.1 i j) (by fun_prop)).isBounded.exists_norm_le
      have P {x} (p : Proper 𝒰 Z.scene.disc x) : Proper 𝒰 Z.scene.disc fun i => W.step (g i) (x i) :=
        let ⟨_, q, h⟩ := p.entry; let ⟨R, q, e⟩ := exists_entry_le q B.toNNReal
        ⟨⟨_, c.image continuous_fst, .of_forall fun _ => ⟨_, k _, rfl⟩⟩, ⟨R, q, h.mono fun i h => (e _ _ h fun u v => NNReal.le_toNNReal_of_coe_le <| by
          simpa using (norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans (l _ ⟨_, k ((x i).1 * g i), rfl⟩))).1⟩, by simpa [Walk.step] using p.base⟩
      refine ⟨T.alike_step W _ fun i => (g i).2, fun A => ⟨A, ?_⟩⟩
      rw [pts_eq]
      exact fun x m => ⟨P m.1, fun l k => (m.2 l k).imp fun _ h => ⟨h.1, h.2.mp ((Z.scene.based.off m.1).mono fun _ o h => h.trans (Wall.abs_sl_smul o ..).ge)⟩⟩
    have S (i) (u : G → ℝ) {c ε} (h : ∀ g : W.steps (out i), |u g - c| ≤ ε) : |∑ g ∈ W.steps (out i), W.prob (out i) g * u g - c| ≤ ε :=
      (convex_closedBall c ε).sum_mem (W.nonneg _) (W.sum _) fun g m => h ⟨g, m⟩
    have B (i j) := S i (f i · j) fun _ => by simpa only [lenIn_of_ge le_rfl] using abs_lenIn_sub_le s t s s _
    simp only [sub_zero] at B
    have L (j : ∀ i, _) := tendsto_nhds_limUnder ⟨_, tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall fun i => B i (j i))⟩
    change Z.stages.mean _ (W.length 𝒰 out s t _) = ((T.all V).list _).length s t (limFun V _)
    unfold Walk.length
    simp only [limFun_perm, ((T.all V).list _).length_perm, Pi.smul_apply, FilledFibreForms.lenIn_smul]
    refine tendsto_nhds_unique (Weight.tendsto_ultralimit₃ _ (f := fun i j => ∑ g ∈ W.steps (out i), W.prob (out i) g * f i g j) L
      ⟨_, fun j => le_of_tendsto' (L j).abs fun _ => B ..⟩) (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_)
    have N (i) : Nonempty (W.steps (out i)) := (Finset.nonempty_of_sum_ne_zero ((W.sum _).trans_ne one_ne_zero)).to_subtype
    refine (Weight.eventually_forall (P := fun i => W.steps (out i)) (l := 𝒰) fun g => ?_).mono fun i h =>
      le_of_eq_of_le (by simp [Real.dist_eq]) (S i (fun g => Z.stages.mass _ i (f i g)) (c := ((T.all V).list (b, r)).length s t (limFun V a)) h)
    exact ((M g).mean_eq V m s t ▸ Z.stages.tendsto_mean V _ (Z.stages.limited_point _ ((M g).fine (Z.stages.fine m))) s t) (Metric.closedBall_mem_nhds _ e)

end Twigs
end Tower
end SteinbergForms.Filling
