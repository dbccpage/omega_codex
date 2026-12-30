import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Ultrapower
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Closure
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Embeddings
import Gln.GaussianModel.SteinbergForms.Variety.Limit
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.RationalField Φ} {T : Φ → Frame Ω G P} {small : Set (Cell G)} {w : Width} {ε : ℝ}

open Uniformity in
theorem exists_mem_closures {M ι : Type*} [UniformSpace M] [CompleteSpace M] [(𝓤 M).IsCountablyGenerated] {C : ι → Set M} (ne : ∀ i, (C i).Nonempty)
    (h : ∀ V ∈ 𝓤 M, ∃ i, ∀ j, ∀ a ∈ C i, ∃ b ∈ C j, (a, b) ∈ V) : ∃ x, ∀ j, x ∈ closure (C j) := by
  let := UniformSpace.pseudoMetricSpace M
  choose i h using fun n : ℕ => h _ (Metric.dist_mem_uniformity (pow_pos one_half_pos n))
  choose! f m d using h
  obtain ⟨a₀, m₀⟩ := ne (i 0)
  let a : ℕ → M := Nat.rec a₀ fun n => f n (i (n + 1))
  have mem : ∀ n, a n ∈ C (i n) := Nat.rec m₀ fun n => m n _ _
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := a) _ 1 one_half_lt_one fun n =>
    (d n _ _ (mem n)).le.trans (one_mul _).ge)
  exact ⟨x, fun j => mem_closure_of_tendsto (t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n j _ (mem n)).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one))) (.of_forall fun n => m n j _ (mem n))⟩

open Uniformity in
theorem exists_entourage {ι M : Type*} [PseudoMetricSpace M] {V} (h : V ∈ 𝓤 (ι → M)) :
    ∃ s : Finset ι, ∃ ε > 0, ∀ a b : ι → M, (∀ i ∈ s, dist (a i) (b i) < ε) → (a, b) ∈ V := by
  rw [Pi.uniformity] at h
  obtain ⟨⟨s, e⟩, ⟨f, p⟩, l⟩ := (HasBasis.iInf' fun _ => Metric.uniformity_basis_dist.comap _).mem_iff.1 h
  obtain ⟨ε, q, k⟩ := (f.eventually_all.2 fun i m => eventually_lt_nhds (p i m)).exists_gt
  exact ⟨f.toFinset, ε, q, fun a b d => l (Set.mem_iInter₂.2 fun i m => (d i (by simpa)).trans (k i m))⟩

open MeasureTheory in
theorem exists_dense_cells (n : small.Nonempty) : ∃ π : ℕ → small, ∀ α ∈ small, ∃ f : ℕ → ℕ, ∀ τ : Scaling G,
    Tendsto (fun n => (τ.app (π (f n))).areaDist (τ.app α)) atTop (𝓝 0) := by
  have i (α : small) := (integrableOn_const (C := (1 : ℝ)) α.1.finite).integrable_indicator α.1.isOpen.measurableSet
  let t := TopologicalSpace.induced (fun α => (i α).toL1) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology small := TopologicalSpace.secondCountableTopology_induced ..
  have := n.to_subtype
  refine (TopologicalSpace.exists_dense_seq small).imp fun π d α m => ?_
  obtain ⟨y, r, l⟩ := mem_closure_iff_seq_limit.1 (closure_induced.1 (d ⟨α, m⟩))
  simp only [← Set.range_comp] at r
  choose f r using r
  obtain rfl := funext r
  have e (α β) : dist (i α).toL1 (i β).toL1 = α.1.areaDist β := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    refine ((integral_congr_ae (.of_forall fun p => ?_)).trans (integral_indicator_one ((α.1 ⊔ β.1).isOpen.measurableSet.diff
      (α.1 ⊓ β.1).isOpen.measurableSet))).trans ?_
    · by_cases p ∈ α.1 <;> by_cases p ∈ β.1 <;> simp [Set.indicator, *]
    rw [measureReal_sdiff (inf_le_sup (a := α.1)) (α.1 ⊓ β.1).isOpen.measurableSet (Cell.finite _), ← Cell.area, ← Cell.area]
    linarith [α.1.areaDist_eq β, α.1.area_sup_add_inf β]
  refine ⟨f, fun τ => ?_⟩
  convert (tendsto_iff_dist_tendsto_zero.1 l).const_mul (G.vol τ.scale) using 2
  · simp only [Function.comp, e _ ⟨α, m⟩, Cell.areaDist_eq, ← τ.app_sup, τ.area_app]; ring
  · simp

namespace Var.RationalField
open Descent.Limit (isPacking_iff turn_unit)
variable {t : Finset Φ} {s : Finset small} {A : small → Ω.Sub Unit} {Θ : Ω.Sub (Unit ⊕ Unit)}

theorem isPacking_act (φ) (c : R.const Θ) (p : IsPacking Θ) : IsPacking (R.act φ Θ) := by
  have g := isPacking_iff.1 p
  refine isPacking_iff.2 ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [← PHom.map_map _ _ (R.le c), ← PHom.map_comap _ _ (R.le c), g.1, g.2, g.3, g.4, PHom.map_top, PHom.map_bot]

variable (R T) in
def Good (t : Finset Φ) (s : Finset small) (ε : ℝ) (A : small → Ω.Sub Unit) : Prop := (∀ α, R.field (A α)) ∧
  ∀ φ ∈ t, ∃ U, v.Copy (T φ) U ∧ ∀ α ∈ s, dist (U.K v.pt ((R.scaling φ).app α)) (R.act φ (A α)) < ε

theorem Good.mono {t' s' δ} (h : R.Good T t s ε A) (a : t' ⊆ t) (b : s' ⊆ s) (l : ε ≤ δ) : R.Good T t' s' δ A :=
  ⟨h.1, fun φ m => (h.2 φ (a m)).imp fun _ k => ⟨k.1, fun α n => (k.2 α (b n)).trans_le l⟩⟩

theorem Good.turn (h : R.Good T t s ε A) (c : R.const Θ) (p : IsPacking Θ) : R.Good T t s ε fun α => Θ.relImage (A α) := by
  refine ⟨fun α => by have := R.le c; have := h.1 α; unfold relImage; in_class, fun φ m => ?_⟩
  obtain ⟨U, k, d⟩ := h.2 φ m
  obtain ⟨V, k, e⟩ := k.turn (isPacking_act φ c p) (R.const_le (R.act_const φ c))
  refine ⟨V, k, fun α m => ?_⟩
  rw [e, turn_unit, PHom.map_relImage _ (R.le c) (h.1 α)]
  exact (GaussianFoundations.dist_relImage ..).trans_lt (by simpa using d α m)

theorem Regular.exists_points (r : R.Regular) : ∃ l ≤ S.generic, l.NeBot ∧ ∀ {X A : Ω.Sub Unit} {f δ}, v.Values X f → R.field A → dist X A < δ →
    ∀ g : G, ∀ᶠ x in l, ∃ C, R.const C ∧ dist (f (g • x)) C < δ := by
  obtain ⟨l, le, ne, h⟩ := r.points
  refine ⟨l, le, ne, fun {X A f δ} x a d g => ?_⟩
  obtain ⟨η, d, u⟩ := exists_between d
  obtain ⟨Y, y, -⟩ := v.exists_values (R.field_le (r.act_mem g a)) (R := .univ) (by simp)
  rw [← (v.act g).dist_eq (v.field_of_values x) (R.field_le a)] at d
  filter_upwards [h (r.act_mem g a) y _ (sub_pos.2 u), ((v.tendsto_dist (v.values_act x g) y).mono_left le).eventually_lt_const d] with z ⟨C, c, b⟩ e
  exact ⟨C, c, by linarith [dist_triangle (f (g • z)) (Y z) C]⟩

theorem Regular.rigid [S.UniqueFrames] (r : R.Regular) (m : small ∈ G.thin) (mem : ∀ φ, T φ ∈ v.frames ∧ (T φ).width = (R.scaling φ).scale * w)
    (fit : ∀ α ∈ small, α.supp ⊆ S.nhd ∧ S.bound • α.peak ≤ w) (s : Finset small) (q : 0 < ε) : ∃ t s', ∃ δ > 0, ∀ A : Bool → small → Ω.Sub Unit,
    (∀ b, R.Good T t s' δ (A b)) → ∃ Θ, R.const Θ ∧ IsPacking Θ ∧ ∀ α ∈ s, dist (Θ.relImage (A false α)) (A true α) < ε := by
  classical
  by_contra! bad
  obtain ⟨Z, c, inf, -⟩ := Copying.exists_infinite (Set.countable_empty (α := Site))
  let I := Finset Φ × Finset small × Finset G × ℕ
  let δ (i : I) : ℝ := 1 / (i.2.2.2 + 1)
  have (i : I) : ∃ (A : Bool → small → Ω.Sub Unit), (∀ b α, R.field (A b α)) ∧
      (∀ Θ, R.const Θ → IsPacking Θ → ∃ α ∈ s, ε ≤ dist (Θ.relImage (A false α)) (A true α)) ∧
      ∀ b φ, ∃ U, ((T φ).IsCopy U ∧ U.space = ⊤ ∧ U.sites ⊆ Z) ∧ (φ ∈ i.1 → ∀ ψ, v.Values (U.K v.pt ψ) (U.K · ψ)) ∧
        (φ ∈ i.1 → ∀ α ∈ i.2.1, dist (U.K v.pt ((R.scaling φ).app α)) (R.act φ (A b α)) < δ i) := by
    obtain ⟨A, good, bad⟩ := bad i.1 i.2.1 (δ i) (by positivity)
    choose U u d using fun a : Bool × i.1 => (good a.1).2 _ a.2.2
    have sites := Set.countable_iUnion fun a => (U a).countable
    obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 sites
    obtain ⟨g, into⟩ := Site.exists_extend sites ((Subtype.val_injective.comp (inf.natEmbedding Z).injective).comp_injOn inj)
    refine ⟨fun b α => perm g (A b α), fun b α => R.field.perm_mem g ((good b).1 α), fun Θ c p => ?_, fun b φ => ?_⟩
    · refine (bad _ (R.const.perm_mem g⁻¹ c) (isPacking_iff.2 (by simpa using (isPacking_iff.1 p).hom (perm g⁻¹).toHom))).imp fun α h => ⟨h.1, ?_⟩
      simpa [-Emb.dist_eq] using h.2.trans_eq ((perm g).dist_eq ..).symm
    by_cases m : φ ∈ i.1
    · let a : Bool × i.1 := (b, ⟨φ, m⟩)
      exact ⟨(U a).move g, ⟨(u a).copy.trans (.move ..), by simp [(u a).space],
        Set.image_subset_iff.2 fun x h => by simp [into x (Set.mem_iUnion_of_mem a h)]⟩, fun _ ψ => ((u a).values ψ).copy g,
        fun _ α n => by simpa [PartialFieldEmb.map_perm _ g ((good b).1 α)] using d a α n⟩
    · obtain ⟨U, c, e, z⟩ := (T φ).exists_copy_on inf
      exact ⟨U, ⟨c, top_unique (excess_eq_zero₂.1 (by simp [excess_eq_rank_sub_rank_inf₂, e])), z⟩, by simp [m]⟩
  choose A field bad U copy values near using this
  choose φ scale aut using fun t : Subtype Width.Pos => R.flow t.2
  have app (t α) : (R.scaling (φ t)).app α = t.1 • α := scale t ▸ Scaling.app_eq_scale _ (aut t) α
  obtain ⟨l, le, _, points⟩ := r.exists_points
  obtain ⟨𝒰, top⟩ := Ultrafilter.exists_le (atTop : Filter I)
  have late (φ s g) {η} (p : 0 < η) : ∀ᶠ i : I in 𝒰, φ ∈ i.1 ∧ s ⊆ i.2.1 ∧ g ∈ i.2.2.1 ∧ δ i < η := by
    obtain ⟨n, h⟩ := exists_nat_one_div_lt p
    filter_upwards [top (eventually_ge_atTop ({φ}, s, {g}, n))] with i ⟨a, b, c, d⟩
    exact ⟨by simpa using a, b, by simpa using c, (Nat.one_div_le_one_div d).trans_lt h⟩
  let t : Subtype Width.Pos := ⟨1, Width.pos_one⟩
  have H := eventually_turn (S := S) (𝒰 := 𝒰) (T := fun t => T (φ t)) (U := fun b t i => U i b (φ t)) (ψ := fun α : s => α.1.1)
    (s := fun i => {x | ∀ b, ∀ φ ∈ i.1, ∀ α ∈ i.2.1, ∀ g ∈ i.2.2.1, ∃ C, R.const C ∧ dist ((U i b φ).K (g • x) ((R.scaling φ).app α)) C < δ i})
    R.rich m c (fun t => ⟨v.subset (mem _).1, scale t ▸ (mem _).2⟩) (fun _ _ _ => copy ..)
    (fun i => .filter_mono (Eventually.frequently (by
      simp only [Set.mem_ofPred_eq, eventually_all_finset, eventually_all (ι := Bool)]
      exact fun b φ m α n g _ => points (values i b φ m _) (R.act.mem φ (field ..)) (near i b φ m α n) g)) le)
    (fun b t α m g η p => (late (φ t) {⟨α, m⟩} g p).mono fun i ⟨a, c, d, e⟩ x h =>
      (h b _ a ⟨α, m⟩ (by simpa using c) g d).imp fun C k => ⟨k.1, app t α ▸ k.2.trans e⟩) (fun α => fit _ α.1.2) (half_pos q) t rfl
  obtain ⟨i, ⟨Θ, c, pack, H⟩, m, sub, -, e⟩ := (H.and (late (φ t) s 1 (half_pos (half_pos q)))).exists
  have c' := R.act_const (φ t)⁻¹ c
  obtain ⟨α, n, far⟩ := bad i _ c' (isPacking_act _ c pack)
  rw [← (R.act (φ t)).dist_eq (by have := R.le c'; have := field i false α; unfold relImage; in_class) (field ..),
    PHom.map_relImage _ (R.le c') (field ..), ← R.act.mul_apply _ _ (R.le c), inv_mul_cancel, R.act.one_apply (R.le c)] at far
  have close := isClosed_Iic.mem_of_frequently_of_tendsto (H.mono fun _ h => h ⟨α, n⟩)
    (v.tendsto_dist (v.values_relImage (R.const_le c) (values i false _ m _)) (values i true _ m _))
  have d (b) := (app t α).trans (Cell.one_scale _) ▸ near i b _ m α (sub n)
  have l := (dist_triangle4 (Θ.relImage (R.act (φ t) (A i false α))) _ _ _).trans (add_le_add_three (GaussianFoundations.dist_relImage ..) close (d true).le)
  rw [dist_self, dist_comm (R.act _ (A i false α))] at l
  have := d false
  linarith

theorem scaling_one : R.scaling 1 = 1 :=
  Scaling.ext (by simpa [(R.scaling 1).scale_pos.isUnit.mul_eq_left, eq_comm (b := _ * _)] using R.scale_mul 1 1) (DFunLike.ext _ _ fun g => by simpa using (R.aut_mul 1 1 g).symm)

theorem NearFrames.exists_orbit [S.UniqueFrames] (h : R.NearFrames) (r : R.Regular) : ∃ U, R.IsOrbit U := by
  classical
  obtain ⟨w, T, mem, small₀, m, h⟩ := h
  have width : (T 1).width = w := by simpa [scaling_one] using (mem 1).2
  obtain ⟨small, m, sub⟩ := ((S.thin_fits (v.subset (mem 1).1)).and m).exists_mem
  have ne (t) (s : Finset small) {ε} (p : 0 < ε) : ∃ A, R.Good T t s ε A := by
    let e := s.equivFin
    obtain ⟨N, A, n, a, h⟩ := h (insert 1 t) _ (fun i => (e.symm i).1) (fun i => (sub _ (e.symm i).1.2).2) _ (half_pos p)
    obtain ⟨Z, z, oN, -, o, -⟩ := Descent.Limit.exists_sites N N A A
    have pos : N ≠ ⊥ := by
      rintro rfl
      obtain ⟨Q, Q', Θ, -, -, -, o, -, q, -, g, -⟩ := h 1 (by simp) _ (T 1).countable
      exact Copying.inf_ne_bot (On.indep (T 1).on_space o disjoint_compl_right) (T 1).space_ne_bot q (by simpa using g.rk_sub)
    obtain ⟨c, k, -⟩ := R.rich.exists_cancel (Class.bot _) n pos.bot_lt z (by simp) oN Set.countable_empty
    refine ⟨fun α => if m : α ∈ s then c.down (A (e ⟨α, m⟩)) else ⊤,
      fun α => by dsimp only; split; exacts [(k.mono R.le).down (Class.bot _) (a _).1, R.field.top], fun φ m => ?_⟩
    have up {ι} [Finite ι] {X : Ω.Sub ι} (c : R.const X) := R.const_le (R.act_const φ c)
    obtain ⟨d, i, down⟩ : ∃ d : Cancel Z ⊥ (R.act φ N), d.In v.const.toClass ∧ ∀ i, R.act φ (c.down (A i)) = d.down (R.act φ (A i)) := by
      have : ∃ d : Cancel Z (R.act φ ⊥) (R.act φ N), d.In v.const.toClass ∧ ∀ i, R.act φ (c.down (A i)) = d.down (R.act φ (A i)) :=
        ⟨c.pmap (R.act φ) (k.mono R.le) (Class.bot _) (R.le n),
          ⟨by simpa [Cancel.pmap, Cancel.transport, PHom.graph_onMap _ (R.le k.1)] using up k.1, up k.2⟩, fun i => c.pmap_down _ _ _ _ (a i).1⟩
      rwa [PHom.map_bot] at this
    obtain ⟨U, u, l⟩ := v.exists_copy_near (mem φ).1 ((h φ (by simp [m])).trans
      (SteinbergRankThree.Turning.near_down v.rich d i (up n) z fun i => (R.act φ).toPPoint.on (a i).1 (o i)) fun i => (R.act φ).toPPoint.mono (a i).1 (R.le n) (a i).2)
    exact ⟨U, u, fun α m => lt_of_le_of_lt (by simpa [m, down] using l (e ⟨α, m⟩)) (half_lt_self p)⟩
  obtain ⟨π, dense⟩ := exists_dense_cells (Filter.nonempty_of_mem m)
  obtain ⟨A, lim⟩ := exists_mem_closures (C := fun i : Finset Φ × Finset small × Set.Ioi (0 : ℝ) => (· ∘ π) '' {A | R.Good T i.1 i.2.1 i.2.2 A})
    (fun i => .image _ (ne _ _ i.2.2.2)) fun V n => by
      obtain ⟨s, ε, p, n⟩ := exists_entourage n
      obtain ⟨t, s', δ, d, H⟩ := r.rigid m mem (fun α a => ⟨(sub α a).1.small, width ▸ (sub α a).1.wide⟩) (s.image π) p
      refine ⟨(t, s', ⟨δ, d⟩), ?_⟩
      rintro ⟨t₁, s₁, η, e⟩ _ ⟨A, a, rfl⟩
      obtain ⟨B, b⟩ := ne (t ∪ t₁) (s' ∪ s₁) (lt_min d e)
      obtain ⟨Θ, c, pack, H⟩ := H (cond · A B) (Bool.rec (b.mono (by simp) (by simp) (by simp)) a)
      exact ⟨_, ⟨_, (b.mono (by simp) (by simp) (by simp)).turn c pack, rfl⟩, n _ _ fun i m => (dist_comm ..).trans_lt (H _ (s.mem_image_of_mem π m))⟩
  have field (i) : R.field (A i) :=
    closure_minimal (by rintro _ ⟨B, b, rfl⟩; exact b.1 _) ((R.field.closed _).preimage (continuous_apply i)) (lim (∅, ∅, ⟨1, by simp⟩))
  choose Z c o using fun i => exists_on (A i)
  have (φ : Φ) := v.exists_copy (π := fun i => (R.scaling φ).app (π i)) (A := fun i => R.act φ (A i)) (mem φ).1
    (((R.scaling φ)⁻¹.tendsto_app_thin.eventually m).mono fun α a ε p => by
      obtain ⟨f, t⟩ := dense _ a
      obtain ⟨n, l⟩ := ((t (R.scaling φ)).eventually_lt_const p).exists
      exact ⟨f n, by simpa [← Scaling.mul_app] using l⟩)
    (Set.countable_iUnion c) (fun i => (R.act φ).toPPoint.on (field i) (On.mono (o i) (Set.subset_iUnion Z i))) fun s ε p => by
      obtain ⟨_, l, B, b, rfl⟩ := mem_closure_iff_nhds.1 (lim ({φ}, s.image π, ⟨_, half_pos p⟩)) _
        (set_pi_mem_nhds s.finite_toSet fun i _ => Metric.ball_mem_nhds (A i) (half_pos p))
      refine (b.2 φ (by simp)).imp fun U ⟨u, d⟩ => ⟨u, fun i m => ?_⟩
      exact (dist_triangle ..).trans ((add_le_add (d _ (s.mem_image_of_mem π m)).le
        (((R.act φ).dist_eq (b.1 _) (field i)).trans_le (l i m).le)).trans_eq (add_halves ε))
  choose U u sites K using this
  refine ⟨U, fun φ => ⟨_, v.subset (mem φ).1, (u φ).copy⟩, fun φ => (u φ).space, fun φ => by rw [(u φ).copy.width, (u 1).copy.width, width, (mem φ).2],
    by simp [sites], fun φ => (u φ).values, mem_of_superset m fun α a => ?_⟩
  obtain ⟨f, t⟩ := dense α a
  have t (φ) := ((U φ).tendsto_K v.pt (t (R.scaling φ))).congr fun n => K φ (f n)
  have t₁ := t 1
  simp only [scaling_one, Scaling.one_app, R.act.one_apply (field _)] at t₁
  have a : R.field ((U 1).K v.pt α) := (R.field.closed _).mem_of_tendsto t₁ (.of_forall fun _ => field _)
  refine ⟨a, fun φ => tendsto_nhds_unique ?_ (t φ)⟩
  rw [tendsto_iff_dist_tendsto_zero] at t₁ ⊢
  simpa only [(R.act φ).dist_eq (field _) a]

end Var.RationalField
end SteinbergForms.Variety
