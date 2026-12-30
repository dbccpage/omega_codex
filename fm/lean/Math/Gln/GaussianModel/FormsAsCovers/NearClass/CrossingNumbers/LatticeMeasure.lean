import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.GenericFibre
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.UnitFlatBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Lattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SublatticeCores

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Grand Grand.𝔸 Grand.Limit NumberField Tests Tests.Global FormsAsCovers.Tube
open FormsAsCovers.Graph (PairPlaces pair pole IsDivisor deg cl)
open scoped Matrix Matrix.Norms.Operator
variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] in
theorem inTube_smul {c : Chain n} (z : c.z = 0) (t : c.InTube) (g : GL (Fin n) 𝔸) : (g • c).InTube := by
  obtain ⟨_, m, r⟩ := (c.inTube_iff (.sym 1)).1 t
  obtain ⟨s, A, rfl⟩ := c.exists_time m
  have A' := (c.carries_smul g).atomic.2 A
  refine ((g • c).inTube_iff (.sym 1)).2 ⟨_, A'.time_mem _, ((g • c).full_of_sharp _ (by simpa) A').2 (top_unique fun u _ => ?_)⟩
  have le : Chain.realSpan (c.fwd.stab s) ≤ (Chain.realSpan ((g • c).fwd.stab s)).comap (realMap g.1).1 :=
    Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => Submodule.subset_span ⟨_, (c.carries_smul g).mem_stab m, real_mulVec ..⟩)
  have : realMap g.1 (real (g⁻¹.1 *ᵥ vec u 0)) ∈ Chain.realSpan ((g • c).fwd.stab s) := le (((c.full_of_sharp _ z A).1 r).ge trivial)
  rwa [← real_mulVec, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec] at this

open FormsAsCovers.Graph.GraphBandOrders in
theorem exists_linear {c : Chain n} (f : c.IsFixed) (z : c.z = 0) (zp : c.zp N = 0) (t : c.InTube) :
    ∃ h ∈ linearGL n, Stays (view c h) ∧ Accurate (view c h) N := by
  obtain ⟨g, s⟩ := Blur.Hodge.exists_stays (c := view c 1) (by simpa) (inTube_smul z t _)
  obtain ⟨σ, t, m⟩ : ∃ σ t, t ∈ FormsAsCovers.Graph.timesAt (view c 1) σ := ⟨_, _, smul_inv_smul (Chain.join g 1) (view c 1) ▸ mem_join g 1
    ((sub_add_cancel (start ((Chain.join g 1)⁻¹ • view c 1)) _).symm ▸ (timesAt_zero s).ge ⟨le_rfl, sub_pos.1 s.duration_pos⟩)⟩
  obtain ⟨g, -, e⟩ := exists_stays m
  obtain ⟨K, comm⟩ := exists_commute g fun a => exists_int (by
    rintro _ ⟨v, rfl⟩
    obtain rfl | o := eq_or_ne a 0
    · exact ⟨0, by simp [acting]⟩
    obtain ⟨b, i, k⟩ := acts_view f z (one_mem _) a o
    obtain ⟨x, p, q, r⟩ := e.ge ⟨v, rfl⟩
    rw [Chain.group_of_mem _ m.2.1] at p
    refine e.le ⟨_, Chain.group_of_mem _ m.2.1 ▸ k _ (Chain.atomic_radius _ m.2.1) x p, ?_, i.mem r⟩
    rw [real_mulVec, q, realMap_apply, Matrix.mulVec_mulVec, i]; rfl)
  let G := g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) K
  have s : Stays (view c (1 * reframe (Chain.join G 1))) := by
    rw [view_reframe]; exact stays_join m.1 m.2.1 (e.trans (spanOf_unit (Matrix.isUnits_det_units K)).symm)
  have lin : 1 * reframe (Chain.join G 1) ∈ linearGL n := mul_mem (one_mem _) <| reframe_mem fun a => by
    refine Matrix.ext fun i j => Prod.ext ?_ ?_
    · simpa only [Matrix.mul_apply (M := (Chain.join G 1).1), Matrix.mul_apply (N := (Chain.join G 1).1), Prod.fst_sum] using! congrFun₂ (comm a) i j
    · simp [Matrix.mul_apply, Prod.snd_sum, Chain.join, joinGL, Matrix.one_apply]
  obtain ⟨k, l, a⟩ := s.exists_accurate f lin (NeZero.ne N) (zp.trans_lt s.duration_pos)
  refine ⟨_ * reframe (Chain.join 1 k), mul_mem lin l, ?_⟩
  rw [view_reframe]; exact ⟨(s.change (g := 1) (γ := 1) (by simp) k).1, a⟩

theorem seen_std {n} (c : Chain n) : Flat.seen c Flat.std = c := by
  have : Flat.frame Flat.std = (1 : GL (Fin n) ℝ) := by rw [← columns_one]; exact frame_columns 1
  rw [seen_eq, this, Prod.mk_one_one, look, adelic.map_one, inv_one, one_smul]

variable {P : Type} [PairPlaces n P]

theorem frequently_tube (Y : Shtukas n) (h : HasNumbers P Y.numbers) {x} (m : x ∈ linearGL n) {Q : Flat.Label n → Prop} (near : ∀ᶠ g in 𝓝 Flat.std, Q g) :
    ∃ᶠ p in horizontal P, ∃ g, Q g ∧ Stays (Flat.seen (view (pair p).chain x) g) ∧ Accurate (Flat.seen (view (pair p).chain x) g) N := by
  obtain ⟨o, q, tube, sees⟩ := exists_seen Y h
  have U : Flat.IsUnits fun p : o.Place => p.chain := ⟨fun φ => ⟨φ, rfl⟩, o.unit, 1, fun φ p => by rw [one_mul]; exact o.places.abs_G_le φ p⟩
  have zero {E : Chain n → ℝ} (a : IsConvex fun p : o.Place => E p.chain) (b : ∀ c, 0 ≤ E c) (e : ∀ᶠ p in horizontal P, E (pair p).chain = 0) : E q.chain = 0 := by
    simpa only [one_smul] using sees 1 (fun p => E p.chain) a.isDivisor (fun _ => b _) (e.mono fun p e r k => (congrArg E k).trans e)
  have zp := zero (E := (·.zp N)) (U.isConvex_zp₂ N) (·.fibreWeight_nonneg N) (eventually_horizontal_zp_eq_zero N)
  obtain ⟨k, lin, s, a⟩ := exists_linear q.fixed (zero (let _ := o.places; isConvex_z) Chain.z_nonneg horizontal_pole) zp tube
  obtain ⟨ε, ⟨e, g, L⟩, fine, (pos : 0 < ε)⟩ := (((isUnits_view U x).exists_level N).and
    ((Flat.tendsto_double.eventually (Flat.eventually_near near)).and self_mem_nhdsWithin)).exists
  intro none
  obtain ⟨r, chain, this⟩ : ∃ r : o.Place, r.chain = (x * k⁻¹) • q.chain ∧ e r = 0 := by
    refine ⟨(⟨x * k⁻¹, mul_mem m (inv_mem lin)⟩ : linearGL n) • q, rfl, sees _ e L.dominated L.nonneg ?_⟩
    filter_upwards [none, horizontal_pole] with p no (z : (pair p).chain.z = 0) r eq
    rw [← eq] at z no
    replace z := (view_z (h := x)).trans z
    exact (L.nonneg r).antisymm' (not_lt.1 fun l => no ⟨g r, fine (L.near.dist_le ⟨z, l⟩), L.near.stays ⟨z, l⟩, L.accurate z l⟩)
  have eq : Flat.seen (view r.chain x) Flat.std = view q.chain k := by rw [seen_std, chain, ← view_smul (g := x * k⁻¹) (h := k), inv_mul_cancel_right]
  rw [L.eq (p := r) (h := Flat.std) (by simpa using pos.le) (by rw [eq]; exact s) (by rw [eq]; exact a), eq, view_zParameter, chain, Chain.smul_fibreWeight, zp] at this
  exact s.duration_pos.not_ge (by simpa using this)

variable {S : Set P} {τ : P → ℝ → ℝ} (K : Charts S (fun p => (pair p).chain) τ N) {f g : Lattices n N → ℝ}

omit [NeZero N] in
theorem exists_near (o x) : ∃ h, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∃ g, Flat.Near (fun p : P => view (pair p).chain h) ε
    (Subtype.val '' {p | 0 < (K.patch o).e p ∧ (K.patch o).label p ∈ V}) g ∧ ∀ p : S, Flat.seen (view (pair p.1).chain h) (g p) = K.sees o p := by
  obtain ⟨A, near⟩ := K.exists_centre o x
  refine ⟨Frame.toGL (o.1 * (A, 1)), fun ε pos => ?_⟩
  have : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, dist (columns g.1) Flat.std ≤ ε :=
    (Continuous.dist (f := fun g : GL (Fin n) ℝ => columns g.1) Units.continuous_val.matrix_transpose continuous_const).continuousAt.eventually_le_const
      (by simpa [columns_one])
  obtain ⟨g, e⟩ : ∃ g : P → Flat.Label n, ∀ p : S, g p = columns (A⁻¹ * Flat.frame ((K.patch o).label p)).1 :=
    ⟨_, Subtype.val_injective.extend_apply (fun p => columns (A⁻¹ * Flat.frame ((K.patch o).label p)).1) 0⟩
  have s (p : S) : Flat.seen (view (pair p.1).chain (Frame.toGL (o.1 * (A, 1)))) (g p) = K.sees o p := by
    rw [view_toGL, e, seen_eq, frame_columns, look_look]; simp [Charts.sees, Charts.basis, move, mul_assoc]
  exact ⟨_, near _ this, g, ⟨by rintro _ ⟨p, m, rfl⟩; exact e p ▸ m.2 p m.1 rfl, by rintro _ ⟨p, m, rfl⟩; exact s p ▸ (K.isChart o).stays m.1⟩, s⟩

def mass (f : Lattices n N → ℝ) (l : ℕ) : ℝ := @volume P _ (fibreMeets P) S
  (weigh (K.patch (K.net.chart l)).label (K.atlas.weight (K.net.chart l) (K.net.part l * f)) (K.patch (K.net.chart l)).e) (K.patch (K.net.chart l)).e

theorem weight_part (s : f ∈ K.atlas.smooth) {l p} (e : 0 < (K.patch (K.net.chart l)).e p) :
    K.atlas.weight (K.net.chart l) (K.net.part l * f) ((K.patch (K.net.chart l)).label p) = K.net.part l (K.point (K.net.chart l) p) * f (K.point (K.net.chart l) p) :=
  Atlas.weight_eq (A := K.atlas) (K.net.part_smooth l s) e

theorem part_nonneg (l x) : 0 ≤ K.net.part l x ∧ (K.net.part l x ≠ 0 → x ∈ K.core (K.net.chart l)) :=
  ⟨mul_nonneg (K.net.mem l x).1 ((Finset.prod_nonneg fun j _ => sub_nonneg.2 (K.net.mem j x).2).trans_eq (Finset.prod_apply x _ (1 - K.net.bump ·)).symm),
    fun n => K.net.core l (left_ne_zero_of_mul n)⟩

variable (all : ∀ p, pole p = 0 → p ∈ S)
include all

theorem isTent (o) : @IsTent P _ _ _ _ (fibreMeets P) S (K.patch o) {p | K.point o p ∈ K.core o} := by
  obtain ⟨E, d, e⟩ := Flat.mem_div_iff.1 (K.patch o).isLabel.div
  refine @IsTent.mk P _ _ _ _ (fibreMeets P) S (K.patch o) _ ⟨E, d, fun p => (e p).symm, horizontal_pole.mono fun p z m => (m (all p z)).elim⟩ fun x => ?_
  obtain ⟨h, near⟩ := exists_near K o x
  have U := isUnits_view K.units h
  obtain ⟨ε, a, b, pos⟩ := ((U.concave_stop (t := 1) one_ne_zero).and ((U.convex_age (t := 1) one_ne_zero).and self_mem_nhdsWithin)).exists
  obtain ⟨V, v, g, near, s⟩ := near ε pos
  obtain ⟨⟨A, cA, eA⟩, B, cB, eB⟩ := And.intro (a _ _ near) (b _ _ near)
  refine ⟨V, v, _, ⟨_, (cA.add cB).add (K.units.isConvex_zp₂ N), rfl⟩, fun p m => ?_⟩
  have e : (K.patch o).e p = duration (K.sees o p) - _ := (K.of_core m.2.1 m.1).1
  simp only [Pi.neg_apply, Function.comp_apply, ← eA ⟨p, m.2, rfl⟩, ← eB ⟨p, m.2, rfl⟩, s, e, view_zParameter]; ring

theorem mass_eq {l} {U E : P → ℝ} (a : IsDivisor U) (b : IsDivisor E) (e : ∀ p, (K.patch (K.net.chart l)).e p = E p)
    (u : ∀ p, weigh (K.patch (K.net.chart l)).label (K.atlas.weight (K.net.chart l) (K.net.part l * f)) (K.patch (K.net.chart l)).e p = U p) :
    mass K f l = deg (cl pole * (cl U * cl E ^ (2 * (frank n - 1)))) := by
  rw [← (even_two_mul _).neg_pow]
  exact @Extends.volume_eq P _ (fibreMeets P) S _ _ U E ⟨a, horizontal_pole.mono fun p z => ⟨fun m => (u ⟨p, m⟩).symm, fun m => (m (all p z)).elim⟩⟩
    (K.patch _).isLabel.div b fun p _ => e p

theorem mass_linear (x : f ∈ K.atlas.smooth) (y : g ∈ K.atlas.smooth) (r s : ℝ) (l) : mass K (r • f + s • g) l = r * mass K f l + s * mass K g l := by
  have t := isTent K all (K.net.chart l)
  let _ := fibreMeets P
  refine .trans (congrArg (volume · _) (funext fun p => ?_)) (volume_linear (t.weigh _) (t.weigh _) r s (K.patch _).isLabel.div)
  obtain e | e := (show 0 ≤ (K.patch (K.net.chart l)).e p from (K.patch _).isLabel.nonneg p).eq_or_lt'; · simp [weigh, e]
  simp only [weigh, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weight_part K x e, weight_part K y e,
    weight_part K (add_mem (K.atlas.smooth.smul_mem x r) (K.atlas.smooth.smul_mem y s)) e]
  ring

theorem mass_mono (x : f ∈ K.atlas.smooth) (y : g ∈ K.atlas.smooth) (c : ℝ) (le : ∀ z, c * f z ≤ g z) (l) : c * mass K f l ≤ mass K g l := by
  have t := isTent K all (K.net.chart l)
  let _ := fibreMeets P
  refine t.volume_mono c fun p e => ?_
  rw [weight_part K x e, weight_part K y e, mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left (le _) (part_nonneg ..).1, fun n => (part_nonneg ..).2 fun e => n (by simp [e])⟩

theorem mass_nonneg (x : f ∈ K.atlas.smooth) (pos : ∀ z, 0 ≤ f z) (l) : 0 ≤ mass K f l := by simpa using mass_mono K all x x 0 (by simpa) l

theorem exists_mass_pos [FormsAsCovers.Graph.IsGauss (Fld n)] (Y : Shtukas n) (h : HasNumbers P Y.numbers) (s : f ∈ K.atlas.smooth) (pos : ∀ z, 0 ≤ f z) (x : frames n)
    (near : ∀ᶠ a in 𝓝 1, ∀ g : GL (Fin n) ℝ, g.1 = a → (g, 1) ∈ frames n → 0 < f (span N (x.1 * (g, 1)))) : ∃ l, 0 < mass K f l := by
  by_contra! zero
  have null (l) : ∀ᶠ p in horizontal P, ∀ m, 0 < (K.patch (K.net.chart l)).e ⟨p, m⟩ →
      ¬0 < K.atlas.weight (K.net.chart l) (K.net.part l * f) ((K.patch (K.net.chart l)).label ⟨p, m⟩) := by
    have loc (y) (w : 0 < K.atlas.weight (K.net.chart l) (K.net.part l * f) y) := @IsTent.almost_zero P _ _ _ _ (fibreMeets P) S _ _ (isTent K all (K.net.chart l)) _ _ w
      (fun p e => weight_part K s e ▸ ⟨mul_nonneg (part_nonneg ..).1 (pos _), fun n => (part_nonneg ..).2 (left_ne_zero_of_mul n)⟩) (by
        obtain ⟨h, near⟩ := exists_near K (K.net.chart l) y
        obtain ⟨ε, a, pos⟩ := ((FormsAsCovers.Graph.isAffine_near (P := P) h).and self_mem_nhdsWithin).exists
        obtain ⟨V, v, g, near, -⟩ := near ε pos
        exact ⟨V, v, a _ _ near⟩) (zero l)
    choose! V v loc using loc
    obtain ⟨t, sub, count, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := {y | 0 < K.atlas.weight (K.net.chart l) (K.net.part l * f) y})
      fun y w => nhdsWithin_le_nhds (v y w)
    filter_upwards [(eventually_countable_ball (l := horizontal P) count).2 fun y m => loc y (sub m)] with p k m e w
    obtain ⟨y, a, b⟩ := Set.mem_iUnion₂.1 (cov w)
    exact (k y a m b).not_gt e
  have lim : Tendsto (fun g : Flat.Label n => (Flat.frame g).1) (𝓝 Flat.std) (𝓝 1) :=
    (Charts.continuous_columns.tendsto' _ _ (by rw [← columns_one]; rfl)).congr' ((Flat.eventually_dist n (r := 8⁻¹)).mono fun _ d => (Flat.val_frame d).symm)
  obtain ⟨p, ⟨g, ⟨near, small⟩, st, acc⟩, z, zp, null⟩ := ((frequently_tube (N := N) Y h x.2 (lim.eventually (near.and (eventually_norm_sub_lt 1 K.pos)))).and_eventually
    (horizontal_pole.and ((eventually_horizontal_zp_eq_zero N).and (eventually_countable_forall.2 null)))).exists
  rw [view_toGL, seen_eq, look_look] at st acc
  obtain ⟨fr, eq⟩ := (K.isChart x).core (p := ⟨p, all p z⟩) small.le st acc (by simpa [zp] using st.duration_pos)
  have e : 0 < (K.patch x).e ⟨p, all p z⟩ := by simpa [eq, zp] using st.duration_pos
  obtain ⟨_, sum⟩ := K.net.exists_sum x
  obtain ⟨l, -, (ne : K.net.part l (K.point x _) ≠ 0)⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum _ e).1.trans_ne one_ne_zero)
  obtain ⟨le, (same : K.point _ _ = K.point _ _)⟩ := K.atlas.le e ((part_nonneg ..).2 ne)
  refine null l _ (e.trans_le le) ?_
  rw [weight_part K s (e.trans_le le), same]
  exact mul_pos ((part_nonneg ..).1.lt_of_ne' ne) (near _ (congrArg _ fr) ((K.isChart x).linear e))

end FormsAsCovers.Near.Cross
