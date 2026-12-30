import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.RowUltrapowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.GenericRank

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology FunctionOperatorPair
open scoped ENNReal

theorem exists_le_nsmul {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] (X : Pads K E) {Q} (q : IsPolytope Q) : ∃ m : ℕ, Q ≤ m • X.H := by
  obtain ⟨s, h, rfl⟩ := q
  choose c _ l using X.absorbs
  obtain ⟨m, k⟩ := exists_nat_ge (s.sup' h c)
  exact ⟨m, fun G => Finset.sup'_le _ _ fun φ i => (l φ G).trans (by simpa using mul_le_mul_of_nonneg_right ((s.le_sup' c i).trans k) (X.H_nonneg G))⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D : P → ℝ}

structure Extension (𝕊 : Room Y) where
  G : Type
  [field : OpField G]
  [consts : Consts 𝕊.L G]
  [points : HasPoints 𝕊.L G]
  change : Change Y.K Y.F 𝕊.L G
  j_eq : change.j = 𝕊.j.comp (UltraPower.diag late)

namespace Extension
open Room
attribute [instance] field consts points
variable {𝕊 : Room Y} (Z : Extension 𝕊) {Q : ∀ n, Val (X.E n) → ℝ}

instance instNonempty : Nonempty (Extension 𝕊) := let ⟨G, _, _, _, c, e⟩ := exists_change Y.F (𝕊.j.comp (UltraPower.diag late)); ⟨G, c, e⟩

abbrev model : X.Over := ⟨𝕊.L, Z.G, Y.change.trans Z.change⟩

def setting : Setting Y.K Y.F 𝕊.L Z.G where
  toChange := Z.change
  ρ := 𝕊.act.comp Y.embed.toRingHom
  S := 𝕊.S
  ambient := Z.j_eq ▸ ⟨𝕊.thick.countable, 𝕊.thick.subset,
    fun a => (𝕊.act_fn _).trans ((congrArg (fun s => 𝕊.σ fun _ => s) (emb_mk fun _ => a).symm).trans (𝕊.thick.const _)),
    fun p q s => (𝕊.smul_act p q _).trans (congrArg _ (map_smul Y.embed _ s).symm), fun o => 𝕊.lies_act (Y.embed.lies_iff.2 o)⟩
  diffuse x := (congrArg (FormsAsCovers.Near.Lift.Diffuse · _ _) (𝕊.act_fn _)).mpr (𝕊.thick.diffuse (fun _ => x) fun _ _ => .of_forall fun _ => le_rfl)

def limit : (ℕ × ℕ → FunctionOperatorPair 𝕊.L Z.G) →+* Z.model.Fn × Z.model.C := (mk₂.comp (fst.compLeft _)).prod (mk₂.comp (snd.compLeft _))

def IsSlow (Q : ∀ n, Val (X.E n) → ℝ) (z : ℕ × ℕ → FunctionOperatorPair 𝕊.L Z.G) : Prop :=
  ∀ n, ∃ A : ℕ → Set Y.F, Tendsto A late ((Y.variety n).sections (Q n)) ∧ ∀ k, z (n, k) ∈ Z.setting.span (A k)

theorem exists_graph : ∃ R, IsGraph R ∧ ∀ {Q z}, (∀ n, IsPolytope (Q n)) → Z.IsSlow Q z → Z.limit z ∈ R := by
  let T n := {A : ℕ → Set Y.F // ∃ m : ℕ, Tendsto A late ((Y.variety n).sections (m • (X.chart n).H))}
  have dir n : Directed (· ≤ ·) (Subtype.val : T n → _) := fun ⟨A, a, p⟩ ⟨B, b, q⟩ =>
    have mono := (Y.variety n).sections_mono.comp (nsmul_H_mono (Y.variety n).toPads)
    ⟨⟨A ⊔ B, a ⊔ b, (Y.variety n).tendsto_union.comp ((p.mono_right (mono le_sup_left)).prodMk (q.mono_right (mono le_sup_right)))⟩, le_sup_left, le_sup_right⟩
  let one n : T n := ⟨_, 0, tendsto_one (Y.variety n).toPads ..⟩
  let S : AddSubgroup (ℕ × ℕ → FunctionOperatorPair 𝕊.L Z.G) := ⟨⟨⟨{z | ∀ n, ∃ A : T n, ∀ k, z (n, k) ∈ Z.setting.span (A.1 k)}, fun p q n =>
    let ⟨A, a⟩ := p n; let ⟨B, b⟩ := q n; (dir n A B).imp fun _ h k => add_mem (Z.setting.span_mono (h.1 k) (a k)) (Z.setting.span_mono (h.2 k) (b k))⟩,
    fun n => ⟨one n, fun _ => zero_mem _⟩⟩, fun p n => (p n).imp fun _ h k => neg_mem (h k)⟩
  refine (HasEqualMatrixRanks.exists_graph (S := S.map Z.limit.toAddMonoidHom) (fun ι _ a m => ?_)
    ⟨1, fun n => ⟨one n, fun _ => Submodule.subset_span ⟨1, rfl, map_one _⟩⟩, map_one Z.limit⟩).imp fun R h => ⟨h.1, fun q s => h.2 _ ⟨_, fun n => ?_, rfl⟩⟩
  swap
  · obtain ⟨A, t, m⟩ := s n
    exact ⟨⟨A, (exists_le_nsmul (Y.variety n).toPads (q n)).imp fun _ l => t.mono_right ((Y.variety n).sections_mono l)⟩, m⟩
  choose z m e using m
  obtain rfl : .of (fun i j => Z.limit (z i j)) = a := Matrix.ext e
  refine tendsto_nhds_unique (tendsto_rk_mk late fun i j n => UltraPower.mk late fun k => fst (z i j (n, k)))
    ((tendsto_rk_mk late fun i j n => UltraPower.mk late fun k => snd (z i j (n, k))).congr fun n => eq_of_forall_dist_le fun ε p => ?_)
  choose A m using fun q : ι × ι => m q.1 q.2 n
  have : Nonempty (T n) := ⟨one n⟩
  obtain ⟨⟨B, r, t⟩, l⟩ := (dir n).finite_le A
  refine le_of_tendsto ((tendsto_rk_mk late _).dist (tendsto_rk_mk late _)) ?_
  filter_upwards [t.eventually (Z.setting.eventually_rk ((X.chart n).map Y.change) r p ι)] with k h
  exact (dist_comm ..).trans_le (h (.of fun i j => z i j (n, k)) fun i j => Z.setting.span_mono (l (i, j) k) (m (i, j) k))

def graph := Z.exists_graph.choose

theorem isGraph : IsGraph Z.graph := Z.exists_graph.choose_spec.1

def ring : Subring Z.model.Ring := (Z.graph.map (.fst _ _)).comap Z.model.fn

theorem exists_hom : ∃ f : Z.ring →+* Z.model.C, ∀ s y, f s = y ↔ (Z.model.fn s, y) ∈ Z.graph := by
  have h (s : Z.ring) : ∃ y, (Z.model.fn s, y) ∈ Z.graph := let ⟨z, m, e⟩ := s.2; ⟨z.2, e ▸ m⟩
  choose f m using h
  have one {s : Z.ring} {y} (k : (Z.model.fn s, y) ∈ Z.graph) : f s = y := 
    sub_eq_zero.1 (norm_eq_zero.1 ((Z.isGraph.norm (sub_mem (m s) k)).symm.trans (by simp)))
  exact ⟨.mk' ⟨⟨f, one (by rw [Subring.coe_one, map_one]; exact one_mem _)⟩, fun s t => one (by rw [Subring.coe_mul, map_mul]; exact mul_mem (m s) (m t))⟩
    fun s t => one (by rw [Subring.coe_add, map_add]; exact add_mem (m s) (m t)), fun s y => ⟨fun e => e ▸ m s, one⟩⟩

def hom : Z.ring →+* Z.model.C := Z.exists_hom.choose

variable {Z} {s : Z.model.Ring} {z : ℕ × ℕ → FunctionOperatorPair 𝕊.L Z.G}

theorem mem_graph (s : Z.ring) : (Z.model.fn s, Z.hom s) ∈ Z.graph := (Z.exists_hom.choose_spec ..).1 rfl

theorem norm_eq (s : Z.ring) : ‖Z.hom s‖ = ‖Z.model.fn s‖ := (Z.isGraph.norm (mem_graph s)).symm

theorem IsSlow.hom_eq (h : Z.IsSlow Q z) (q : ∀ n, IsPolytope (Q n)) {s : Z.ring} (e : Z.model.fn s = mk₂ (fst <| z ·)) : Z.hom s = mk₂ (snd <| z ·) :=
  (Z.exists_hom.choose_spec ..).2 (e ▸ Z.exists_graph.choose_spec.2 q h)

theorem exists_ratio {p q} (a : p ∈ Z.graph) (b : q ∈ Z.graph) (u : IsUnit q.1) (e : Z.model.fn s * q.1 = p.1) : ∃ m, IsUnit q.2 ∧ Z.hom ⟨s, m⟩ * q.2 = p.2 := by
  obtain ⟨q, rfl⟩ := Z.isGraph.isUnit b u
  obtain ⟨w, m, rfl⟩ : ∃ w ∈ Z.graph, w * q = p := ⟨_, mul_mem a (Z.isGraph.inv b), q.inv_mul_cancel_right p⟩
  replace e : Z.model.fn s = w.1 := u.mul_right_cancel e
  exact ⟨⟨w, m, e.symm⟩, (Prod.isUnit_iff.1 q.isUnit).2, congrArg (· * _) ((Z.exists_hom.choose_spec ..).2 (by rwa [e]))⟩

variable (big : X.IsBig H) (N : 𝕊.Source H) {g g' : Nef H}

theorem exists_slow (q : ∀ n, IsPolytope (Q n)) (m : ∀ n, s n ∈ (Z.model.variety n).𝒜 (Q n)) :
    ∃ a b, Z.IsSlow Q a ∧ Z.IsSlow 0 b ∧ ∃ m, IsUnit (Z.limit b).2 ∧ Z.hom ⟨s, m⟩ * (Z.limit b).2 = (Z.limit a).2 := by
  have lift {Q : ∀ n, Val (X.E n) → ℝ} {p : Z.model.Ring} (h : ∀ n, Free.IsSlow (Z.model.variety n).toPads (Y.variety n).toPads Z.change.hom (Q n) (p n)) :
      ∃ z, Z.IsSlow Q z ∧ (Z.limit z).1 = Z.model.fn p := by
    choose a A e t m using h
    choose z m k using fun n k => Z.setting.exists_mem_span (m n k)
    exact ⟨fun q => z q.1 q.2, fun n => ⟨A n, t n, m n⟩, congrArg Z.model.fn (funext fun n => (congrArg _ (funext (k n))).trans (e n))⟩
  have pad (Y : X.Over) n D j : (Y.variety n).pad D j = Y.change.hom '' (X.chart n).variety.pad D j := (X.chart n).pad_map ..
  choose p r hp hr u e using fun n => Free.exists_slow (X := (Z.model.variety n).toPads) (Z := (Y.variety n).toPads) (i := Z.change.hom) (f := .id _)
    (Z.model.variety n).axioms (fun D => ⟨_, (Y.variety n).tendsto_pad D, fun j => (pad Z.model n D j).trans
      ((congrArg (Z.change.hom '' ·) (pad Y n D j)).trans (image_image Z.change.hom Y.change.hom _)).symm⟩) (m n)
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro (lift (Q := Q) hp) (lift (Q := 0) hr)
  exact ⟨a, b, ha, hb, exists_ratio (Z.exists_graph.choose_spec.2 q ha) (Z.exists_graph.choose_spec.2 (fun _ => .zero) hb)
    (eb ▸ (Pi.isUnit_iff.2 u).map Z.model.fn) (by rw [ea, eb, ← map_mul]; exact congrArg _ (funext e))⟩

theorem mem_ring (m : s ∈ Z.model.all.sec D) : s ∈ Z.ring := by
  obtain rfl | ⟨U, Q, q, -, m⟩ := m
  · exact zero_mem _
  obtain ⟨R, r⟩ := X.exists_near X.isConvex_first
  obtain ⟨τ, a, b, u⟩ := Z.model.exists_terms q r X.vol_first ((Tests.Tower.mem_sec q).2 m)
  obtain ⟨-, -, -, -, a, -⟩ := exists_slow r.polytope a
  obtain ⟨-, -, -, -, b, -⟩ := exists_slow (q.add r).polytope b
  exact (exists_ratio (mem_graph ⟨_, b⟩) (mem_graph ⟨_, a⟩) u (map_mul ..).symm).1

theorem hom_const (c m) : Z.hom ⟨Z.model.const c, m⟩ = ev (UltraPower.mk late c) := by
  obtain ⟨a, e⟩ := mk₂_surjective (UltraPower.mk late c)
  refine (IsSlow.hom_eq (Q := 0) (z := (FunctionOperatorPair.const <| a ·)) (fun n => ⟨fun _ => {1}, by simpa using! tendsto_one (Y.variety n).toPads (late : Filter ℕ) 0,
    fun _ => Z.setting.const_mem (mem_singleton 1) _⟩) (fun _ => .zero) (by rw [Z.model.fn_const, ← e]; exact emb_mk₂ a)).trans ?_
  rw [← e]; exact (move_mk₂ ..).symm

include big

theorem IsSlow.quotientImageDimLeak_limit_eq_zero (h : Z.IsSlow Q z) (q : X.Near D Q) (l : g.1.1 + D ≤ g'.1.1) : quotientImageDimLeak (up N g) (up N g') (Z.limit z).2 = 0 := by
  suffices h : ∀ F, Tendsto (quotientImageDimLeak (finiteCoordinateProj F (N.sec g)) (finiteCoordinateProj F (N.sec g')) <| snd <| z ·) iteratedPairUltrafilter (𝓝 0) from
    quotientImageDimLeak_eq_zero fun _ m => limit_smul_mem (N.fg g') (N.seen g').choose_spec h m
  refine fun F => ENNReal.tendsto_nhds_zero.2 fun ε p => eventually_pair_iff_eventually_eventually.2 ?_
  have pos : 0 < ε / 4 := ENNReal.div_pos p.ne' (by simp)
  have o g : LiesOn (finiteCoordinateProj F (N.sec g)) 𝕊.S := .finiteCoordinateProj_liesOn (fun _ => N.smul_mem g) F
  obtain ⟨δ, p, near⟩ := Y.exists_mem_nearby q.convex ((tendsto_quotientImageDimLeak_nearby N big q.convex l F).eventually_le_const pos)
  filter_upwards [q.lim δ p] with n close
  obtain ⟨A, t, m⟩ := h n
  filter_upwards [t.eventually (𝕊.eventually_quotientImageDimLeak_sum_le (o g) (o g') ((N.fg g').map _) (q.polytope n) pos.ne'
    (near _ (X.isConvex (q.polytope n)) fun x => sub_le_iff_le_add'.1 (le_of_abs_le (close x)))
    ((tendsto_quotientImageDimLeak_nearby N big (Model.Near.zero (X := X)).convex (add_zero g'.1.1).le F).eventually_le_const pos))] with k h
  obtain ⟨r, c, v, e⟩ := Submodule.mem_span_set'.1 (m k)
  choose s mem eq using fun i => (v i).2
  refine le_trans (le_of_eq (congrArg _ ?_)) ((h r (fun i => ⟨s i, mem i⟩) (c · |>.unop)).trans ENNReal.mul_div_le)
  rw [← e, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← eq]; rfl

theorem leak_invarianceDefect_hom_eq_zero (q : X.Near D Q) (l : g.1.1 + D ≤ g'.1.1) (s : Z.ring) (m : ∀ n, s.1 n ∈ (Z.model.variety n).𝒜 (Q n)) : quotientImageDimLeak (up N g) (up N g') (Z.hom s) = 0 := by
  obtain ⟨a, b, ha, hb, _, u, e⟩ := exists_slow q.polytope m
  have := leak_invarianceDefect_le_add_mul_right (N' := up N g') (fg_up N g) u (Z.hom s)
  rwa [e, ha.quotientImageDimLeak_limit_eq_zero big N q l, hb.quotientImageDimLeak_limit_eq_zero big N .zero (add_zero g.1.1).le, add_zero, nonpos_iff_eq_zero] at this

theorem smul_mem_up (s : Z.ring) (m : s.1 ∈ Z.model.all.sec D) (l : g.1.1 + D ≤ g'.1.1) {ξ} (k : ξ ∈ up N g) : Z.hom s • ξ ∈ up N g' := by
  obtain e | ⟨U, Q, q, le, m⟩ := m
  · simp [show s = 0 from Subtype.ext e]
  refine (saturated_up N g').eq_zero_iff.1 (show quotientImageDimLeak (up N g) (up N g') (Z.hom s) = 0 from ?_) ⟨ξ, k, rfl⟩
  refine nonpos_iff_eq_zero.1 ((ge_of_tendsto ((tendsto_margin N big.nonneg g).add (tendsto_margin N big.nonneg g'))
    (eventually_nhdsWithin_of_forall fun δ p => ?_)).trans_eq (add_zero 0))
  obtain ⟨R, r⟩ := X.exists_near (big.smul p).convex
  obtain ⟨τ, a, b, u⟩ := Z.model.exists_terms q r (big.smul p).pos ((Tests.Tower.mem_sec q).2 m)
  lift τ to Z.ring using let ⟨_, _, _, _, m, _⟩ := exists_slow r.polytope a; m
  rw [← coe_margin p] at r
  have near {g'} {y} (z : quotientImageDimLeak (up N g) (up N (g' + margin H δ)) y = 0) : quotientImageDimLeak (up N g) (up N g') y ≤ Rk (N.sec (g' + margin H δ)) (N.sec g') :=
    (Rk.triangle _ (up N (g' + margin H δ)) _).trans ((add_le_add z.le (FormsAsCovers.Near.Lift.Semi.Rk_le ..)).trans_eq (zero_add _))
  refine (leak_invarianceDefect_le_add_mul_right (fg_up N g) (isUnit_iff_rank.2 ((norm_eq τ).trans (isUnit_iff_rank.1 u))) _).trans
    (add_le_add (near (leak_invarianceDefect_hom_eq_zero big N r le_rfl τ a)) (near (map_mul Z.hom s τ ▸ leak_invarianceDefect_hom_eq_zero big N (q.add r) ?_ (s * τ) b)))
  exact (add_assoc ..).ge.trans (add_le_add ((add_le_add le_rfl le).trans l) le_rfl)

end Extension
end FormsAsCovers.Summit.Near
