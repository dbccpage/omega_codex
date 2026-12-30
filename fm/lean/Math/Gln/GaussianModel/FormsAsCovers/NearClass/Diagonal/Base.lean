import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.TailTerms
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Points
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.FractionField
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.GeneratedField
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety Powers
open OpHom (ofFEmb)
variable {L : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {F : CoverField L} {Y : Set (Op F.lin)} {𝓣 : F.Two} {η : ℝ}
  {E : Type} [AddCommGroup E] [Module ℚ E] {n : ℕ} (X : Grand.Variety (Op F.sqConsts.lin) E n) (φ : Op F.Sq →ₒ X.F) {D D' : Val E → ℝ}

variable (𝓣) in
def HasPoles (a : SitedFieldEmbedding F.lin F.Sq) (D : Val E → ℝ) : Prop :=
  0 ≤ D ∧ ∀ d : ℚ, 0 < d → Tendsto (fun i => {φ (ofFEmb a ((power 𝓣 d i)⁻¹).1)}) late (X.sections ((d : ℝ) • D))

variable {X φ}

theorem IsLeg.hasUnits {a C W} {r w : ℝ} (h : IsLeg (k := F.sqConsts) a (withPowers 𝓣 Y) C) (p : HasPoles 𝓣 X φ a D) (m : W ∈ X.sections (w • D)) (l : r ∈ Set.Ioo 0 w)
    (one : w ≤ 1) : HasUnits C (fun u => ∀ g : 𝔖, {φ (g • u)} ∈ W) r := by
  have mem {c : ℝ} (l : c ≤ w) : ∀ᶠ N in X.sections (c • D), ∀ u, N = {φ u} → ∀ g : 𝔖, {φ (g • u)} ∈ W :=
    X.sections_mono (smul_le_smul_of_nonneg_right l p.1) ((X.eventually_span m).mono fun N k u e g => k g⁻¹ _ (by simp) (by simp [e]))
  refine ⟨(Set.mem_ofPred.1 (X.one_mem_sections (X.sections_mono (zero_smul ℝ D).ge (mem (l.1.trans l.2).le)))) 1 (by rw [map_one]; rfl), fun c ε z le q => ?_⟩
  obtain ⟨δ, δ0, small⟩ := exists_rat_btwn (lt_min one_pos (show 0 < ε / 10 by positivity))
  rw [lt_min_iff] at small
  obtain ⟨i, k, v⟩ := (((p.2 c z).eventually (mem (le.trans l.2.le))).and
    (Nat.hyperfilter_le_atTop (eventually_vanishing 𝓣 z (by linarith [l.2]) ⟨δ0, small.1.le⟩))).exists
  obtain ⟨g, -, o⟩ := exists_move Set.countable_empty C.countable (by simp) (OpField.lies (power 𝓣 c i).1)
  refine ⟨⟨ofFEmb a (g • (power 𝓣 c i).1), ofFEmb a (g • ((power 𝓣 c i)⁻¹).1), ?_, ?_⟩, (ofFEmb a).lies_iff.2 o,
    (h.lowers g (.inr ⟨(c, i), rfl⟩) o v).mono (by linarith [small.2]), fun f => by simpa [mul_smul] using k _ rfl (f * g)⟩ <;> rw [← map_mul, ← smul_mul'] <;> simp

namespace Base
variable (B : Base 𝓣 Y)

theorem rank_V {v : ℝ × ℝ} (p : 0 ≤ v) (l : v ≤ 1) : ‖B.cells.V v‖ = v.1 * v.2 :=
  (Diagonal.rank_V B.disjoint ..).trans (by rw [B.first.rank_eq p.1 l.1, B.second.rank_eq p.2 l.2])

theorem tendsto : Tendsto (‖B.cells.p ·‖) B.cells.thin (𝓝 0) :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun i => l.trans (B.seed.pos i), fun _ p => (B.seed.tiny (half_pos p)).mono fun _ l => l.trans_lt (half_lt_self p)⟩

theorem «extends» {R : Type} [OpField R] (j : Op F.sqConsts.lin →ₒ R) : B.cells.Extends j := B.seed.extends j

theorem isTailTerm_base_cells (const : ∀ a, φ (emb (Op F.sqConsts.lin) (Op F.Sq) a) = emb _ X.F a) (p : HasPoles 𝓣 X φ F.leg₁ D) (q : HasPoles 𝓣 X φ F.leg₂ D')
    (narrow : ∀ U ∈ X.sections 0, ∃ t ∈ Set.Ioc (0 : ℝ) (1 / 2), Sums X B.cells φ (t, t) U) : B.cells.IsTailTerm X φ fun v => v.1 • D + v.2 • D' := by
  refine Spanned.isTailTerm_of_spanned const (fun w ne ⟨(l : w.1 ≤ 1 / 2), (l' : w.2 ≤ 1 / 2)⟩ U m => ?_) B.seed
  obtain ⟨t, ⟨z, top⟩, sums⟩ := narrow U m
  obtain ⟨a, b⟩ := ((V_ne B.disjoint).1 ne).imp B.first.ne_zero.1 B.second.ne_zero.1
  refine ⟨(t, t), ⟨top, top⟩, (V_ne B.disjoint).2 ⟨B.first.ne_zero.2 z, B.second.ne_zero.2 z⟩, sums, fun δ δ0 => ?_⟩
  obtain ⟨n, r, i, x⟩ := B.first.exists_spans a z (by linarith) (half_pos δ0)
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos δ0) n
  obtain ⟨m, s, j, y⟩ := B.second.exists_spans b z (by linarith) θ0
  refine ⟨n * m, fun W mem => ?_⟩
  obtain ⟨V, v, mul⟩ := eventually_lmul X mem
  exact Spans.prod B.disjoint (x (B.first.hasUnits p v i (by linarith))) (y (B.second.hasUnits q mul j (by linarith))) B.first.toEven B.second.toEven
    (movable_all (P := ({φ ·} ∈ V))) (movable_all (P := fun u => ∀ ⦃s⦄, {s} ∈ V → (s * ·) '' {φ u} ∈ W)) (by linarith) fun u s h k g => by simpa using k.2 g (h.2 g)

end Base

variable (𝓣) in
def large : Filter (Σ Y, Base 𝓣 Y) := countableGenerate (.range fun x : Op F.lin × Site => {B | x.1 ∈ B.1 ∧ x.2 ∉ both B.2.cells})

instance : CountableInterFilter (large 𝓣) := inferInstanceAs (CountableInterFilter (countableGenerate _))

instance (N : Integers.Cover (thetaCode L) Z) (𝓣 : (CoverField.of N).Two) : (large 𝓣).NeBot := forall_mem_nonempty_iff_neBot.1 fun U m => by
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  have := c.to_subtype
  choose x e using fun s : S => sub s.2
  obtain ⟨B, d, -⟩ := exists_base N 𝓣 (Set.countable_range (x · |>.1)) (Set.countable_range (x · |>.2))
  exact ⟨⟨_, B⟩, l fun s m => (e ⟨s, m⟩).subset ⟨⟨_, rfl⟩, d.subset_compl_right ⟨_, rfl⟩⟩⟩

theorem eventually_large (y : Op F.lin) (s : Op F.Sq) : ∀ᶠ B in large 𝓣, y ∈ B.1 ∧ Lies (both B.2.cells)ᶜ s := by
  obtain ⟨T, c, o⟩ := exists_lies s
  have h (t) : ∀ᶠ B in large 𝓣, y ∈ B.1 ∧ t ∉ both B.2.cells := CountableGenerateSets.basic ⟨(y, t), rfl⟩
  filter_upwards [h (Classical.arbitrary _), (eventually_countable_ball c).2 fun t _ => h t] with B a b using ⟨a.1, o.mono fun t m => (b t m).2⟩

theorem generates_legs : Generates (Sum.elim (ofFEmb F.leg₁) (ofFEmb F.leg₂)) := fun φ K h y => by
  let P : SubField F.Sq := ⟨K.toClass.preimage φ.toSitedFieldEmbedding.toHom, K.closed.preimage _, fun g X m => (congrArg (K ·) (φ.toSitedFieldEmbedding.map_perm g X)).mpr (K.perm_mem g m)⟩
  have mem (x : Op F.Sq) : P x.graph ↔ K (φ x).graph := by rw [← φ.toFEmb_graph]; rfl
  have leg {a : SitedFieldEmbedding F.lin F.Sq} (h : ∀ x, K (φ (ofFEmb a x)).graph) ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι) : P (a X) :=
    mem_of_graphs (P := P.toClass.preimage a.toHom) (fun x => (congrArg (P ·) (graph_ofFEmb a x)).mp ((mem _).2 (h x))) X
  exact (mem y).1 (CoverField.mem_of_legs (leg (h <| .inl ·)) (leg (h <| .inr ·)) _)

theorem legs_induction {P : Op F.Sq → Prop} (legs : ∀ y, P (ofFEmb F.leg₁ y) ∧ P (ofFEmb F.leg₂ y)) (const : ∀ c, P (emb (Op F.sqConsts.lin) (Op F.Sq) c))
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b)) (inv : ∀ a, IsUnit a → P a → P (Ring.inverse a)) (closed : IsClosed {a | P a}) (s) : P s := by
  let _ := Blur.Skoda.withConsts (Op F.sqConsts.lin) (Op F.Sq)
  let A := ConstSubfield.adjoin (.range (Sum.elim (ofFEmb F.leg₁) (ofFEmb F.leg₂)))
  obtain ⟨s, rfl⟩ : ∃ x, A.incl x = s := Generates.mem_range generates_legs (.id _) A.incl (fun i => A.exists_incl (ConstSubfield.subset_adjoin ⟨i, rfl⟩)) s
  refine ConstSubfield.adjoin_induction ?_ (Set.forall_mem_range.2 const) add mul inv closed (A.incl_mem s)
  rintro _ ⟨y | y, rfl⟩ g
  exacts [by simpa using (legs (g • y)).1, by simpa using (legs (g • y)).2]

theorem eventually_legs (y) (p : 0 < η) : ∀ᶠ t in atBot, ∀ᶠ B in large 𝓣,
    IsPoly B.2.cells η (ofFEmb (F.flows t t) (ofFEmb F.leg₁ y)) 0 ∧ IsPoly B.2.cells η (ofFEmb (F.flows t t) (ofFEmb F.leg₂ y)) 0 := by
    obtain ⟨δ, z, small⟩ := exists_rat_btwn (lt_min one_pos (show 0 < η / 20 by positivity))
    rw [lt_min_iff] at small
    filter_upwards [F.eventually_small (Op.graph y) (pow_pos z 2)] with t size
    rw [show ofFEmb (F.flows t t) (ofFEmb F.leg₁ y) = ofFEmb F.leg₁ (ofFEmb (F.flow t) y) from Op.graph_inj.1 (by simp),
      show ofFEmb (F.flows t t) (ofFEmb F.leg₂ y) = ofFEmb F.leg₂ (ofFEmb (F.flow t) y) from Op.graph_inj.1 (by simp)]
    rw [← graph_ofFEmb] at size
    generalize ofFEmb (F.flow t) y = y at *
    have v : Vanishing (pole L) δ (0 : ℚ) (F.incl y.graph) := ⟨⟨z, small.1.le⟩, by simp, by simp, size.mono (by simp; nlinarith) le_rfl, by simpa using z.le⟩
    filter_upwards [eventually_large y (ofFEmb F.leg₁ y)] with ⟨Y, B⟩ ⟨m, o⟩
    replace o : Lies (B.σ₁.S ∪ B.σ₂.S)ᶜ y := ((ofFEmb _).lies_iff.1 o).mono (Set.compl_subset_compl.2 Set.subset_union_left)
    have poly {a C} (h : IsLeg (k := F.sqConsts) a (withPowers 𝓣 Y) C) (o : Lies C.Sᶜ y) : IsPoly C η (ofFEmb a y) 0 := fun w z l =>
      (h.isPoly (ε := 10 * δ) (by simpa using h.lowers 1 (.inl m) (by simpa) v) w z l).mono (by linarith [small.2])
    exact ⟨(poly B.first (o.mono (by simp))).left B.disjoint B.second.toEven ((ofFEmb _).lies_iff.2 o),
      (poly B.second (o.mono (by simp))).right B.disjoint B.first.toEven ((ofFEmb _).lies_iff.2 o)⟩

theorem eventually_isPoly : ∀ s : Op F.Sq, ∀ η > 0, ∀ᶠ t in atBot, ∀ᶠ B in large 𝓣, IsPoly B.2.cells η (ofFEmb (F.flows t t) s) 0 := by
  have off (t s) : ∀ᶠ B in large 𝓣, Lies B.2.cells.Sᶜ (ofFEmb (F.flows t t) s) := (eventually_large 0 _).mono fun _ h => h.2.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  refine legs_induction (fun y => ⟨fun _ p => (eventually_legs y p).mono fun _ h => h.mono fun _ => And.left,
    fun _ p => (eventually_legs y p).mono fun _ h => h.mono fun _ => And.right⟩) (fun c η p => ?_)
    (fun a b h k η p => ?_) (fun a b h k η p => ?_) (fun a u h η p => ?_) (isClosed_of_closure_subset fun a m η p => ?_)
  · refine .of_forall fun t => (off t (emb _ _ c)).mono fun B o w _ _ => ?_
    rw [ofFEmb_const (flows_const t t)] at o ⊢
    rw [add_zero]; exact (Into.const ((emb _ _).lies_iff.1 o)).mono p.le
  · filter_upwards [h _ (half_pos p), k _ (half_pos p)] with t h k
    filter_upwards [h, k] with B h k w z l using by simpa using (h w z l).add (k w z l)
  · filter_upwards [h _ (half_pos p), k _ (half_pos p)] with t h k
    filter_upwards [h, k] with B h k using by simpa using h.mul k le_rfl le_rfl
  · refine (h _ (half_pos p)).mono fun t h => h.mono fun B h w z l => ?_
    specialize h w z l; rw [add_zero] at h ⊢
    exact (h.inv B.2.seed.toEven (by rw [← map_mul, Ring.inverse_mul_cancel _ u, map_one])).mono (by linarith)
  · obtain ⟨b, h, near⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
    filter_upwards [h _ (half_pos p)] with t h
    filter_upwards [h, off t (a - b)] with B h o w z l
    rw [← add_sub_cancel b a, map_add]
    exact ((h w z l).add (.of_rank B.2.seed.toEven o)).mono (by rw [OpHom.rank_map, ← dist_eq_norm]; linarith)

theorem eventually_acts (s : Op F.Sq) (p : 0 < η) : ∀ᶠ t in atBot, ∀ᶠ B in large 𝓣, ∃ γ, B.2.cells.Acts η (ofFEmb (F.flows t t) s) γ 0 := by
  filter_upwards [eventually_isPoly (𝓣 := 𝓣) s _ (half_pos p)] with t h
  filter_upwards [h, eventually_large 0 (ofFEmb (F.flows t t) s)] with B h o
  simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using B.2.seed.acts h le_rfl o.2

end FormsAsCovers.Near.Diagonal
