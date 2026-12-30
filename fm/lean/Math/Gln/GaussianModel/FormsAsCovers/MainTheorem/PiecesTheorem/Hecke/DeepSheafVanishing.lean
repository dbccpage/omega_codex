import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PencilTransport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.StrictTransformNode
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingOperators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (polar sup_div inf_div)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Set P} {B H : (convex P).Convex} {V : AddSubgroup (P → ℝ)} {Z U υ f u v : P → ℝ}
  {L : List (P → ℝ)} {C δ : ℝ} {ξ : Tests.Poly P} {r : ℕ} {c : Class Z} {Y : X.Over}

theorem div_of_deg (m : u ∈ Deg B) : u ∈ (whole P).Div := m.choose_spec.div

theorem exists_dom_deg {b g : Deg H} (e : b.1 = B) (m : g.1 ∈ Deg B) : ∃ x ≥ (1 : ℝ), Dom (X.self.all.rich H) (x • b) g :=
  let ⟨x, k⟩ := m; ⟨max x 1, le_max_right .., .of_le (show b.1 ∈ (convex P).Convex from e ▸ B.2) (show (convex P).Dominates (x • b.1) g from e ▸ k) (le_max_left ..)⟩

theorem absorbs_deg {b g : Deg H} (e : b.1 = B) (m : g.1 ∈ Deg B) : Absorbs X b g := (exists_dom_deg e m).imp fun _ => .imp_left one_pos.trans_le

variable (X B V Z υ f L) in
structure Stage : Prop where
  le : ∀ u ∈ V, u ∈ Deg B
  sup {u v : P → ℝ} : u ∈ V → v ∈ V → u ⊔ v ∈ V
  legs : ∃ z ∈ V, ∃ z' ∈ V, IsLeg X z ∧ IsLeg X z' ∧ z ⊓ z' = Z
  line : υ ∈ V
  lines : ∀ v ∈ υ :: L, v ∈ units P ∧ |v| ∈ Deg B ∧ v ⊔ 0 ∈ Deg B
  fibre : f ∈ Deg B ∧ IsConvex f ∧ f ⊓ Z = 0
  spare : IsSpare X

theorem Stage.inf (s : Stage X B V Z υ f L) (a : u ∈ V) (b : v ∈ V) : u ⊓ v ∈ V := by simpa [neg_sup] using neg_mem (s.sup (neg_mem a) (neg_mem b))

theorem Stage.node (s : Stage X B V Z υ f L) : Z ∈ V := let ⟨_, a, _, b, _, _, e⟩ := s.legs; e ▸ s.inf a b

variable (X B V Z U υ f L) in
def Nears : Prop := ∃ W ∈ Deg B, 0 ≤ W ∧ ∃ k : ℕ, ∀ n : ℕ, ∃ (s : Finset (P → ℝ)) (G : P → ℝ),
  (∀ u ∈ s, u ∈ units P ∧ u ∈ V ∧ (∀ p, 0 < Z p → u p ≤ U p) ∧ ∀ᶠ H in polars P, X.IsBig H.1 → IsPencil X H (slow u υ L) f) ∧ 0 ≤ G ∧
    (convex P).Dominates ((2 ^ (n + k) : ℝ) • B.1) G ∧ G ≤ ∑ u ∈ s, (u - υ ⊔ 0) ⊔ 0 ∧ Z - υ ⊔ 0 ≤ ((n.factorial : ℝ) ^ 2)⁻¹ • W + G

namespace Class

set_option maxHeartbeats 800000 in
theorem vanishes_strict (node : IsNode Ω Z) (st : Stage X B V Z υ f L) (near : Nears X B V Z U υ f L) (dies : c.PolynomialsVanishOn d (U - (r : ℝ) • Z))
    (times : c.Times ((υ ⊔ 0) ⊓ (r : ℝ) • Z) ξ) :
    ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b G : Deg H⦄, b.1 = B → G.1 = (Z - υ ⊔ 0) ⊔ 0 → Vanishes X (polyTest d H ξ L) b G := by
  classical
  obtain ⟨⟨W, mW, pW, n₀, near⟩, C, C0, δ, δ0, moves⟩ := And.intro near (exists_transports d)
  choose s G good pG dom sum le using near
  have pt := st.sup st.line (zero_mem _)
  have mD : (υ ⊔ 0) ⊓ (r : ℝ) • Z ∈ V := st.inf pt (Nat.cast_smul_eq_nsmul ℝ r Z ▸ nsmul_mem st.node r)
  filter_upwards [polars_mem (Space.mem_div B.2), times.value X L, dies.model X L, c.exists_norm X node,
    eventually_countable_forall.2 fun n => (eventually_all_finset (s n)).2 fun u m => (good n u m).2.2.2.and <| vanishes_unit node
      (dies.mono (F' := u - (r : ℝ) • Z) node.div (sub_mem (div_of_deg (st.le _ (good n u m).2.1)) (Submodule.smul_mem _ _ node.div))
        ⟨1, zero_le_one, fun p z _ => by simpa using (good n u m).2.2.1 p z⟩) r.cast_nonneg (good n u m).1 (st.lines · · |>.1) times st.fibre.2.1 st.fibre.2.2
      (moves st.spare) C0 δ0]
    with H mB val ex norm unit big b G₀ eb eG
  have up {u} (m : u ∈ V) : u ∈ Deg H := deg_le mB (st.le u m)
  have nef : b ∈ nefs H := show b.1 ∈ (convex P).Convex from eb ▸ B.2
  have cover (n) (t : Finset _) (l : t ⊆ s n) (G : Deg H) (p : 0 ≤ G.1) (k : G.1 ≤ ∑ u ∈ t, (u - υ ⊔ 0) ⊔ 0) : Vanishes X (polyTest d H ξ L) b G := by
    have mem {u} (m : u ∈ s n) := st.sup (sub_mem (good n u m).2.1 pt) (zero_mem _)
    induction t using Finset.induction generalizing G with
    | empty =>
      refine .of_large nef p big <| .of_forall fun _ _ _ ε e => .of_forall fun N h _ Y _ E m _ _ mod z => ?_
      rw [show G = 0 from Subtype.ext (k.antisymm p), smul_zero, Killed, Cox.form_zero] at z
      rw [(additive_value _).zero (FinPart.isZero_iff.2 ((Mods.avoids_one _).isZero (Mods.nil_of_kills z))), abs_zero]
      exact mul_nonneg e.le ((size_nonneg h E).trans mod.size)
    | insert u t o ih =>
      obtain ⟨m, l⟩ := Finset.insert_subset_iff.1 l
      have rest := V.sum_mem fun u m => mem (l m)
      have pos : 0 ≤ ∑ u ∈ t, (u - υ ⊔ 0) ⊔ 0 := Finset.sum_nonneg fun _ _ => le_sup_right
      have o' := (good n u m).2.1
      have sl : slow u υ L ∈ Deg B := add_mem (add_mem (st.le _ (st.sup o' (neg_mem o'))) (list_sum_mem (List.forall_mem_map.2 fun v m => (st.lines v m).2.1)))
        (st.le _ (st.sup o' pt))
      exact .add (W := ⟨_, up (mem m)⟩) (G' := ⟨_, up rest⟩) nef p big ((unit n u m).2 big ((unit n u m).1 big) nef rfl
        (rfl : (⟨_, deg_le mB sl⟩ : Deg H).1 = _) (rfl : (⟨_, deg_le mB st.fibre.1⟩ : Deg H).1 = _)
        (exists_dom_deg eb (add_mem sl st.fibre.1))) (ih l _ pos le_rfl) le_sup_right pos (absorbs_deg eb (st.le _ (mem m))) (absorbs_deg eb (st.le _ rest))
        (k.trans_eq (Finset.sum_insert o))
  refine .limit (W := ⟨W, deg_le mB mW⟩) nef (eG ▸ le_sup_right) big pW (absorbs_deg eb mW) (absorbs_deg eb (eG ▸ st.le _ (st.sup (sub_mem st.node pt) (zero_mem _)))) ?_
    fun K η p => ?_
  · have all {u} (m : u ∈ Deg B) : ∀ᶠ x in atTop, ∀ {N h Y} (a : Above b 1 N h), (sized (a.ample (X := X) (Y := Y) nef one_pos)).Dom x ((N : ℝ) • u) := by
      obtain ⟨x, p, k⟩ := absorbs_deg (X := X) (g := ⟨u, deg_le mB m⟩) eb m
      exact (eventually_ge_atTop _).mono fun _ l N _ Y a =>
        (sized_dom (Y := Y) (g := (N : ℝ) • (⟨u, deg_le mB m⟩ : Deg H)) _ ((a.dom (Y := Y) one_pos p.le k).congr rfl)).mono l
    obtain ⟨x, one, dD, dL⟩ := ((eventually_ge_atTop 1).and ((all (st.le _ mD)).and
      ((eventually_all_finite L.finite_toSet).2 fun v m => all (st.lines v (.tail _ m)).2.2))).exists
    obtain ⟨⟨e, e0, norm⟩, n, price⟩ := And.intro (norm 1 one_pos) (price_exists_degreeNormBound_eq_pow (Cox.const d 0))
    refine ⟨((2 * x) ^ n) ^ 2 * (e * ((2 * x) ^ n) ^ L.length), by positivity, fun N h a Y E => ?_⟩
    obtain ⟨t, g, -⟩ := ex Y N
    have am := a.ample (Y := Y) nef one_pos
    have eff : (theory H Y).Eff _ := ⟨(div_theory H Y).ge (up mD), le_inf le_sup_right (smul_nonneg r.cast_nonneg node.nonneg)⟩
    rw [val g, ← res_nsmul eff (g.1.mono fun M y => (on_right M y).of_smul), ← price (sized am) rfl, ← size_out]
    exact (thick_top.isTest_res (T := sized am) (eff_smul eff N.cast_nonneg) ((norm am (a.polar nef one_pos)
      ((isTest_points (sized_euler am) one fun v m => dL v m a).mono fun _ _ => trivial) g).mono fun M y => (on_right M y.2.of_smul).of_smul) one (dD a)).le trivial
  obtain ⟨n, x, y⟩ := ((((FloorSemiring.tendsto_pow_div_factorial_atTop K).mul_const (K ^ n₀)).eventually_le_const (show _ < η by simpa)).and
    ((FloorSemiring.tendsto_pow_div_factorial_atTop 1).eventually_le_const p)).exists
  refine ⟨n + n₀, n.factorial, ⟨G n, deg_le mB ⟨_, dom n⟩⟩, (div_le_iff₀ (by positivity)).1 (by rwa [pow_add, mul_div_right_comm]), cover n _ le_rfl _ (pG n) (sum n), pG n,
    show (convex P).Dominates ((2 ^ (n + n₀) : ℝ) • b.1) (G n) by rw [eb]; exact dom n,
    eG.trans_le <| sup_le ((le n).trans (add_le_add_left (smul_le_smul_of_nonneg_right ?_ pW) _)) (add_nonneg (smul_nonneg (by positivity) pW) (pG n))⟩
  grw [← y]; simp [sq, div_eq_mul_inv]

end Class

set_option maxHeartbeats 800000 in
theorem Class.always (node : IsNode Ω Z) (st : Stage X B V Z υ f L) (near : Nears X B V Z U υ f L) (dies : c.PolynomialsVanishOn d (U - (r : ℝ) • Z)) (one : 1 ≤ r) :
    ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = B → ∀ R > 0, ∀ᶠ j : ℕ in atTop, ∀ C > 0, ∀ k : ℕ, Always X b R fun N h Y σ E ε =>
      Above b R (j * N) h → ∀ ⦃I⦄,
      IsShare σ E I h (supportFrameCostConst d) C (Y.all.rich H) → σ.Between (-(Real.pi / 4)) (1 / 4) I → (theory H Y).Kills (k • N • Z) (ob I) →
      ∀ t, c.Gives (theory H Y) euler t → |(theory H Y).op (points N (υ :: L)) t (ob I)| ≤ ε := by
  have pt := st.sup st.line (zero_mem _)
  have dv {u} (m : u ∈ V) := div_of_deg (st.le u m)
  have dD := inf_div (dv pt) ((whole P).Div.smul_mem r node.div)
  have pD : 0 ≤ (υ ⊔ 0) ⊓ (r : ℝ) • Z := le_inf le_sup_right (smul_nonneg r.cast_nonneg node.nonneg)
  have mG := st.sup (sub_mem st.node pt) (zero_mem _)
  obtain ⟨ξ, times⟩ := c.exists_poly node.div dD pD r.cast_nonneg inf_le_right
  obtain ⟨z, mz, z', mz', leg, leg', eZ⟩ := st.legs
  have null : .X (υ ⊔ 0) ∈ (whole P).null (υ ⊔ 0) := Space.cls_eq_zero.1 <| Space.cls_flat ⟨⟨_, unit_convex (st.lines υ (.head _)).1, by intro; simp +contextual [le_of_lt]⟩,
    _, unit_convex (neg_mem (st.lines υ (.head _)).1), by intro; simp +contextual [le_of_lt]⟩ (dv pt)
  filter_upwards [polars_mem (Space.mem_div B.2), Times.value X L times, vanishes_strict node st near dies times, polars_true X (eventually_theories_of_rich (Space.eventually_inf node.div (dv pt))),
    polars_sized X (mem_zero.1 (degree_zero node.div (dv pt) (Space.null_mono null fun _ _ => inf_le_right))), c.exists_norm X node,
    polars_true X (eventually_theories_of_rich (res_eq_on (dv pt) dD (dv mG) pD inf_le_left fun p => by
      have := le_mul_of_one_le_left (node.nonneg p) (Nat.one_le_cast.2 one); dsimp; clear * - this; grind))]
    with H mB val van inf null norm same big b eb R R0
  have up {u} (m : u ∈ V) : ∃ g : Deg H, g.1 = u ∧ Absorbs X b g := ⟨⟨u, deg_le mB (st.le u m)⟩, rfl, absorbs_deg eb (st.le u m)⟩
  have div {u} (m : u ∈ V) (Y : X.Over) := (div_theory H Y).ge (deg_le mB (st.le u m))
  have nef : b ∈ nefs H := show b.1 ∈ (convex P).Convex from eb ▸ B.2
  obtain ⟨⟨G, eG, aG⟩, G₂, e₂, a₂⟩ := And.intro (up mG) (up (add_mem mG mG))
  have pG : 0 ≤ G.1 := le_sup_right.trans eG.ge
  have p₂ : 0 ≤ G₂.1 := (add_nonneg le_sup_right le_sup_right).trans e₂.ge
  replace van := (van big eb eG).add nef p₂ big (van big eb eG) pG pG aG aG (by rw [e₂, eG])
  have wall {z} (m : z ∈ V) (leg : IsLeg X z) : ∀ᶠ j : ℕ in atTop, ∀ ⦃N h⦄, Above b R (j * N) h → HasWall X h N z (υ ⊔ 0) := by
    obtain ⟨⟨x, ex, a⟩, ⟨y, ey, b⟩, w, ew, c⟩ := And.intro (up m) (And.intro (up (st.inf m pt)) (up (sub_mem m (st.inf m pt))))
    filter_upwards [a.small_mul nef R0, b.small_mul nef R0, c.small_mul nef R0] with j a b c N h k using ⟨leg, x, y, w, ex, ey, ew, a k, b k, c k⟩
  filter_upwards [wall mz leg, wall mz' leg', a₂.small_mul nef R0] with j s s' sG C C0 k ω lim ε e
  have c1 := one_le_supportFrameCostConst d
  have K0 : 0 < wallCostConstant d k := by unfold wallCostConstant; positivity
  filter_upwards [van.parts nef p₂ R0 (mul_pos two_pos (mul_pos K0 C0)) lim (ε / (k + 1) ^ 2) (by positivity), eventually_gt_atTop 0]
    with N van N0 h a Y σ E m F fine mod a' I sh narrow kill t g
  have am := a.ample (Y := Y) nef R0
  replace g := g.op (points N L)
  have test := (norm R R0).choose_spec.2 am (a.polar nef R0) ((thick_liesOn (T := sized am) Z).exists_op ((sized_euler am).mono fun _ _ => trivial) (points N L)).choose_spec g
  have on : (theory H Y).LiesOn Z (ob I) := kill.liesOn.of_le (k * N) (by simp [mul_assoc])
  have eq : (theory H Y).op (points N (υ :: L)) t (ob I) = N * (theory H Y).op (.X (υ ⊔ 0)) ((theory H Y).op (points N L) t) (ob I) :=
    (congrFun op_mul _).trans ((thick_liesOn Z).op_X_smul test on (div pt Y) N)
  obtain ⟨Q, oQ, sQ, kQ, le⟩ := exists_transform F.1 N0 (s a') (s' a') eZ le_sup_right (div st.node Y) (div mG Y) ((thick_liesOn Z).additive_op g.1 (.X (υ ⊔ 0)))
    (fun M x y => null am _ _ test M (inf Y M x y)) narrow kill
  have := van a F fine mod (sG a') (sh.trans sQ C0.le K0.le) (((Y.all.cox H).killed_ord (g := N • G₂) (nsmul_nonneg p₂ N)).1 (by rw [← e₂] at kQ; exact kQ))
  rw [val g, ← same Y (g.1.mono fun _ o => o.1.mono fun p _ => sup_le (sub_le_self Z le_sup_right) node.nonneg p)
    (kQ.liesOn.of_le (N * 2) (by simp [mul_two, add_mul])), (thick_liesOn Z).res_eq_op ⟨div pt Y, le_sup_right⟩ g.1 oQ, abs_mul] at this
  grw [eq, abs_mul, le, mul_left_comm, this]; exact le_of_eq (by field)

end FormsAsCovers.Summit.Hecke
