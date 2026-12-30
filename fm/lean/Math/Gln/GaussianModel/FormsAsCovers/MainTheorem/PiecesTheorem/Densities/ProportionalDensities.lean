import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.RoundingPair
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SmallSection

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Tests.Limit (Lim big Tends piMod)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open scoped NNReal ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Module ℝ G] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {η : ℝ}

theorem Alike.exists_weighted [HasStandard 𝔸] {R : Bool → Type} [∀ k, Ring (R k)] [∀ k, Algebra ℚ (R k)] [∀ k, BigLength (R k)] {c : Bool → ℝ≥0} (c0 : ∀ k, 0 < c k) {V : ∀ k, GrMod 𝒜 (ModuleCat.{0} (R k))}
    {M : ∀ k, GrMod 𝒜 (Spaces (R k))} {Q : ∀ k, 𝔸.Mod (R k)} (alike : Alike (R := fun k _ => R k) (window κ h (reach r)) (pure ()) (fun k _ => c k) fun k _ => V k) (am : IsAmple A h)
    (moves : Rate.Moves 𝒜 .univ) (kills : κ.kill = ∅) (units : κ.unit = ∅) (η0 : 0 ≤ η) (cast : ∀ k, Casts (V k) ((rowModuleFunctor _ 𝒜).obj (M k)) κ h (reach r) (η / c k))
    (near : ∀ k, IsNear κ h (reach r) (M k) (Q k) (η / c k)) :
    letI γ θ := (4 * reach r) ^ 2 * ∑ k, c k * κ.gauge h θ (Q k)
    ∃ (T : Type) (_ : Ring T) (_ : Algebra ℚ T) (_ : BigLength T) (V : GrMod 𝒜 (Spaces T)), ∀ k, ∃ (E : 𝔸.Mod T) (X Z : 𝔸.Mod (R k)),
      E.obj.chi = (c k : ℝ) • ((Q k).obj.chi - X.obj.chi - Z.obj.chi) ∧ size h X + size h Z ≤ 2 * reach r ^ 2 * (η / c k) ∧
      IsNear κ h (reach r) V E (3 * ((1 + 4 * cost r (reach r) * reach r ^ 2) * η)) ∧ κ.Under h γ E ∧ ∀ F ∈ [X, Z], κ.Has h F ∧ κ.Under h (γ · / c k) F := by
  obtain ⟨a, b, K, C, one, le, big, win⟩ := (exists_reach r).choose_spec.1
  rw [← reach_def] at le big
  have := cost_twist_constant_pos r (reach r); have big : C ≤ reach r := by linarith
  choose σ w using fun k => win ⟨⟨A, ⟨R k⟩⟩, moves, h, am, κ⟩
  choose E X Z n narrow add light all using fun k => (near k).narrow (w k) ⟨fun _ m => (kills.le m).elim, fun _ m => (units.le m).elim⟩ le
  replace c0 k : (0 : ℝ) < c k := c0 k
  have under {k F} (o : F ∈ [E k, X k, Z k]) : κ.Under h (fun θ => (4 * reach r) ^ 2 * (∑ k, c k * κ.gauge h θ (Q k)) / c k) F := fun θ m => ((all k F o).2 θ m).trans <| by
    dsimp only; rw [mul_div_assoc]
    exact mul_le_mul (by gcongr) ((le_div_iff₀' (c0 k)).2 (single_le_sum (f := fun k => c k * κ.gauge h θ (Q k)) (fun k _ => mul_nonneg (c k).2 (Kind.gauge_nonneg m.1)) (mem_univ k)))
      (Kind.gauge_nonneg m.1) (by positivity)
  obtain ⟨T, _, _, _, V, key⟩ := alike.exists_chi (M := fun k _ => M k) (η := (1 + 4 * cost r (reach r) * reach r ^ 2) * η) (ω := fun θ => (4 * reach r) ^ 2 * ∑ k, c k * κ.gauge h θ (Q k))
    (fun k _ => w k) am (by positivity) (fun k a => ⟨c k * len ((M k).obj a), .of_forall fun _ => le_rfl⟩) (fun _ _ _ y m => (units.le m).elim) (fun k _ => cast k)
    (fun k _ => (mul_div_cancel₀ η (c0 k).ne').trans_le <| le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))) (fun k _ => n k) 
    (fun k _ => by rw [mul_left_comm, mul_div_cancel₀ η (c0 k).ne']; gcongr) (fun k _ => narrow k)
    (fun k θ m _ => (le_div_iff₀' (c0 k)).1 (under (.head _) θ m)) (by
      simpa only [zero_mul, add_zero, sum_const_zero, mul_zero] using! ((tendsto_finsetSum univ fun k _ =>
        ((near k).has.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size h (Q k)))).const_mul (c k : ℝ)).const_mul ((4 * reach r : ℝ) ^ 2)))
  refine ⟨T, ‹_›, ‹_›, ‹_›, V, fun k => ?_⟩
  obtain ⟨F, x, y, t⟩ := key k
  refine ⟨F, X k, Z k, funext fun g => ?_, (light k).trans (by have := c0 k; gcongr), x, y, fun F m => ⟨(all k F (.tail _ m)).1, under (.tail _ m)⟩⟩
  rw [← tendsto_const_nhds_iff.1 (t g)]
  exact congrArg ((c k : ℝ) * ·) (by simp only [Pi.sub_apply]; linarith only [add k (t := (·.obj.chi g)) fun _ _ _ e _ _ _ => chi_additive _ _ g e])

end FormsAsCovers.Summit.Generic

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Space (polar)
open Generic (Alike Casts IsNear window reach)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {b l : Deg H} {a r η : ℝ} {ω : ℝ → ℝ} {U : P → ℝ}

variable (Y l ω η) in
structure Rounded where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  Q : (Y.all.axes H).Mod R
  V : GrMod (Y.all.deg H) (ModuleCat.{0} R)
  c : ℝ≥0
  pos : 0 < c
  under : (thicks Y H).Under l (ω · / c) Q
  reads : Reads l V Q (η / c)

namespace Rounded
attribute [instance] ring algebra big
variable (T : Rounded Y l η ω)

def chi : Deg H → ℝ := (T.c : ℝ) • T.Q.obj.chi

def Like (T' : Rounded Y l η ω) : Prop := ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window (bare Y H) l (reach d)) (b : β → window (bare Y H) l (reach d)) (s : α → β → _),
  (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) →
    T.c * Grand.ParametrisedFamilies.gauge _ (Generic.matrix T.V (a ·) (b ·) s).range ⊥ = T'.c * Grand.ParametrisedFamilies.gauge _ (Generic.matrix T'.V (a ·) (b ·) s).range ⊥

theorem has (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) : (thicks Y H).Has l T.Q := by
  constructor
  any_goals exact fun _ => False.elim
  exact squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (eventually_of_mem (Icc_mem_nhdsGT one_pos) fun θ m =>
    (le_add_of_nonneg_right (mul_nonneg m.1 (size_nonneg ..))).trans (T.under θ m)) (by simpa using lim.div_const (T.c : ℝ))

theorem alike {T : Bool → Rounded Y l η ω} (h : (T true).Like (T false)) :
    Alike (R := fun j _ => (T j).R) (window (thicks Y H) l (reach d)) (pure ()) (fun j _ => (T j).c) fun j _ => (T j).V := by
  have fin j {a} (i : a ∈ window (bare Y H) l (reach d)) := (T j).reads.1.choose_spec.1.1 i
  refine ⟨fun j _ i => ⟨(T j).c * ENNReal.toNNReal _, .of_forall fun _ => by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (fin j i)]⟩,
    fun a b t mem => ⟨_, ?_, Bool.forall_bool.2 ⟨tendsto_const_nhds, tendsto_const_nhds.congr fun _ => (h a b t mem).symm⟩⟩⟩
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_ ((Generic.erank_gauge (ModuleCat.ofHom (Generic.matrix (T false).V (a ·) (b ·) t))).ge.trans (imageLength_le_tgt _)))
  refine ne_top_of_le_ne_top ?_ (objectLength_le_of_mono (ModuleCat.biproductIsoPi ((T false).V.obj <| b ·)).inv)
  rw [objectLength_biproduct]; exact ENNReal.sum_ne_top.2 fun j _ => fin false (b j).2

end Rounded

set_option maxHeartbeats 1600000 in
theorem HasNorm.like {𝒯} (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (η0 : 0 ≤ η) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ l : Deg H, IsConvex (l.1 - U) → IsConvex (l - r • (polar H + N • b)).1 → ∀ T : Bool → Rounded Y l η ω, (T true).Like (T false) → ∀ τ ∈ 𝒯 l,
      |τ (T true).chi - τ (T false).chi| ≤ a * Generic.Scale.slack d * η + ε := by
  by_contra bad
  obtain ⟨N, late, bad⟩ := exists_seq_forall_of_frequently ((not_eventually.1 bad).and_eventually (eventually_ge_atTop 0))
  simp only [not_forall, forall_and] at bad
  obtain ⟨bad, N0⟩ := bad
  choose l inside rest T like τ admits no using bad
  replace late := late.mono_left Nat.hyperfilter_le_atTop
  have o (i) : Holds (X := X) (l i) (polar H + N i • b) r := ⟨r0, add_mem (by exact H.2) ((X.self.all.rich H).nef.smul_mem (x := b) (N0 i) nb), rest i⟩
  have am (i) : IsAmple (Y.all.rich H) (l i) := ⟨r, r0, (o i).round (N0 i) nb⟩
  have long : AreLong b U (Y := fun _ => Y) l (fun _ => thicks Y H) (hyperfilter ℕ) := ⟨nb, r, r0, 0, N, late, .of_forall fun i => ⟨o i, inside i, fun n _ =>
    let ⟨z, inj, mem⟩ := exists_injective Y ((Y.all.rich H).nef.smul_mem (x := l i - r • (polar H + N i • b)) (show 0 ≤ (n : ℝ)⁻¹ by positivity) (rest i))
    ⟨z, mem, fun _ j _ => ⟨mul_mem_injective inj j, mul_mem_injective j inj⟩⟩⟩⟩
  choose M casts roof using fun i j => (T i j).reads.near
  choose S _ _ _ V F A B chi light near under ends using fun i => Alike.exists_weighted (κ := thicks Y H) (M := M i) (Q := (T i · |>.Q)) (T i · |>.pos) (Rounded.alike (like i)) (am i)
    (Frame.moves ..) rfl rfl η0 (fun j => ⟨(casts i j).1, (casts i j).2⟩) fun j => ⟨(T i j).has lim, roof i j, (T i j).reads.regular⟩
  have small {δ : ℝ} (p : 0 < δ) : ∀ᶠ θ in 𝓝[>] 0, θ ∈ Icc 0 1 ∧ ∀ i, (4 * reach d) ^ 2 * ∑ j, (T i j).c * (thicks Y H).gauge (l i) θ (T i j).Q ≤ δ := by
    filter_upwards [((lim.add lim).const_mul ((4 * reach d : ℝ) ^ 2)).eventually_le_const (u := δ) (by simpa), Icc_mem_nhdsGT one_pos] with θ k m
    have le i j := (le_div_iff₀' (NNReal.coe_pos.2 (T i j).pos)).1 ((T i j).under θ m)
    exact ⟨m, fun i => by grw [Fintype.sum_bool, le, le, k]⟩
  obtain ⟨σ, ext⟩ := (Generic.exists_reach d).choose_spec.2 (hyperfilter ℕ) (L := stage S (fun _ => thicks Y H) am) (.of_forall fun _ => ⟨fun _ => False.elim, fun _ => False.elim⟩)
    (norm.isDeepTest (c := a⁻¹) (by rw [abs_inv, abs_of_pos a0]; exact inv_mul_le_one) long (.of_forall admits))
  rw [← Generic.reach_def] at ext
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt ε0 (2 * a + 4)
  have middle (j) := Generic.abs_rank_sub (L := stage S (fun _ => thicks Y H) am) (M := V) (Q := (F · j)) ext (fun _ p => (small p).mono fun θ k =>
    .of_forall fun i => ⟨(near i j).has, (under i j θ k.1).trans (k.2 i)⟩) (.of_forall (near · j)) δ0
  have side (j) (G : ∀ i, _) (m : ∀ i, G i ∈ [A i j, B i j]) := norm.deep (R := (T · j |>.R)) (E := G) (μ := fun i => (T i j).c⁻¹) long (.of_forall fun i => (ends i j _ (m i)).1)
    (fun _ p => (small p).mono fun θ k => .of_forall fun i => ((ends i j _ (m i)).2 θ k.1).trans (div_le_div_of_nonneg_right (k.2 i) (T i j).c.2)) δ0
  obtain ⟨i, all⟩ := (eventually_all.2 fun j => (middle j).and ((side j (A · j) fun _ => .head _).and (side j (B · j) fun _ => .tail _ (.head _)))).exists
  have key (j) : |τ i (T i j).chi - a * σ V| ≤ a * Generic.Scale.slack d * η / 2 + (a + 2) * δ := by
    obtain ⟨x, y, z⟩ := all j
    have p : (0 : ℝ) < (T i j).c := (T i j).pos
    have ends : |(T i j).c * (τ i (A i j).obj.chi + τ i (B i j).obj.chi)| ≤ a * (2 * reach d ^ 2 * η) + 2 * δ := by
      grw [abs_mul, abs_of_pos p, abs_add_le, y (by simp [IsAnnihilatedByEquations]) _ (admits i), z (by simp [IsAnnihilatedByEquations]) _ (admits i), add_add_add_comm, ← mul_add, light i j]
      exact le_of_eq (by push_cast; field_simp; ring)
    rw [show τ i (T i j).chi - a * σ V = a * (a⁻¹ * τ i (F i j).obj.chi - σ V) + (T i j).c * (τ i (A i j).obj.chi + τ i (B i j).obj.chi) by
      rw [chi, Rounded.chi, map_smul, map_smul, map_sub, map_sub, smul_eq_mul, smul_eq_mul]; field_simp; ring]
    grw [abs_add_le, ends, abs_mul, abs_of_pos a0, abs_sub_comm, x, Generic.Scale.slack]; linarith only
  exact no i (by grw [abs_sub_le _ (a * σ V), key, abs_sub_comm, key, ← lt]; linarith only)

end FormsAsCovers.Summit.Strong
