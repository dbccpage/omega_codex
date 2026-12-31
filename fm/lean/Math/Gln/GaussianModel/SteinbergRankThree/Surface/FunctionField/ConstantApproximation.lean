import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.PointTypes
import Gln.GaussianModel.MaassForms.Variety.Systems
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {R U : Set Site} {ε : ℝ}

namespace Generation
variable {k : SubField Ω} {B N K : Ω.Sub ι}

open Nullstellensatz in
theorem exists_cheaper (b : k B) (n : k N) (o : On R N) (o' : On R K) {Λ : ℝ} (p : 0 ≤ Λ) :
    ∃ E, k E ∧ On R E ∧ exc N E + Λ * exc E B ≤ exc N K + Λ * exc K B := by
  obtain l | l := le_or_gt Λ 1
  · exact ⟨N, n, o, by nlinarith [excess_triangle₄ N K B, exc_nonneg N K, excess_self₃ N]⟩
  have s := isShadow_shadow (Shadow.lawSupportedIn_ind (B ⊓ N)) R
  have m : k (shadow R (Flag.ind (B ⊓ N)) (1 - Λ⁻¹)) := by
    obtain ⟨X, e⟩ := k.exists_incl (k.inf b n)
    have : shadow R (Flag.ind (k.incl X)) (1 - Λ⁻¹) = k.incl (shadow R (Flag.ind X) (1 - Λ⁻¹)) := by
      simpa using DFunLike.congr_fun (shadow_img (Shadow.lawSupportedIn_ind X) k.incl R) (1 - Λ⁻¹)
    rw [← e, this]; exact k.incl_mem _
  have best := mul_le_mul_of_nonneg_left (s.max (1 - Λ⁻¹) (Class.inf _ o' o)) p
  refine ⟨_, k.inf m n, Class.inf _ (s.mem _) o, ?_⟩
  generalize shadow R (Flag.ind (B ⊓ N)) (1 - Λ⁻¹) = E at best
  have a := mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_left (a := K) (b := N)) (le_refl B)) p
  have c := mul_le_mul_of_nonneg_left (rk_mono (inf_le_left (a := E) (b := N))) (sub_nonneg.2 l.le)
  simp only [Flag.meanOn_ind, mul_sub, ← mul_assoc, mul_inv_cancel₀ (one_pos.trans l).ne'] at best
  rw [show B ⊓ N ⊓ (K ⊓ N) = K ⊓ N ⊓ B by order, show B ⊓ N ⊓ E = E ⊓ N ⊓ B by order] at best
  rw [excess_eq_rank_sub_rank_inf₂] at a
  rw [excess_eq_rank_sub_rank_inf₂ N, excess_eq_rank_sub_rank_inf₂ N, excess_eq_rank_sub_rank_inf₂ (E ⊓ N), inf_eq_right.2 inf_le_right, inf_comm N K]
  linarith

theorem rk_pi_graph {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (X : Bool → Ω.Sub Unit) :
    rk (Lin.Sub.pi X ⊓ Θ.comap (.pull (Sum.elim (false, ·) (true, ·)))) = rk (turn Θ (X false) ⊓ X true) := by
  have e (x : Bool × Unit → Ω.M) : (fun k => x (Sum.elim (false, ·) (true, ·) k)) = Sum.elim (fun _ => x (false, ())) fun _ => x (true, ()) := by
    ext (_ | _) <;> rfl
  rw [← rk_map_eq (f := .pull (true, ·))]
  · congr 1; ext y
    simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_comap, Mat.pull_app, e, mem_turn]
    constructor
    · rintro ⟨x, ⟨a, b⟩, rfl⟩; exact ⟨⟨_, a false, fun _ => b⟩, a true⟩
    · rintro ⟨⟨x, a, b⟩, c⟩; exact ⟨fun i => cond i.1 y x (), ⟨Bool.forall_bool.2 ⟨a, c⟩, b ()⟩, rfl⟩
  · simp only [mem_inf, Lin.Sub.mem_comap, Mat.pull_app, e]
    intro x m z
    ext ⟨_ | _, _⟩
    exacts [congrFun ((p.packs.zero_iff m.2).2 z) (), congrFun z ()]

end Generation

namespace Surface
open Generation
variable {S : Surface Ω G P} {F : S.Ground} {T : ι → Frame Ω G P} {ψ : ι → Profile G}

namespace Ground
variable (F) (m : ∀ i, T i ∈ F.frames) (f : ∀ i, S.Fits (T i) (ψ i))

include f in
theorem exists_diagonals (c : U.Countable) (e : 0 < ε) : ∃ W ∈ F.frames, Disjoint W.sites U ∧ (∀ i, S.Fits W (ψ i) ∧ Disjoint W.sites (T i).sites) ∧
    ∀ X, On W.sitesᶜ X → |exc (W.diagonals T ψ) X / rk W.space - ⨆ x, exc (Frame.block T ψ x) X| ≤ ε := by
  obtain ⟨C, h⟩ := S.abs_diagonals f
  obtain ⟨w, p, wide, small⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all.2 fun i => eventually_ge_atTop (S.bound * (ψ i).peak)).and
    ((tendsto_id.const_div_atTop C).eventually_le_const e))).exists
  obtain ⟨W, m, rfl, d⟩ := F.exists_frame_off (c.union (Set.countable_iUnion fun i => (T i).countable)) p
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  exact ⟨W, m, d.1, fun i => ⟨⟨F.subset m, (f i).small, wide i⟩, d.2 i⟩, fun X o => (h W (F.subset m) d.2 X o).trans small⟩

include m f in
theorem exists_imitation (c : U.Countable) (e : 0 < ε) : ∃ (R : Set Site) (B : _), R.Countable ∧ Disjoint R U ∧ F.const B ∧
    ∀ X, On Rᶜ X → |exc B X - ⨆ x, exc (Frame.block T ψ x) X| ≤ ε := by
  obtain ⟨W, w, d, k, h⟩ := F.exists_diagonals f c e
  obtain ⟨V, c', o⟩ := exists_on (W.diagonals T ψ)
  obtain ⟨q, i, off⟩ := F.rich.exists_cancel (le_baseConstantPart F.const.toClass.bot) (F.const_space w) W.space_ne_bot.bot_lt W.countable (Class.bot _)
    W.on_space (c.union c')
  rw [Set.disjoint_union_right] at off
  refine ⟨W.sites ∪ q.new, q.down (W.diagonals T ψ), W.countable.union q.countable, Set.disjoint_union_left.2 ⟨d, off.1⟩,
    i.down (Class.bot _) (Class.pi _ fun i => F.const_D w (m i) (k i).2 (k i).1 (f i)), fun X x => ?_⟩
  have l : W.diagonals T ψ ≤ W.space.pow _ := fun z a => mem_pow.2 fun i => W.D_le_left _ _ (mem_pi.1 a i.1)
  rw [q.excess_down_left_eq_div (On.compl o off.2) x, inf_eq_left.2 l]
  simpa using h X (On.mono x (by simp))

end Ground

namespace Var
variable (v : S.Var) {A : Ω.Sub ι}

theorem field_le_overfield_const : v.field ≤ old v.const := v.field_le_of_fits le_baseConstantPart univ_mem fun T m ψ f _ => exchangeable_of_dist_turn_perm_lt fun g ε e => by
  let L (b : Bool) := cond b (T.move g) T
  have l : ∀ b, L b ∈ v.frames := Bool.forall_bool.2 ⟨m, v.move_mem m g⟩
  have fits : ∀ b, S.Fits (L b) ψ := Bool.forall_bool.2 ⟨f, f.move g⟩
  obtain ⟨W, w, -, k, h⟩ := v.exists_diagonals fits Set.countable_empty (ε := ε / 8) (by positivity)
  obtain ⟨p, fix, eq⟩ := Site.exists_glue₂ W.countable T.countable 1 g (k false).2 (by simpa [L] using (k true).2)
  obtain ⟨Θ, c, o, pack, near⟩ := v.rich.exists_swap_family (fun _ : Unit => le_baseConstantPart (v.const_D w m (k false).2 (k false).1 f)) p W.countable fix
    (mul_pos (half_pos e) W.rk_pos)
  let X : Ω.Sub (Bool × Unit) := Θ.comap (.pull (Sum.elim (false, ·) (true, ·)))
  have r (A : Bool → Ω.Sub Unit) : dist (turn Θ (A false)) (A true) = 2 * exc (Lin.Sub.pi A) X - exc (Lin.Sub.pi A) ⊥ := by
    rw [excess_eq_rank_sub_rank_inf₂ _ X, rk_pi_graph pack, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
    simp [← turnEmb_apply pack]; ring
  have a := abs_le.1 (h X (Class.comap _ o))
  have b := abs_le.1 (h ⊥ (Class.bot _))
  rw [← v.generic.excess_block_eq_iSup l fits (v.const.comap c)] at a
  rw [← v.generic.excess_block_eq_iSup l fits v.const.toClass.bot] at b
  have near := (div_lt_iff₀ W.rk_pos).2 (near ())
  rw [← Frame.D_move, W.move_eq_self fix, T.move_congr eq, show dist (turn Θ (W.D T ψ)) (W.D (T.move g) ψ) =
    2 * exc (W.diagonals L fun _ => ψ) X - exc (W.diagonals L fun _ => ψ) ⊥ from r fun b => W.D (L b) ψ, sub_div, mul_div_assoc] at near
  exact ⟨Θ, c, (r fun b => (L b).K v.pt ψ).trans_lt (by unfold Frame.block at a b; linarith [a.1, b.2])⟩

theorem rich_field : v.field.Rich := v.rich.hasPackingsAndSwaps_of_le_of_le v.const_le v.field_le_overfield_const

theorem fieldAt_rich (U) : (v.fieldAt U).Rich := v.rich.hasPackingsAndSwaps_of_le_of_le (v.const_le_fieldAt U) ((v.fieldAt_le_field U).trans v.field_le_overfield_const)

section
variable (l : v.toGround.GroundLe F) (g : F.Generic v.pt)
include l g

theorem exists_imitation (a : v.field A) (c : U.Countable) (e : 0 < ε) : ∃ (R : Set Site) (B : _), R.Countable ∧ Disjoint R U ∧ v.const B ∧
    ∀ X, F.const X → On Rᶜ X → |exc B X - exc A X| ≤ ε := by
  obtain ⟨n, T, ψ, Q, m, q, near⟩ := v.exists_expr_fits a univ_mem (ε := ε / 5) (by positivity)
  obtain ⟨V, c', o⟩ := exists_on Q
  obtain ⟨R, B, r, d, b, h⟩ := v.toGround.exists_imitation (m · |>.1) (m · |>.2.1) (c.union c') (ε := ε / 5) (by positivity)
  rw [Set.disjoint_union_right] at d
  have h {X} (x : F.const X) (o : On Rᶜ X) := abs_le.1 (g.excess_block_eq_iSup (l.frames <| m · |>.1) (m · |>.2.1) x ▸ h X o)
  generalize Frame.block T ψ v.pt = K at near h
  have k {Q : Ω.Sub (Fin n × Unit ⊕ ι)} (q : F.const Q) (o : On Rᶜ Q) : |rk (Q.relImage B) - rk (Q.relImage K)| ≤ 2 * (ε / 5) := by
    have a := h (F.const.map (f := .fst) q) (Class.map _ o)
    have b := h (F.const.comap (f := .inl) q) (Class.comap _ o)
    simp only [excess_eq_rank_sub_rank_inf₂] at a b
    rw [rk_relImage, rk_relImage, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨R, Q.relImage B, r, d.1, Class.relImage _ q b, fun X x o' => ?_⟩
  have e (B) : Q.relImage B ⊓ X = (Q ⊓ X.comap .snd).relImage B := by ext; simp only [mem_inf, mem_relImage, rel_inf, rel_comap_snd]; aesop
  have a := abs_le.1 (k (l.const q) (On.compl o d.2))
  have b := abs_le.1 (k (F.const.inf (l.const q) (F.const.comap (f := .snd) x)) (Class.inf _ (On.compl o d.2) (Class.comap _ o')))
  simp only [← e] at b
  rw [dist_eq_excess_add_excess] at near
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, excess_eq_rank_sub_rank_inf₂ (Q.relImage B) X, excess_eq_rank_sub_rank_inf₂ (Q.relImage K) X, excess_triangle₄ A (Q.relImage K) X,
    excess_triangle₄ (Q.relImage K) A X, exc_nonneg A (Q.relImage K), exc_nonneg (Q.relImage K) A]

theorem const_of_field (a : v.field A) (c : F.const A) : v.const A := (v.const.closed ι).closure_subset <| Metric.mem_closure_iff.2 fun ε e => by
  obtain ⟨U, u, o⟩ := exists_on A
  obtain ⟨R, B, -, d, b, h⟩ := v.exists_imitation l g a u (ε := ε / 4) (by positivity)
  have x := abs_le.1 (h A c (On.compl o d))
  have y := abs_le.1 (h ⊥ F.const.toClass.bot (Class.bot _))
  simp only [excess_self₃, excess_bot₂] at x y
  exact ⟨B, b, by rw [dist_comm, dist_eq_two_mul_excess]; linarith [x.2, y.1]⟩

theorem rawHull_eq {N} (n : v.const N) (a : v.field A) {Λ : ℝ} (p : 0 ≤ Λ) : rawHull F.const Λ N A = rawHull v.const Λ N A := by
  have le {k : SubField Ω} {K} (c : k K) : rawHull k Λ N A ≤ exc N K + Λ * exc K A :=
    ciInf_le (f := fun K : {K : Ω.Sub ι // k K} => exc N K.1 + Λ * exc K.1 A)
      ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg p (exc_nonneg ..))⟩ ⟨K, c⟩
  have (k : SubField Ω) : Nonempty {K : Ω.Sub ι // k K} := ⟨⊤, k.top⟩
  refine le_antisymm (le_ciInf fun K => le (l.const K.2)) (le_ciInf fun ⟨K, c⟩ => le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt e (2 * Λ)
  obtain ⟨U, u, o, o'⟩ := Site.exists_large ((eventually_on N).and (eventually_on A))
  obtain ⟨R, B, r, d, b, h⟩ := v.exists_imitation l g a u e
  obtain ⟨s, fix, off⟩ := exists_freshPerm u (eventually_on_off U r K)
  rw [Set.union_eq_right.2 d.subset_compl_left] at off
  obtain ⟨E, m, on, cheap⟩ := exists_cheaper b n (On.compl o d) off p
  have x := (abs_le.1 (h _ (F.const.perm_mem s c) off)).2
  have y := (abs_le.1 (h _ (l.const m) on)).1
  rw [← (perm s).excess_hom_eq N, ← (perm s).excess_hom_eq _ A, On.fixed o fix, On.fixed o' fix]
  have : exc E A - exc E B + exc (perm s K) B - exc (perm s K) A ≤ 2 * δ := by
    linarith [excess_swap₂ E A, excess_swap₂ E B, excess_swap₂ (perm s K) A, excess_swap₂ (perm s K) B]
  exact (le m).trans (by linarith [mul_le_mul_of_nonneg_left this p])

theorem hull_eq {X : Sys Ω} (o : X.Over v.const v.field) {Λ : ℝ} (n : 0 ≤ Λ) : X.hull F.const Λ = X.hull v.const Λ :=
  congrArg (· / _) (v.rawHull_eq l g o.source o.kernel n)

end

theorem generic_symm {y} (h : (v.enlarge v.field v.const_le v.rich_field).Generic y) :
    ∃ g : v.Generic y, (v.enlarge _ (const_le ⟨_, y, g⟩) (rich_field _)).Generic v.pt := by
  have g := h.anti (v.le_enlarge ..)
  refine ⟨g, Ground.generic_iff.2 fun n T ψ X m x z => le_of_forall_pos_le_add fun ε e => ?_⟩
  have f (i) := (m i).2
  have m (i) : T i ∈ v.frames := (m i).1
  obtain ⟨U, u, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (Frame.block T ψ v.pt)))
  obtain ⟨R, B, r, d, b, first⟩ := v.toGround.exists_imitation m f u (ε := ε / 4) (by positivity)
  obtain ⟨R', Y, r', d', c, second⟩ := exists_imitation ⟨_, y, g⟩ (v.le_enlarge ..) h x u (ε := ε / 4) (by positivity)
  obtain ⟨s, fix, e₁, e₂, o₁, o₂⟩ := exists_freshPerm u ((eventually_excessOver₂ u B Y).and ((eventually_excessOver₂ u Y B).and
    ((eventually_on_off U r Y).and (eventually_on_off U r' B))))
  rw [Set.union_eq_right.2 (Disjoint.subset_compl_left ‹_›)] at o₁ o₂
  have h₀ : exc (Frame.block T ψ z) X ≤ ⨆ z, exc (Frame.block T ψ z) X :=
    le_ciSup (f := fun z => exc (Frame.block T ψ z) X) ⟨_, Set.forall_mem_range.2 fun _ => (excess_le_rk₂ ..).trans (rk_le_card _)⟩ z
  have h₁ := (abs_le.1 (first X (On.compl o d))).1
  have h₂ := (abs_le.1 (second _ (v.const_le (v.const.perm_mem s b)) o₂)).1
  have h₃ := (abs_le.1 (first _ o₁)).2
  have h₄ := (abs_le.1 (second _ (v.field_block m ψ) (On.compl o' d'))).2
  have move {X : Ω.Sub (Fin n × Unit)} (o : On U X) (Y) : exc X (perm s Y) = exc X Y := by rw [← (perm s).excess_hom_eq X Y, On.fixed o fix]
  rw [← v.generic.excess_block_eq_iSup m f (v.const.perm_mem s c), move o'] at h₃
  rw [move o] at h₂
  linarith [excessOver₂_swap u B Y, excess_swap₂ B X, excess_swap₂ (Frame.block T ψ v.pt) X, excess_swap₂ (Frame.block T ψ v.pt) Y]

end Var
end Surface
end SteinbergRankThree
