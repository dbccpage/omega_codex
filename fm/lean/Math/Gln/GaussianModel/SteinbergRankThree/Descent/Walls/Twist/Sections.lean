import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Twist.SlopeBound
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Span

namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Hulls RankTwoForms Pieces Filter Topology

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {a b ν L Λ x : ℝ}

theorem proj_chern (Y) : F.S.proj (F.S.V.family.chern fun _ => Y) = F.S.chern Y := by
  rw [Varieties.chern, map_smul, corank_family]; exact congrArg _ (Surf.proj_cls _)

theorem proj_rulings : F.S.proj F.S.V.family.rulings = (1, 0) := by simp [rulings, funext_iff]

noncomputable def extend : Sys (Fun K.k) →* Sys (Fun F.k) where
  toFun := e.change.toChange.sys
  map_one' := (sys_map e ⊤ ⊥).trans (by simp; rfl)
  map_mul' X Y := by
    obtain ⟨N, A, N', A', R, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
    let j := Fun.map e.emb
    rw [sys_mul n a n' a', sys_map, sys_map, sys_map, sys_mul (j.on n) (j.on a) (j.on n') (j.on a'), Hom.map_inf, Hom.map_sup]

theorem exists_line_pad {α : Type} [Countable α] (X : α → Sys (Fun F.k)) (p : 0 < a) (q : 0 < b) :
    ∃ T W κ, (K.S.V.family.Box T fun _ => b) ∧ (K.S.V.family.Box W fun _ => a) ∧ Growth.HasRoots F.S.V.family (extend e ∘ W) (fun _ => a) ∧
      Spare F.S.V (extend e ∘ (T * W)) κ (fun _ => a) ∧ ∀ j {μ}, Sloped F.S (X j) μ → Computes F.S (extend e ∘ (T * W)) κ (b + a) (X j) := by
  let c := e.change.toChange
  obtain ⟨B, one⟩ := K.S.V.family.exists_box (a := 1) (by simp)
  obtain ⟨W, w, line⟩ := K.S.V.family.exists_box_line fun _ => p.le
  choose Z z h using fun j : {j // (X j).Over F.S.V.const F.S.V.field} => exists_fits_of_forall_fits c j.2 one
  obtain ⟨S, s, sw⟩ := exists_swallows (Over.one (𝓕 := K.S.V.family))
  obtain ⟨T, eq, ab⟩ := exists_pad (𝓕 := K.S.V.family) (X := fun j : Option (_ × ℕ × ℕ) => W * j.elim (1 * S) fun j => (fun _ => Z j.1 j.2.1) * B ^ j.2.2)
    (fun j => w.even.over.mul (j.rec (Over.one.mul s) fun j => (Variety.modest (z _ _)).over.mul (one.even.over.pow _))) fun _ => q
  have t := T.isPad_mul w (Stable.absorbed_factors T w.even.over (Over.one.mul s) (ab none))
  simp only [← mul_assoc] at ab
  rw [eq] at t
  have all : K.S.V.family.Swallows (T.sys * W) T.κ := by simpa using sw t (ab none)
  have w' : F.S.V.family.Box (extend e ∘ W) _ := c.family.box w
  have o : F.S.V.family.Over (extend e ∘ (T.sys * W)) := c.family.over t.box.even.over
  refine ⟨T.sys, W, T.κ, eq ▸ T.box, w, fun l p => ?_, ⟨T.κ_pos, fun {X C d σ Λ} x l k share => ?_⟩, fun j μ x Λ l => ?_⟩
  · obtain ⟨V, E, v, z, rfl⟩ := (w.even.deg_eq ▸ line.roots) l p
    exact ⟨extend e ∘ V, extend e ∘ E, c.family.even v, c.family.even z, by ext1; simp⟩
  · simp only [Function.comp, Pi.mul_apply, map_mul, mul_assoc (extend e _)] at k share
    rw [← F.S.V.hullAt_family, (Variety.modest x).hullAt_eq w' (fun _ => p) l]
    exact (c.family.isPad T.isPad (all.of_mul T.over w.even.over T.κ_pos)).hull_le_sub (w'.even.over.mul (Variety.modest x).over) l k share
  refine Tendsto.congr' (f₁ := fun n => (X j).rank * (((extend e ∘ (T.sys * W)) n * X j).hull F.S.V.const (Λ * T.κ n) / T.κ n)) (o.mono fun n o => ?_) ?_
  · have := o.pos
    beta_reduce
    rw [← Sys.rank_mul_hull (Sys.source_mem_mul (k := F.S.V.const) o.1 x.1) (mul_nonneg l (T.κ_pos n).le), Sys.rank_mul]
    field_simp
  obtain r | r := (X j).rank_nonneg.eq_or_lt
  · simp [wide, ← r]
  have m := Variety.modest (x.isOver r)
  exact Tendsto.const_mul _ ((tendsto_hullIn (o.mul m.over) T.κ_pos l).trans_eq <| congrArg _ <| ((c.family.isPad t all).hullIn_eq_hullAt (c.family.box one)
    (h ⟨j, x.isOver r⟩ t all fun q => (Variety.modest (z _ q)).fits t one fun m => ab (some (_, q, m))) m l).trans (F.S.V.hullAt_family ..))

variable {A B P Q : (Fun K.k).Sub Unit} {Y : (Fun F.k).Sub Unit} (u : K.S.V.Subsheaf A) (v : Gentle K.S B L) (le : A ≤ B)
  (h : K.S.SlopeBound (1, 0) A B ν) (hi : Y ≤ Fun.map e.emb B) (big : ν ≤ L)
include u v le h hi big

theorem exists_term {S : Set Site} (cs : S.Countable) (oA : On S A) (oB : On S B) (oY : On S Y) (oP : On Sᶜ P) (oQ : On Sᶜ Q)
    (t : (sys P Q).Over K.S.V.const K.S.V.field) (l : 0 < Λ) : letI T := extend e (sys P Q)
    ∃ C, Sys.Valued F.S.V.const (spill (T * sys ⊤ Y) F.S.V.const Λ / T.rank) T C ⊤ (Fun.map e.emb A) Y ∧
      (T * wild e ⊤ A).size - C.size ≤ (T * sys ⊤ Y).raw F.S.V.const (2 * Λ) ∧
      ∀ {Q' μ ε δ}, Gentle K.S Q' μ → 0 ≤ μ + ν → 0 < ε → dist (P ⊓ Q') (P ⊓ Q) ≤ δ → spill (T * wild e ⊤ B) F.S.V.const Λ ≤ δ →
        Near e (μ + ν + ε) ((2 * (L - ν) / ε + 1) * δ) C := by
  have ⟨p, q, pos⟩ := Sys.over_sys.1 t
  let j := Fun.map e.emb
  have eq : extend e (sys P Q) = sys (j P) (j Q) := sys_map e P Q
  have w {Y} (o : On S Y) : sys (j P) (j Q) * sys ⊤ Y = sys (j P) (j Q ⊔ Y) := by
    rw [mul_comm, sys_mul (Class.top _) o (j.on oP) (j.on oQ), top_inf_eq, sup_comm]
  simp only [eq, w oY, w (j.on oA), w (j.on oB), wild, show Fun.map e.emb = j from rfl]
  obtain ⟨R, r⟩ : ∃ R, IsMinimiser K.S.V.const (2 * Λ) P (Q ⊔ B) R := ⟨_, isMinimiser p (by positivity) _⟩
  have r' : IsMinimiser F.S.V.const (2 * Λ) (j P) (j (Q ⊔ B)) (j R) := ⟨r.nonneg, const_map e p, const_map e r.mem, j.mono r.le, by
    rw [j.excess_hom_eq, j.excess_hom_eq, ← r.eq, ← e.change.toChange.rawHull p (K.S.V.field.sup q v.1.1) r.nonneg, ← e.change.toChange_apply, ← e.change.toChange_apply]⟩
  have small := excess_le_spill_of_isMinimiser r' l
  rw [j.excess_hom_eq] at small
  rw [Hom.map_sup] at r' small
  obtain ⟨N, n, sub⟩ : ∃ N, IsMinimiser F.S.V.const (2 * Λ) (j P) (j Q ⊔ Y) N ∧ N ≤ j R := by
    obtain ⟨N, n⟩ : ∃ N, IsMinimiser F.S.V.const (2 * Λ) (j P) (j Q ⊔ Y) N := ⟨_, isMinimiser r'.source r.nonneg _⟩
    refine ⟨N ⊓ j R, isMinimiser_of_le n.source n.nonneg (F.S.V.const.inf n.mem r'.mem) (inf_le_left.trans n.le) ?_, inf_le_right⟩
    have h₁ := excess_submodular₄ (j P) N (j P) (j R)
    have h₂ := excess_submodular₄ N (j Q ⊔ Y) (j R) (j Q ⊔ j B)
    rw [sup_idem, inf_idem] at h₁
    rw [sup_of_le_right (sup_le_sup_left hi _), inf_of_le_left (sup_le_sup_left hi _)] at h₂
    linear_combination h₁ + 2 * Λ * h₂ + r'.cost_minimiser_excess_add_le (F.S.V.const.sup n.mem r'.mem) - n.eq
  refine ⟨sys N (j Q ⊔ j A), ⟨_, _, N, S, ⟨Class.top _, j.on oA, oY⟩, j.on oP, j.on oQ, n.mem, le_inf n.le le_top, ?_, rfl, rfl⟩, ?_, fun {Q' μ ε δ} g z e0 d s => ?_⟩
  · simpa [j.excess_hom_eq, pos.ne'] using excess_le_spill_of_isMinimiser n l
  · simpa only [Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull, exc, sup_of_le_left n.le] using n.corank_le_unnormalisedHull
  obtain ⟨Q', g, o, d⟩ : ∃ Q', Gentle K.S Q' μ ∧ On Sᶜ Q' ∧ dist (P ⊓ Q') (P ⊓ Q) ≤ δ := by
    obtain ⟨π, fix, o⟩ := exists_perm_off (X := P.prod Q) cs (by sites) Q'
    replace fix : perm π P = P ∧ perm π Q = Q := by
      constructor <;> ext x
      · simpa [← Pi.zero_def] using congrArg (Sum.elim x 0 ∈ ·) fix
      · simpa [← Pi.zero_def] using congrArg (Sum.elim (fun _ => 0) x ∈ ·) fix
    exact ⟨_, (gentle_perm π).2 g, o, by rwa [← (perm π).dist_eq, Hom.map_inf, Hom.map_inf, fix.1, fix.2] at d⟩
  rw [← compl_compl S] at oA oB
  have near {U} (oU : On Sᶜᶜ U) : dist (R ⊓ (Q' ⊔ U)) (R ⊓ (Q ⊔ U)) ≤ δ := by
    have k := dist_inf_inf R (P ⊓ ⊤ ⊓ (Q' ⊔ U)) R (P ⊓ ⊤ ⊓ (Q ⊔ U))
    rw [dist_kernel_inf_sup oP o oQ (Class.top _) oU] at k
    simp only [inf_top_eq, ← inf_assoc, inf_of_le_left r.le, dist_self, zero_add] at k
    exact k.trans ((mul_le_of_le_one_right dist_nonneg (by simp [exc, rk_nonneg])).trans d)
  have m := g.2.mul h g.1 (Class.top _) u v.1 le_top le ⟨o, Class.top _⟩ ⟨oA, oB⟩
  rw [top_inf_eq, sup_assoc, sup_of_le_right le] at m
  obtain ⟨Z, z, k⟩ := exists_gentle_near (ε := ε) m (Class.sup _ g.1 u) ⟨Class.sup _ g.1 v.1, g.2.sup v.2 g.1 v.1 o oB⟩ (sup_le_sup_left le _) r.mem
    (by positivity) (by gcongr)
  have few : exc R (Q' ⊔ B) ≤ 2 * δ := by rw [excess_eq_rank_sub_rank_inf₂] at small ⊢; linarith [(abs_le.1 ((abs_rk_sub_le ..).trans (near oB))).1]
  replace k : dist Z (R ⊓ (Q' ⊔ A)) ≤ 2 * (L - ν) * δ / ε := (le_div_iff₀ e0).2 (by nlinarith)
  refine ⟨_, _, Z, z, ?_, rfl⟩
  have i := dist_inf_inf N (j Z) N (j (R ⊓ (Q ⊔ A)))
  rw [j.dist_eq, Hom.map_inf, Hom.map_sup, ← inf_assoc, inf_of_le_left sub, dist_self] at i
  linear_combination i + k + near oA + dist_triangle Z (R ⊓ (Q' ⊔ A)) (R ⊓ (Q ⊔ A))

theorem exists_sections (y : Gentle F.S Y L) (lo : Fun.map e.emb A ≤ Y) (l0 : 0 ≤ L) (p : 0 < a) (q : 0 < b) (z : 0 < 2 * (b + a) + ν)
    (price : (b + a + L / 2) ^ 2 < Λ) (x0 : 0 ≤ x) (count : wide F.S (sys ⊤ Y) (b + a) Λ + (2 * (b + a) + ν) * x / 4 < wide F.S (wild e ⊤ A) a Λ) :
    ∃ σ > (0 : ℝ), ∃ γ, (∀ β, Surf.Nef β → Bounds e β → Surf.dot β γ ≤ 2 * (b + a) + ν) ∧ x ≤ σ * Surf.dot (1, 0) γ ∧
      ∀ η > 0, ∃ X, F.S.V.family.Subsheaf X ∧ F.S.V.family.gap X (fun _ => Y) ≤ rk Y - rk (Fun.map e.emb A) - σ + η ∧
        Surf.IsNefLe (F.S.proj (F.S.V.family.chern X) + σ • γ) (F.S.chern (Fun.map e.emb A) + (σ * a + b) • (1, 0)) := by
  have l := (sq_nonneg _).trans_lt price
  obtain ⟨T, W, κ, t, w, roots, spare, comp⟩ := exists_line_pad e ![sys ⊤ Y, wild e ⊤ B] p q
  have sy := sloped_sys.2 ⟨Class.top _, y⟩
  have sb := sloped_sys.2 ⟨Class.top _, gentle_map (e := e) v⟩
  have cy : Computes F.S _ κ _ (sys ⊤ Y) := comp 0 sy
  have cb : Computes F.S _ κ _ (wild e ⊤ B) := comp 1 sb
  have t' : F.S.V.family.Box (extend e ∘ T) _ := e.change.toChange.family.box t
  have w' : F.S.V.family.Box (extend e ∘ W) _ := e.change.toChange.family.box w
  have box : K.S.V.family.Even (T * W) fun _ => b + a := (t.mul w).even
  have o : F.S.V.family.Over (extend e ∘ (T * W)) := e.change.toChange.family.over box.over
  have eq n : extend e (T n) * extend e (W n) = (extend e ∘ (T * W)) n := (map_mul ..).symm
  obtain ⟨S, cs, oY, oA, oB⟩ := Site.exists_large ((eventually_on Y).and ((eventually_on A).and (eventually_on B)))
  choose P Q U _ d oP oQ rep using fun n => ((T * W) n).exists_off cs
  rw [← funext rep] at cy cb box o spare eq
  obtain ⟨C, c⟩ := (box.over.mono fun n o =>
    exists_term e u v le h hi big cs oA oB oY (On.compl (oP n) (d n)) (On.compl (oQ n) (d n)) o (mul_pos l (spare.pos n))).choice
  have y0 := (sy.wide_mem (add_pos q p) l.le).1
  have oa := Sys.over_sys.2 ⟨F.S.V.const.top, field_map e u.1, (exc_nonneg ..).lt_of_ne' fun r =>
    count.not_ge (by rw [wide, Sys.rank_sys, r, zero_mul]; positivity)⟩
  obtain ⟨σ, s, share, many⟩ := cy.exists_share (C := C) spare o oa l.le (c.mono fun n c => ⟨c.1.isSub, c.2.1⟩)
  have flat := sy.wide_two_mul l0 (add_pos q p) price
  rw [flat] at many
  replace s := s.lt_of_ne' (by rintro rfl; linarith [mul_nonneg z.le x0])
  have half := ((share.eventually_const_le (half_lt_self s)).and o).mono fun n h => (le_div_iff₀ h.2.pos).1 h.1
  have oc : F.S.V.family.Over C := (o.mul (Variety.modest oa).over).sub (div_pos (half_pos s) oa.pos) <|
    (c.and half).mono fun n h => ⟨h.1.1.isSub, h.2.trans_eq' (by rw [Pi.mul_apply, Sys.rank_mul]; have := oa.pos; field_simp)⟩
  have ⟨bound, few⟩ := bounds_of_near (e := e) oc (fun ε e0 => by
    obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt (mul_pos e0 (half_pos s)) (2 * (L - ν) / (ε / 2) + 1)
    filter_upwards [c, half, o, eventually_gentle box (add_pos q p) (lt_add_of_pos_right _ (half_pos e0)) d0,
      (cb.tendsto_spill l.le (sb.wide_two_mul l0 (add_pos q p) price)).eventually_le_const d0] with n c half o ⟨Q', g, d⟩ spill
    rw [div_le_iff₀ o.pos] at spill
    have ⟨N, A, B, g, d, eq⟩ := c.2.2 g (by linarith) (half_pos e0) (d.trans_eq (by simp [extend, sys_map, Emb.excess_hom_eq])) spill
    exact ⟨N, A, B, g.mono (by linarith), by grw [d, ← half, ← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right small.le o.pos.le, eq⟩) z
  refine ⟨σ, s, _, bound, le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left (few Λ l.le) s.le]) z, fun η e0 => ?_⟩
  obtain ⟨X, x, -, h₁, h₂, h₃⟩ := (subsheaf_family_iff.2 (e.change.subsheaf u)).exists_span (Y := fun _ => Y) (K := C) (e := η / 2) (σ := σ) (fun _ => lo) roots
    t'.even.rational ((c.and ((cy.tendsto_spill l.le flat).eventually_le_const (half_pos e0))).mono fun n h => by
      simp only [Function.comp_apply, eq]; exact h.1.1.mono h.2) (by simp only [Function.comp_apply, eq]; exact share)
  refine ⟨X, x, ?_, ?_⟩
  · have m := corank_modular (𝓕 := F.S.V.family) X fun _ => Y
    rw [corank_family] at h₁ h₂ m
    rw [gap_eq]; linarith
  · convert Surf.proj_mono h₃ using 1
    · simp
    · rw [map_add, map_add, proj_chern, w'.cls_cube.1, t'.cls_cube.1]
      simp only [map_smul, proj_rulings]; module

end SteinbergRankThree.Descent.Walls.Twist
