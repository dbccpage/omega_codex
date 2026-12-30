import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.NaturalTestLimits

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open FormsAsCovers.Tests.Mods (tw row)
open Language.Thick (coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b N K : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {κ : Kind 𝒜} {h c : G} {C η δ ε : ℝ} {σ : Stability (𝔸.Mod R)} {X Y Z Q : 𝔸.Mod R}
  {M V W : GrMod 𝒜 (Spaces R)} {ω : ℝ → ℝ}

theorem row_cone {f : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri f q) (a) : row Z a + 2 * rank ((cohMap f).app a) ≤ row X a + row Y a := by
  have sum (X : 𝔸.Mod R) : HasSum (fun j => len ((coh j X).obj a)) (row X a) := hasSum_row X a
  have le (j) : len ((coh j Z).obj a) ≤ len ((coh j Y).obj a) + len ((coh (j + 1) X).obj a) := by
    simpa [side, Language.Thick.len_coh, hl_shift₂] using side_ext t.isExt.rot {j} a
  rw [two_mul, add_comm (row X a)]
  refine hasSum_le (fun j => ?_) ((sum Z).add ((hasSum_ite_eq 0 _).add (hasSum_ite_eq (-1) _))) ((sum Y).add ((Equiv.addRight 1).hasSum_iff.2 (sum X)))
  rcases eq_or_ne j 0 with rfl | h
  · simp; linarith [coker_le t a, len_tri t a]
  rcases eq_or_ne j (-1) with rfl | k; swap; simpa [h, k] using le j
  have ⟨_, d⟩ := t
  have u := ker_le (X := Z⟦(-1 : ℤ)⟧) (q := f) ⟨_, Pretriangulated.inv_rot_of_distTriang _ d⟩ a
  have w := len_tri (X := Z⟦(-1 : ℤ)⟧) (q := f) ⟨_, Pretriangulated.inv_rot_of_distTriang _ d⟩ a
  rw [len_shift] at u; simp; linarith

theorem ext_self (X : 𝔸.Mod R) : IsExt 0 X X := ⟨_, _, _, Pretriangulated.contractible_distinguished₁ X⟩

theorem size_le_rows (nef : h ∈ A.nef) (l : ∀ n ∈ Icc 1 (r + 1), row X (n • h) ≤ η) : size h X ≤ (r + 1) * (cost r (r + 1) * ((r + 1) * η)) := by
  have sum {Y : 𝔸.Mod R} {x} (l : ∀ n ≤ r, row Y (n • h) ≤ x) : size h Y ≤ (r + 1) * x :=
    (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ x fun n m => l n (mem_range_succ_iff.1 m)).trans (by simp))
  have := cost_twist_constant_pos r (r + 1)
  refine sum fun n k => ?_
  grw [← sum (Y := (tw h).obj X) fun n _ => Tests.Mods.row_tw.trans_le (succ_nsmul h n ▸ l _ (mem_Icc.2 (by omega))),
    ← row_le nef (Dom.of_abs (x := n - 1) (y := r + 1) nef (abs_le.2 ⟨by linarith [n.cast_nonneg (α := ℝ), r.cast_nonneg (α := ℝ)], by linarith [(Nat.cast_le (α := ℝ)).2 k]⟩)), Tests.Mods.row_tw]
  exact (congrArg _ (by module)).le

theorem _root_.FormsAsCovers.Summit.Generic.IsNear.mono (k : IsNear κ h K M Q η) (l : η ≤ δ) (le : N ≤ K := by omega) : IsNear κ h N M Q δ :=
  have s := Icc_subset_Icc_right (a := 1) le
  let ⟨_, u, v, p⟩ := k.roof.mono l; ⟨k.has, ⟨_, u, v, fun n m => p n (s m)⟩, fun n m => (k.irreg n (s m)).trans l⟩

theorem pullback_near (v : W ⟶ V) (f : M ⟶ V) (c) : isoError ((pullback.fst v f).app c) ≤ isoError (f.app c) ∧
    (κ.Inverts W c → κ.Inverts V c → κ.Inverts M c → κ.Inverts (pullback v f) c) := by
  have p (a) : IsPullback ((pullback.fst v f).app a) ((pullback.snd v f).app a) (v.app a) (f.app a) := (IsPullback.of_hasPullback v f).map (GrMod.eval 𝒜 _ a)
  refine ⟨Far.Lift.isoError_pullback (p c), fun x y z s o => ?_⟩
  have := x s o; have := y s o; have := z s o
  have q := (p (c - s.g)).of_iso (.refl _) (asIso (W.act _ c s.x)) (asIso (M.act _ c s.x)) (asIso (V.act _ c s.x))
    (Category.id_comp _).symm (Category.id_comp _).symm (v.comm ..).symm (f.comm ..).symm
  convert (q.isoIsPullback _ _ (p c)).isIso_hom using 1
  exact (p _).hom_ext (((pullback.fst v f).comm ..).trans (by simp)) (((pullback.snd v f).comm ..).trans (by simp))

theorem rank_comp (f : M ⟶ V) (g : V ⟶ W) (c) : rank (f.app c) ≤ rank ((f ≫ g).app c) + isoError (g.app c) ∧ rank (g.app c) ≤ rank ((f ≫ g).app c) + isoError (f.app c) ∧
    rank ((f ≫ g).app c) ≤ rank (f.app c) ∧ isoError ((f ≫ g).app c) ≤ isoError (f.app c) + isoError (g.app c) := by
  have := rank_sylvester (f.app c) (g.app c)
  simp only [isoError_eq, GrMod.comp_app]
  exact ⟨by linarith [rank_le_tgt (g.app c)], by linarith [rank_le_src (f.app c)], rank_comp_le_left .., by linarith⟩

theorem len_le (f : M ⟶ V) (c) : len (M.obj c) ≤ len (V.obj c) + isoError (f.app c) ∧ len (V.obj c) ≤ rank (f.app c) + isoError (f.app c) := by
  rw [isoError_eq]; constructor <;> linarith [rank_le_src (f.app c), rank_le_tgt (f.app c)]

theorem exists_graph (w : IsWindow A h a b N C σ) (small : κ.Small A ((2 * C)⁻¹ • h)) (φ : M ⟶ coh 0 Y) (n : σ.Between (-(1 / 5)) (1 / 5) Y) (has : κ.Has h Y)
    (inv : κ.Inverts M (a • h)) : ∃ T : Robustness.Ranks.Sub σ (At 𝔸 R (a • h)) (Q := Y) (φ.app (a • h)), Spans σ (At 𝔸 R (a • h)) T.w ∧ κ.Has h T.A ∧
      (∀ n ≤ a, ∀ {X} (p : Y ⟶ X), rank ((φ ≫ cohMap p).app (n • h)) ≤ rank ((cohMap (T.i ≫ p)).app (n • h))) ∧
      ∀ {X η} (p : Y ⟶ X), σ.above (-(1 / 5)) X → (∀ n ∈ Icc 1 N, irreg X (n • h) ≤ η ∧ isoError ((φ ≫ cohMap p).app (n • h)) ≤ η) → σ.mass (cone (T.i ≫ p)) ≤ 10 ^ 9 * (C * η) := by
  have := pi_gt_three; have nef := w.ample.nef; have order := w.order
  obtain ⟨T, s⟩ := (w.isRow (nef_sub nef order.2.1)).exists_span w.complete (Q := Y) ⟨n.above.mono, n.below⟩ (φ.app (a • h))
  have zero {g} (m : g ∈ A.nef) := w.zero_earlier (φ ≫ cohMap T.q) T.above.mono (nef_sub nef order.2.1) T.kill m
  refine ⟨T, s, (w.has_of_gap small T.tri.isExt has (w.loose_span small.2 T (fun y m => zero (small.2 y m)) has.loose s fun y m => have := inv y m; inferInstance)
    T.below T.above).1, fun n l X p => ?_, fun {X η} p x k => ?_⟩
  · have z := zero (nef_sub nef l)
    rw [sub_sub_cancel] at z
    obtain ⟨v, (e : v ≫ (cohMap T.i).app _ = _)⟩ := (w.isRow (nef_sub nef (l.trans order.2.1))).lift (v := φ.app (n • h)) T.tri T.above.mono z
    rw [GrMod.comp_app, ← e, cohMap_comp, GrMod.comp_app, Category.assoc]; exact rank_comp_le_right ..
  obtain ⟨Z, j, u, comm, e, mono, iso⟩ := w.restrict T
  have := iso _ (by simp) T.kill
  have up := T.tri.isExt.above₁ n.above T.above
  have ka := (k a (mem_Icc.2 (by omega))).2; have kb := (k b (mem_Icc.2 (by omega))).2
  obtain ⟨O, i, z, o, le⟩ := (w.key u (T.i ≫ p) (fun n m => (k n m).1) (by
    rw [← GrMod.comp_app, cohMap_comp, ← reassoc_of% comm, GrMod.comp_app, rank_epi_comp]; linarith [(len_le (φ ≫ cohMap p) (a • h)).2])).2 up.mono x.mono
    (by linarith [(len_le (φ ≫ cohMap p) (b • h)).1, rank_le_tgt (j.app (b • h)), rank_of_mono (j.app (b • h))])
  have low := s.below (tri_cone i) o.mono (zero_of_epi_comp (j.app _) (by rwa [e, Category.assoc] at z))
  have t := (ext_comp (f := i) (g := T.i ≫ p) rfl).rot
  have hi : σ.above (-(17 / 10) - π) (cone (T.i ≫ p)) := (ext_cone (T.i ≫ p)).rot.above₂ x.mono (up.shift 1)
  grw [σ.isNorm.le_add (σ.cuts (-(17 / 10) - π) (cone (T.i ≫ p))).1, σ.mass_lo_eq_zero.2 hi]
  grw [hi_ext _ t (-(7 / 4) - π) (-(17 / 10) - π) (by linarith), σ.mass_hi_eq_zero.2 (low.shift 1), σ.mass_hi_le, ← le]
  linarith [σ.mass_nonneg (cone (i ≫ T.i ≫ p))]

variable (κ h) in
structure IsFirm (t : 𝔸.Mod R → ℝ) (ω : ℝ → ℝ) (ε : ℝ) : Prop where
  add : κ.IsAdditive h t
  le {X Y Z W D} : IsExt X Y W → IsExt W Z D → κ.Has h X → κ.Has h Y → κ.Has h Z → κ.Under h ω D → |t Y - t X - t Z| ≤ size h D + ε

theorem IsFirm.zero {t : 𝔸.Mod R → ℝ} (k : IsFirm κ h t ω ε) : t 0 = 0 := by
  have z : κ.Has h (0 : 𝔸.Mod R) := .zero (isZero_zero _)
  linarith [k.add (ext_self 0) z z z]

theorem IsFirm.cone {t} (k : IsFirm κ h t ω ε) (e : IsExt X Y Z) (x : κ.Has h X) (y : κ.Has h Y) (u : κ.Under h ω Z) : |t X - t Y| ≤ size h Z + ε := by
  simpa [k.zero] using k.le (ext_self X) e (.zero (isZero_zero _)) x y u

theorem IsFirm.self {t} (k : IsFirm κ h t ω ε) (x : κ.Has h X) (u : κ.Under h ω X) : |t X| ≤ size h X + ε := by
  simpa [k.zero] using k.cone (ext_self X) (.zero (isZero_zero _)) x u

variable (h) in
def Short (K : ℕ) (M V W : GrMod 𝒜 (Spaces R)) (η : ℝ) : Prop := ∃ (f : M ⟶ V) (g : V ⟶ W), f ≫ g = 0 ∧ ∀ n ∈ Icc 1 K, letI c := n • h
  len (M.obj c) ≤ rank (f.app c) + η ∧ len (W.obj c) ≤ rank (g.app c) + η ∧ len (V.obj c) ≤ len (M.obj c) + len (W.obj c) + η

theorem under_le {x y : ℝ} (u : κ.Under h (x • ω) X) (v : κ.Under h (y • ω) Y) (l : ∀ μ : 𝔸.Mod R → ℝ, IsSize μ → μ Z ≤ μ X + μ Y) : κ.Under h ((x + y) • ω) Z :=
  add_smul x y ω ▸ u.of_le v l

set_option maxHeartbeats 800000 in
theorem Short.narrow {t} (k : Short h N M V W η) (w : IsWindow A h a b N C σ) (big : r < a) (small : κ.Small A ((2 * C)⁻¹ • h)) (x : IsNear κ h N M X η) (y : IsNear κ h N V Y η)
    (z : IsNear κ h N W Z η) (n : ∀ Q ∈ [X, Y, Z], σ.Between (-(1 / 5)) (1 / 5) Q ∧ κ.Under h ((1 : ℝ) • ω) Q) (firm : IsFirm κ h t ((17 * C) • ω) ε) :
    |t Y - t X - t Z| ≤ ((r + 1) ^ 2 * cost r (r + 1) * (40 + 12 * 10 ^ 9 * cost r N * C ^ 2) + 4 * 10 ^ 9 * C ^ 2) * η + 3 * ε := by
  obtain ⟨f, g, zero, k⟩ := k
  obtain ⟨⟨Z₁, u₁, v₁, k₁⟩, ⟨Z₂, u₂, v₂, k₂⟩, Z₃, u₃, v₃, k₃⟩ := And.intro x.roof (And.intro y.roof z.roof)
  simp only [List.forall_mem_cons] at n
  obtain ⟨⟨nx, ux⟩, ⟨ny, uy⟩, ⟨nz, uz⟩, -⟩ := n
  have order := w.order; have one := w.one_le; have := cost_twist_constant_pos r N; have := cost_twist_constant_pos r (r + 1)
  have ma : a ∈ Icc 1 N := mem_Icc.2 (by omega)
  have pos := (isoError_nonneg _).trans (k₁ a ma).2.1
  have graph {M V Z₁ Z₂ : GrMod 𝒜 (Spaces R)} {X Y} (f : M ⟶ V) (u₁ : Z₁ ⟶ M) (v₁ : Z₁ ⟶ coh 0 X) (u₂ : Z₂ ⟶ V) (v₂ : Z₂ ⟶ coh 0 Y) (nx : σ.Between (-(1 / 5)) (1 / 5) X)
      (ny : σ.Between (-(1 / 5)) (1 / 5) Y) := exists_graph w small (pullback.fst (u₁ ≫ f) u₂ ≫ v₁ ≫ cohMap biprod.inl + pullback.snd (u₁ ≫ f) u₂ ≫ v₂ ≫ cohMap biprod.inr)
    ⟨(IsExt.biprod X Y).above₂ nx.above ny.above, (IsExt.biprod X Y).below₂ nx.below ny.below⟩
  obtain ⟨T₁, s, has₁, r₁, m₁⟩ := graph f u₁ v₁ u₂ v₂ nx ny (x.has.sum y.has) ((pullback_near ..).2 (k₁ a ma).1.1 (k₂ a ma).1.2.1 (k₂ a ma).1.1)
  obtain ⟨T₂, -, has₂, r₂, m₂⟩ := graph g u₂ v₂ u₃ v₃ ny nz (y.has.sum z.has) ((pullback_near ..).2 (k₂ a ma).1.1 (k₃ a ma).1.2.1 (k₃ a ma).1.1)
  clear graph
  have fst {P : GrMod 𝒜 (Spaces R)} {X Y : 𝔸.Mod R} (p : P ⟶ coh 0 X) (q : P ⟶ coh 0 Y) : (p ≫ cohMap biprod.inl + q ≫ cohMap biprod.inr) ≫ cohMap biprod.fst = p ∧
      (p ≫ cohMap biprod.inl + q ≫ cohMap biprod.inr) ≫ cohMap biprod.snd = q := by simp [-cohMap_comp, ← cohMap_comp]
  replace fst {P Z Z' X Y} (p : P ⟶ Z) (q : P ⟶ Z') (v : Z ⟶ coh 0 X) (v' : Z' ⟶ coh 0 Y) := fst (X := X) (Y := Y) (p ≫ v) (q ≫ v')
  simp only [Category.assoc] at fst
  replace m₁ := m₁ (η := 2 * η) biprod.fst nx.above fun n m => ⟨by linarith only [x.irreg n m, pos], by
    grw [(fst ..).1, (rank_comp ..).2.2.2, (pullback_near (κ := κ) ..).1, (k₂ n m).2.1, (k₁ n m).2.2, two_mul]⟩
  replace m₂ := m₂ (η := 2 * η) biprod.fst ny.above fun n m => ⟨by linarith only [y.irreg n m, pos], by
    grw [(fst ..).1, (rank_comp ..).2.2.2, (pullback_near (κ := κ) ..).1, (k₃ n m).2.1, (k₂ n m).2.2, two_mul]⟩
  have large {M V Z₁ Z₂ P : GrMod 𝒜 (Spaces R)} (f : M ⟶ V) (u₁ : Z₁ ⟶ M) (u₂ : Z₂ ⟶ V) (v : Z₂ ⟶ P) (c) :
      rank (f.app c) ≤ rank ((pullback.snd (u₁ ≫ f) u₂ ≫ v).app c) + isoError (u₁.app c) + isoError (u₂.app c) + isoError (v.app c) := by
    have := (rank_comp (pullback.fst (u₁ ≫ f) u₂) (u₁ ≫ f) c).2.1
    rw [pullback.condition] at this
    linarith only [this, (rank_comp u₁ f c).2.1, (pullback_near (κ := κ) (u₁ ≫ f) u₂ c).1, (rank_comp (pullback.snd (u₁ ≫ f) u₂) u₂ c).2.2.1, (rank_comp (pullback.snd (u₁ ≫ f) u₂) v c).1]
  obtain ⟨p, e⟩ := T₂.tri.lift (T₁.i ≫ biprod.snd ≫ biprod.inl) <| s T₂.above _ <| by
    have := (pullback.lift (f := u₂ ≫ g) (g := u₃) (pullback.snd (u₁ ≫ f) u₂) 0 (by simp [← pullback.condition_assoc, zero])).app (a • h) ≫= T₂.kill
    rw [Category.assoc, Functor.map_comp, reassoc_of% T₁.fac]
    simp only [← GrMod.comp_app, comp_zero] at this ⊢
    refine .trans ?_ this; congr 1; simp [-cohMap_comp, ← cohMap_comp]
  obtain ⟨q, e'⟩ := (tri_cone p).desc (T₂.i ≫ biprod.snd) (by simp [reassoc_of% e])
  have u₁' := (w.under_cut T₁.tri.isExt T₁.below.mono T₁.above (under_le ux uy fun _ m => m.le_add (.biprod ..))).1
  have u₂' := (w.under_cut T₂.tri.isExt T₂.below.mono T₂.above (under_le uy uz fun _ m => m.le_add (.biprod ..))).1
  rw [smul_smul] at u₁' u₂'
  have a₁ := firm.cone (ext_cone (T₁.i ≫ biprod.fst)) has₁ x.has ((under_le u₁' ux fun _ m => m.le₃ (ext_cone _)).mono (by positivity) (by linarith only [one]))
  have a₂ := firm.cone (ext_cone (T₂.i ≫ biprod.fst)) has₂ y.has ((under_le u₂' uy fun _ m => m.le₃ (ext_cone _)).mono (by positivity) (by linarith only [one]))
  have a₃ := firm.le (ext_cone p) (ext_cone q) has₁ has₂ z.has
    ((under_le (under_le u₁' u₂' fun _ m => m.le₃ (ext_cone p)) uz fun _ m => m.le₃ (ext_cone _)).mono (by positivity) (by linarith only [one]))
  grw [w.le_mass] at a₁ a₂; grw [m₁] at a₁; grw [m₂] at a₂
  grw [size_le_rows (η := (40 + 12 * 10 ^ 9 * cost r N * C ^ 2) * η) w.ample.nef fun n m => ?_] at a₃
  · rw [abs_le] at *; constructor <;> linarith only [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2]
  rw [mem_Icc] at m
  have mem : n ∈ Icc 1 N := mem_Icc.2 (by omega)
  have rows {G X : 𝔸.Mod R} {Z M : GrMod 𝒜 (Spaces R)} (f : G ⟶ X) (u : Z ⟶ M) (v : Z ⟶ coh 0 X) (m : σ.mass (cone f) ≤ 10 ^ 9 * (C * (2 * η))) :
      row G (n • h) ≤ len (M.obj (n • h)) + isoError (u.app (n • h)) + isoError (v.app (n • h)) + irreg X (n • h) + cost r N * C * (10 ^ 9 * (C * (2 * η))) := by
    grw [(isSize_row (n • h)).le₁ (ext_cone f), w.row_le (mem_Icc.1 mem).2 (cone f), m, irreg]
    linarith only [(len_le u (n • h)).1, (len_le v (n • h)).2, rank_le_src (v.app (n • h))]
  replace r₁ := r₁ n (by omega) biprod.snd; replace r₂ := r₂ n (by omega) biprod.snd
  rw [(fst ..).2] at r₁ r₂
  rw [show T₁.i ≫ biprod.snd = p ≫ T₂.i ≫ biprod.fst by simp [reassoc_of% e], cohMap_comp] at r₁
  rw [← e', cohMap_comp] at r₂
  obtain ⟨l₁, l₂, l₃⟩ := k n mem
  linarith only [l₁, l₂, l₃, r₁.trans (rank_comp ..).2.2.1, r₂.trans (rank_comp_le_right ((cohMap (toCone p)).app _) ((cohMap q).app (n • h))), large f u₁ u₂ v₂ (n • h), large g u₂ u₃ v₃ (n • h),
    row_cone (tri_cone p) (n • h), row_cone (tri_cone q) (n • h), rows _ u₁ v₁ m₁, rows _ u₂ v₂ m₂, (k₁ n mem).2.1, (k₁ n mem).2.2, (k₂ n mem).2.1, (k₂ n mem).2.2,
    (k₃ n mem).2.1, (k₃ n mem).2.2, x.irreg n mem, y.irreg n mem, show row Z _ - _ ≤ _ from z.irreg n mem, (len_le u₃ (n • h)).1, (len_le v₃ (n • h)).2,
    rank_le_src (v₃.app (n • h)), pos, show 0 ≤ cost r N * C ^ 2 * η by positivity]

variable (r) in
theorem exists_short [NeZero r] : ∃ K : ℕ, 1 ≤ K ∧ ∃ C ≥ (1 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (l : Stage r), l.κ.Small l.A (C⁻¹ • l.h) → ∀ {M V W : l.Mod} {X Y Z : l.Cx} {t ω η ε},
    Short l.h K M V W η → IsNear l.κ l.h K M X η → IsNear l.κ l.h K V Y η → IsNear l.κ l.h K W Z η → l.κ.Under l.h ω X → l.κ.Under l.h ω Y → l.κ.Under l.h ω Z →
      IsFirm l.κ l.h t (C • ω) ε → |t Y - t X - t Z| ≤ D * η + 9 * ε := by
  obtain ⟨b, N, C, one, window⟩ := exists_windows r r.lt_add_one
  have := cost_twist_constant_pos r N; have := cost_twist_constant_pos r (r + 1); have := cost_twist_constant_pos r ↑(N + 1)
  have l : 1 ≤ (4 * C) ^ 2 := by nlinarith
  refine ⟨N + 1, by omega, 17 * C * (4 * C) ^ 2, by nlinarith, ((r + 1) ^ 2 * cost r (r + 1) * (40 + 12 * 10 ^ 9 * cost r N * C ^ 2) + 4 * 10 ^ 9 * C ^ 2) *
    (1 + 4 * cost r ↑(N + 1) * C ^ 2) + 6 * C ^ 2, by positivity, fun l small M V W X Y Z t ω η ε ⟨f, g, zero, k⟩ x y z ux uy uz firm => ?_⟩
  obtain ⟨σ, w⟩ := window l
  replace small := small.mono (φ := (2 * C)⁻¹) l.ample.nef (inv_anti₀ (by positivity) (by nlinarith))
  have trim {M : l.Mod} {X : l.Cx} (x : IsNear l.κ l.h (N + 1) M X η) (u : l.κ.Under l.h ω X) : ∃ E : l.Cx, IsNear l.κ l.h N M E ((1 + 4 * cost r ↑(N + 1) * C ^ 2) * η) ∧
      (σ.Between (-(1 / 5)) (1 / 5) E ∧ l.κ.Under l.h ((1 : ℝ) • (4 * C) ^ 2 • ω) E) ∧ |t X - t E| ≤ 2 * C ^ 2 * η + 2 * ε := by
    obtain ⟨E, P, Q, near, n, add, le, k⟩ := x.narrow w small N.le_succ
    have under F m : l.κ.Under l.h ((4 * C) ^ 2 • ω) F := fun θ o => ((k F m).2 θ o).trans (mul_le_mul_of_nonneg_left (u θ o) (by positivity))
    have ends F m := abs_le.1 (firm.self (k F m).1 ((under F m).mono (by positivity) (by nlinarith)))
    refine ⟨E, near.mono le_rfl, ⟨n, by simpa using under E (by simp)⟩, ?_⟩
    rw [add firm.add, abs_le]; constructor <;> linarith only [le, (ends P (by simp)).1, (ends P (by simp)).2, (ends Q (by simp)).1, (ends Q (by simp)).2]
  obtain ⟨⟨X', x', nx, a₁⟩, ⟨Y', y', ny, a₂⟩, Z', z', nz, a₃⟩ := And.intro (trim x ux) (And.intro (trim y uy) (trim z uz))
  have pos : 0 ≤ η := let ⟨_, _, _, k⟩ := x.roof; (isoError_nonneg _).trans (k 1 (by simp)).2.1
  have le : η ≤ (1 + 4 * cost r ↑(N + 1) * C ^ 2) * η := le_mul_of_one_le_left pos (le_add_of_nonneg_right (by positivity))
  have main := Short.narrow (t := t) (ε := ε) ⟨f, g, zero, fun n m => by grw [← le]; exact k n (Icc_subset_Icc_right N.le_succ m)⟩ w r.lt_add_one small x' y' z'
    (by simp only [List.forall_mem_cons]; exact ⟨nx, ny, nz, nofun⟩) (by rwa [smul_smul])
  rw [abs_le] at *; constructor <;> linarith only [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, main.1, main.2]

end FormsAsCovers.Summit.Prime.Lift.First
