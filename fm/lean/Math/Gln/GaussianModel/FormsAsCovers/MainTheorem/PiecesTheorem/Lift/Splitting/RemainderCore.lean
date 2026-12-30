import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.Subquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology Products GenericFibreTheory.Rational
open Products.Rough (HasLengths ex dm ex_of_le ex_eq ex_eq' ex_nonneg ex_mono convex_add convex_smul convex_nsmul convex_of)
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple Dom injective cost)
open Transport.Frame (rowsOf)
open FormsAsCovers.Shear (tw)
open scoped Grand.GradedComplexes
open Robustness.Ranks hiding koszulHomologyLength₃ koszulHomologyLength_nonneg₂ abs_koszulHomologyLength_sub_le_sum_isoError

variable {P K ι : Type} [Divisors P] [OpField K] {d L N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {a b c g h o x y z w : Deg H} {m δ η : ℝ} {κ : Kind (Y.all.deg H)}

structure Degrees (L : ℕ) (y g z w : Deg H) : Prop where
  cv : IsConvex y.1 ∧ IsConvex g.1
  le : y ≤ g
  step : 3 • z ≤ g
  near : L • (g - y) ≤ w

theorem Degrees.nonneg (k : Degrees L y g z w) : 0 ≤ w := (nsmul_nonneg (sub_nonneg.2 k.le) L).trans k.near

theorem Degrees.within (k : Degrees L y g z w) {i : ℤ} (l : i.natAbs ≤ L) (c o) : i • y + c + o ≤ i • g + c + o + w ∧ i • g + c + o ≤ i • y + c + o + w := by
  have le {j : ℤ} (l : j ≤ L) : j • (g - y) ≤ w := (zsmul_le_zsmul_left (sub_nonneg.2 k.le) l).trans (by simpa only [natCast_zsmul] using k.near)
  exact ⟨le_of_sub_nonneg ((sub_nonneg.2 (le (j := -i) (by omega))).trans_eq (by module)), le_of_sub_nonneg ((sub_nonneg.2 (le (j := i) (by omega))).trans_eq (by module))⟩

structure IsWellBehaved (U : GradedSubmodules M) (L : ℕ) (o h y z w : Deg H) (m δ : ℝ) : Prop where
  calm : ∀ a ∈ plane y h L, HasSmallDefect U z (2 • w) (a + o) δ
  size : ∀ a ∈ plane y h L, row U (a + o) ≤ m
  flat : ∀ a ∈ plane y h L, IsFlat (whole U) (h + factors d • y) (a + o) δ

theorem range_le (l : a ≤ b) (k : b ≤ c) : (equation M a c).range ≤ (equation M b c).range := equation_comp (M := M) l k ▸ LinearMap.range_comp_le_range ..

theorem exists_mono {F : (Y.all.axes H).Mod Kᵐᵒᵖ} (Z : GradedSubmodules (rowsOf F)) : ∃ φ : sq Z ⊥ ⟶ Language.Thick.coh 0 F, Mono φ :=
  Generic.Part.exists_mono _ (part Z) (Generic.pointRowsModuleIso _)

theorem form_eq (p : 0 ≤ g) : ((Y.all.cox H).form g).x = Y.all.of g 1 := ite_eq_left p

attribute [local irreducible] sq sqMap

local notation "𝐞" => 3 • z + 2 • 2 • w

theorem HasSmallDefect.bar_mem (k : HasSmallDefect U z (2 • w) x δ) (p : a ≤ x) (q : x ≤ a + 2 • w) (r : x ≤ b) (s : b ≤ x + 2 • w) :
    bar (outer U 𝐞) a b ∈ Set.Icc (row (outer U 𝐞) x - 4 * δ) (row (outer U 𝐞) x) := by
  have o := k.onto.mono (le_outer U (e := 𝐞))
  have := bar_mono (outer U 𝐞) (a := x - 4 • 2 • w) (by places [p, q]) p le_rfl
  exact ⟨by unfold Onto at o; linarith [k.into_outer.le p r s], (bar_mono _ p le_rfl r).trans (bar_le_right ..)⟩

theorem HasSmallDefect.rank_le (k : HasSmallDefect U z (2 • w) x δ) (step : 3 • z ≤ g) (l₁ : x ≤ a + w) (l₂ : a ≤ x + w) (e : a + g = b) :
    RamanujanBound.rank ((core (outer U 𝐞) w).act a b (Y.all.of g 1)) ≤ δ := by
  obtain ⟨onto, -, _, ⟨z0, -, -, -⟩, -⟩ := k
  have w0 : 0 ≤ w := by places [l₁, l₂]
  subst e
  rw [rank_core w0 (by places [z0, step]) (add_sub_cancel_left ..)]
  have le : x ≤ a + g + w := by places [l₁, z0, step]
  grw [bar_mono _ (a := a - w) (by places [l₂]) le le_rfl, (onto.mono (le_outer U)).le (a := x - 4 • w) (by places [w0]) (by places [w0]) le,
    bar_mono _ (a := x - 4 • w) (b := a + g + w - 𝐞) (c := a + g + w) (by places [l₁, step]) (by places [z0, w0]) le_rfl, bar, outer_apply, ex_eq', ← sup_assoc, sup_idem]
  rw [sub_self, zero_add]

theorem IsWellBehaved.rank_le (q : IsWellBehaved U L o h y z w m δ) (k : Degrees L y g z w) :
    ∀ a ∈ plane g h L, RamanujanBound.rank (((core (outer U 𝐞) w).twist o).act a (a + g) (Y.all.of g 1)) ≤ δ := by
  rintro _ ⟨i, j, u, v, rfl⟩
  exact (q.calm _ ⟨i, j, u, v, rfl⟩).rank_le k.step (k.within u (j • h) o).1 (k.within u (j • h) o).2 (add_right_comm _ o g)

variable (d) in
theorem exists_even (N : ℕ) : ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {o g h y z w m δ}, IsAmple (Y.all.rich H) h → IsWellBehaved U L o h y z w m δ → Degrees L y g z w →
      IsEven (Y.all.rich H) ((core (outer U (3 • z + 2 • 2 • w)) w).twist o) (plane g h N) (C * δ) := by
  obtain ⟨n, key⟩ := (eventually_raise d N).exists
  refine ⟨max 1 (n * (4 + 2 ^ (d + 3))), le_max_left .., (eventually_ge_atTop (N + 2 * (n * (N + factors d + 1)) + (d + 1) * factors d + (d + 1))).mono ?_⟩
  intro L big P K _ _ X Y H M _ U o g h y z w m δ am q k 𝔹 _ nef dir c ⟨i₀, j₀, _, _, ec⟩
  have pos := (q.calm 0 ⟨0, 0, by simp⟩).nonneg
  have two : 0 ≤ 2 ^ (d + 3) * δ := by positivity
  grw [Robustness.Hodge.koszulHomologyLength_twist, defect_core_le k.nonneg, ← le_max_right, mul_assoc]
  refine key (p := h + factors d • y) (e := h + factors d • g) (ample_of am (nef_of (a := factors d • y) (convex_nsmul k.cv.1 _))) (by gcongr; exact k.le)
    (convex_add am.cv (convex_nsmul k.cv.2 (factors d))) nef ?_ (by positivity) (fun s t u v => ?_) 𝔹 rfl
  · obtain ⟨i, j, u, v, e⟩ := dir
    have : N ≤ N * factors d := Nat.le_mul_of_pos_right _ factors_pos
    exact convex_add (convex_smul k.cv.2 (t := ((N * factors d : ℕ) - i : ℤ)) (Int.cast_nonneg (by omega))) (convex_smul am.cv (t := (N - j : ℤ)) (Int.cast_nonneg (by omega)))
      (by rw [← e]; module)
  rw [abs_le] at u v
  obtain ⟨i, j, _, _, e⟩ := plane_trans (L := n) (N := N + factors d + 1) (b := h + factors d • g) (plane_mono (by omega) dir) ⟨factors d, 1, by omega, by omega, by module⟩
    ⟨s, t, by omega, by omega, rfl⟩
  rw [add_assoc (c + o + w), ← e, ← ec, show i₀ • g + j₀ • h + o + w + (i • g + j • h) = (i₀ + i) • g + (j₀ + j) • h + o + w by module]
  have far {l} (le : l ≤ d + 1) : (i₀ + i + (l * factors d : ℕ)).natAbs ≤ L := by have := Nat.mul_le_mul_right (factors d) le; omega
  have eq (g : Deg H) (l : ℕ) : (i₀ + i) • g + (j₀ + j) • h + o + l • (h + factors d • g) = (i₀ + i + (l * factors d : ℕ)) • g + (j₀ + j + l) • h + o := by module
  have calm (l) (le : l ≤ d + 1) := (eq y l).symm ▸ q.calm _ ⟨_, j₀ + j + l, far le, by omega, rfl⟩
  refine ⟨_, (k.within (by omega) _ _).1, ((q.flat _ ⟨_, _, by omega, by omega, rfl⟩).parts calm).2.mono (by linarith), fun l le => ?_⟩
  obtain ⟨calm, l₁, l₂⟩ := And.intro (calm l le) (k.within (far le) ((j₀ + j + l) • h) o)
  rw [← eq, ← eq] at l₁ l₂
  rw [add_right_comm _ w]
  generalize (i₀ + i) • y + (j₀ + j) • h + o + l • (h + factors d • y) = x, (i₀ + i) • g + (j₀ + j) • h + o + l • (h + factors d • g) = b at calm l₁ l₂
  clear * - calm l₁ l₂ two
  have lo : b - w ≤ x := by places [l₂]
  rw [miss, im_apply (a := b - w) (by module), inf_of_le_left (range_le lo l₁), dim_top_quot_eq_row, dim_range_equation_eq_bar]
  linarith [(calm.bar_mem lo (by places [l₁]) l₁ (by places [l₂])).1]

section
variable {S V W Z : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)}

def twistMap (c : Deg H) (f : V ⟶ W) : V.twist c ⟶ W.twist c := ⟨fun a => f.app (a + c), fun _ _ => f.comm _ _⟩

theorem error_lift (i : S ⟶ V) (f : V ⟶ W) (g : V ⟶ Z) : isoError ((biprod.lift (twistMap c f) (twistMap c g)).app a) ≤ len (V.obj (a + c)) + len (W.obj (a + c)) +
    len (Z.obj (a + c)) - 2 * (RamanujanBound.rank (f.app (a + c)) + RamanujanBound.rank ((i ≫ g).app (a + c)) - RamanujanBound.rank ((i ≫ f).app (a + c))) := by
  have key {S V W Z : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (i : S ⟶ V) (f : V ⟶ W) (g : V ⟶ Z) : isoError ((biprod.lift f g).app a) ≤
      len (V.obj a) + len (W.obj a) + len (Z.obj a) - 2 * (RamanujanBound.rank (f.app a) + RamanujanBound.rank ((i ≫ g).app a) - RamanujanBound.rank ((i ≫ f).app a)) := by
    have x := RamanujanBound.rank_frobenius (i.app a) ((biprod.lift f g).app a) ((biprod.fst : W ⊞ Z ⟶ W).app a)
    have y := rank_comp_le_left (i.app a ≫ (biprod.lift f g).app a) ((biprod.snd : W ⊞ Z ⟶ Z).app a)
    simp only [← GrMod.comp_app, Category.assoc, biprod.lift_fst, biprod.lift_snd] at x y
    rw [isoError_eq, len_sum]; linarith only [x, y]
  exact key (twistMap c i) (twistMap c f) (twistMap c g)

end

theorem error_compl {A B : GradedSubmodules M} (l : U ≤ A) (n : U ≤ B) (p : row (A ⊔ B) (a + c) ≤ δ + δ) (q : ex ((A ⊓ B).1 (a + c)) (U.1 (a + c)) ≤ δ + δ) :
    isoError ((biprod.lift (twistMap c (sqMap (le_refl ⊤) l)) (twistMap c (sqMap (le_refl ⊤) n))).app a) ≤ 4 * δ := by
  refine (error_lift (a := a) (c := c) (sqMap (le_top (a := A)) (le_refl U)) (sqMap (le_refl ⊤) l) (sqMap (le_refl ⊤) n)).trans ?_
  have rk {Z : GradedSubmodules M} (k : U ≤ Z) : RamanujanBound.rank ((sqMap (le_top (a := A)) (le_refl U) ≫ sqMap (le_refl ⊤) k).app (a + c)) = ex (A.1 (a + c)) (Z.1 (a + c)) :=
    (congrArg (fun f => RamanujanBound.rank (GrMod.Hom.app f (a + c))) (sqMap_comp (le_top (a := A)) (le_refl U) (le_refl ⊤) k)).trans (rank_sqMap ..)
  have size (Z : GradedSubmodules M) := len_sq (Z := ⊤) (U := Z) (a := a + c)
  have eq := congr($(size U) + $(size A) + $(size B) - 2 * ($(rank_sqMap (a := a + c) (le_refl ⊤) l) + $(rk n) - $(rk l)))
  suffices ex ⊤ (U.1 (a + c)) + ex ⊤ (A.1 (a + c)) + ex ⊤ (B.1 (a + c)) -
    2 * (ex ⊤ (A.1 (a + c)) + ex (A.1 (a + c)) (B.1 (a + c)) - ex (A.1 (a + c)) (A.1 (a + c))) ≤ 4 * δ from eq.trans_le this
  clear eq rk size
  replace p : ex ⊤ (A.1 (a + c) ⊔ B.1 (a + c)) ≤ δ + δ := p
  replace q : ex (A.1 (a + c) ⊓ B.1 (a + c)) (U.1 (a + c)) ≤ δ + δ := q
  rw [ex_of_le (le_inf (l _) (n _))] at q
  generalize A.1 (a + c) = A, B.1 (a + c) = B, U.1 (a + c) = U at p q
  rw [ex_of_le le_top] at p
  rw [ex_of_le le_top, ex_of_le le_top, ex_of_le le_top, ex_of_le (le_refl A)]
  linarith only [p, q, ex_eq A B, ex_eq' A B]

theorem HasSmallDefect.error_le (k : HasSmallDefect U z w (a + c) δ) : isoError ((biprod.lift (twistMap c (sqMap (le_refl ⊤) (le_inner U (e := 3 • z + 2 • w))))
    (twistMap c (sqMap (le_refl ⊤) (le_outer U (e := 3 • z + 2 • w))))).app a) ≤ 4 * δ := error_compl _ _ k.compl.1 k.compl.2

theorem HasSmallDefect.errors (k : HasSmallDefect U z (2 • w) x δ) (l : x ≤ b) (n : b ≤ x + w) (e : b - x = g) : letI B := outer U 𝐞
    len ((core B w).obj x) ≤ row B x ∧ isoError ((sqMap (le_refl ⊤) (le_inner B (e := w))).app x) ≤ 8 * δ ∧
      isoError ((sqMap (le_top (a := im M w)) (le_refl (inner B w))).app x) ≤ 8 * δ ∧ isoError ((core B w).act x b (Y.all.of g 1)) ≤ 8 * δ := by
  have w0 : 0 ≤ w := by places [l, n]
  have p : x - w ≤ x := sub_le_self _ w0
  have q : x ≤ x + w := le_add_of_nonneg_right w0
  have r : x + w ≤ x + 2 • w := by places [w0]
  have s : x ≤ x - w + 2 • w := by places [w0]
  have t : x ≤ b + w ∧ b + w ≤ x + 2 • w ∧ b - w ≤ x ∧ x ≤ b - w + 2 • w := by and_intros <;> places [l, n]
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (k.bar_mem p s q r) (k.bar_mem le_rfl (q.trans r) q r)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (k.bar_mem p s t.1 t.2.1) (k.bar_mem t.2.2.1 t.2.2.2 t.1 t.2.1)
  have top (A : GradedSubmodules M) : len ((sq ⊤ A).obj x) = row A x := len_sq
  simp only [isoError_eq, rank_sqMap, ← len_sq, len_core w0, top, row_inner, rank_core w0 l e]
  and_intros <;> linarith

theorem inverts_sum {V W : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (p : κ.Inverts V a) (q : κ.Inverts W a) : κ.Inverts (V ⊞ W) a := fun y l => by
  have := p y l; have := q y l
  have := epi_act_sum (M := V) (N := W) (a := a - y.g) (b := a) (x := y.x) inferInstance inferInstance
  exact isIso_of_epi_of_len_le _ (by rw [len_sum, len_sum, len_congr (asIso (V.act (a - y.g) a y.x)), len_congr (asIso (W.act (a - y.g) a y.x))])

theorem one_comm (V : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)) {a' b'} (p : a + c = a') (q : b + c = b') (s) :
    V.act a b s ≫ V.act b b' (Y.all.of c 1) = V.act a a' (Y.all.of c 1) ≫ V.act a' b' s := by
  subst p q; exact ((Axes.toTwistF (Y.all.deg H) _ (Y.all.cen c 1) c).app V).comm a b s

def slide (V : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)) (b o c : Deg H) : V.twist b ⟶ (V.twist o).twist c :=
  ⟨fun a => V.act (a + b) (a + c + o) (Y.all.of (c + o - b) 1), fun _ _ => one_comm V (by abel) (by abel)⟩

def glide (V : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)) (b c : Deg H) : V.twist b ⟶ V.twist c :=
  ⟨fun a => V.act (a + b) (a + c) (Y.all.of (c - b) 1), fun _ _ => one_comm V (by abel) (by abel)⟩

theorem error_one (e : b - a = g) : isoError ((sq ⊤ U).act a b (Y.all.of g 1)) = loss U a b := by
  rw [← e, isoError_eq, len_sq, len_sq, rank_sq (Tests.Filtration.of_mem ..), show (⊤ : GradedSubmodules M).1 a = ⊤ from rfl, Submodule.map_top]; rfl

def Links (κ : Kind (Y.all.deg H)) {V W : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)} (f : V ⟶ W) (a : Deg H) (m η : ℝ) : Prop :=
  len (V.obj a) ≤ m ∧ κ.Inverts V a ∧ κ.Inverts W a ∧ isoError (f.app a) ≤ η

section
variable {V W : GrMod (Y.all.deg H) (Spaces Kᵐᵒᵖ)}

theorem len_twist (l : len (V.obj (a + c)) ≤ m) : len ((V.twist c).obj a) ≤ m := l

theorem Links.twist {f : V ⟶ W} (k : Links κ f (a + c) m η) : Links κ (twistMap c f) a m η := ⟨k.1, inverts_twist k.2.1, inverts_twist k.2.2.1, k.2.2.2⟩

theorem links_slide (l : len (V.obj (a + b)) ≤ m) (p : κ.Inverts V (a + b)) (q : κ.Inverts V (a + c + o))
    (e : isoError (V.act (a + b) (a + c + o) (Y.all.of (c + o - b) 1)) ≤ η) : Links κ (slide V b o c) a m η := ⟨l, inverts_twist p, inverts_twist (inverts_twist q), e⟩

theorem exists_twisted {F : (Y.all.axes H).Mod Kᵐᵒᵖ} (φ : V ⟶ Language.Thick.coh 0 F) (mono : Mono φ) (p : V ⟶ W) (onto : ∀ a, RamanujanBound.rank (p.app a) = len (W.obj a))
    (inv : ∀ a, κ.Inverts V a) (o) : ∃ (Z : _) (φ : Z ⟶ Language.Thick.coh 0 ((tw _ _ o).obj F)) (p : Z ⟶ W.twist o), Mono φ ∧ Epi p ∧ ∀ a, κ.Inverts Z a := by
  obtain ⟨e⟩ : Nonempty (Language.Thick.coh 0 ((tw _ _ o).obj F) ≅ (Language.Thick.coh 0 F).twist o) := Rate.Fast.rows_tw 0 o F
  exact ⟨_, twistMap o φ ≫ e.inv, twistMap o p, mono_comp' ((GrMod.mono_iff _).2 fun c => (GrMod.mono_iff _).1 mono (c + o)) inferInstance,
    (GrMod.epi_iff _).2 fun c => (epi_iff_rank _).2 (onto (c + o)), fun _ => inverts_twist (inv _)⟩

end

end FormsAsCovers.Summit.Prime.Split
