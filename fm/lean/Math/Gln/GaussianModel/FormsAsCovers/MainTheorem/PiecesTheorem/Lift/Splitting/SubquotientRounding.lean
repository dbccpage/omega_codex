import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularSubquotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.BoundarySupportedComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ComparablePolarisationBound

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔹 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {κ : Kind 𝒜} {a b c h : G} {η δ : ℝ} {M V Z : GrMod 𝒜 (Spaces R)} {E : 𝔸.Mod R}

theorem act_then {x} (m : x ∈ 𝒜 (b - a)) (y) : M.act a b x ≫ M.act b c y = M.act a c (y * x) := by simp [M.act_mul _ _ m (sub_add_cancel ..)]

variable (A) in
def Spares (h : G) (y : Form 𝒜) : Prop := ∀ g, g - h ∈ A.nef → ∀ x ∈ 𝒜 g, ∃ c s : Fin (r + 1) → B, (∀ i, c i ∈ 𝒜 (g - y.g) ∧ s i ∈ 𝒜 y.g) ∧ ∑ i, c i * s i = x

variable (A) in
set_option maxHeartbeats 600000 in
theorem exists_spanning (Z : GrMod 𝒜 (Spaces R)) (h a : G) : ∃ (T : _) (i : T ⟶ Z), (∀ c, Mono (i.app c)) ∧ Epi (i.app a) ∧
    ∀ y c, Spares A h y → c - a - h ∈ A.nef → Epi (Z.act (a - y.g) a y.x) → Mono (Z.act (c - y.g) c y.x) → IsIso (T.act (c - y.g) c y.x) := by
  choose T m mono fac univ using fun c => Far.Lift.exists_sum fun x : 𝒜 (c - a) => Z.act a c x
  have lift (b c y) (k : y ∈ 𝒜 (c - b)) : ∃ f : T b ⟶ T c, f ≫ m c = m b ≫ Z.act b c y := ⟨_, Abelian.monoLift_comp (m c) _ <| (Category.assoc ..).trans <|
    univ b _ fun x => by
      obtain ⟨g, e⟩ := fac c ⟨y * x, by simpa using SetLike.mul_mem_graded k x.2⟩
      rw [← Category.assoc, act_then x.2, ← e]; simp⟩
  choose f eq using lift
  have k (y : Form 𝒜) (c) : y.x ∈ 𝒜 (c - (c - y.g)) := by simpa using y.mem
  have onto : Epi (m a) := by
    obtain ⟨g, e⟩ := fac a ⟨1, by rw [sub_self]; exact SetLike.one_mem_graded 𝒜⟩
    exact epi_of_epi_fac (h := 𝟙 _) (e.trans (by simp))
  suffices iso : ∀ y c, Spares A h y → c - a - h ∈ A.nef → Epi (Z.act (a - y.g) a y.x) → Mono (Z.act (c - y.g) c y.x) → IsIso (f _ _ _ (k y c)) from
    ⟨.mk' T f (fun _ b _ _ _ _ => by rw [← cancel_mono (m b), Preadditive.add_comp, eq, eq, eq, map_add, Preadditive.comp_add])
      (fun b _ => by rw [← cancel_mono (m b), eq, GrMod.act_one, Category.comp_id, Category.id_comp])
      fun _ _ c _ _ p _ _ => by rw [← cancel_mono (m c), Category.assoc, eq, eq, reassoc_of% eq, act_then p],
      GrMod.homMk m fun _ _ _ k => by rw [GrMod.mk'_act k]; exact eq .., mono, onto, fun y c => by rw [GrMod.mk'_act (k y c)]; exact iso y c⟩
  intro y c spare late _ _
  have k := k y
  have := mono_of_mono_fac (eq _ _ _ (k c))
  have zero : m c ≫ cokernel.π (m _ ≫ Z.act (c - y.g) c y.x) = 0 := univ c _ fun x => zero_of_epi_comp (Z.act (a - y.g) a y.x) <| by
    obtain ⟨t, s, mem, e⟩ := spare _ late x x.2
    rw [← Category.assoc, act_then (k a), show x * y.x = y.x * x from Subring.mem_center_iff.1 y.cen.2 x, ← e, mul_sum, map_sum, Preadditive.sum_comp]
    refine sum_eq_zero fun i _ => ?_
    have p : t i ∈ 𝒜 (c - y.g - a) := sub_right_comm c a y.g ▸ (mem i).1
    obtain ⟨g, e⟩ := fac _ ⟨_, p⟩
    rw [← mul_assoc, ← act_then (b := a) (by simpa using (mem i).2), ← act_then p, ← e, Category.assoc g, Category.assoc, Category.assoc g, cokernel.condition]; simp
  have : Epi (f _ _ _ (k c)) := epi_of_epi_fac (f := Abelian.monoLift _ _ zero) (h := 𝟙 _) (by rw [← cancel_mono (m c), Category.assoc, eq, Abelian.monoLift_comp, Category.id_comp])
  exact isIso_of_mono_of_epi _

theorem coh_earlier [Same 𝔸 𝔹] (neg : ∀ k < r + 2, ∀ j < 0, E.obj.hl (c + k • 𝔹.h) j = 0) (f : M ⟶ coh 0 E) : rank (f.app c) ≤ (r + 1) * rank (f.app (c + 𝔹.h)) + 0 := by
  refine le_step ?_ (rank_nonneg _) le_rfl
  rw [← erank_onRay (𝔸 := 𝔹) (c := c) (a := c) (n := 0) f, ← erank_onRay (𝔸 := 𝔹) (c := c) (a := c + 𝔹.h) (n := 1) f]
  exact (erank_earlier _).trans (add_le_add le_rfl ((socle_coh neg).le.trans bot_le))

theorem ker_add (f : M ⟶ V) (c) : len (M.obj c) = len ((kernel f).obj c) + rank (f.app c) := by
  rw [show len ((kernel f).obj c) = len (kernel (f.app c)) from len_congr (PreservesKernel.iso (GrMod.eval 𝒜 _ c) f)]; linarith [len_kernel (f.app c)]

theorem coker_eq (f : M ⟶ V) (c) : len ((cokernel f).obj c) = len (V.obj c) - rank (f.app c) := by
  rw [show len ((cokernel f).obj c) = len (cokernel (f.app c)) from len_congr (PreservesCokernel.iso (GrMod.eval 𝒜 _ c) f)]; linarith [len_cokernel (f.app c)]

theorem error_eq (f : M ⟶ V) (c) : isoError (f.app c) = len ((kernel f).obj c) + len ((cokernel f).obj c) := by
  rw [isoError_eq, ker_add f, coker_eq]; ring

theorem exists_joint (u : Z ⟶ M) (v : Z ⟶ V) : ∃ (T : _) (p : T ⟶ M) (q : T ⟶ V), (∀ {c W} (g : W ⟶ T.obj c), g ≫ p.app c = 0 → g ≫ q.app c = 0 → g = 0) ∧
    (∀ {a b x}, Epi (Z.act a b x) → Epi (T.act a b x)) ∧ ∀ c, isoError (p.app c) ≤ isoError (u.app c) ∧ isoError (q.app c) ≤ isoError (v.app c) := by
  refine ⟨_, image.ι (biprod.lift u v) ≫ biprod.fst, image.ι _ ≫ biprod.snd, fun {c _} g x y => zero_of_comp_mono ((image.ι (biprod.lift u v)).app c) ?_,
    epi_act (factorThruImage _), fun c => ?_⟩
  · rw [← Category.comp_id (image.ι _), ← biprod.total]
    simp only [GrMod.comp_app] at x y
    simp only [GrMod.comp_app, GrMod.add_app, Preadditive.comp_add, reassoc_of% x, reassoc_of% y, zero_comp, add_zero]
  have k {P} (f : _ ⟶ P) : isoError ((image.ι (biprod.lift u v) ≫ f).app c) ≤ isoError ((biprod.lift u v ≫ f).app c) := by
    rw [isoError_eq, isoError_eq, ← rank_epi_comp ((factorThruImage (biprod.lift u v)).app c), ← GrMod.comp_app, image.fac_assoc, len_image_obj]
    linarith [ker_add (biprod.lift u v) c, len_nonneg ((kernel (biprod.lift u v)).obj c)]
  exact ⟨(k _).trans_eq (by rw [biprod.lift_fst]), (k _).trans_eq (by rw [biprod.lift_snd])⟩

structure NearComplexInRow (κ : Kind 𝒜) (u : Z ⟶ M) (v : Z ⟶ coh 0 E) (c : G) (η : ℝ) : Prop where
  inverts : κ.Inverts Z c
  left : isoError (u.app c) ≤ η
  right : isoError (v.app c) ≤ η
  irreg : irreg E c ≤ η

def plane (c h : G) (L : ℕ) : Set G := {a | ∃ i j : ℤ, i.natAbs ≤ L ∧ j.natAbs ≤ L ∧ i • c + j • h = a}

variable (A) in
def IsEven (M : GrMod 𝒜 (Spaces R)) (Γ : Set G) (η : ℝ) : Prop := ∀ (𝔹 : Axes 𝒜 r) [Same 𝔸 𝔹], 𝔹.h ∈ A.nef → 𝔹.h ∈ Γ → ∀ c ∈ Γ, koszulHomologyLength₃ 𝔹 M c ≤ η

theorem nef_of (p : a ∈ A.nef) (e : b = a := by module) : b ∈ A.nef := e ▸ p

theorem ample_of (am : IsAmple A h) (l : a - h ∈ A.nef) : IsAmple A a := am.imp fun _ k => ⟨k.1, nef_of (add_mem l k.2)⟩

set_option maxHeartbeats 1000000 in
theorem exists_spread (r K : ℕ) [NeZero r] : ∃ L > 0, ∃ D ≥ (0 : ℝ), ∀ (l : Stage r) {M : l.Mod} {Q : l.Cx} {η}, l.κ.Small l.A (((L : ℕ) : ℝ)⁻¹ • l.h) →
    (∀ y ∈ l.κ.unit, Spares l.A l.h y) → (∀ c, c - l.h ∈ l.A.nef → l.κ.Inverts M c) → Generic.IsNear l.κ l.h L M Q η → ∃ (E : l.Cx) (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 E), l.κ.Has l.h E ∧
      (∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ E ≤ D * l.κ.gauge l.h θ Q) ∧
        ∀ c, c - 2 • l.h ∈ l.A.nef → K • l.h - c ∈ l.A.nef → IsEven l.A M (plane c l.h L) η → NearComplexInRow l.κ u v c (D * η) := by
  obtain ⟨p, C, one, convex⟩ := exists_convex r K
  obtain ⟨b, hb⟩ : ∃ b, b = K + p + r + 2 := ⟨_, rfl⟩
  obtain ⟨b', N, C', one', window⟩ := exists_windows r (a := (r + 2) * b + b) (by omega)
  obtain ⟨L, long, big⟩ := ((eventually_ge_atTop (r * b + b + N)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * C'))).exists
  have := cost_twist_constant_pos r L; have w0 := weight_pos r
  obtain ⟨F, hF⟩ : ∃ F, F = 1 + 4 * cost r L * C' ^ 2 := ⟨_, rfl⟩
  have F1 : 1 ≤ F := hF ▸ le_add_of_nonneg_right (by positivity)
  refine ⟨L, by omega, max ((4 * C') ^ 2) ((4 + C * (1 + 2 * weight r)) * ((r + 2) * F)), by positivity, fun l M Q η small spare inv near => ?_⟩
  obtain ⟨σ, w⟩ := window l
  have nef := l.ample.nef; have order := w.order
  have pos := (Frame.irreg_nonneg ..).trans (near.irreg 1 (mem_Icc.2 (by omega)))
  obtain ⟨E, _, _, ⟨has, ⟨_, u, v, roof⟩, reg⟩, narrow, -, -, gauge⟩ := near.narrow w (small.mono nef (inv_anti₀ (by positivity) big)) (by omega)
  rw [← hF] at roof reg
  have clean : Clean l.A (((r + 2) * b + b) • l.h) 0 E.obj := (w.clean narrow.1.mono).mono
    (by rw [smul_smul]; exact nef_sub nef (order.2.1.trans (Nat.le_mul_of_pos_left _ (by omega))))
  obtain ⟨Z, u, v, joint, onto, better⟩ := exists_joint u v
  replace onto (y) (m : y ∈ l.κ.unit) : Epi (Z.act (1 • l.h - y.g) (1 • l.h) y.x) := have := (roof 1 (mem_Icc.2 (by omega))).1.1 y m; onto inferInstance
  replace roof {n : ℕ} (m : 1 ≤ n ∧ n ≤ L) := have k := (roof n (mem_Icc.2 m)).2; And.intro ((better _).1.trans k.1) ((better _).2.trans k.2)
  have part {V : l.Mod} {f : Z ⟶ V} {c} (k : isoError (f.app c) ≤ F * η) : len ((kernel f).obj c) ≤ F * η ∧ len ((cokernel f).obj c) ≤ F * η := by
    rw [error_eq] at k; constructor <;> linarith only [k, len_nonneg ((kernel f).obj c), len_nonneg ((cokernel f).obj c)]
  obtain ⟨T, i, _, _, spans⟩ := exists_spanning l.A Z l.h (1 • l.h)
  refine ⟨E, T, i ≫ u, i ≫ v, has, fun θ m => ((gauge E (by simp)).2 θ m).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Kind.gauge_nonneg m.1)), fun c lo hi even => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (r + 2) * F * η := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ by positivity
  have le₁ : η ≤ F * η := le_mul_of_one_le_left pos F1
  have le₂ : (r + 1) * (F * η) + η ≤ δ := by linarith only [le₁, hδ]
  have le₃ : F * η ≤ δ := by linarith only [le₂, pos, show 0 ≤ r * (F * η) by positivity]
  have cv : c ∈ l.A.nef := nef_of (add_mem lo (nsmul_mem nef 2))
  have later {n} (m : n ≤ p + r + 1) {T : l.Mod} (f : T ⟶ M) (k : len ((cokernel f).obj (1 • l.h)) ≤ F * η) : len ((cokernel f).obj (c + n • l.h)) ≤ δ := by
    have am := ample_of (a := c + n • l.h - l.h) l.ample (nef_of (add_mem lo (nsmul_mem nef n)))
    have x := rank_app_le_mul_add_koszulHomologyLength (𝔸 := am.axes) (c := l.h - r • (c + n • l.h - l.h)) (cokernel.π f)
    have : r * n ≤ r * b := Nat.mul_le_mul_left _ (by omega)
    rw [show am.axes.h = c + n • l.h - l.h from rfl, show l.h - r • (c + n • l.h - l.h) + (r + 1) • (c + n • l.h - l.h) = c + n • l.h by module,
      show l.h - r • (c + n • l.h - l.h) + r • (c + n • l.h - l.h) = 1 • l.h by module, rank_of_epi, rank_of_epi] at x
    grw [x, k, even am.axes am.nef ⟨1, n - 1, by omega, by omega, show _ = c + n • l.h - l.h by module⟩ _ ⟨-r, 1 + r - (r * n : ℕ), by omega, by omega, by module⟩, le₂]
  have earlier {n} (m : n ≤ p + r + 1) : len ((kernel u).obj (c + n • l.h)) ≤ δ ∧ len ((kernel v).obj (c + n • l.h)) ≤ δ := by
    have am := ample_of (a := b • l.h - (c + n • l.h)) l.ample (nef_of (add_mem hi (show b • l.h - (K + n + 1) • l.h ∈ _ from nef_sub nef (by omega))))
    have eq : am.axes.h = b • l.h - (c + n • l.h) := rfl
    have mono {V W : l.Mod} {f : Z ⟶ V} {g : Z ⟶ W} {c} (k : ∀ {W} (x : W ⟶ Z.obj c), x ≫ f.app c = 0 → x ≫ g.app c = 0 → x = 0) :
        rank ((kernel.ι f ≫ g).app c) = len ((kernel f).obj c) :=
      have : Mono ((kernel.ι f ≫ g).app c) := Preadditive.mono_of_cancel_zero _ fun x z => zero_of_comp_mono ((kernel.ι f).app c)
        (k _ (by rw [Category.assoc, ← GrMod.comp_app, kernel.condition]; exact comp_zero) ((Category.assoc ..).trans z))
      rank_of_mono _
    have x := coh_earlier (𝔹 := am.axes) (c := c + n • l.h) (fun k lt => clean (nef_of (add_mem (add_mem am.nef (nsmul_mem (add_mem cv (nsmul_mem nef n)) k))
      (show ((r + 2) * b) • l.h - (k * b) • l.h ∈ _ from nef_sub nef (Nat.mul_le_mul_right _ lt.le))) (by rw [eq]; module))) (kernel.ι u ≫ v)
    have y := rank_earlier (𝔸 := am.axes) (c := c + n • l.h) (kernel.ι v ≫ u)
    rw [eq, add_sub_cancel] at x y
    rw [mono joint, mono joint] at x
    rw [mono fun g => flip (joint g), mono fun g => flip (joint g)] at y
    have k := roof (n := b) (by omega)
    exact ⟨by grw [x, (part k.1).1]; linarith only [le₂, pos], by
      grw [y, (part k.2).1, even am.axes am.nef ⟨-1, b - n, by omega, by omega, by rw [eq]; module⟩ _ ⟨1, n, by omega, by omega, by module⟩, le₂]⟩
  have first := (part (roof (n := 1) (by omega)).1).2
  have more : 0 ≤ weight r * δ := by positivity
  replace convex := @convex l.toCase l.ample.axes _ l.ample
  obtain ⟨x, y⟩ := convex (η := (1 + 2 * weight r) * δ) v (clean.mono (nef_sub nef (by omega))) cv hi (fun n m => by
    rw [mem_Icc] at m
    have := (part (roof (n := n) (by omega)).2).2
    rw [coker_eq] at this
    change irreg E (n • l.h) ≤ _ ∧ len ((coh 0 E).obj (n • l.h)) ≤ rank (v.app (n • l.h)) + _
    constructor <;> linarith only [this, le₃, more, reg n (mem_Icc.2 (by omega))]) fun n m => by
      change koszulHomologyLength₃ _ Z (c + n • l.h) ≤ _ ∧ len (Z.obj (c + n • l.h)) ≤ rank (v.app (c + n • l.h)) + _
      refine ⟨?_, by linarith only [ker_add v (c + n • l.h), (earlier (n := n) (by omega)).2, more]⟩
      grw [(defect_le_add_of_isoError_le (η := δ + δ) u fun k _ => by
        rw [show c + n • l.h + k • l.ample.axes.h = c + (n + k) • l.h from (add_assoc ..).trans (congrArg _ (add_smul ..).symm), error_eq]
        exact add_le_add (earlier (by omega)).1 (later (by omega) u first)).1,
        even l.ample.axes nef ⟨0, 1, by omega, by omega, show _ = l.h by module⟩ _ ⟨1, n, by omega, by omega, by module⟩]
      linarith only [le₁, le₃]
  have k₁ := later (n := 0) (by omega) u first
  have k₂ := later (n := 0) (by omega) (i ≫ u) (by rwa [coker_eq, GrMod.comp_app, rank_epi_comp, ← coker_eq])
  obtain ⟨k₃, k₄⟩ := earlier (n := 0) (by omega)
  rw [zero_smul, add_zero] at k₁ k₂ k₃ k₄
  have err : isoError (i.app c) ≤ 2 * δ := by
    rw [coker_eq, GrMod.comp_app] at k₂
    rw [isoError_eq, rank_of_mono]
    linarith only [k₂, k₃, rank_comp_le_left (i.app c) (u.app c), rank_of_mono (i.app c), ker_add u c, coker_eq u c, len_nonneg ((cokernel u).obj c)]
  have fin : 4 * δ + C * ((1 + 2 * weight r) * δ) ≤ max ((4 * C') ^ 2) ((4 + C * (1 + 2 * weight r)) * ((r + 2) * F)) * η := by grw [← le_max_right, hδ]; exact le_of_eq (by ring)
  have C0 : 0 ≤ C * ((1 + 2 * weight r) * δ) := by positivity
  refine ⟨fun y m => spans y c (spare y m) (nef_of lo) ?_ ?_, ?_, ?_, by linarith only [x, fin, δ0]⟩
  · exact onto y m
  · have := inv c (nef_of (add_mem lo nef)) y m; have := has.inverts c y m
    exact Preadditive.mono_of_cancel_zero _ fun g z => joint g (zero_of_comp_mono (M.act _ c y.x) (by rw [Category.assoc, ← u.comm, reassoc_of% z, zero_comp]))
      (zero_of_comp_mono ((coh 0 E).act _ c y.x) (by rw [Category.assoc, ← v.comm, reassoc_of% z, zero_comp]))
  all_goals grw [GrMod.comp_app, isoError_comp_le, err, error_eq]; linarith only [k₁, k₃, k₄, y, fin, δ0, C0, coker_eq v c]

theorem plane_mono {L N : ℕ} (l : L ≤ N) : plane c h L ⊆ plane c h N := fun _ ⟨i, j, p, q, e⟩ => ⟨i, j, p.trans l, q.trans l, e⟩

theorem plane_trans {L N : ℕ} (p : a ∈ plane c h N) (q : b ∈ plane c h N) : plane a b L ⊆ plane c h (2 * (L * N)) := by
  rintro _ ⟨i, j, x, y, rfl⟩
  obtain ⟨⟨k, l, _, _, rfl⟩, m, n, _, _, rfl⟩ := And.intro p q
  refine ⟨i * k + j * m, i * l + j * n, ?_, ?_, by module⟩ <;> grw [Int.natAbs_add_le, Int.natAbs_mul, Int.natAbs_mul, two_mul] <;> gcongr

theorem IsEven.mono {Γ Γ'} (e : IsEven A M Γ η) (s : Γ' ⊆ Γ) (l : η ≤ δ) : IsEven A M Γ' δ := fun 𝔹 _ n m c k => (e 𝔹 n (s m) c (s k)).trans l

theorem inverts_twist (k : κ.Inverts M (c + a)) : κ.Inverts (M.twist a) c := fun y m => by
  change IsIso (M.act (c - y.g + a) (c + a) y.x); rw [sub_add_eq_add_sub]; exact k y m

structure IsInside (l : Stage r) (N : ℕ) (F : l.Cx) (M : l.Mod) : Prop where
  small : l.κ.Small l.A ((N : ℝ)⁻¹ • l.h)
  spares : ∀ y ∈ l.κ.unit, Spares l.A l.h y
  has : l.κ.Has l.h F
  neg : ∀ c ∈ l.A.nef, ∀ j < 0, F.obj.hl c j = 0
  inverts (c : l.G) : c - l.h ∈ l.A.nef → l.κ.Inverts M c
  sub : ∃ (Y : l.Mod) (φ : Y ⟶ coh 0 F) (p : Y ⟶ M), Mono φ ∧ Epi p ∧ ∀ c, l.κ.Inverts Y c

theorem eventually_nearComplexInRow (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) {F M η}, IsInside l N F M → IsEven l.A M (plane 0 l.h N) η →
    ∃ (E : l.Cx) (Z : _) (u : Z ⟶ M.twist (2 • l.h)) (v : Z ⟶ coh 0 E), l.κ.Has l.h E ∧ (∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ E ≤ N * l.κ.gauge l.h θ F) ∧
      ∀ c ∈ l.A.nef, K • l.h - c ∈ l.A.nef → IsEven l.A M (plane c l.h N) η → NearComplexInRow l.κ u v c (N * η) := by
  obtain ⟨L, L0, D, D0, spread⟩ := exists_spread r (K + 2)
  obtain ⟨n, round, n0⟩ := ((Generic.eventually_isNear r L).and (eventually_gt_atTop 0)).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have := cost_twist_constant_pos r 1
  filter_upwards [eventually_ge_atTop (n + 2 * (L * 2)), large (D * n), large (cost r 1 * (cost r 1 * (D * n)))] with N l₀ l₁ l₂ l F M η k even
  obtain ⟨Y, φ, p, _, _, inv⟩ := k.sub
  have nef := l.ample.nef
  have ray (j : ℕ) (m : j ≤ N) := even l.ample.axes nef ⟨0, 1, by omega, by omega, show _ = l.h by module⟩ (j • l.h) ⟨0, j, by omega, by omega, by module⟩
  have pos := koszulHomologyLength_nonneg₂.trans (ray 0 (by omega))
  have small {j : ℕ} (m : 0 < j ∧ j ≤ N) : l.κ.Small l.A ((j : ℝ)⁻¹ • l.h) := k.small.mono nef (inv_anti₀ (mod_cast m.1) (mod_cast m.2))
  obtain ⟨Q, near, first⟩ := round l l.ample.axes rfl (small (by omega)) φ p k.has fun j m =>
    ⟨k.neg _ (nsmul_mem nef j), ⟨inv _, k.inverts _ (nef_of (nef_sub nef (mem_Icc.1 m).1))⟩, ray j (by rw [mem_Icc] at m; omega)⟩
  obtain ⟨E, Z, u, v, has, second, ties⟩ := spread l (small (by omega)) k.spares k.inverts near
  have next {E : l.Cx} (e : l.κ.Has l.h E) := (Robustness.Hodge.like_tw (Dom.refl nef) E).has nef k.small e
  have third (E : l.Cx) {θ} (m : θ ∈ Set.Icc (0 : ℝ) 1) : l.κ.gauge l.h θ ((tw _ _ l.h).obj E) ≤ cost r 1 * l.κ.gauge l.h θ E :=
    (Robustness.Hodge.under_tw (Dom.refl nef) E).thin m.1 m.2 (Dom.refl (l.A.nef.smul_mem m.1 nef)) _
  obtain ⟨e⟩ : Nonempty (coh 0 ((tw _ _ (l.h + l.h)).obj E) ≅ (coh 0 E).twist (l.h + l.h)) := Rate.Fast.rows_tw 0 (l.h + l.h) E
  have i : (tw _ _ (l.h + l.h)).obj E ≅ (tw _ _ l.h).obj ((tw _ _ l.h).obj E) := by first | exact FormsAsCovers.Shear.twAdd rfl E | exact (FormsAsCovers.Shear.twAdd rfl E).symm
  rw [two_smul]
  refine ⟨_, Z.twist _, (GrMod.twistF _ _ (l.h + l.h)).map u, (GrMod.twistF _ _ (l.h + l.h)).map v ≫ e.inv ≫ cohMap i.hom, next (next has), fun θ m => ?_, fun c lo hi ev => ?_⟩
  · have := Kind.gauge_nonneg (κ := l.κ) (h := l.h) (X := F) m.1
    grw [third _ m, third _ m, second θ m, first θ m, ← l₂]; exact le_of_eq (by ring)
  have t := ties (c + (l.h + l.h)) (nef_of lo) (nef_of hi) (ev.mono ((plane_trans (N := 2) ⟨1, 2, by omega, by omega, by module⟩ ⟨0, 1, by omega, by omega, by module⟩).trans
    (plane_mono (by omega))) (le_mul_of_one_le_left pos (mod_cast n0)))
  have le : D * (n * η) ≤ N * η := by grw [← l₁, mul_assoc]
  have : IsIso (cohMap i.hom) := ⟨cohMap i.inv, by simp [← cohMap_comp], by simp [← cohMap_comp]⟩
  refine ⟨inverts_twist t.1, t.2.trans le, ?_, by rw [Frame.irreg_tw, Frame.irreg_tw, add_assoc]; exact t.4.trans le⟩
  grw [GrMod.comp_app, isoError_comp_le, isoError_eq_zero_iff.2 ((GrMod.isIso_iff (e.inv ≫ cohMap i.hom)).1 inferInstance c), add_zero]
  exact t.3.trans le

end FormsAsCovers.Summit.Prime.Split
