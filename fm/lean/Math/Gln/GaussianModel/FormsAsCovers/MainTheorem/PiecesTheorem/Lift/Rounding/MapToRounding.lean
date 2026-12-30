import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.RayToBall
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.GradedModule

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Prime.Split (nef_of)

set_option maxHeartbeats 1000000 in
theorem eventually_map (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) →
    ∀ {F : l.Cx} {M : l.Mod} {η} (φ : M ⟶ coh 0 F) [Mono φ], l.κ.Has l.h F →
      (∀ n ∈ Icc 1 N, (∀ j < 0, F.obj.hl (n • l.h) j = 0) ∧ l.κ.Inverts M (n • l.h) ∧ koszulHomologyLength₃ 𝔸 M (n • l.h) ≤ η) →
      ∃ (Q : l.Cx) (Z : _) (j : Z ⟶ M) (u : Z ⟶ coh 0 Q), l.κ.Has l.h Q ∧ Clean l.A (K • l.h) 0 Q.obj ∧ (∀ c, K • l.h - c ∈ l.A.nef → IsIso (j.app c) ∧ Mono (u.app c)) ∧
        ∀ n ∈ Icc 1 K, irreg Q (n • l.h) ≤ N * η ∧ len ((coh 0 Q).obj (n • l.h)) ≤ len (M.obj (n • l.h)) + N * η := by
  obtain ⟨a, big⟩ := exists_gt (r + 4 + K)
  obtain ⟨b, N₀, C, one, window⟩ := exists_windows r (a := a) (by omega)
  obtain ⟨_, -, q₁, C₁, one₁, near⟩ := exists_near r N₀.succ_pos
  obtain ⟨q₂, clean⟩ := exists_clean r q₁
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have := Real.pi_gt_three; have := cost_twist_constant_pos r N₀
  filter_upwards [eventually_ge_atTop (a + q₁ + q₂ + N₀), large (2 * C), large (8002 * (cost r N₀ * C * (C * C₁)) + C₁)] with N l₀ l₁ l₂ l 𝔸 _ e small F M η φ _ has k
  obtain ⟨σ, w⟩ := window l
  have nef := l.ample.nef; have order := w.order
  replace k {n} (x : 1 ≤ n ∧ n ≤ N) := k n (mem_Icc.2 x)
  have pos := koszulHomologyLength_nonneg₂.trans (k (n := 1) (by omega)).2.2
  obtain ⟨T, s⟩ := exists_span w (w.above_of fun n m => (k (by rw [mem_Icc] at m; omega)).1) (φ.app (a • l.h))
  have zero {c} (m : a • l.h - c ∈ l.A.nef) : φ.app c ≫ (cohMap T.q).app c = 0 :=
    (w.clean T.above.mono).zero_earlier l.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m
  have hasA := (w.has_of_gap (small.mono nef (inv_anti₀ (by positivity) l₁)) T.tri.isExt has (w.loose_span (κ := l.κ) small.2 T
    (fun y m => zero (by simpa using small.2 y m)) has.loose s fun y m => have := (k (n := a) (by omega)).2.1 y m; inferInstance) T.below T.above).1
  replace near := @near l.toCase 𝔸 _
  rw [e] at near
  obtain ⟨O, j, o, q, inside, -, near⟩ := near l.ample φ (clean l.toCase l.ample fun n m => (k (by rw [mem_Icc] at m; omega)).1)
  replace near n (m : 1 ≤ n ∧ n ≤ N₀) := near η (fun n m => ⟨(k (by rw [mem_Icc] at m; omega)).2.2, by simpa [rank_of_mono]⟩) n (mem_Icc.2 (by omega))
  have above {X : l.Cx} (x : Clean l.A (N₀.succ • l.h) 0 X.obj) := w.above_of fun n m => x (nef_sub nef ((mem_Icc.1 m).2.trans N₀.le_succ))
  obtain ⟨P, x, y, first, second⟩ := w.span_near T s j (inside _ (nef_sub nef)) (above o).mono (above q) (fun n m => (near n (mem_Icc.1 m)).1) (near a (by omega)).2
  have main {n} (m : n ∈ Icc 1 K) : irreg T.A (n • l.h) ≤ N * η ∧ len ((coh 0 T.A).obj (n • l.h)) ≤ len (M.obj (n • l.h)) + N * η := by
    rw [mem_Icc] at m
    have h₁ := w.row_le (n := n) (by omega) (cone x); have h₂ := w.row_le (n := n) (by omega) (cone y)
    grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂
    obtain ⟨k₁, k₂⟩ := near n (by omega)
    rw [rank_of_mono] at k₂; grw [← l₂]
    exact ⟨by linarith only [h₁, h₂, k₁, (irreg_near (ext_cone x) (n • l.h)).2, (irreg_near (ext_cone y) (n • l.h)).1, show 0 ≤ cost r N₀ * C * (C * (C₁ * η)) by positivity],
      by linarith only [h₁, h₂, k₂, (abs_le.1 (len_near (ext_cone x) (n • l.h))).2, (abs_le.1 (len_near (ext_cone y) (n • l.h))).1]⟩
  obtain ⟨Z, j, u, eq, -, -, iso⟩ := w.restrict T
  have early {c} (m : K • l.h - c ∈ l.A.nef) : a • l.h - c ∈ l.A.nef := nef_trans (nef_sub nef) m
  have clean {X : l.Cx} (x) : Clean l.A (a • l.h) 0 X.obj := (w.clean (X := X) x).mono (by rw [smul_smul]; exact nef_sub nef (order.2.1.trans (Nat.le_mul_of_pos_left _ (by omega))))
  refine ⟨T.A, Z, j, u, hasA, fun c m i lt => zero₁ (T.tri.isExt.map (ObjectProperty.ι _)) (clean (w.above_of fun n m => (k (by rw [mem_Icc] at m; omega)).1).mono (early m) i lt)
    (clean T.above.mono (early m) _ (by omega)), fun c m => ?_, fun _ => main⟩
  have := iso _ (early m) (zero (early m))
  exact ⟨this, mono_of_mono_fac (h := j.app c ≫ φ.app _) congr(($eq).app c).symm⟩

set_option maxHeartbeats 1000000 in
theorem exists_ball (r K : ℕ) [NeZero r] : ∃ o N : ℕ, o + 2 * K ≤ N ∧ ∃ C : ℝ, ∀ l : Stage r, l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → ∀ {F : l.Cx} {M : l.Mod} {η} (φ : M ⟶ coh 0 F) [Mono φ],
    l.κ.Has l.h F → Clean l.A (N • l.h) 0 F.obj → 0 ≤ η → (∀ n ∈ Icc 1 N, l.κ.Inverts M (n • l.h) ∧ koszulHomologyLength₃ l.ample.axes M (n • l.h) ≤ η) →
      ∃ (Q : l.Cx) (Z : _) (j : Z ⟶ M) (u : Z ⟶ coh 0 Q), l.κ.Has l.h Q ∧ Clean l.A ((o + 2 * K) • l.h) 0 Q.obj ∧ (∀ c, (o + 2 * K) • l.h - c ∈ l.A.nef → IsIso (j.app c) ∧ Mono (u.app c)) ∧
        ∀ c ∈ l.A.nef, (2 * K) • l.h - c ∈ l.A.nef → irreg Q (c + o • l.h) ≤ C * η ∧ len ((coh 0 Q).obj (c + o • l.h)) ≤ len (M.obj (c + o • l.h)) + C * η := by
  obtain ⟨p, C, -, convex⟩ := exists_convex r (2 * K)
  obtain ⟨o, q, D, spread⟩ := Products.First.exists_defect_le_near_ray r (2 * K + p)
  obtain ⟨N, map, big⟩ := ((eventually_map r (o + 2 * K + p + r + 2)).and (eventually_ge_atTop (o + 2 * K + q))).exists
  refine ⟨o, N, by omega, C * (N + |D|), fun l small F M η φ _ has clean pos k => ?_⟩
  have nef := l.ample.nef
  obtain ⟨Q, Z, j, u, has, neat, iso, ray⟩ := map l l.ample.axes rfl small φ has fun n m => ⟨clean (nef_sub nef (mem_Icc.1 m).2), k n m⟩
  have early {n c} (m : n • l.h - c ∈ l.A.nef) (le : n ≤ o + 2 * K + p + r + 2) := iso c (nef_trans (nef_sub nef le) m)
  let v := (GrMod.twistF _ _ (o • l.h)).map u ≫ (Prime.Lift.First.cohTw Q _).inv
  have i := (GrMod.isIso_iff (Prime.Lift.First.cohTw Q (o • l.h)).inv).1 inferInstance
  have size (c) : len ((coh 0 ((FormsAsCovers.Shear.tw _ _ (o • l.h)).obj Q)).obj c) = len ((coh 0 Q).obj (c + o • l.h)) := (len_congr (asIso ((Prime.Lift.First.cohTw Q _).inv.app c))).symm
  have rk {n c} (m : n • l.h - c ∈ l.A.nef) (le : n ≤ 2 * K + p) : rank (v.app c) = len (Z.obj (c + o • l.h)) ∧ len (Z.obj (c + o • l.h)) = len (M.obj (c + o • l.h)) :=
    have ⟨_, _⟩ := early (n := n + o) (c := c + o • l.h) (nef_of m) (by omega)
    ⟨(rank_comp_mono (u.app _) ((Prime.Lift.First.cohTw Q _).inv.app c)).trans (rank_of_mono _), len_congr (asIso (j.app _))⟩
  have hl (c j) : ((FormsAsCovers.Shear.tw _ _ (o • l.h)).obj Q).obj.hl c j = Q.obj.hl (c + o • l.h) j := by
    rw [cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr ((GrMod.eval _ _ c).mapIso (Rate.Fast.rows_tw j (o • l.h) Q).some))
  have more := mul_nonneg (abs_nonneg D) pos; have less := mul_nonneg N.cast_nonneg pos
  refine ⟨Q, Z, j, u, has, neat.mono (nef_sub nef), fun c m => early m (by omega), fun c lo hi => ?_⟩
  obtain ⟨x, y⟩ := convex l.toCase l.ample.axes l.ample (η := (N + |D|) * η) v (fun c (m : p • l.h - c ∈ _) j lt => (hl c j).trans
    (neat (nef_trans (nef_sub nef (show p + o ≤ _ by omega)) (nef_of m)) j lt)) lo hi (fun n m => by
      rw [mem_Icc] at m
      obtain ⟨x, y⟩ := ray (n + o) (mem_Icc.2 (by omega))
      obtain ⟨a, b⟩ := rk (nef_sub nef (le_refl n)) (by omega)
      rw [show l.ample.axes.h = l.h from rfl, Frame.irreg_tw, size, a, b, ← add_smul]; constructor <;> linarith only [x, y, more]) fun n m => by
    have top : (2 * K + n) • l.h - (c + n • l.h) ∈ l.A.nef := nef_of hi
    refine ⟨?_, le_add_of_le_of_nonneg (rk top (by omega)).1.ge (by positivity)⟩
    have first := spread l.toCase l.ample.axes l.ample φ (fun _ => rank_of_mono _) (clean.mono (nef_sub nef)) (fun n m => (k n (Icc_subset_Icc_right (by omega) m)).2) pos (g := c + n • l.h)
      (by rw [Nat.cast_smul_eq_nsmul]; exact ⟨add_mem (nsmul_mem nef _) (add_mem lo (nsmul_mem nef _)), nef_trans (nef_sub nef) top⟩)
    have second := (defect_le_add_of_isoError_le (𝔸 := l.ample.axes) (c := o • l.h + (c + n • l.h)) (η := 0) j fun k lt =>
      (isoError_eq_zero_iff.2 (early (n := 2 * K + n + o + k) (c := o • l.h + (c + n • l.h) + k • l.h) (nef_of hi) (by omega)).1).le).1
    rw [Robustness.Hodge.koszulHomologyLength_twist, add_comm]
    exact second.trans (by rw [mul_zero, add_zero]; exact first.trans (by grw [le_abs_self D]; linarith only [less]))
  rw [size, (rk hi (by omega)).1, (rk hi (by omega)).2] at y
  rw [Frame.irreg_tw] at x
  rw [mul_assoc]; exact ⟨x, y⟩

set_option maxHeartbeats 1000000 in
theorem exists_cast (r K : ℕ) [NeZero r] : ∃ (o T : ℕ) (C : ℝ), o + 2 * K ≤ T ∧ ∀ᶠ N : ℕ in atTop, ∀ {w} {l : Stage r} {V 𝔹 y} (E : Embedding T w l V 𝔹 y) {η},
    l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → E.Loses η → (∀ n ∈ Icc 1 T, koszul 𝔹 ((⊤ : Part V).mod ⊥) (n • 𝔹.h) ≤ .ofReal η) →
      ∃ (Q : l.Cx) (g : Shadow V ((Frame.rowModuleFunctor _ _).obj (coh 0 Q)) {c | (o + 2 * K) • l.h - c ∈ l.A.nef}), l.κ.Has l.h Q ∧ Clean l.A ((o + 2 * K) • l.h) 0 Q.obj ∧
        (∀ a m n, erank (g.app ⟨a, m⟩) = erank (E.f.app ⟨a, n⟩)) ∧
        ∀ c ∈ l.A.nef, ∀ m, irreg Q (c + o • l.h) ≤ C * η ∧ len ((coh 0 Q).obj (c + o • l.h)) ≤ (erank (g.app ⟨c + o • l.h, m⟩)).toReal + C * η := by
  obtain ⟨o, N, le, C, ball⟩ := exists_ball r (K + 1)
  obtain ⟨T, big, flat⟩ := exists_flat r (N + r + 2)
  obtain ⟨P, flat, P0⟩ := (flat.and (eventually_gt_atTop 0)).exists
  have := weight_pos r
  refine ⟨o, T, C * ((2 ^ (r + 1) * (r + 2) + 2 * weight r) * P), by omega, (eventually_ge_atTop (N + P)).mono fun S large w l V 𝔹 y E η small lose reg => ?_⟩
  have nef := l.ample.nef; have pos := lose.1
  replace small {j : ℕ} (m : 0 < j ∧ j ≤ S) : l.κ.Small l.A ((j : ℝ)⁻¹ • l.h) := small.mono nef (inv_anti₀ (mod_cast m.1) (mod_cast m.2))
  have bot : (⊥ : Part V).IsSteady l.A l.κ := fun _ _ _ _ => Submodule.map_bot _
  have top : (⊤ : Part V).IsSteady l.A l.κ := by intro _ _ _ _; exact (Submodule.map_top _).trans (LinearMap.range_eq_top.2 (E.weak.unit ‹_› _ ‹_› rfl).2)
  obtain ⟨-, _, ⟨-, ⟨_, u, v, roof⟩, irr⟩, -⟩ := flat E (small (by omega)) bot top lose reg
  obtain ⟨φ, _⟩ := (E.f.gen ⊤).exists_mono (hasRows_rowModule _) (pointRowsModuleIso (coh 0 E.F))
  obtain ⟨Q, Z, j, u, has, clean, iso, near⟩ := ball l (small (by omega)) (η := (2 ^ (r + 1) * (r + 2) + 2 * weight r) * P * η) φ E.has (E.clean.mono (nef_sub nef)) (by positivity) fun n m => by
    rw [mem_Icc] at m
    have row {p : l.G → Prop} (k : ∀ n ∈ Icc 1 (N + r + 2), p (n • l.h)) (j) (lt : j < r + 2) : p (n • l.h + j • l.h) := add_smul n j l.h ▸ k _ (mem_Icc.2 (by omega))
    refine ⟨(E.inverts bot top (by omega)).2, ?_⟩
    linarith only [defect_coh_le_of_irreg_le (𝔸 := l.ample.axes) (row (p := (irreg _ · ≤ _)) irr),
      (defect_le_add_of_isoError_le (𝔸 := l.ample.axes) v (row (p := fun a => isoError (v.app a) ≤ _) fun n m => (roof n m).2.2)).1,
      (defect_le_add_of_isoError_le (𝔸 := l.ample.axes) u (row (p := fun a => isoError (u.app a) ≤ _) fun n m => (roof n m).2.1)).2,
      (defect_le_add_of_isoError_le (𝔸 := l.ample.axes) (c := n • l.h) (η := 0) (Part.spMap (hasRows_rowModule _) (le_refl (E.f.gen ⊤)) (show ⊥ ≤ E.f.gen ⊥ from fun _ => bot_le)) fun k lt => by
        rw [isoError_eq, Part.rank_spMap, Part.len_subquotient_eq, Part.len_subquotient_eq, show (E.f.gen ⊥).row (n • l.h + k • l.ample.axes.h) = (⊥ : Part _).row _ from
          (E.f.row_gen ⊥ ⟨_, row (p := (T • l.h - · ∈ l.A.nef)) (fun _ m => nef_sub nef ((mem_Icc.1 m).2.trans big)) k lt⟩).trans (Submodule.map_bot _)]; linarith only).1]
  obtain ⟨g, null⟩ := exists_through (W := {c | (o + 2 * K) • l.h - c ∈ l.A.nef}) ((E.f.gen ⊤).finite_mod ⊥ (hasRows_rowModule _)) j u fun c => iso c (nef_trans (nef_sub nef) c.2)
  let f : Shadow V ((E.f.gen ⊤).mod ⊥) {c | T • l.h - c ∈ l.A.nef} := ⟨fun a => ModuleCat.ofHom ((Submodule.mkQ _ ∘ₗ (E.f.app a).hom).codRestrict _ fun v => ⟨_, E.f.le_gen ⊤ a (x := v) trivial, rfl⟩),
    fun a b s m => by rw [Part.act_mod m]; exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (congrArg Submodule.Quotient.mk congr($(E.f.comm a b m) v)))⟩
  have size (a) : erank (E.f.app a) = Grand.ParametrisedFamilies.gauge _ ((E.f.gen ⊤).row a) ⊥ := by rw [E.f.row_gen, erank_gauge]; exact congrArg (Grand.ParametrisedFamilies.gauge _ · ⊥) (Submodule.map_top _).symm
  have same (a m n) : erank (f.app ⟨a, n⟩ ≫ g.app ⟨a, m⟩) = erank (E.f.app ⟨a, n⟩) := by
    have : Epi (f.app ⟨a, n⟩) := (ModuleCat.epi_iff_surjective _).2 <| by rintro ⟨_, _, k, rfl⟩; obtain ⟨v, -, rfl⟩ := (E.f.row_gen ⊤ ⟨a, n⟩).le k; exact ⟨v, rfl⟩
    rw [imageLength_epi_comp, size, erank_gauge, ← Submodule.map_top, ← Submodule.map_bot (g.app ⟨a, m⟩).hom, Diagonal.PartialClassEmbedding.gauge_map (null _)]
    exact (elen_eq_top_bot _).symm.trans (Part.elen_mod_obj ..)
  refine ⟨Q, (f.mono fun _ m => nef_trans (nef_sub nef) m).comp g, has, clean.mono (nef_sub nef), same, fun c lo m => ?_⟩
  obtain ⟨x, y⟩ := near c lo (nef_of (add_mem m.out (nsmul_mem nef 2)))
  rw [mul_assoc C]
  exact ⟨x, y.trans_eq (congrArg (· + _) ((Part.len_subquotient_eq ..).trans (congrArg _ ((same _ m (nef_trans (nef_sub nef) m)).trans (size _)).symm)))⟩

end FormsAsCovers.Summit.Generic
