import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.GradedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.SubquotientRounding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open Transport.Frame (points rowModuleFunctor pointsIso)
open Split (IsEven NearComplexInRow Spares plane nef_of ample_of)

variable {r : ℕ} {l : Stage r}

theorem exists_saturation {T E : l.Mod} {y a} (φ : T ⟶ E) (unit : l.κ.unit = {y}) (nef : y.g ∈ l.A.nef) (away : Away _ l.κ E) (inv : ∀ c, c - a ∈ l.A.nef → l.κ.Inverts T c) :
    ∃ (Z : l.Mod) (j : T ⟶ Z) (ψ : Z ⟶ E), j ≫ ψ = φ ∧ Away _ l.κ Z ∧ ∀ c, c - a ∈ l.A.nef → Epi (j.app c) := by
  let V := (rowModuleFunctor _ _).obj E
  let f := (rowModuleFunctor _ _).map φ
  have bij {M : l.Mod} {a b} (k : l.κ.Inverts M b) (e : a + y.g = b) : Function.Bijective (((rowModuleFunctor _ _).obj M).act a b y.x) := by
    obtain rfl := eq_sub_of_add_eq e
    have := k y (unit ▸ rfl)
    exact ConcreteCategory.bijective_of_isIso (((isFinite _).ι ⋙ points _).map (M.act (b - y.g) b y.x))
  have comp {a b s} (m : s ∈ l.𝒜 (b - a)) (c t v) : V.act b c t (V.act a b s v) = V.act a c (t * s) v := congr($(Generic.act_comp V m c t) v).symm
  have deg {a b} {k : ℕ} (e : a + k • y.g = b) : y.x ^ k ∈ l.𝒜 (b - a) := by rw [← e, add_sub_cancel_left]; exact SetLike.pow_mem_graded k y.mem
  have one {a b} (e : a + y.g = b) : y.x ∈ l.𝒜 (b - a) := by rw [← e, add_sub_cancel_left]; exact y.mem
  have keeps {a v} (b s) : v ∈ (f.app a).hom.range → V.act a b s v ∈ (f.app b).hom.range := fun ⟨v, e⟩ => ⟨_, congr($(f.comm a b s) v).trans (congrArg (V.act a b s) e)⟩
  let P : Part V := ⟨fun a => {
      carrier := {v | ∀ᶠ k : ℕ in atTop, V.act a (a + k • y.g) (y.x ^ k) v ∈ (f.app _).hom.range}
      zero_mem' := .of_forall fun _ => by simp
      add_mem' p q := (p.and q).mono fun _ k => by rw [map_add]; exact add_mem k.1 k.2
      smul_mem' c _ p := Eventually.mono p fun _ k => by rw [map_smul]; exact Submodule.smul_mem _ c k },
    fun a b s m v p => Eventually.mono p fun k o => by
      have := keeps (b + k • y.g) s o
      rwa [comp (deg rfl), ((y.central s).pow_left k).eq.symm, ← comp m] at this⟩
  have fin := hasRows_rowModule E
  have sub := P.finite_sub fin
  let g : (rowModuleFunctor _ _).obj T ⟶ P.sub := GrMod.homMk (fun a => ModuleCat.ofHom ((f.app a).hom.codRestrict _ fun v => .of_forall fun _ => keeps _ _ ⟨v, rfl⟩)) fun a b s m => by
    rw [GrMod.mk'_act m]; ext v; exact congr($(f.comm a b s) v)
  refine ⟨spaces sub, (pointRowsModuleIso T).hom ≫ spacesMap _ sub g, spacesMap sub fin P.ι ≫ (pointRowsModuleIso E).inv, ?_, fun a z o => ?_, fun c m => ?_⟩
  · rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact GrMod.hom_ext fun a => ObjectProperty.hom_ext _ ((_ ≫= ((toQuot _).map_comp (g.app a) (P.ι.app a)).symm).trans ((pointsIso _).hom.naturality (φ.app a).hom).symm)
  · obtain rfl : z = y := by rwa [unit] at o
    have k := bij (away a) (sub_add_cancel ..)
    have : IsIso (P.sub.act (a - z.g) a z.x) := (ConcreteCategory.isIso_iff_bijective _).2 <| by
      rw [GrMod.mk'_act (one (sub_add_cancel ..))]
      refine ⟨fun _ _ e => Subtype.ext (k.1 congr($e.1)), fun ⟨w, p⟩ => ?_⟩
      obtain ⟨v, rfl⟩ := k.2 w
      refine ⟨⟨v, Eventually.filter_mono (map_add_atTop_eq_nat 1).ge (eventually_map.2 (Eventually.mono p fun n o => ?_))⟩, rfl⟩
      rwa [comp (one (sub_add_cancel ..)), ← pow_succ, show a + n • z.g = a - z.g + (n + 1) • z.g by module] at o
    exact @isIso_of_fully_faithful _ _ _ _ (isFinite _).ι _ _ _ _ _ (inferInstanceAs (IsIso ((toQuot _).map (P.sub.act (a - z.g) a z.x))))
  have : Epi (g.app c) := (ModuleCat.epi_iff_surjective _).2 fun ⟨v, p⟩ => by
    suffices v ∈ (f.app c).hom.range from this.imp fun _ => Subtype.ext
    obtain ⟨k, o⟩ := Eventually.exists p
    induction k with
    | zero => rw [zero_smul, add_zero] at o; simpa using o
    | succ k ih =>
      have e : c + k • y.g + y.g = c + (k + 1) • y.g := by module
      obtain ⟨w, o⟩ := o
      obtain ⟨w, rfl⟩ := (bij (inv _ (nef_of (add_mem m (nsmul_mem nef (k + 1))))) e).2 w
      exact ih ⟨w, (bij (away _) e).1 (congr($(f.comm _ _ y.x) w).symm.trans (o.trans (by rw [pow_succ', ← comp (deg (k := k) rfl)])))⟩
  have : Epi ((spacesMap (hasRows_rowModule T) sub g).app c) := (isFinite _).ι.epi_of_epi_map (inferInstanceAs (Epi ((toQuot _).map (g.app c))))
  exact epi_comp ((pointRowsModuleIso T).hom.app c) _

theorem away_biprod {M V : l.Mod} (p : Away _ l.κ M) (q : Away _ l.κ V) : Away _ l.κ (M ⊞ V) := fun a z o => by
  have total (a) := GrMod.congr_app (biprod.total (X := M) (Y := V)) a
  have := p a z o; have := q a z o
  refine ⟨(biprod.fst : M ⊞ V ⟶ _).app a ≫ inv (M.act (a - z.g) a z.x) ≫ (biprod.inl : _ ⟶ M ⊞ V).app _ +
    (biprod.snd : M ⊞ V ⟶ _).app a ≫ inv (V.act (a - z.g) a z.x) ≫ (biprod.inr : _ ⟶ M ⊞ V).app _, ?_, ?_⟩
  · simp only [Preadditive.comp_add, reassoc_of% GrMod.Hom.comm, IsIso.hom_inv_id_assoc]; exact total _
  simp only [Preadditive.add_comp, Category.assoc, ← GrMod.Hom.comm, IsIso.inv_hom_id_assoc]; exact total _

theorem dom_between {c} {n : ℕ} (x : c ∈ l.A.nef) (y : n • l.h - c ∈ l.A.nef) : Dom l.A ((n : ℝ) • l.h) c :=
  Nat.cast_smul_eq_nsmul ℝ n l.h ▸ ⟨add_mem (nsmul_mem l.ample.nef _) x, y⟩

theorem dom_plane {c a} {n k : ℕ} (d : Dom l.A ((n : ℝ) • l.h) c) : a ∈ plane c l.h k → Dom l.A (((k * n + k : ℕ) : ℝ) • l.h) a := by
  rintro ⟨i, j, x, y, rfl⟩
  have nef := l.ample.nef
  have first : Dom l.A ((i.natAbs * n : ℝ) • l.h) (i • c) := by
    obtain ⟨i, rfl | rfl⟩ := i.eq_nat_or_neg
    exacts [(d.smul i.cast_nonneg).congr (by simp [mul_smul]) (by module), (d.smul i.cast_nonneg).neg.congr (by simp [mul_smul]) (by module)]
  exact ((first.of_le nef (show _ ≤ (k * n : ℝ) by gcongr)).add (.of_abs (x := j) (y := k) nef (by norm_cast; rw [abs_le]; omega))).congr (by push_cast; module) (by module)

variable (r) in
theorem exists_away [NeZero r] (K : ℕ) : ∃ N > 0, ∃ C ≥ (1 : ℝ), ∀ (l : Stage r) {M : l.Mod} {Q : l.Cx} {η y}, l.κ.Small l.A (((N : ℕ) : ℝ)⁻¹ • l.h) → l.κ.unit = {y} → Spares l.A l.h y →
    Away _ l.κ M → IsNear l.κ l.h N M Q η → IsEven l.A M {c | Dom l.A ((N : ℝ) • l.h) c} η → ∃ (E : l.Cx) (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 E), l.κ.Has l.h E ∧ Away _ l.κ Z ∧
      (∀ θ ∈ Set.Icc 0 1, l.κ.gauge l.h θ E ≤ C * l.κ.gauge l.h θ Q) ∧ ∀ c, c - 3 • l.h ∈ l.A.nef → K • l.h - c ∈ l.A.nef → NearComplexInRow l.κ u v c (C * η) := by
  obtain ⟨N, N0, C, C0, spread⟩ := Split.exists_spread r (K + 2)
  obtain ⟨n, l₁, l₂⟩ := ((eventually_ge_atTop N).and (eventually_ge_atTop (2 * r + 2))).exists
  refine ⟨n * (K + 2) + n, by omega, (r + 3) * C + 1, le_add_of_nonneg_left (by positivity), fun l M Q η y small unit spare away near even => ?_⟩
  have nef := l.ample.nef
  have pos := (Frame.irreg_nonneg ..).trans (near.irreg 1 (mem_Icc.2 (by omega)))
  have mem : y ∈ l.κ.unit := unit ▸ rfl
  replace even {c} (x : c - 2 • l.h ∈ l.A.nef) (y) := even.mono (fun _ => dom_plane (k := n) (dom_between (c := c) (n := K + 2) (nef_of (add_mem x (nsmul_mem nef 2))) y)) le_rfl
  obtain ⟨E, _, u, v, has, gauge, ties⟩ := spread l (small.mono nef (inv_anti₀ (mod_cast N0) (mod_cast by omega))) (by simpa [unit]) (fun _ _ => away _) (near.mono le_rfl)
  replace ties (c x y) := ties c x y ((even x y).mono (Split.plane_mono l₁) le_rfl)
  have first := ties (2 • l.h) (by simp) (nef_sub nef)
  obtain ⟨Z, u, v, joint, onto, better⟩ := Split.exists_joint u v
  obtain ⟨T, i, _, _, spans⟩ := Split.exists_spanning l.A Z l.h (2 • l.h)
  obtain ⟨V, j, ψ, fac, inv, epi⟩ := exists_saturation (a := 3 • l.h) (i ≫ biprod.lift u v) unit (small.2 y mem) (away_biprod away has.inverts) fun c m z o => by
    obtain rfl : z = y := by rwa [unit] at o
    have := first.1 z o; have := away c z o; have := has.inverts c z o
    exact spans z c spare (nef_of m) (onto inferInstance) (Preadditive.mono_of_cancel_zero _ fun g e => joint g
      (zero_of_comp_mono (M.act _ c z.x) (by rw [Category.assoc, ← u.comm, reassoc_of% e, zero_comp]))
      (zero_of_comp_mono ((coh 0 E).act _ c z.x) (by rw [Category.assoc, ← v.comm, reassoc_of% e, zero_comp])))
  have le : C ≤ (r + 3) * C + 1 := by linarith only [C0, show 0 ≤ r * C by positivity]
  refine ⟨E, V, ψ ≫ biprod.fst, ψ ≫ biprod.snd, has, inv, fun θ m => (gauge θ m).trans (mul_le_mul_of_nonneg_right le (Kind.gauge_nonneg m.1)), fun c lo hi => ?_⟩
  have am := ample_of (a := c - 2 • l.h) l.ample (nef_of lo)
  replace hi : (K + 2) • l.h - c ∈ l.A.nef := nef_trans (nef_sub nef) hi
  have t := ties c am.nef hi
  have later := rank_app_le_mul_add_koszulHomologyLength (𝔸 := am.axes) (c := 2 • l.h - r • (c - 2 • l.h)) (cokernel.π (i ≫ u))
  rw [show am.axes.h = c - 2 • l.h from rfl, show 2 • l.h - r • (c - 2 • l.h) + (r + 1) • (c - 2 • l.h) = c by module, sub_add_cancel, rank_of_epi, rank_of_epi, len_coker, len_coker,
    GrMod.comp_app _ _ (2 • l.h), rank_epi_comp] at later
  grw [even am.nef hi am.axes am.nef ⟨1, -2, by omega, by omega, show _ = c - 2 • l.h by module⟩ _ ⟨-r, 2 + 2 * r, by omega, by omega, by module⟩,
    sub_le_iff_le_add'.2 (len_le u (2 • l.h)).2, (better _).1, first.2] at later
  have error {W} (p : _ ⟶ W) (k : isoError ((biprod.lift u v ≫ p).app c) ≤ C * η) : isoError ((ψ ≫ p).app c) ≤ ((r + 3) * C + 1) * η := by
    have := epi c lo
    have a := (rank_comp i (biprod.lift u v ≫ p) c).2.2.2
    rw [← Category.assoc, ← fac, Category.assoc, isoError_eq, isoError_eq (i.app c), GrMod.comp_app, rank_epi_comp] at a
    rw [isoError_eq]
    linarith only [a, k, later, (rank_comp i u c).2.2.1, (len_le u c).1, (better c).1, t.2, rank_of_mono (i.app c), rank_of_epi (j.app c), rank_le_src (j.app c)]
  exact ⟨inv _, error _ (by simpa using (better c).1.trans t.2), error _ (by simpa using (better c).2.trans t.3), by grw [t.4, ← le]⟩

end FormsAsCovers.Summit.Prime.Lift.First
