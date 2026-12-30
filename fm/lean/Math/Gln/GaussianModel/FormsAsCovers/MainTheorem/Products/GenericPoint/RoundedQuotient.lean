import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.ComplexAlongPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfStep

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Rough.Remote

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf rowModuleFunctor irreg irreg_tw)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}

theorem hilbert_twist (s : IsSheaf M) (am : IsAmple (Y.all.rich H) h) (p : IsConvex (c - h).1) (q : IsConvex g.1) (Z : GradedSubmodules M) :
    hilbert h c (twist Z g) = shift g (hilbert h (c + g) Z) := by
  let R (φ : Deg H → Deg H) (k : ∀ x a b, x + φ a = φ b ↔ x + a = b) : Y.Mod H :=
    ⟨(M.obj <| φ ·), fun _ _ => M.act _ _, fun m n => M.act_of_ne m (mt (k ..).1 n), fun _ => M.act_one _, fun _ y m n => M.act_mul _ y m ((k ..).2 n)⟩
  have key φ ψ k l (e : φ = ψ) (s : IsSheaf (R φ k)) (t : IsSheaf (R ψ l)) : (span am s.toSheaf ⟨(Z.1 <| φ ·), fun _ _ => Z.2 _ _⟩).T.A.obj.chi =
    (span am t.toSheaf ⟨(Z.1 <| ψ ·), fun _ _ => Z.2 _ _⟩).T.A.obj.chi := by subst e; rfl
  have r : IsConvex (c + g - h).1 := convex_add p q
  rw [hilbert_eq (M := M.twist g) am (isSheaf_of (s.toSheaf.twist g q)) p, hilbert_eq am s r]
  ext a; simp only [shift_apply, show a + g + (h - (c + g)) = a + (h - c) by module]
  exact congrFun (key (· + (c - h) + g) (· + (c + g - h)) (by simp [← add_assoc]) (by simp [← add_assoc]) (funext fun _ => by module)
    (isSheaf_of ((s.toSheaf.twist g q).twist _ p)) (isSheaf_of (s.toSheaf.twist _ r))) _

theorem untwisted {B : Y.Cx H} (t : Transport.IsThick ((tw _ _ g).obj B)) : Transport.IsThick B := (t.twist (-g)).iso
  (Shear.twAdd (add_neg_cancel g) B ≪≫ ObjectProperty.isoMk _ ((Axes.twistZero _ _).app B.obj))

theorem exists_comp [HasLengths M] [HasLengths N] {B : Y.Cx H} (u : N ⟶ rowsOf B) (f : M ⟶ N.twist e) : ∃ p : M ⟶ rowsOf ((tw _ _ e).obj B),
    ∀ ⦃a A Z δ⦄, Agrees u (a + e) Z δ → cokerLen f a ≤ δ → A ≤ Z.comap (f.app a).hom → ex (Z.comap (f.app a).hom) A ≤ δ → Agrees p a A (2 * δ) := by
  obtain ⟨i⟩ := Rate.Fast.rows_tw 0 e B
  let v := f ≫ (GrMod.twistF _ _ e).map u
  let j : (rowsOf B).twist e ≅ rowsOf ((tw _ _ e).obj B) := (rowModuleFunctor _ _).mapIso i.symm
  refine ⟨v ≫ j.hom, fun a A Z δ k onto le into => ?_⟩
  have ⟨x, y⟩ := lens_iso v j a
  refine ⟨?_, y ▸ ((ex_mono le le_rfl).trans ((ex_comap_le (f.app a).hom ..).trans k.low)).trans (by linarith [(ex_nonneg ..).trans into]),
    y ▸ (ex_triangle ..).trans ((add_le_add ((ex_comap_le (f.app a).hom ..).trans k.high) into).trans (two_mul δ).ge)⟩
  have z : cokerLen v a ≤ cokerLen u (a + e) + cokerLen f a := cokerLen_comp ..
  have m := k.missed
  rw [missed] at m ⊢; rw [irreg_tw]; linarith

set_option maxHeartbeats 400000 in
variable (d) in
theorem exists_quotient : ∃ N ≥ (1 : ℕ), ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H} {Z : GradedSubmodules M} {δ κ ω},
    IsBase M h c κ ω → IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → ∃ (B : Y.Cx H) (u : M.twist (c - h) ⟶ rowsOf B),
      (Transport.IsThick B ∧ IsTame h κ (2 * |Transport.Frame.cutCostErrorConstant d (constants d).C₀| * ω + ω) ((tw _ _ ((constants d).o • h)).obj B)) ∧
      shift (h - c) B.obj.chi = hilbert h c (⊤ : GradedSubmodules M) - hilbert h c Z ∧ ∀ a, Dom (Y.all.rich H) h (a - h) → Agrees u a (Z.1 _) (C * δ) := by
  obtain ⟨q, D, D0, near⟩ := (exists_near d (d + 2)).choose_spec.2 (constants d).b (constants d).N _ (constants d).one.2
  obtain ⟨N, le, B, B1, spread⟩ := exists_window d (q + 1)
  refine ⟨N, by omega, 2 * (D * B) + 1, le_add_of_nonneg_left (by positivity), fun {P _ X Y H M h c Z δ κ ω} base am first reg => ?_⟩
  have s := base.sheaf; have p := base.first; have := s.lengths; have δ0 := reg.nonneg am
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  let E := s.toSheaf.twist _ p
  have flaws {a} (m : Dom (Y.all.rich H) 𝔸.h (a - 𝔸.h)) (j) (l : j ≤ q) : submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (unit E) (twist Z _)) (a + j • 𝔸.h) ≤ B * δ :=
    (koszulDefect_map_le_of_kerLen_eq_zero 𝔸 (fun n => (lens_unit E (convex_add m.plus (convex_nsmul am.cv (j + n)) (by module))).1) _).trans <| submoduleKoszulLength_twist.trans_le <|
      isNear_iff.1 ((spread 𝔸 s am first (isNear_iff.1 reg 𝔸 rfl) (dom_trans am.cv (m.congr (one_smul ℝ _).symm rfl) (.refl (convex_smul am.cv j.cast_nonneg)) (by norm_cast; omega)
        (by module))).1 am.cv (convex_of (convex_nsmul am.cv q) (by module))) 𝔸 rfl _ rfl
  have thick := isTame_span am (span am E (twist Z _)) base.tame
  rw [hilbert_eq am s p Z, show hilbert 𝔸.h c (⊤ : GradedSubmodules M) = _ from (hilbert_ends am s.toSheaf p).2]
  generalize span am (s.toSheaf.twist _ p) (twist Z _) = z at thick
  replace thick := thick.of_le base.tame fun _ m => m.le₃ (z.T.tri.isExt.map (tw _ _ ((constants d).o • 𝔸.h)))
  refine ⟨z.T.Z, unit E ≫ (rows _ _).map z.T.q, ⟨untwisted (thick.isThick base.mem am), thick⟩, funext fun a => ?_, fun a m => ?_⟩
  · have := chi_additive _ _ (a + (𝔸.h - c)) z.T.tri.isExt
    have e := ((additive_chi (a + (𝔸.h - c))).iso (complexTwistIso s.toSheaf p)).symm.trans (congrFun (chi_twist ..) _)
    simp only [Pi.sub_apply, shift_apply, show a + (𝔸.h - c) + (c - 𝔸.h) = a by module] at this e ⊢; linarith
  have cv : IsConvex a.1 := convex_of m.plus
  have lens := lens_unit E cv
  have n := (near 𝔸 z ((constants d).window (isSharp_sharp am)) (fun _ => irregularity_sheafComplex_eq_zero E) (by
    simpa only [zero_add] using flaws (a := 0) ((Dom.refl am.nef).neg.congr rfl (by module)))).2.2 a cv
      (convex_add m.minus (convex_nsmul am.cv d) (show (d + 2) • 𝔸.h - a = _ by module)) (flaws m)
  have pos : 0 ≤ D * (B * δ) := by positivity
  exact ⟨(add_le_add n.quot ((cokerLen_comp ..).trans ((add_le_of_nonpos_right lens.2.le).trans ((rows_tri z.T.tri _).2.2.2.trans n.sub)))).trans (by linarith only [δ0]),
    ((ex_map ((unit E).app _).hom _ (((rows _ _).map z.T.q).app a).hom.ker).symm.trans n.escape).trans_le (by positivity),
    (ex_of_null lens.1 ..).ge.trans ((ex_mono (Submodule.map_comap_le ((unit E).app _).hom (((rows _ _).map z.T.q).app a).hom.ker) le_rfl).trans (n.fill.trans (by linarith only [δ0, pos])))⟩

variable (d) in
theorem exists_walk (c n : ℕ) (l : (exists_move d).choose ≤ c) : ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h : Deg H}
    {Z : GradedSubmodules M} {δ κ ω}, X.IsBig H → IsSlim M h κ ω → IsAmple (Y.all.rich H) h → (∀ j < n, IsNear (GradedSubmodules.mod Z) h (ray h ((c + j) • h) (exists_move d).choose) δ) →
    IsSlight X h κ (C * δ) (C * ω) (hilbert h ((c + n) • h) Z - hilbert h (c • h) Z) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by intros; intro _ _ _ _; simp⟩
  | succ n ih =>
    obtain ⟨C, C0, ih⟩ := ih
    obtain ⟨A, A0, move⟩ := (exists_move d).choose_spec
    obtain ⟨B, B0, move⟩ := move (c + n + 1) (by norm_cast; omega)
    obtain ⟨D, D0, back⟩ := exists_slight d (K := c + n + 1) (by norm_cast; omega)
    refine ⟨C + D * (A + B), by positivity, fun {P _ X Y H M h Z δ κ ω} big s am reg t x y k => ?_⟩
    have last := reg n n.lt_succ_self
    have a := back (k := h) (q := hilbert h ((c + (n + 1)) • h) Z - hilbert h ((c + n) • h) Z) ((c + (n + 1)) • h) big s.mem am am.cv
      (convex_of (convex_nsmul am.cv (c + n)) (by module)) ((Dom.refl (convex_nsmul am.cv (c + (n + 1)))).congr (by module) rfl)
      (move big s am am (convex_of (convex_nsmul am.cv 0)) ((Dom.refl am.nef).congr rfl (by module))
        (convex_of (convex_nsmul am.cv (c + n - (exists_move d).choose)) (by rw [sub_nsmul _ (by omega)]; rfl)) (convex_of am.cv (by module)) last) (fun _ => rfl) k
    have b := ih big s am (fun j l => reg j (by omega)) k
    rw [map_sub] at a b ⊢
    have := s.toIsSheaf.lengths; have := last.nonneg am; have := s.nonneg; have ⟨_, _⟩ := k.nonneg
    exact ((abs_sub_le ..).trans (add_le_add a b)).trans (by linarith [show 0 ≤ D * (x * B * δ + y * A * ω) by positivity])

end FormsAsCovers.Summit.Products.Rough.Remote
