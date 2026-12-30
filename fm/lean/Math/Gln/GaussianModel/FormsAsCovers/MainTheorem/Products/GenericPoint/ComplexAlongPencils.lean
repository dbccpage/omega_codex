import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubmoduleRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Pencil

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Rough.Remote

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf rowModuleFunctor irreg irreg_nonneg irreg_tw)
open Language.Thick (coh)
open Tests.Mods (res ext_res)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {Q : 𝔸.Mod Kᵐᵒᵖ} (p : M ⟶ rowsOf Q) {x y u v : Form 𝒜} {a : G} {δ : ℝ}

def missed (a : G) : ℝ := irreg Q a + cokerLen p a

structure Agrees (a : G) (Z : Submodule Kᵐᵒᵖ (M.obj a)) (δ : ℝ) : Prop where
  missed : missed p a ≤ δ
  low : ex Z (p.app a).hom.ker ≤ δ
  high : ex (p.app a).hom.ker Z ≤ δ

theorem exists_cone (x : Form 𝒜) : ∃ q : M.twist x.g ⟶ rowsOf (res x Q),
    (∀ ⦃y : Form 𝒜⦄, 𝔸.NoZero {x.x, y.x} → y.g = x.g → ∀ a (j : ℕ), missed p (a + j • x.g) ≤ missed p a + j * missed q a ∧ missed q (a + j • x.g) ≤ missed q a) ∧
      ∀ ⦃a A Z δ⦄, Agrees p a A δ → Agrees p (a + x.g) Z δ → ex (Z.comap (M.act a _ x.x).hom) A ≤ δ → Agrees q a (Z ⊔ (M.act a _ x.x).hom.range) (6 * δ) := by
  obtain ⟨f, h⟩ := Far.Line.exists_toFibre x Q
  let q : M.twist x.g ⟶ rowsOf (res x Q) := (GrMod.twistF 𝒜 _ x.g).map p ≫ (rowModuleFunctor _ 𝒜).map f
  let φ a : (rowsOf Q).obj (a + x.g) →ₗ[Kᵐᵒᵖ] (rowsOf (res x Q)).obj a := pt (f.app a)
  let z a := ((rowsOf Q).act a (a + x.g) x.x).hom
  have app a : (q.app a).hom = φ a ∘ₗ (p.app _).hom := rfl
  have rz a : dm (z a).range = _ := length_range_pt_eq_rank ((coh 0 Q).act a (a + x.g) x.x)
  have rφ a : dm (φ a).range = _ := length_range_pt_eq_rank (f.app a)
  have le a : (z a).range ≤ (φ a).ker := LinearMap.range_le_ker_iff.2 ((pt_comp ((coh 0 Q).act a (a + x.g) x.x) (f.app a)).symm.trans (by rw [(h a).1]; simp [pt]))
  have comm a : (M.act a (a + x.g) x.x).hom.range.map (p.app _).hom = (p.app a).hom.range.map (z a) := by
    rw [← LinearMap.range_comp, ← LinearMap.range_comp]; exact congrArg _ (LinearMap.ext (hom_act p _))
  have ker a : ex (φ a).ker ((M.act a (a + x.g) x.x).hom.range.map (p.app _).hom) ≤ cokerLen p a := by
    grw [ex_triangle _ (z a).range, ex_of_le (le a), comm]
    linarith [Submodule.map_top (z a) ▸ ex_map_le (z a) ⊤ (p.app a).hom.range, dim_range_eq_sub_dim_ker (φ a), rz a, rφ a, (h a).2.1, show dm (⊤ : Submodule _ ((rowsOf Q).obj (a + x.g))) = _ from
      length_top_rowModule (coh 0 Q) _, show cokerLen p a = ex ⊤ (p.app a).hom.range from rfl]
  have top a : ex ⊤ (φ a).range ≤ irreg Q a := by rw [ex_of_le le_top, rφ]; exact sub_le_iff_le_add'.2 ((length_top_rowModule (coh 0 (res x Q)) a).trans_le (h a).2.2)
  have step a : missed p (a + x.g) ≤ missed p a + missed q a := by
    have i := irreg_tw.ge.trans (Robustness.Ranks.irreg_ext (ext_res x Q) a)
    have c := (ex_map (φ a) ⊤ (q.app a).hom.range).ge.trans (ex_mono le_top le_rfl)
    conv_lhs at c => rw [app, LinearMap.range_comp, Submodule.comap_map_eq, ex_of_le le_top, sup_comm]
    have k := (ex_mono le_rfl LinearMap.map_le_range).trans (ker a)
    rw [ex_eq'] at k; simp only [missed, cokerLen] at k ⊢; rw [ex_of_le le_top]; linarith
  refine ⟨q, fun y no deg a j => ?_, fun a A Z δ s t into => ?_⟩
  · have same a : missed q (a + x.g) ≤ missed q a := by
      rw [show a + x.g = a + y.g by rw [deg]]; refine add_le_add (Far.Line.irreg_res_step no Q a).le ?_
      have := (Far.Line.isIso_res_act no Q 0 a 0).2
      have iso : IsIso ((rowsOf (res x Q)).act a (a + y.g) y.x) := Functor.map_isIso (ObjectProperty.ι _ ⋙ Transport.Frame.points Kᵐᵒᵖ) ((coh 0 (res x Q)).act a (a + y.g) y.x)
      refine (ex_mono ?_ ?_).trans (ex_map_le ((rowsOf (res x Q)).act a (a + y.g) y.x).hom ⊤ _)
      · rw [Submodule.map_top, ModuleCat.range_eq_top_of_epi]
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, hom_act q _ v⟩
    induction j generalizing a with
    | zero => simp
    | succ j ih => rw [succ_nsmul', ← add_assoc]; exact ⟨by grw [(ih _).1, step, same]; push_cast; linarith, (ih _).2.trans (same a)⟩
  have ⟨s₁, s₂, s₃⟩ := s; have ⟨t₁, t₂, t₃⟩ := t
  have pos := And.intro (irreg_nonneg (X := Q) (a := a)) ((ex_nonneg ..).trans s₂)
  rw [missed] at s₁ t₁; refine ⟨?_, le_trans ?_ (t₂.trans (by linarith)), ?_⟩
  · have i := Far.Line.irreg_res_le (x := x) Q a
    have c := (ex_triangle ⊤ _ _).trans (add_le_add (top a) (Submodule.map_top (φ a) ▸ ex_map_le (φ a) ⊤ (p.app _).hom.range))
    have l := (dim_submodule_mono ((comm a).trans_le LinearMap.map_le_range)).trans_eq (rz a)
    rw [← LinearMap.range_comp, dim_range_eq_sub_dim_ker, LinearMap.ker_comp] at l; rw [← LinearMap.range_comp, ← app] at c
    have k := (ex_triangle ..).trans (add_le_add ((ex_comap_le (M.act a _ x.x).hom ..).trans t₃) ((ex_triangle ..).trans (add_le_add into s₂)))
    rw [ex_eq'] at k; simp only [missed, cokerLen] at s₁ t₁ ⊢; rw [ex_of_le le_top, dim_range_eq_sub_dim_ker] at s₁
    linarith [dim_range_eq_sub_dim_ker (p.app a).hom, dim_submodule_mono (le_top (a := (p.app a).hom.range)), show dm (⊤ : Submodule _ ((rowsOf Q).obj a)) = _ from length_top_rowModule (coh 0 Q) _,
      dim_submodule_mono (le_sup_left (a := (p.app (a + x.g)).hom.ker.comap (M.act a _ x.x).hom) (b := (p.app a).hom.ker))]
  · refine (ex_mono le_rfl (sup_le (LinearMap.ker_le_ker_comp (p.app _).hom (φ a)) ((Submodule.map_le_iff_le_comap (f := (p.app _).hom)).1 ((comm a).trans_le (LinearMap.map_le_range.trans (le a)))))).trans ?_
    simpa only [Submodule.comap_map_eq, Submodule.ker_mkQ] using (ex_comap_le (M.act a (a + x.g) x.x).hom.range.mkQ ..).trans (ex_map_le (Submodule.mkQ _) Z (p.app _).hom.ker)
  · have k := (ex_comap_le (p.app _).hom ..).trans (ker a)
    have l := (ex_comap_le (M.act a (a + x.g) x.x).hom.range.mkQ ..).trans ((ex_map_le (Submodule.mkQ _) ..).trans t₃)
    simp only [Submodule.comap_map_eq, Submodule.ker_mkQ] at k l; rw [sup_comm] at k
    exact ((ex_triangle ..).trans (add_le_add k l)).trans (by linarith)

variable {p}

omit [Module ℝ G] in
theorem abs_chi_sub (p : M ⟶ rowsOf Q) (a) : |Q.obj.chi a - ex ⊤ (p.app a).hom.ker| ≤ missed p a := by
  grw [abs_sub_le _ (RamanujanBound.len ((coh 0 Q).obj a)), Transport.Frame.abs_chi_le, ex_of_le le_top, ← dim_range_eq_sub_dim_ker, ← length_top_rowModule]
  exact add_le_add le_rfl ((abs_of_nonneg (sub_nonneg.2 (dim_submodule_mono (U := (p.app a).hom.range) le_top))).trans (ex_of_le le_top).symm).le

omit [Module ℝ G] in
theorem Agrees.chi {Z} (h : Agrees p a Z δ) : |Q.obj.chi a - ex ⊤ Z| ≤ 2 * δ := by
  have := abs_le.1 ((abs_chi_sub p a).trans h.missed)
  rw [abs_le]; constructor <;> linarith [ex_triangle ⊤ Z (p.app a).hom.ker, ex_triangle ⊤ (p.app a).hom.ker Z, h.low, h.high]

omit [Module ℝ G] [HasLengths M] in
theorem chi_line (no : 𝔸.NoZero {x.x, y.x}) (deg : y.g = x.g) (Q : 𝔸.Mod Kᵐᵒᵖ) (a) (j : ℕ) :
    Q.obj.chi (a + j • x.g) = Q.obj.chi a + j * (Q.obj.chi (a + x.g) - Q.obj.chi a) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih => have e := Far.Line.chi_pair no Q a; rw [deg] at e; rw [succ_nsmul', ← add_assoc, ih, e]; push_cast; ring

theorem exists_remote (no : 𝔸.NoZero {x.x, y.x}) (deg : y.g = x.g) (no' : 𝔸.NoZero {u.x, v.x}) (deg' : v.g = u.g) {Z : GradedSubmodules M}
    (h : ∀ b ∈ [a, a + x.g], Agrees p b (Z.1 b) δ ∧ Agrees p (b + u.g) (Z.1 _) δ ∧ ex ((Z.1 (b + u.g)).comap (M.act b _ u.x).hom) (Z.1 b) ≤ δ)
    (into : letI U b := Z.1 (b + u.g) ⊔ (M.act b _ u.x).hom.range; ex ((U (a + x.g)).comap (M.act _ _ x.x).hom) (U a) ≤ 6 * δ) :
    ∃ C, ∀ i j : ℕ, letI b := a + i • x.g + j • u.g; letI c b := ex ⊤ (Z.1 (b + u.g)) - ex ⊤ (Z.1 b)
      missed p b + |ex ⊤ (p.app b).hom.ker - i * j * (c (a + x.g) - c a)| ≤ i * j * (80 * δ) + C * (i + j + 1) := by
  obtain ⟨p₁, line₁, -⟩ := exists_cone p x
  obtain ⟨p₂, line₂, fits⟩ := exists_cone p u
  obtain ⟨p₃, line₃, last⟩ := exists_cone p₂ x
  obtain ⟨a₁, a₂, a₃⟩ := h a (by simp); obtain ⟨b₁, b₂, b₃⟩ := h (a + x.g) (by simp)
  replace last := (last (fits a₁ a₂ a₃) (fits b₁ b₂ b₃) into).missed
  obtain ⟨C, c⟩ := Finite.exists_le ![missed p a, missed p₁ a, missed p₂ a, |Q.obj.chi a|, |Q.obj.chi (a + x.g) - Q.obj.chi a|, |Q.obj.chi (a + u.g) - Q.obj.chi a|]
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at c
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := c
  refine ⟨3 * C, fun i j => ?_⟩
  have m := (line₂ no' deg' (a + i • x.g) j).1
  grw [(line₁ no deg _ _).1, (line₃ no deg _ _).1, last, c₁, c₂, c₃] at m
  generalize eq : (_ - _ - (_ - _) : ℝ) = s
  have near : |Q.obj.chi (a + x.g + u.g) - Q.obj.chi (a + x.g) - (Q.obj.chi (a + u.g) - Q.obj.chi a) - s| ≤ 8 * δ := by
    rw [← eq, abs_le]; constructor <;> linarith [abs_le.1 a₁.chi, abs_le.1 a₂.chi, abs_le.1 b₁.chi, abs_le.1 b₂.chi]
  have chi : Q.obj.chi (a + i • x.g + j • u.g) - i * j * s = Q.obj.chi a + i * (Q.obj.chi (a + x.g) - Q.obj.chi a) + j * (Q.obj.chi (a + u.g) - Q.obj.chi a) +
      i * j * (Q.obj.chi (a + x.g + u.g) - Q.obj.chi (a + x.g) - (Q.obj.chi (a + u.g) - Q.obj.chi a) - s) := by
    rw [chi_line no' deg', add_right_comm a, chi_line no deg, chi_line no deg, add_right_comm a]; ring
  grw [abs_sub_le _ (Q.obj.chi (a + i • x.g + j • u.g)), abs_sub_comm, abs_chi_sub, m, chi, abs_add_le, abs_add_three]
  simp only [abs_mul, Nat.abs_cast]; grw [c₄, c₅, c₆, near]; linarith

theorem exists_between (no : 𝔸.NoZero {x.x, y.x}) (deg : y.g = x.g) (no' : 𝔸.NoZero {u.x, v.x}) (deg' : v.g = u.g) {k : ℕ} (k0 : 0 < k) (δ0 : 0 ≤ δ) {s C : ℝ}
    (h : ∀ (i j : ℕ) b, a + i • k • x.g + j • u.g = b → missed p b + |ex ⊤ (p.app b).hom.ker - i * j * (k * s)| ≤ i * j * (k * δ) + C * (i + j + 1)) :
    ∃ C ≥ 0, ∀ (i j : ℕ) b, a + i • x.g + j • u.g = b → missed p b + |ex ⊤ (p.app b).hom.ker - i * j * s| ≤ i * j * (3 * δ) + C * (i + j + 1) := by
  obtain ⟨p₁, line₁, -⟩ := exists_cone p x
  obtain ⟨p₂, line₂, -⟩ := exists_cone p₁ u
  let Δ b := Q.obj.chi (b + x.g) - Q.obj.chi b
  obtain ⟨D, c⟩ := Finite.exists_le ![0, C, missed p₁ a, missed p₂ a, |Δ a|, |Δ (a + u.g) - Δ a - s|]
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at c
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, -⟩ := c
  refine ⟨3 * D * (k + 1), by positivity, fun i j b e => ?_⟩
  obtain ⟨i, r, l, rfl⟩ : ∃ t r, r ≤ k ∧ i = t * k + r := ⟨_, _, (i.mod_lt k0).le, (Nat.div_add_mod' ..).symm⟩
  obtain rfl : a + j • u.g + (i * k) • x.g + r • x.g = b := by rw [← e]; module
  replace h := h i j (a + j • u.g + (i * k) • x.g) (by module)
  have m := (line₁ no deg (a + j • u.g + (i * k) • x.g) r).1
  grw [(line₁ no deg _ (i * k)).2, (line₂ no' deg' a j).1, c₂, c₃] at m
  have chi : |Q.obj.chi (a + j • u.g + (i * k) • x.g + r • x.g) - Q.obj.chi (a + j • u.g + (i * k) • x.g) - r * j * s| ≤ r * (D + j * D) := by
    rw [show _ - _ - _ = r * (Δ a + j * (Δ (a + u.g) - Δ a - s)) by
      simp only [Δ]; rw [add_assoc _ _ (r • x.g), ← add_smul, chi_line no deg, chi_line no deg, add_right_comm a _ x.g, add_right_comm a _ x.g, chi_line no' deg', chi_line no' deg']
      push_cast; ring]
    grw [abs_mul, abs_add_le, abs_mul, c₄, c₅, Nat.abs_cast, Nat.abs_cast]
  generalize a + j • u.g + (i * k) • x.g = b at h m chi
  have e₁ := abs_le.1 (abs_chi_sub p b); have e₂ := abs_le.1 (abs_chi_sub p (b + r • x.g))
  have z : r * (D + j * D) ≤ k * (D + j * D) ∧ D * i * 1 ≤ D * i * k ∧ 0 ≤ D * (k * i * k + (k + 1) * r) := ⟨by gcongr, by gcongr; exact_mod_cast k0, by positivity⟩
  grw [c₁] at h; rw [← le_sub_iff_add_le', abs_le] at h ⊢; rw [abs_le] at chi; push_cast
  constructor <;> linarith [show 0 ≤ r * j * δ by positivity]

end FormsAsCovers.Summit.Products.Rough.Remote
