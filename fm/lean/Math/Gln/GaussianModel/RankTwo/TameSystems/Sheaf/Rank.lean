import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z X' Y' : ∀ n, (Ω n).Sub Unit} {α ξ : 𝓕.Cl} {c ε τ : ℝ}

open Printed.Sheaves (HasClass)

theorem tendsto_corank (Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => 1 - rk (Y n)) 𝓕.𝒰 (𝓝 (𝓕.corank Y)) :=
  𝓕.tendsto_lim (a := 0) (b := 1) (.of_forall fun n => ⟨sub_nonneg.2 (rk_le_one _), sub_le_self _ (rk_nonneg _)⟩)

theorem tendsto_one_sub_corank (Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => rk (Y n)) 𝓕.𝒰 (𝓝 (1 - 𝓕.corank Y)) := by
  simpa using (tendsto_corank (𝓕 := 𝓕) Y).const_sub 1

theorem tendsto_excess_corank (X Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => exc (X n) (Y n)) 𝓕.𝒰 (𝓝 (𝓕.corank Y - 𝓕.corank (X ⊔ Y))) := by
  simpa [exc] using (tendsto_corank (𝓕 := 𝓕) Y).sub (tendsto_corank (X ⊔ Y))

theorem corank_nonneg (Y) : 0 ≤ 𝓕.corank Y := ge_of_tendsto' (tendsto_corank Y) fun _ => sub_nonneg.2 (rk_le_one _)
theorem corank_le_one (Y) : 𝓕.corank Y ≤ 1 := le_of_tendsto' (tendsto_corank Y) fun _ => sub_le_self _ (rk_nonneg _)
@[simp] theorem corank_top : 𝓕.corank ⊤ = 0 := by simp [corank]
@[simp] theorem corank_bot : 𝓕.corank ⊥ = 1 := by simp [corank]

theorem corank_anti' (l : ∀ᶠ n in 𝓕.𝒰, X n ≤ Y n) : 𝓕.corank Y ≤ 𝓕.corank X :=
  le_of_tendsto_of_tendsto (tendsto_corank Y) (tendsto_corank X) (l.mono fun _ l => sub_le_sub_left (rk_mono l) _)

theorem corank_anti (l : X ≤ Y) : 𝓕.corank Y ≤ 𝓕.corank X := corank_anti' (.of_forall l)

theorem corank_modular (X Y) : 𝓕.corank (X ⊓ Y) + 𝓕.corank (X ⊔ Y) = 𝓕.corank X + 𝓕.corank Y :=
  tendsto_nhds_unique ((tendsto_corank _).add (tendsto_corank _)) <| ((tendsto_corank (𝓕 := 𝓕) X).add (tendsto_corank Y)).congr fun n => by
    simp only [Pi.inf_apply, Pi.sup_apply]; linarith [rk_sup_add_inf (X n) (Y n)]

theorem Sheaf.tendsto_dist (X Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => dist (X n) (Y n)) 𝓕.𝒰 (𝓝 (𝓕.corank (X ⊓ Y) - 𝓕.corank (X ⊔ Y))) := by
  simp only [dist_eq_excess_add_excess]
  convert (tendsto_excess_corank (𝓕 := 𝓕) X Y).add (tendsto_excess_corank Y X) using 2
  rw [sup_comm Y]; linarith [corank_modular (𝓕 := 𝓕) X Y]

theorem gap_eq (X Y) : 𝓕.gap X Y = 𝓕.corank (X ⊓ Y) - 𝓕.corank (X ⊔ Y) := 𝓕.lim_eq (Sheaf.tendsto_dist X Y)

theorem tendsto_gap (X Y : ∀ n, (Ω n).Sub Unit) : Tendsto (fun n => dist (X n) (Y n)) 𝓕.𝒰 (𝓝 (𝓕.gap X Y)) := gap_eq (𝓕 := 𝓕) X Y ▸ Sheaf.tendsto_dist X Y

theorem gap_nonneg (X Y) : 0 ≤ 𝓕.gap X Y := ge_of_tendsto' (tendsto_gap X Y) fun _ => dist_nonneg
theorem gap_le_one (X Y) : 𝓕.gap X Y ≤ 1 := by linarith [gap_eq (𝓕 := 𝓕) X Y, corank_le_one (𝓕 := 𝓕) (X ⊓ Y), corank_nonneg (𝓕 := 𝓕) (X ⊔ Y)]
@[simp] theorem gap_self (Y) : 𝓕.gap Y Y = 0 := by simp [gap]
theorem gap_comm (X Y) : 𝓕.gap X Y = 𝓕.gap Y X := by simp only [gap, dist_comm]
theorem gap_of_le (l : X ≤ Y) : 𝓕.gap X Y = 𝓕.corank X - 𝓕.corank Y := by rw [gap_eq, inf_eq_left.2 l, sup_eq_right.2 l]
theorem gap_of_ge (l : Y ≤ X) : 𝓕.gap X Y = 𝓕.corank Y - 𝓕.corank X := by rw [gap_comm, gap_of_le l]

theorem gap_triangle (X Y Z) : 𝓕.gap X Z ≤ 𝓕.gap X Y + 𝓕.gap Y Z :=
  le_of_tendsto_of_tendsto' (tendsto_gap X Z) ((tendsto_gap X Y).add (tendsto_gap Y Z)) fun _ => dist_triangle ..

theorem abs_corank_sub_le (X Y) : |𝓕.corank X - 𝓕.corank Y| ≤ 𝓕.gap X Y :=
  gap_eq (𝓕 := 𝓕) X Y ▸ abs_sub_le_of_le_of_le (corank_anti le_sup_left) (corank_anti inf_le_left) (corank_anti le_sup_right) (corank_anti inf_le_right)

theorem corank_of_gap (h : 𝓕.gap X Y = 0) : 𝓕.corank X = 𝓕.corank Y := by simpa [h, sub_eq_zero] using abs_corank_sub_le (𝓕 := 𝓕) X Y

theorem gap_submodular (X X' Y Y') : 𝓕.gap (X ⊓ X') (Y ⊓ Y') + 𝓕.gap (X ⊔ X') (Y ⊔ Y') ≤ 𝓕.gap X Y + 𝓕.gap X' Y' :=
  le_of_tendsto_of_tendsto' ((tendsto_gap _ _).add (tendsto_gap _ _)) ((tendsto_gap X Y).add (tendsto_gap X' Y')) fun n => by
    simp only [dist_eq_excess_add_excess, Pi.inf_apply, Pi.sup_apply]
    linarith [Hulls.excess_submodular₄ (X n) (Y n) (X' n) (Y' n), Hulls.excess_submodular₄ (Y n) (X n) (Y' n) (X' n)]

theorem gap_eq_zero (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.gap X Y = 0 := (𝓕.lim_congr (h.mono fun _ h => dist_eq_zero.2 h)).trans (𝓕.lim_const 0)

@[simp] theorem nef_chern (Y) : Nef (𝓕.chern Y) := .smul (corank_nonneg Y) (.cls _)

theorem Sheaf.excess_top_eq_one_sub_rank {Ω : Lin} [Tensor Ω] (Y : Ω.Sub Unit) : exc ⊤ Y = 1 - rk Y := by simp [exc]

theorem rank_quot (Y : ∀ n, (Ω n).Sub Unit) (n) : (quot Y n).rank = 1 - rk (Y n) := by rw [Sys.rank_sys, Sheaf.excess_top_eq_one_sub_rank]

theorem over_quot (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (p : 0 < 𝓕.corank Y) : 𝓕.Over (quot Y) := by
  filter_upwards [y, (tendsto_corank Y).eventually_const_lt p] with n y p using Sys.over_sys.2 ⟨Class.top _, y, by rwa [Sheaf.excess_top_eq_one_sub_rank]⟩

theorem tendsto_tiltHt_quot (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (i) (t : 0 ≤ τ) :
    Tendsto (fun n => tiltHt (τ * 𝓕.unit n) (((𝓕.term n).height i).emb (Y n)) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.corank Y * 𝓕.tilt (quot Y) i τ)) := by
  obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  · rw [← z, zero_mul]
    refine squeeze_zero' (.of_forall fun n => div_nonneg (tiltHt_nonneg (mul_unit_nonneg_for_price 𝓕 t n) _) (𝓕.unit_pos n).le) (y.mono fun n y => ?_)
      (by simpa [← z] using (tendsto_corank (𝓕 := 𝓕) Y).const_mul τ)
    rw [div_le_iff₀ (𝓕.unit_pos n)]
    refine (tiltHt_le_dist (mul_unit_nonneg_for_price 𝓕 t n) (Class.top _) _).trans_eq ?_
    simp [dist_eq_excess_add_excess, exc, ((𝓕.term n).height i).emb.rk_eq y]; ring
  · refine ((tendsto_corank Y).mul ((over_quot y p).tendsto_tilt i t)).congr' ?_
    filter_upwards [y, (tendsto_corank Y).eventually_const_lt p] with n y p
    rw [Height.tilt_sys _ (Class.top _) y, PHom.map_top, top_inf_eq, Sheaf.excess_top_eq_one_sub_rank]; field_simp

theorem Subsheaf.degree_chern (y : 𝓕.Subsheaf Y) (i) : 𝓕.degree i (𝓕.chern Y) = 𝓕.corank Y * 𝓕.deg (quot Y) i := by
  obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  exacts [by simp [chern, ← z], by simp [chern, degree_cls (y.rational p)]]

theorem Subsheaf.tendsto_tilt (y : 𝓕.Subsheaf Y) (i) : Tendsto (fun τ => 𝓕.corank Y * 𝓕.tilt (quot Y) i τ) atTop (𝓝 (𝓕.degree i (𝓕.chern Y))) := by
  rw [y.degree_chern]
  obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  exacts [by simp [← z], ((y.rational p).tendsto_deg i).const_mul _]

theorem Subsheaf.tilt_le (y : 𝓕.Subsheaf Y) (i) (t : 0 ≤ τ) : 𝓕.corank Y * 𝓕.tilt (quot Y) i τ ≤ 𝓕.degree i (𝓕.chern Y) := by
  rw [y.degree_chern]
  obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
  exacts [by simp [← z], mul_le_mul_of_nonneg_left ((y.rational p).over.tilt_le_of_nat ((y.rational p).tilt_le i) t) p.le]

theorem subsheaf_of_tilt {a : Fin 2 → ℝ} (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (h : ∀ i, ∀ τ : ℕ, 𝓕.corank Y * 𝓕.tilt (quot Y) i τ ≤ a i) :
    𝓕.Subsheaf Y ∧ ∀ i, 𝓕.degree i (𝓕.chern Y) ≤ a i :=
  have s : 𝓕.Subsheaf Y := ⟨y, fun p => ((over_quot y p).rational fun i τ => (le_div_iff₀' p).2 (h i τ)).1⟩
  ⟨s, fun i => le_of_tendsto' ((s.tendsto_tilt i).comp tendsto_natCast_atTop_atTop) (h i)⟩

theorem tilt_quot_le (x : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (X n)) (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (i) (t : 0 ≤ τ) :
    𝓕.corank Y * 𝓕.tilt (quot Y) i τ ≤ 𝓕.corank X * 𝓕.tilt (quot X) i τ + τ * 𝓕.gap X Y := by
  refine le_of_tendsto_of_tendsto (tendsto_tiltHt_quot y i t) ((tendsto_tiltHt_quot x i t).add ((tendsto_gap X Y).const_mul τ)) ?_
  filter_upwards [x, y] with n x y
  have := 𝓕.unit_pos n
  grw [tiltHt_le_add (mul_unit_nonneg_for_price 𝓕 t n) _ (((𝓕.term n).height i).emb (X n)), ((𝓕.term n).height i).emb.dist_eq y x, dist_comm]
  exact le_of_eq (by field_simp)

theorem covers_quot (x : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (X n)) (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (p : 0 < 𝓕.corank Y) (e : 0 < ε)
    (h : 2 * 𝓕.gap X Y < ε * 𝓕.corank X) : ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (quot X n) (quot Y n) := by
  filter_upwards [over_quot x (pos_of_mul_pos_right (by linarith [gap_nonneg (𝓕 := 𝓕) X Y]) e.le), over_quot y p,
    ((tendsto_gap X Y).const_mul 2).eventually_lt ((tendsto_corank X).const_mul ε) h] with n x y h
  rw [← Sheaf.excess_top_eq_one_sub_rank, dist_comm] at h
  exact ((Sys.incl_sys (ε := ε / 2) le_rfl (by simp only [top_inf_eq]; linarith) (by simp; positivity [exc_nonneg ⊤ (X n)])).covers (𝓕.term n).rich y x).mono (by linarith)

theorem Subsheaf.of_gap (y : 𝓕.Subsheaf Y) (x : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (X n)) (h : 𝓕.gap X Y = 0) : 𝓕.Subsheaf X :=
  (subsheaf_of_tilt x fun i τ => (tilt_quot_le y.field x i τ.cast_nonneg).trans (by simpa [gap_comm Y, h] using y.tilt_le i τ.cast_nonneg)).1

theorem Subsheaf.chern_of_gap (y : 𝓕.Subsheaf Y) (x : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (X n)) (h : 𝓕.gap X Y = 0) : 𝓕.chern X = 𝓕.chern Y := by
  have le {X Y} (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) (h : 𝓕.gap X Y = 0) : 𝓕.chern Y ≤ 𝓕.chern X := by
    have e := corank_of_gap h
    obtain z | p := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
    · simp [chern, e, ← z]
    rw [chern, chern, e]
    exact smul_le_smul_of_nonneg_left (Covers.cls_le (fun ε ε0 => covers_quot x.field y.field p ε0 (by rw [h, e, mul_zero]; positivity))
      (x.rational (e ▸ p)) (y.rational p)) p.le
  exact (le y (y.of_gap x h) (gap_comm (𝓕 := 𝓕) X Y ▸ h)).antisymm (le (y.of_gap x h) y h)

theorem Subsheaf.congr (y : 𝓕.Subsheaf Y) (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Subsheaf X ∧ 𝓕.chern X = 𝓕.chern Y :=
  have x : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (X n) := (h.and y.field).mono fun _ h => h.1 ▸ h.2
  ⟨y.of_gap x (gap_eq_zero h), y.chern_of_gap x (gap_eq_zero h)⟩

theorem Sheaf.exists_field (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) : ∃ X : ∀ n, (Ω n).Sub Unit, (∀ n, 𝓕.field n (X n)) ∧ X ≤ Y ∧ ∀ᶠ n in 𝓕.𝒰, X n = Y n := by
  classical
  exact ⟨fun n => if 𝓕.field n (Y n) then Y n else ⊥, fun n => by dsimp only; split_ifs with h; exacts [h, Class.bot _],
    fun n => by dsimp only; split_ifs <;> simp, y.mono fun _ h => by simp [h]⟩

@[simp] theorem Sheaf.corank_eq (Y) : Printed.Sheaves.corank 𝓕 1 ⊤ Y = 𝓕.corank Y := by simp [Printed.Sheaves.corank, corank, Sheaf.excess_top_eq_one_sub_rank]

theorem Subsheaf.hasClass (y : 𝓕.Subsheaf Y) (f : ∀ n, 𝓕.field n (Y n)) : HasClass 𝓕 1 ⊤ Y (𝓕.chern Y) :=
  ⟨⟨by simp, fun _ => Class.top _, f, by simpa [Sheaf.excess_top_eq_one_sub_rank] using tendsto_corank Y⟩, by rw [Sheaf.corank_eq]; exact y.rational, by rw [Sheaf.corank_eq]; rfl⟩

theorem Printed.Sheaves.HasClass.subsheaf (h : HasClass 𝓕 1 ⊤ Y ξ) : 𝓕.Subsheaf Y ∧ 𝓕.chern Y = ξ :=
  ⟨⟨.of_forall h.field, Sheaf.corank_eq (𝓕 := 𝓕) Y ▸ h.rational⟩, by rw [← h.eq, Sheaf.corank_eq]; rfl⟩

theorem subsheaf_const (k : ∀ n, 𝓕.const n (Y n)) : 𝓕.Subsheaf Y ∧ 𝓕.chern Y = 0 :=
  (Printed.Sheaves.IsSubspace.hasClass_zero (u := 1) (W := ⊤) ⟨by simp, fun _ => Class.top _, fun n => (𝓕.term n).le (k n),
    by simpa [Sheaf.excess_top_eq_one_sub_rank] using tendsto_corank Y⟩ k).subsheaf

@[simp] theorem Subsheaf.top : 𝓕.Subsheaf ⊤ := (subsheaf_const fun _ => Class.top _).1
@[simp] theorem Subsheaf.bot : 𝓕.Subsheaf ⊥ := (subsheaf_const fun _ => Class.bot _).1
@[simp] theorem chern_top : 𝓕.chern ⊤ = 0 := (subsheaf_const fun _ => Class.top _).2
@[simp] theorem chern_bot : 𝓕.chern ⊥ = 0 := (subsheaf_const fun _ => Class.bot _).2

theorem Sheaf.lattice (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) :
    𝓕.Subsheaf (X ⊓ Y) ∧ 𝓕.Subsheaf (X ⊔ Y) ∧ 𝓕.chern (X ⊓ Y) + 𝓕.chern (X ⊔ Y) ≤ 𝓕.chern X + 𝓕.chern Y := by
  obtain ⟨X', f, -, e⟩ := exists_field x.field
  obtain ⟨Y', f', -, e'⟩ := exists_field y.field
  obtain ⟨α, β, a, b, l⟩ := ((x.congr e).1.hasClass f).submodular ((y.congr e').1.hasClass f') le_top le_top
  have p := a.subsheaf.1.congr (X := X ⊓ Y) ((e.and e').mono (by simp +contextual))
  have q := b.subsheaf.1.congr (X := X ⊔ Y) ((e.and e').mono (by simp +contextual))
  exact ⟨p.1, q.1, by rwa [p.2, q.2, a.subsheaf.2, b.subsheaf.2, ← (x.congr e).2, ← (y.congr e').2]⟩

theorem Subsheaf.inf (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) : 𝓕.Subsheaf (X ⊓ Y) := (Sheaf.lattice x y).1
theorem Subsheaf.sup (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) : 𝓕.Subsheaf (X ⊔ Y) := (Sheaf.lattice x y).2.1

theorem Subsheaf.submodular (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) : 𝓕.chern (X ⊓ Y) + 𝓕.chern (X ⊔ Y) ≤ 𝓕.chern X + 𝓕.chern Y := (Sheaf.lattice x y).2.2

theorem Subsheaf.chern_inf_le (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) : 𝓕.chern (X ⊓ Y) ≤ 𝓕.chern X + 𝓕.chern Y :=
  (le_add_of_nonneg_right (nef_chern _).nonneg).trans (x.submodular y)

theorem Subsheaf.chern_sup_le (x : 𝓕.Subsheaf X) (y : 𝓕.Subsheaf Y) : 𝓕.chern (X ⊔ Y) ≤ 𝓕.chern X + 𝓕.chern Y :=
  (le_add_of_nonneg_left (nef_chern _).nonneg).trans (x.submodular y)

theorem Nef.degree_le_total (a : Nef α) (i) : 𝓕.degree i α ≤ 𝓕.dot 𝓕.rulings α := by
  rw [dot_rulings, ← Fin.sum_univ_two (𝓕.degree · α)]
  exact Finset.single_le_sum (fun j _ => a.degree_nonneg j) (Finset.mem_univ i)

end
end Maass.Varieties
