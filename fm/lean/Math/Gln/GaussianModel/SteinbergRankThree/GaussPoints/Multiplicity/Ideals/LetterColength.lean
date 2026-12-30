import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.RankSpecialisation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.ColengthLaws
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.JetSeparation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.GradedWords

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge

variable {F : Lin} [Tensor F] [Complete F] [IsRich F] {G : HaarGroup} {P Q : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} [v.Pointed]
  {ψ : Profile G} {X Z : Sys F} {N A : F.Sub Unit} {ε e g s : ℝ} {n : ℕ} {R : Q → Set Site} {T : Set Site} {I : FibrewiseSubspaceMap v.variety.const Q}
  {B : Fibre v.variety.const} {C : Q → F.Sub Unit} {y : Q → B.κ.Sub Unit}

theorem eventually_size_pad {η : ℝ} (p : 0 < η) : ∀ᶠ p in v.variety.pads η, 0 < p.2 ∧ p.1.Over v.const v.field ∧ p.1.size = p.2 * η ^ 2 * p.1.rank := by
  obtain ⟨C, h⟩ := v.variety.pad_width
  have : ∀ᶠ p in v.variety.pads η, p.1.size = p.2 * η ^ 2 * p.1.rank := v.tower.eventually_pads.2 fun T m w => by
    rw [show v.tower.level.thin = Maass.thin G from Level.thin_bot]
    filter_upwards [thin_ne_zero.and (S.thin_fits (v.subset m))] with α ⟨n, f⟩
    have := area_pos.2 n
    simp only [Surface.Var.pad, Sys.size_sys, Sys.rank_sys, S.exc_K f, T.rk_space, w]; field_simp
  filter_upwards [h η p, this] with q a b using ⟨a.2, (v.variety.width_over a.1).mono le_rfl le_rfl, b⟩

theorem Separates.le_colength_of_near (x : Separates v ε X) (top : v.field = ⊤) (small : tsupport ψ ⊆ S.nhd) (thin : S.bound * ψ.peak ≤ 1)
    (fin : v.variety.Finite (sys N A)) (z : Z.Over v.const ⊤) (eq : sys N A = X ^ n * Z) (poly : Poly R T I) (c : T.Countable) (oN : On T N) (oA : On T A)
    (part : B.IsPartial C y) (oy : ∀ p, On (R p) (y p)) (oC : ∀ p, On (R p) (C p)) (le : I B y ≤ B.c N) (le' : I (.generic _) C ≤ N)
    {D : F.Sub Unit} {δ u : ℝ} {t : ℕ → ℕ} (oD : On T D) (near : exc (I (.generic _) C) D ≤ δ) (few : ∀ m : ℕ, t m ≤ u * m + 1)
    (tail : Tendsto (fun m => 3 ^ m * δ ^ t m / exc N A ^ m) atTop (𝓝 0))
    (h : Nearly v (s • ψ) g N A D) (g0 : 0 < g) (s0 : 0 ≤ s) (room : n ≤ (1 - e - 4 * g - u) * s) :
    (1 - ε) * ψ.area * n ^ 2 ≤ B.colength N A (I B y) e := by
  obtain nonpos | pos := le_or_gt ((1 - ε) * ψ.area * n ^ 2) 0
  · exact nonpos.trans (Fibre.colength_nonneg fin)
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
  replace pos := pos_of_mul_pos_left pos (sq_nonneg _)
  have ε1 := pos_of_mul_pos_left pos (area_nonneg ψ)
  obtain ⟨Λ, Λ0, dear⟩ := x.vanishingCodimGe_mul_pow (sub_pos.1 ε1) small thin (area_pos.1 (pos_of_mul_pos_right pos ε1.le))
  have all (A : F.Sub Unit) : v.field A := top ▸ trivial
  refine le_of_forall_sub_le fun γ γ0 => Fibre.le_colength fin (Λ := Λ * n ^ 2) c oN oA (poly.on oy) fun Y fY => ?_
  have ρ : 0 < exc N A := by simpa using fin.over.pos
  have := fY.over.pos
  filter_upwards [(show Tendsto (· / (n : ℝ)) (𝓝[>] 0) (𝓝[>] 0) by
    simpa [div_eq_mul_inv] using TendstoNhdsWithinIoi.mul_const (show 0 < (n : ℝ)⁻¹ by positivity) (tendsto_id (x := 𝓝[>] 0))).eventually dear,
    self_mem_nhdsWithin] with η dear (η0 : 0 < η)
  have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop g0)).const_mul (Λ * n ^ 2)).add
    (tail.const_mul (η ^ 2 * Y.size / Y.rank))
  filter_upwards [(tendsto_id.const_mul_atTop' n0).eventually dear, eventually_gt_atTop 0, lim.eventually_le_const (u := γ) (by simpa)] with m dear m0 err
  rw [show η / n * (n * id m : ℕ) = η * m by simp; field_simp] at dear
  filter_upwards [dear, eventually_size_pad (v := v) (show 0 < η * m by positivity)] with p dear ⟨p0, op, size⟩ l W w sub
  have ol := op.mul fY.over
  have cl : v.const l.N := by simpa [← l.sys_eq] using ol.source
  have eq' := Letter.sys_layout l m oN oA
  have cs : v.const (l.source m N) := by simpa [← eq'] using (ol.mul (fin.over.pow m)).source
  set j := ⌈(1 - e) * m⌉₊
  obtain ⟨A', van, lost⟩ := (Letter.graded_layout l m h g0.le cl (by simpa using fin.over.source) oN oA oD).nearly (j - t m + 1) (4 * g * m)
  have cN : v.const N := by simpa using fin.over.source
  have big : ((n * id m : ℕ) : ℝ) • ψ ≤ (j - t m + 1 - 4 * g * m : ℝ) • s • ψ := fun u => by
    simp only [Divisor.smul_apply, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ψ.nonneg u)
    grw [max_eq_left (Nat.cast_nonneg _), max_eq_left s0, ← le_max_left, ← Nat.le_ceil, few m, Nat.cast_mul, room]; simp only [id]; linarith
  have h₁ := mul_excess_le_of_vanishes dear (op.mul (x.finite.over.pow _)) (fY.over.mul (Y := Z ^ m) ((z.mono le_rfl top.ge).pow m)) (by simp; positivity) (by positivity)
    (eq'.trans (by rw [eq, mul_pow, ← pow_mul, id]; ac_rfl)) (all _)
    ((van.mono big le_rfl (le_sup_left (b := W)) (all _)).sup (v.vanishes_of_le w (all _) le_sup_right) |>.mono le_rfl le_rfl le_rfl (all _))
  have h₂ := (excess_sup_right_le _ _ W).trans (Letter.excess_graded_words_le l m poly oC cl cN oN oD le' near j (t m))
  have h₃ := (((poly.poly_parametrisedWords l cl cN oN m j).mono (Set.subset_univ _)).sup (.const w (on_univ W))).rk_le_of_partial part oy oC
  have h₄ := excess_triangle₄ (l.source m N) (l.parametrisedWords N I m j (.generic _) C ⊔ W) (Letter.graded l N D m (j - t m + 1) ⊔ W)
  replace h₄ := h₄.trans (add_le_add (excess_of_ge₂ (sup_le ((l.specialised_ideal_words_eq_words cl cN oN (poly.on (B := .generic _) oC) le' m j).trans_le inf_le_left) sub)).le h₂)
  replace h₄ := h₄.trans (add_le_add (sub_le_sub_left h₃ _) le_rfl)
  change _ ≤ rk (l.source m N) - rk (l.parametrisedWords N I m j B y ⊔ B.c W) + _ at h₄
  rw [l.specialised_ideal_words_eq_words (k := v.variety.const) cl cN oN (poly.on oy) le] at h₄
  rw [excess_of_ge₂ (sup_le (show l.words m B N _ _ ≤ _ from inf_le_left) (B.c.mono w cs sub)), B.c.rk_eq cs]
  grw [excess_sup_le₂ A', lost, show 3 * g * m - 4 * g * m = -(g * m) by ring] at h₁
  have rank : exc (l.source m N) (l.kernel m A) = p.1.rank * Y.rank * exc N A ^ m := by simpa using congrArg Sys.rank eq'
  have : rk l.N * 3 ^ m * δ ^ t m = p.2 * m ^ 2 * exc (l.source m N) (l.kernel m A) * (η ^ 2 * Y.size / Y.rank * (3 ^ m * δ ^ t m / exc N A ^ m)) := by
    rw [show rk l.N = p.1.size * Y.size by simpa using congrArg Sys.size l.sys_eq, size, rank]; field_simp
  have err := mul_le_mul_of_nonneg_left err (mul_nonneg (show 0 ≤ p.2 * m ^ 2 by positivity) (exc_nonneg (l.source m N) (l.kernel m A)))
  simp only [id, Nat.cast_mul, Function.comp] at h₁ err
  linarith

theorem Separates.le_colength (x : Separates v ε X) (top : v.field = ⊤) (small : tsupport ψ ⊆ S.nhd) (thin : S.bound * ψ.peak ≤ 1)
    (fin : v.variety.Finite (sys N A)) (z : Z.Over v.const ⊤) (eq : sys N A = X ^ n * Z) (poly : Poly R T I) (c : T.Countable) (oN : On T N) (oA : On T A)
    (part : B.IsPartial C y) (oy : ∀ p, On (R p) (y p)) (oC : ∀ p, On (R p) (C p)) (le : I B y ≤ B.c N) (le' : I (.generic _) C ≤ N)
    (h : Nearly v (s • ψ) g N A (I (.generic _) C)) (g0 : 0 < g) (s0 : 0 ≤ s) (room : n ≤ (1 - e - 4 * g) * s) :
    (1 - ε) * ψ.area * n ^ 2 ≤ B.colength N A (I B y) e :=
  x.le_colength_of_near top small thin fin z eq poly c oN oA part oy oC le le' (δ := 0) (u := 0) (t := fun _ => 1) (poly.on (B := .generic _) oC)
    (by simp) (by simp) (by simp) h g0 s0 (by simpa)

end SteinbergRankThree.Gauss.Cell
