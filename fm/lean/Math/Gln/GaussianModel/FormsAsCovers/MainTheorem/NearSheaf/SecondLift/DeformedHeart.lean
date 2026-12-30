import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.WildTensorComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.WildLift
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickAlongDivisor.ThickPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ChangeOfAxes
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.CloseConditions

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory Grand RamanujanBound RamanujanBound.Axes Finset Real
open Grand.Lift (Carrier)
open Language.Thick (coh)
open Tests.Mods (tw)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Near.Lift (DeformedStability)

section

variable {D : Type*} [Category D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

def scaled (F : Hall.Angles.RankFn D) {c : ℝ} (p : 0 ≤ c) : Hall.Angles.RankFn D where
  r f := c * F.r f
  zero _ _ := by rw [F.zero, mul_zero]
  left _ _ := by grw [F.left]
  right _ _ := by grw [F.right]
  add_le _ _ := by grw [F.add_le, mul_add]
  frobenius _ _ _ := by grw [← mul_add, F.frobenius, mul_add]
  exact' t := by rw [← mul_add, F.exact' t]

theorem scaled_r (F : Hall.Angles.RankFn D) {c : ℝ} (p : 0 ≤ c) {A B : D} (f : A ⟶ B) : (scaled F p).r f = c * F.r f := rfl

theorem hasSum_rk [IsTriangulated D] (σ : Stability D) (E : D) : HasSum (fun j : ℤ => j.negOnePow * σ.rk (0 + j * π) E) (σ.proj 0 E) := by
  obtain ⟨a, -, b⟩ := σ.exists_between E
  obtain ⟨n, l⟩ := exists_nat_ge (a + π)
  have := two_le_pi; have := le_mul_of_one_le_right n.cast_nonneg (one_le_two.trans two_le_pi)
  let F (j : ℤ) := σ.proj 0 (σ.lo (j * π - π / 2) E)
  have step (j : ℤ) : j.negOnePow * σ.rk (0 + j * π) E = F (j + 1) - F j := by
    simp only [σ.rk_eq_sub, F, Stability.proj, zero_add, sin_int_mul_pi, cos_int_mul_pi, Int.cast_negOnePow, zero_mul, add_zero, ← mul_sub, ← mul_assoc, ← mul_zpow]
    norm_num; ring_nf
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := (range (2 * n)).image fun k : ℕ => (k - n : ℤ)) (f := fun j : ℤ => j.negOnePow * σ.rk (0 + j * π) E)
    fun j m => mul_eq_zero_of_right _ ?_
  · rw [sum_image (by simp [Set.InjOn])]
    simp only [step, sub_add_eq_add_sub]
    refine .trans ?_ (sum_range_sub (fun k : ℕ => F (k - n)) _).symm
    simp only [F, (σ.proj_additive 0).zero (Slicing.isZero_lo.2 (b.above.mono (by push_cast; linarith : ((0 : ℕ) - n : ℤ) * π - π / 2 ≤ -a))), sub_zero]
    exact ((σ.proj_additive 0).iso (b.below.mono (by push_cast; linarith : a ≤ ((2 * n : ℕ) - n : ℤ) * π - π / 2)).loIso).symm
  obtain k | k : j ≤ -n ∨ n ≤ j := by by_contra; exact m (mem_image.2 ⟨(j + n).toNat, by grind, by grind⟩)
  · exact σ.rk_of_above b.above (by nlinarith [(by exact_mod_cast k : (j : ℝ) ≤ -n)])
  · exact σ.rk_of_below b.below (by nlinarith [(by exact_mod_cast k : (n : ℝ) ≤ j)])

end

variable {G B S R A P : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} [FineAxes 𝔸] [Ring R] [Algebra ℚ R] [BigLength R] [Ring A] {𝔽 : FormsAsCovers.Near.Lift.Frame A 𝔸} {s : Scale r} {ν} {𝕂 : Tests.Cox 𝔸 P} {𝕃 : Language.Rich 𝔸} {γ : G}
  (D : DeformedStability 𝔽 R s ν) (pos : 0 ≤ 𝕂.ord γ) (same : D.Q = ThickOn 𝕂 γ)

abbrev thickPart : 𝔸.Mod R ⥤ D.Q.FullSubcategory := D.Q.lift (Language.True.along R 𝕂 pos) fun M => same ▸ Language.True.thick_along _ _ M

abbrev wildRank := (D.τ.rankFn 0).comap (thickPart D pos same)

theorem dim_shift (M : 𝔸.Mod R) (j : ℤ) : (wildRank D pos same).dim (M⟦j⟧) = D.τ.rk (0 + j * π) ((thickPart D pos same).obj M) := by
  rw [Hall.Angles.RankFn.comap_dim, Hall.Angles.dim_rankFn, ← D.τ.rk_shift]; exact D.τ.rk_iso (((thickPart D pos same).commShiftIso j).app M)

theorem rk_thickPart {M} (q : D.Q M) (θ) : D.τ.rk θ ((thickPart D pos same).obj M) = D.τ.rk θ ⟨M, q⟩ :=
  D.τ.rk_iso (D.Q.isoMk (Language.True.along_iso 𝕂 pos (same ▸ q)).some)

theorem wildRank_eq {M N : Copy.Nice D} (f : M ⟶ N) : (wildRank D pos same).r ((Copy.niceToComplex D).map f).hom = Copy.hrk f := by
  obtain ⟨C, g, t⟩ := IsTri.cone ((Copy.niceToComplex D).map f)
  obtain ⟨_, next⟩ := t.rot
  have dim (M : D.Q.FullSubcategory) : (wildRank D pos same).dim (D.Q.ι.obj M) = D.τ.rk 0 M := by
    rw [Hall.Angles.RankFn.comap_dim, Hall.Angles.dim_rankFn]; exact rk_thickPart D pos same M.2 0
  have low := D.τ.rk_of_below (θ := 0) ((Copy.between M).below.shift (θ := -π / 2) 1)
  have a := (wildRank D pos same).exact (t.map D.Q.ι)
  have b := Hall.len_of_isTri (Copy.about D.τ 0) t
  have c := rank_le_tgt ((Copy.about D.τ 0).map g)
  rw [Hall.Angles.RankFn.onto' _ (t.map D.Q.ι) ((dim_shift ..).trans ((rk_thickPart D pos same ((Copy.niceToComplex D).obj M).2 _).trans ((D.τ.rk_shift ..).symm.trans low))), dim, dim] at a
  rw [Copy.len_about] at b c
  exact (eq_sub_of_add_eq a).trans (show _ = rank ((Copy.about D.τ 0).map ((Copy.niceToComplex D).map f)) by linarith [Copy.rk_le_rank D.τ 0 next])

variable (s) in
def price : ℝ := 2 * (s.C * (2 ^ Tests.Cox.const r 0 * 2 ^ Tests.Mods.twistCostConstant r))

theorem price_deformedHeartConstant_nonneg : 0 ≤ price s := by have := s.one_le_C; unfold price; positivity

variable {g : G} (dom : Transport.Dom 𝕃 𝔸.h g)

include dom

theorem sum_dim_le (J : Finset ℤ) (M) : ∑ j ∈ J, (wildRank D pos same).dim (((tw g).obj M)⟦j⟧) ≤ price s * ‖M‖ := by
  have := s.one_le_C
  simp only [dim_shift]
  grw [Hall.Angles.Ordinary.sum_rk_le, D.mass_le, D.standard.mass_le, show ‖((thickPart D pos same).obj ((tw g).obj M)).obj‖ ≤ _ from Language.True.norm_along _ _ _,
    Tests.Mods.norm_tw_le 𝕃.toAmple (n := 1) le_rfl (by simpa using dom.1) (by simpa using dom.2) (.refl _)]
  exact le_of_eq (by rw [price]; push_cast; ring)

theorem sum_outside_le (one : 1 ≤ s.v) {J : Finset ℤ} (z : 0 ∉ J) {M} (q : D.Q M) : ∑ j ∈ J, (wildRank D pos same).dim (((tw g).obj M)⟦j⟧) ≤
    price s * s.C ^ 2 * ((M.obj.hsum s (.Iio 0)).toReal + (M.obj.hsum s (.Ioi 0)).toReal) := by
  have := s.one_le_C; have := price_deformedHeartConstant_nonneg (s := s); have := two_le_pi; have := s.le; have := s.pos
  have back : D.σ.Raises D.σ.toSlicing (tw (-𝔸.h)).obj s.ε := by simpa using (D.standard.turns_twist (n := -1) (by simpa)).1
  have turn {g} (m : Transport.Dom 𝕃 𝔸.h g) : D.σ.Raises D.σ.toSlicing (tw g).obj s.ε := fun _ M b =>
    (back (Transport.Frame.below_of_mild 𝕃 (k := 𝔸.h) ⟨1, one_pos, by simp⟩ (back.mono (by linarith)) m.1 b)).of_iso (Shear.twAdd (by abel) M)
  replace turn : D.σ.Turns D.σ.toSlicing (tw g).obj s.ε := ⟨turn dom, Tests.Mods.lowers_of_raises (turn dom.neg)⟩
  have ext {A B C : 𝔸.Mod R} (t : IsExt A B C) := (sum_le_sum (s := J) fun j _ => (wildRank D pos same).dim_le ((t.map (tw g)).shift j)).trans_eq sum_add_distrib
  have mid : D.Q (D.σ.slice (-s.ε) s.ε M) := D.Q.ext_of_isTriangulatedClosed₃ _ (D.σ.isTri _ _).choose_spec (D.lo _ _ (D.lo _ _ q)) (D.lo _ _ q)
  replace mid : D.Q ((tw g).obj (D.σ.slice (-s.ε) s.ε M)) := by rw [same] at mid ⊢; exact mid.twist 𝕃.toAmple g
  have b := D.σ.between_slice (-s.ε) s.ε M
  grw [ext (D.σ.isExt s.ε M), ext (D.σ.cuts_lo (a := -s.ε) (by linarith) M).isExt, sum_dim_le D pos same dom J (D.σ.lo _ M), sum_dim_le D pos same dom J (D.σ.hi _ M),
    D.standard.norm_le, D.standard.norm_le, D.standard.mass_lo_le, D.standard.mass_hi_le, sum_eq_zero fun j m => ?_]
  · linarith
  rw [dim_shift, rk_thickPart D pos same mid]
  obtain k | k : j ≤ -1 ∨ 1 ≤ j := by grind
  · exact D.τ.rk_of_above (D.turns.above (E := ⟨_, mid⟩) (θ := -s.ε - s.ε) (turn.above b.above)) (by nlinarith [(by exact_mod_cast k : (j : ℝ) ≤ -1)])
  · exact D.τ.rk_of_below (D.turns.below (E := ⟨_, mid⟩) (θ := s.ε + s.ε) (turn.below b.below)) (by nlinarith [(by exact_mod_cast k : (1 : ℝ) ≤ j)])

omit dom

variable {G' B' S' K : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r' : ℕ} {𝔸' : Axes 𝒜' r'}
  [GaussianFoundations.Laurent.OpField K] (V : Carrier K R) (f : AxesMap 𝔸 𝔸') [Fact f.Affine] {E : 𝔸'.Mod Kᵐᵒᵖ}

local notation "Ψ" => wildTensorOnComplex V f (f.deg 𝔸.h)

set_option backward.isDefEq.respectTransparency true in
def ranks : Hall.Angles.RankFn (𝔸'.Mod Kᵐᵒᵖ) :=
  scaled ((wildRank D pos same).comap Ψ) (c := Copy.share s / (moduleLength R V.V).toReal) (div_nonneg Copy.share_pos.le ENNReal.toReal_nonneg)

theorem dim_ranks (E) (j : ℤ) {M} (i : (Ψ).obj E ≅ M) : (ranks D pos same V f).dim (E⟦j⟧) = Copy.share s / (moduleLength R V.V).toReal * (wildRank D pos same).dim (M⟦j⟧) := by
  rw [ranks, ← Hall.Angles.RankFn.r_id, scaled_r, Hall.Angles.RankFn.r_id, Hall.Angles.RankFn.comap_dim,
    Hall.Angles.RankFn.dim_iso _ (show (Ψ).obj (E⟦j⟧) ≅ M⟦j⟧ from ((Ψ).commShiftIso j).app E ≪≫ (shiftFunctor _ j).mapIso i)]

theorem ranks_bounded (E : 𝔸'.Mod Kᵐᵒᵖ) : ∀ᶠ j : ℤ in .cofinite, (ranks D pos same V f).dim (E⟦j⟧) = 0 := by
  simp only [fun j => dim_ranks D pos same V f E j (.refl _), dim_shift, Int.cofinite_eq, zero_add]
  obtain ⟨a, -, b⟩ := D.τ.exists_between ((thickPart D pos same).obj ((Ψ).obj E))
  exact ⟨((tendsto_intCast_atBot_iff.2 Filter.tendsto_id).atBot_mul_const pi_pos |>.eventually_le_atBot (-a - π / 2)).mono fun _ _ => mul_eq_zero_of_right _ (D.τ.rk_of_above b.above (by dsimp at *; linarith)),
    (tendsto_intCast_atTop_atTop.atTop_mul_const pi_pos |>.eventually_ge_atTop (a + π / 2)).mono fun _ _ => mul_eq_zero_of_right _ (D.τ.rk_of_below b.below)⟩

theorem ranks_eq {M N} (u : M ⟶ N) (p q) {M' N' : Copy.Nice D} (v : M' ⟶ N') (i : (onMod V f (f.deg 𝔸.h)).obj M ≅ M'.obj) (j : (onMod V f (f.deg 𝔸.h)).obj N ≅ N'.obj)
    (e : (onMod V f (f.deg 𝔸.h)).map u ≫ j.hom = i.hom ≫ v.hom) :
    (ranks D pos same V f).r (A := ⟨_, p⟩) (B := ⟨_, q⟩) (ObjectProperty.homMk ((𝔸'.of _).map u)) = Copy.share s / (moduleLength R V.V).toReal * Copy.hrk v := by
  let k := deriveOf 𝔸' 𝔸 (onMod V f (f.deg 𝔸.h))
  let a : (Ψ).obj ⟨_, p⟩ ≅ ((Copy.niceToComplex D).obj M').obj := ObjectProperty.isoMk _ (k.app M ≪≫ (𝔸.of R).mapIso i)
  let b : (Ψ).obj ⟨_, q⟩ ≅ ((Copy.niceToComplex D).obj N').obj := ObjectProperty.isoMk _ (k.app N ≪≫ (𝔸.of R).mapIso j)
  have : (Ψ).map (X := ⟨_, p⟩) (Y := ⟨_, q⟩) (ObjectProperty.homMk ((𝔸'.of _).map u)) ≫ b.hom = a.hom ≫ ((Copy.niceToComplex D).map v).hom :=
    ObjectProperty.hom_ext _ ((k.hom.naturality_assoc u ((𝔸.of R).map j.hom)).trans
      ((k.hom.app M ≫= (((𝔸.of R).map_comp ..).symm.trans (((𝔸.of R).congr_map e).trans ((𝔸.of R).map_comp ..)))).trans (Category.assoc ..).symm))
  rw [← wildRank_eq D pos same, ← Hall.Angles.RankFn.iso_comp _ a.hom, ← this, Hall.Angles.RankFn.comp_iso, ranks, scaled_r, Hall.Angles.RankFn.comap_r]

theorem homologyLength_ray (E : 𝔸'.Mod Kᵐᵒᵖ) (n : ℕ) (j) : ((Ψ).obj E).obj.hl (n • 𝔸.h) j = moduleLength R V.V * E.obj.hl ((n + 1) • f.deg 𝔸.h) j := by
  rw [succ_nsmul, ← map_nsmul]; exact hl_derive_eq_mlen_mul ..

variable {V} (len : 0 < (moduleLength R V.V).toReal)

include len

theorem ranks_euler (q : D.Q ((Ψ).obj E)) {x} (proj : D.τ.proj 0 ⟨_, q⟩ = (moduleLength R V.V).toReal * x) :
    HasSum (fun j : ℤ => j.negOnePow * (ranks D pos same V f).dim (E⟦j⟧)) (Copy.share s * x) := by
  convert (hasSum_rk D.τ ⟨_, q⟩).mul_left (Copy.share s / (moduleLength R V.V).toReal) using 1
  · ext j; rw [dim_ranks D pos same V f E j (.refl _), dim_shift, rk_thickPart D pos same q, mul_left_comm]
  · rw [proj, ← mul_assoc, div_mul_cancel₀ _ len.ne']

variable {C : ℕ} (big : Copy.share s * price s * (2 * s.C ^ 2) ≤ C)

include big dom

theorem ranks_outside (one : 1 ≤ s.v) (many : s.b₁.toNat + 1 ≤ C) (q : D.Q ((Ψ).obj E)) {J : Finset ℤ} (z : 0 ∉ J) : ∑ j ∈ J, (ranks D pos same V f).dim (((tw (f.deg g)).obj E)⟦j⟧) ≤
    C * ∑ n ∈ range C, (∑' j : {j : ℤ // j ≠ 0}, E.obj.hl ((n + 1) • f.deg 𝔸.h) j).toReal := by
  have := price_deformedHeartConstant_nonneg (s := s); have := Copy.share_pos (s := s)
  have le (J : Set ℤ) (z : 0 ∉ J) : (((Ψ).obj E).obj.hsum s J).toReal ≤ (moduleLength R V.V).toReal * ∑ n ∈ range C, (∑' j : {j : ℤ // j ≠ 0}, E.obj.hl ((n + 1) • f.deg 𝔸.h) j).toReal := by
    have fin (a) : ∑' j : {j : ℤ // j ≠ 0}, E.obj.hl a j ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) E.2.ne)
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans ((𝔸'.exists_tsum_cohomologyLength_le a).choose_spec _ _))
    rw [← ENNReal.toReal_sum fun _ _ => fin _, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top V.fin (ENNReal.sum_ne_top.2 fun _ _ => fin _)) ?_
    grw [← sum_le_sum_of_subset (range_mono many), sum_range, mul_sum, Large.hsum, Copy.sum_window D.b₀ fun a => ∑' j : J, ((Ψ).obj E).obj.hl a j]
    simp only [homologyLength_ray, ENNReal.tsum_mul_left]
    gcongr 2; exact ENNReal.tsum_mono_subtype (t := {j | j ≠ 0}) _ fun _ m => ne_of_mem_of_not_mem m z
  simp only [fun j => dim_ranks D pos same V f _ j (nonempty_twist V f _ g E).some, ← mul_sum]
  grw [sum_outside_le D pos same dom one z q, le _ (by simp), le _ (by simp), ← big]
  exact le_of_eq (by field_simp; ring)

theorem ranks_size (E) : (ranks D pos same V f).dim ((tw (f.deg g)).obj E) ≤ C * ∑ n ∈ range (r + 1), (∑' j, E.obj.hl ((n + 1) • f.deg 𝔸.h) j).toReal := by
  have := s.one_le_C; have := price_deformedHeartConstant_nonneg (s := s); have := Copy.share_pos (s := s)
  rw [← Hall.Angles.RankFn.dim_iso _ (shiftZero ℤ ((tw (f.deg g)).obj E)), dim_ranks D pos same V f _ 0 (nonempty_twist V f _ g E).some]
  grw [(sum_singleton ..).ge.trans (sum_dim_le D pos same dom {0} _), ← big, ← show 1 ≤ 2 * s.C ^ 2 by nlinarith]
  rw [FinPart.norm_def, show esize ((Ψ).obj E).obj = ∑ n ∈ range (r + 1), ∑' j, ((Ψ).obj E).obj.hl (n • 𝔸.h) j by
    classical exact (ite_eq_or_eq ..).resolve_right ((Ψ).obj E).2.ne]
  simp only [homologyLength_ray, ENNReal.tsum_mul_left, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) E.2.ne) ((𝔸'.exists_tsum_cohomologyLength_le _).choose_spec _ _)]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Near.Second
