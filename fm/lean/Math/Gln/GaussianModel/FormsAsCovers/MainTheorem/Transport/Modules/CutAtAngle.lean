import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.SpannedComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language RamanujanBound.Descent

variable {r : ℕ} [NeZero r]

variable (r) in
def hullScale : Scale r := ⟨1 / 10, by simp, le_rfl, 0, (Grand.GradedComplexes.exists_standard r 0).choose⟩

variable (r) in
irreducible_def partCostConstant : ℝ := cost r ((hullScale r).b₁ + 1) * ((hullScale r).C * (61 * (16 * (hullScale r).C ^ 5)))

theorem partCostConstant_pos : 0 < partCostConstant r := by have := (hullScale r).one_le_C; rw [partCostConstant]; exact mul_pos (cost_twist_constant_pos ..) (by positivity)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {Y : Bool → 𝔸.Large R} {X : Bool → 𝔸.Mod R} (f : ∀ i, Y i ⟶ (X i).obj) {h : G} {η : ℝ}

def HasParts (h : G) (η : ℝ) : Prop := ∃ (O : Bool → 𝔸.Mod R) (j : ∀ i, (O i).obj ⟶ Y i), (∀ i k (u : (O i).obj ⟶ Y k), ∃ v, v ≫ j k = u) ∧
  ∀ i (u : O i ⟶ X i), u.hom = j i ≫ f i → size h (cone u) ≤ η

theorem hasParts_standard {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (pos : 0 < η)
    (near : ∀ i, ∀ n ∈ Finset.Icc s.b₀ s.b₁, IsNearAt (f i) (n • 𝔸.h) (.ofReal η)) : HasParts f 𝔸.h (s.C * (61 * (16 * s.C ^ 5 * η))) := by
  have := s.one_le_C
  have zero {E : 𝔸.Large R} {J : Set ℤ} (z : ∀ n ∈ Finset.Icc s.b₀ s.b₁, ∀ j ∈ J, E.hl (n • 𝔸.h) j = 0) : E.hsum s J = 0 :=
    Finset.sum_eq_zero fun n m => ENNReal.tsum_eq_zero.2 fun j => z n m j j.2
  have fin {E : 𝔸.Large R} (z : ∀ n ∈ Finset.Icc s.b₀ s.b₁, E.hl (n • 𝔸.h) 0 ≠ ⊤) : E.hsum s {0} ≠ ⊤ := ENNReal.sum_ne_top.2 fun n m => (tsum_singleton ..).trans_ne (z n m)
  have a i : Low s σ (Y i) := (Descent.Tame.nonempty_low ⟨zero fun n m => (near i n m).source, fin fun n m => ne_top_of_le_ne_top (by
    have := ne_top_of_le_ne_top (cohomologyLength_ne_top₂ (X i).2 (n • 𝔸.h) 0) (hrank_le_tgt (f i) ..); finiteness) (le_self_add.trans (near i n m).near)⟩ st).some
  have b i : Low s σ (X i).obj := (Descent.Tame.nonempty_low ⟨zero fun n m j l => (near i n m).target j (ne_of_lt l), fin fun _ _ => cohomologyLength_ne_top₂ (X i).2 _ 0⟩ st).some
  have low i : σ.below (1 / 10) (X i) := (Slicing.isZero_hi.1 (σ.mass_eq_zero.1 (((st.mass_hi_le (X i)).trans (by
    rw [zero (J := Set.Ioi 0) fun n m j l => (near i n m).target j (ne_of_gt l)]; simp)).antisymm (σ.mass_nonneg _)))).mono s.le
  have iso i : ∃ e : (b i).A ≅ X i, e.hom.hom = (b i).i := by
    obtain ⟨v, e⟩ := upper_lift (b i).upper ((low i).mono (by norm_num)) (𝟙 _)
    exact ⟨⟨⟨(b i).i⟩, v, upper_ext (b i).upper (b i).below (by simp [e]), ObjectProperty.hom_ext _ e⟩, rfl⟩
  choose e k using iso
  obtain ⟨t, m, small⟩ := exists_low_cut σ (fun i => (a i).map (b i) (f i)) (η := fun _ => 16 * s.C ^ 5 * η) (fun _ => by positivity)
    fun i => Low.mass_lo_le st _ _ pos.le fun n m => (near i n (Finset.mem_Icc.2 m)).near
  refine ⟨fun i => σ.lo t (a i).A, fun i => (σ.loι t _).hom ≫ (a i).i, fun i n u => ?_, fun i u q => ?_⟩
  · obtain ⟨v, rfl⟩ := upper_lift (a n).upper ((σ.below_lo t (a i).A).mono (m.2.trans (by norm_num))) u
    obtain ⟨w, rfl⟩ := (σ.isTri t _).lift v ((σ.below_lo t _).perp (σ.above_hi t _) le_rfl _)
    exact ⟨w.hom, (Category.assoc ..).symm⟩
  · have := (σ.isTri t (b i).A).isIso_left.2 (Slicing.isZero_hi.2 (((low i).of_iso (e i).symm).mono (m.1.trans' (by norm_num))))
    have c : cone u ≅ cone (σ.loMap t ((a i).map (b i) (f i))) := coneCongr (.refl _) (asIso (σ.loι t (b i).A) ≪≫ e i) (by
      rw [Iso.trans_hom, asIso_hom, Slicing.loMap_ι_assoc]; exact ObjectProperty.hom_ext _ (by simp [k, q]))
    grw [size_polar, st.norm_le, σ.mass_iso c, small]; norm_num

theorem hasParts [Module ℝ G] [Algebra ℚ R] {A : Rich 𝔸} (am : IsAmple A h) (pos : 0 < η)
    (near : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, IsNearAt (f i) (x • h) (.ofReal η)) : HasParts f h (partCostConstant r * η) := by
  have top : 0 ≤ (hullScale r).b₁ := by unfold Scale.b₁; dsimp only [hullScale]; positivity
  have p := am.smul (x := ((hullScale r).b₁ + 1 : ℝ)⁻¹) (by positivity)
  obtain ⟨σ, st⟩ := (Grand.GradedComplexes.exists_standard r 0).choose_spec (hullScale r) le_rfl p.axes p.rich.regular R
  let F := Same.large 𝔸 R p.axes
  obtain ⟨O', j', lift, small⟩ := hasParts_standard (X := fun i => (switch p.axes).obj (X i)) (fun i => F.map (f i)) st pos fun i n m => by
    obtain ⟨(l : 0 ≤ n), u⟩ := Finset.mem_Icc.1 m
    obtain ⟨x, y, z⟩ := near i (n / ((hullScale r).b₁ + 1)) ⟨by positivity, (div_le_one (by positivity)).2 (by grw [u]; simp)⟩
    rw [show n • p.axes.h = (n / ((hullScale r).b₁ + 1) : ℝ) • h by rw [IsAmple.axes_h]; module]
    exact ⟨fun j l => (Same.homologyLength_large_obj ..).trans (x j l), fun j l => (Same.homologyLength_large_obj ..).trans (y j l), by
      rw [Same.hrank_large]; exact le_of_eq_of_le congr($(Same.homologyLength_large_obj ..) + $(Same.homologyLength_large_obj ..)) z⟩
  have e i := (switch (𝔸 := 𝔸) p.axes).objObjPreimageIso (O' i)
  choose j k using fun i => F.map_surjective (X := ((switch (𝔸 := 𝔸) p.axes).objPreimage (O' i)).obj) ((e i).hom.hom ≫ j' i)
  refine ⟨_, j, fun i n u => ?_, fun i u q => ?_⟩
  · obtain ⟨v, q⟩ := lift i n ((e i).inv.hom ≫ F.map u)
    exact ⟨F.preimage ((e i).hom.hom ≫ v ≫ (e n).inv.hom), F.map_injective (by rw [F.map_comp, F.map_preimage, k]; simp [q])⟩
  · have l := small i ((e i).inv ≫ (switch p.axes).map u) (by change _ ≫ F.map u.hom = _; rw [q, F.map_comp, k]; simp)
    rw [(isSize_size _).iso (coneCongr (f := (switch p.axes).map u) (e i) (.refl _) (by simp) ≪≫ coneMap ..), size_switch] at l
    have := cost_twist_constant_pos r ((hullScale r).b₁ + 1)
    grw [size_le (K := (hullScale r).b₁ + 1) (h := p.axes.h) p.nef ((Dom.refl am.nef).congr (smul_inv_smul₀ (by positivity) h).symm rfl), l, partCostConstant]
    exact le_of_eq (by ring)

end FormsAsCovers.Summit.Transport
