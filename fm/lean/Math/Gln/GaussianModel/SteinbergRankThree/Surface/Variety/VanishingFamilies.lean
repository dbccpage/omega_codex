import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T : Frame Ω G P} {E E' ζ : Profile G} {N A A' B Q : Ω.Sub Unit} {U : Level G} {c : ℝ}

instance [h : v.Pointed] : (S.generic.comap (Subtype.val (p := v.Rational))).NeBot := comap_neBot_iff_frequently.2 (by simpa using h.out)

def rationals [v.Pointed] : Ultrafilter {x // v.Rational x} := .of (S.generic.comap Subtype.val)

theorem tendsto_rationals [v.Pointed] : Tendsto Subtype.val v.rationals.toFilter S.generic := tendsto_iff_comap.2 (Ultrafilter.of_le _)

variable [IsRich Ω] [v.Pointed]

def Vanish (E : Profile G) (A : Ω.Sub Unit) (Y : {x // v.Rational x} → Ω.Sub Unit) : Prop :=
  ∃ B Z, v.Values B Z ∧ v.Vanishes E B A ∧ ∀ᶠ y in v.rationals, Y y ≤ Z y

variable {v} {Y Y' : {x // v.Rational x} → Ω.Sub Unit}

theorem vanish_const (c : v.const B) : v.Vanish E B fun _ => B :=
  ⟨_, _, v.values_const c, v.vanishes_of_le c (v.const_le c) le_rfl, .of_forall fun _ => le_rfl⟩

namespace Vanish

theorem mono (h : v.Vanish E' A Y') (e : E ≤ E') (l : A ≤ A') (a : v.field A') (y : ∀ᶠ y in v.rationals, Y y ≤ Y' y) : v.Vanish E A' Y :=
  let ⟨B, Z, b, h, z⟩ := h; ⟨B, Z, b, h.mono e le_rfl l a, EventuallyLE.trans y z⟩

theorem sup : v.Vanish E A Y → v.Vanish E A Y' → v.Vanish E A (Y ⊔ Y')
  | ⟨_, _, b, h, z⟩, ⟨_, _, b', h', z'⟩ => ⟨_, _, b.sup b', h.sup h', EventuallyLE.sup z z'⟩

theorem inf : v.Vanish E A Y → v.Vanish E A' Y → v.Vanish E (A ⊓ A') Y
  | ⟨_, _, b, h, z⟩, ⟨_, _, b', h', z'⟩ => ⟨_, _, b.inf b', h.inf h', (z.and z').mono fun _ => le_inf_iff.2⟩

theorem copy (g) : v.Vanish E A Y → v.Vanish E (perm g A) fun y => perm g (Y y)
  | ⟨_, _, b, h, z⟩ => ⟨_, _, b.copy g, h.perm g, z.mono fun _ l => (perm g).mono l⟩

theorem mul {R : Set Site} (r : R.Countable) (a : On R A) (a' : On Rᶜ A') (y' : ∀ y, On Rᶜ (Y' y)) [HasLim Y'] :
    v.Vanish E A Y → v.Vanish E' A' Y' → v.Vanish (E + E') (A ⊔ A') (Y ⊓ Y') := by
  rintro ⟨B, Z, b, h, z⟩ ⟨B', Z', b', h', z'⟩
  obtain ⟨V, c, o⟩ := HasLim.exists_on Y'
  obtain ⟨V', -, c', o'⟩ := On.exists_countable a'
  obtain ⟨g, W, fix, -, -, d, w⟩ := exists_perm_fresh ((c.union c').mono (Set.inter_subset_left (t := Rᶜ))) r B'
  have k := h'.perm g
  rw [On.fixed (On.inter (On.inr o') a') fix] at k
  refine ⟨_, _, b.inf (b'.copy g), h.mul k ⟨R, a, On.mono w (Set.union_subset Set.inter_subset_right d.subset_compl_left)⟩, ?_⟩
  filter_upwards [z, z'] with y z z'
  exact inf_le_inf z ((On.fixed (On.inter (On.inl (o y)) (y' y)) fix).ge.trans ((perm g).mono z'))

end Vanish

theorem exists_vanish (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (f : U.Fixes ζ.star) (i : tsupport ζ ⊆ interior S.nhd) (l : ζ.area < c) :
    ∃ ρ, ∀ s > 0, ∀ T ∈ v.frames, ρ * s ≤ T.width → ∃ E : Profile G, E.area ≤ c * s ^ 2 ∧
      ∀ᶠ α in U.thin, v.Vanish (s • ζ) (T.K v.pt α) (T.K · E) := by
  obtain ⟨φ, x, inside, sm, -, area⟩ := f.exists_outside (V := (interior S.nhd)⁻¹)
    (isOpen_interior.inv.mem_nhdsSet.2 (by simpa [tsupport_star_eq])) (sub_pos.2 l)
  obtain ⟨δ, d, inside⟩ := inside_iff.1 inside.star
  refine ⟨S.bound * φ.peak, fun s p T m w => ⟨s • φ.star, ?_, ?_⟩⟩
  · rw [area_smul, max_eq_left p.le, mul_comm]; gcongr; simpa using area
  have e : S.Fits T (s • φ.star) := ⟨v.subset m, (tsupport_smul_subset ..).trans ((tsupport_star_eq φ).le.trans
    ((Set.inv_subset.2 sm).trans interior_subset)), le_of_eq_of_le (by simp [p.le]; ring) w⟩
  have fix : U.Fixes (s • φ.star).star := by convert x.smul s using 1; ext; simp
  have i : (s • ζ).Inside (s • φ.star) := inside_iff.2 ⟨s * δ, by positivity, fun g => by simpa [p, p.le, ← mul_add] using inside g⟩
  filter_upwards [fix.margin_left i, S.level_fits u (v.subset m)] with α i f
  exact ⟨_, _, v.values_K m _, v.vanishes_K m e f i, .of_forall fun _ => le_rfl⟩

theorem le_excess_of_vanishing_family (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (f : U.Fixes E.star) (m : T ∈ v.frames) (e : S.Fits T E) (l : c < E.area) :
    ∀ᶠ α in U.thin, ∀ Q A Y (b : ℝ), v.const Q → On T.sitesᶜ Q → v.Vanish E A Y → (∀ᶠ y in v.rationals, exc (T.space ⊓ Q) (Y y) ≤ b) →
      (T.unit * c * rk Q - b) * α.area ≤ E.area * exc A (T.K v.pt α) := by
  obtain ⟨δ, d, area⟩ := E.exists_lower_area (sub_pos.2 l)
  have fits := S.level_fits u (v.subset m)
  filter_upwards [fits, U.tendsto_star.eventually (fits.and (f.margin_left (E.inside_lower d)))]
  rintro α f ⟨f', i⟩ Q A Y b q o ⟨B, Z, val, h, z⟩ le
  have cost : exc (T.space ⊓ Q) B ≤ b := le_of_tendsto ((v.tendsto_excess₂ (v.values_const (v.const.inf (v.const_space m) q)) val).comp
    v.tendsto_rationals) ((z.and le).mono fun _ h => (excess_mono₃ le_rfl h.1).trans h.2)
  refine le_trans ?_ ((h.mono le_rfl (inf_le_right (a := T.space ⊓ Q)) le_rfl h.field).excess_kernel_le_of_vanishes m (e.lower δ)
    (inf_le_left.trans inf_le_left) f f' i e.small)
  have jets := excess_inf_sup_of_on_compl₂ T.on_space (T.on_K v.pt (E.lower δ)) o (Class.bot _)
  rw [sup_bot_eq, excess_bot₂, S.exc_K (e.lower δ)] at jets
  have tri := excess_triangle₄ (T.space ⊓ Q) (T.space ⊓ Q ⊓ B) (T.K v.pt (E.lower δ))
  rw [excess_eq_rank_sub_rank_inf₂ _ (_ ⊓ B), inf_left_idem, ← excess_eq_rank_sub_rank_inf₂] at tri
  have : T.unit * c * rk Q ≤ T.unit * (E.lower δ).area * rk Q := by have := T.unit_pos; gcongr; exacts [rk_nonneg _, by linarith]
  exact mul_le_mul_of_nonneg_right (by linarith) α.area_nonneg

end SteinbergRankThree.Surface.Var
