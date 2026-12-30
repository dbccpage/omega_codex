import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Set

variable {k k' K : Lin} [Tensor k] [Tensor k'] [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {e : SitedFieldEmbedding k' k} {R S T : Set Site}

structure Retraction (e : SitedFieldEmbedding k' k) (R : Set Site) extends PSpec (On Rᶜ : Class k) k' where
  countable : R.Countable
  map_perm {ι : Type} [Finite ι] {X : k.Sub ι} {g : Equiv.Perm Site} : On Rᶜ X → (∀ s ∈ R, g s = s) → toFun (perm g X) = perm g (toFun X)
  fixes {ι : Type} [Finite ι] {X : k'.Sub ι} : On Rᶜ X → toFun (e X) = X

instance : CoeFun (Retraction e R) fun _ => ∀ {ι : Type} [Finite ι], k.Sub ι → k'.Sub ι := ⟨fun s => @PSpec.toFun _ _ _ _ _ s.toPSpec⟩

namespace Retraction
variable (s : Retraction e R) {X : k.Sub ι} {A : k'.Sub Unit}

theorem off_perm {g : Equiv.Perm Site} (o : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : On Rᶜ (perm g X) := by
  simpa [image_compl_eq g.bijective, Site.image_of_fix f] using On.image o g

protected theorem on (r : On Rᶜ X) : On S X → On (S ∪ R) (s X) := fun ⟨T, l, c, h⟩ =>
  ⟨T ∪ R, union_subset_union_left _ l, c.union s.countable, fun g f => by rw [← s.map_perm r fun _ m => f _ (.inr m), h g fun _ m => f _ (.inl m)]⟩

theorem off (d : Disjoint T R) (r : On Rᶜ X) (x : On Tᶜ X) : On Tᶜ (s X) := On.mono (s.on r x) (union_subset le_rfl d.subset_compl_left)

theorem indep {Y : k'.Sub κ} (r : On Rᶜ X) (y : On Rᶜ Y) : Indep X (e Y) → Indep (s X) Y := fun ⟨_, a, b⟩ =>
  ⟨_, s.on r a, compl_union .. ▸ On.inter (e.on_iff.1 b) y⟩

theorem map_inf {X : k.Sub Unit} (r : On Rᶜ X) (a : On Rᶜ A) (i : Indep X (e A)) : s (X ⊓ e A) = s X ⊓ A := by
  rw [s.map_inf_of_rk r (e.on a), s.fixes a]
  rw [s.fixes a, i.rk_inf, (s.indep r a i).rk_inf, s.rk_eq r, e.rk_eq]

theorem map_sup {X : k.Sub Unit} (r : On Rᶜ X) (a : On Rᶜ A) (i : Indep X (e A)) : s (X ⊔ e A) = s X ⊔ A := by
  simpa only [s.fixes a] using (s.map_inf_iff r (e.on a)).1 (by rw [s.map_inf r a i, s.fixes a])

def move (g : Equiv.Perm Site) : Retraction e (g '' R) :=
  have o {L : Lin} [Sited L] {ι : Type} [Finite ι] {X : L.Sub ι} (h : On (g '' R)ᶜ X) : On Rᶜ (perm g⁻¹ X) := by
    rwa [← on_image_perm (g := g), perm_perm_inv, image_compl_eq g.bijective]
  { toFun X := perm g (s (perm g⁻¹ X))
    rk_eq x := by simp [s.rk_eq (o x)]
    le_comap x y l := (perm g).le_comap (s.le_comap (o x) (o y) ((perm g⁻¹).le_comap l))
    countable := s.countable.image _
    map_perm {_ _ X h} x f := by
      have := congrArg (perm g ·) (s.map_perm (g := g⁻¹ * h * g) (o x) fun s m => by simp [f _ ⟨s, m, rfl⟩])
      simpa only [perm_mul, perm_perm_inv] using this
    fixes x := by rw [← e.map_perm, s.fixes (o x), perm_perm_inv] }

theorem move_apply (g) : s.move g X = perm g (s (perm g⁻¹ X)) := rfl

variable {I : Type} (𝒰 : Ultrafilter I) {F F' : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (F' i)] [∀ i, Complete (F i)] [∀ i, Complete (F' i)]
  {σ : ∀ i, SitedFieldEmbedding (F' i) (F i)}

theorem exists_uprod (c : R.Countable) (s : ∀ i, Retraction (σ i) R) : ∃ d : Retraction (.uprod 𝒰 σ) R,
    ∀ {ι : Type} [Finite ι] {Y : ∀ i, (F i).Sub ι} [HasLim Y], (∀ i, On Rᶜ (Y i)) → HasLim (fun i => s i (Y i)) ∧ d (ulim 𝒰 Y) = ulim 𝒰 fun i => s i (Y i) := by
  have lim {ι : Type} [Finite ι] {Y : ∀ i, (F i).Sub ι} [h : HasLim Y] (y : ∀ i, On Rᶜ (Y i)) : HasLim fun i => s i (Y i) :=
    have ⟨_, t, o⟩ := h.out; .of_on (t.union c) fun i => (s i).on (y i) (o i)
  have (ι : Type) [Finite ι] (X : (FieldUltraproduct 𝒰 F).Sub ι) : ∃ Z, ∀ Y, HasLim Y → (∀ i, On Rᶜ (Y i)) → ulim 𝒰 Y = X → Z = ulim 𝒰 fun i => s i (Y i) := by
    by_cases e : ∃ Y, HasLim Y ∧ (∀ i, On Rᶜ (Y i)) ∧ ulim 𝒰 Y = X
    · obtain ⟨X, _, x, rfl⟩ := e
      refine ⟨ulim 𝒰 fun i => s i (X i), fun Y _ y e => ?_⟩
      have := lim x; have := lim y
      exact ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (s i).dist_le (x i) (y i)) (ultralimit_eq_iff.1 e.symm))
    · exact ⟨⊥, fun Y h y p => (e ⟨Y, h, y, p⟩).elim⟩
  choose d e using this
  replace e {ι : Type} [Finite ι] {Y} [h : HasLim Y] y := e ι _ Y h y rfl
  refine ⟨⟨⟨fun X => d _ X, fun p => ?_, fun {_ _ _ _ m _ _} p q l => ?_⟩, c, fun {_ _ _ g} p f => ?_, fun p => ?_⟩, fun y => ⟨lim y, e y⟩⟩ <;>
    obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on p
  · have := lim x
    rw [e x]; exact rk_ultralimit_eq (by simpa only [(s _).rk_eq (x _)] using tendsto_rk_ultralimit _ X)
  · obtain ⟨Y, _, y, rfl⟩ := exists_ultralimit_on q
    have := lim x; have := lim y
    rw [e x, e y]
    rw [← ultralimit_comap, ultralimit_le_iff] at l ⊢
    exact squeeze_zero (fun _ => exc_nonneg ..) (fun i => (excess_mono₃ le_rfl ((s i).comap_le m (y i))).trans ((s i).exc_value_le₂ (x i) (Class.comap _ (y i)))) l
  · have := lim x
    dsimp only; rw [← ultralimit_perm, e x, e fun i => off_perm (x i) f, ← ultralimit_perm]; simp only [(s _).map_perm (x _) f]
  · dsimp only; rw [SitedFieldEmbedding.uprod_ultralimit, e fun i => (σ i).on (x i)]; simp only [(s _).fixes (x _)]

variable [Complete k] [Complete k'] {Y : I → k.Sub ι} [HasLim Y]

@[irreducible] def upow : Retraction (e.upow 𝒰) R := (exists_uprod 𝒰 s.countable fun _ => s).choose

theorem hasLim (y : ∀ i, On Rᶜ (Y i)) : HasLim fun i => s (Y i) :=
  have ⟨_, t, o⟩ := ‹HasLim Y›.out; .of_on (t.union s.countable) fun i => s.on (y i) (o i)

theorem retractionUltrapower_ultralimit (y : ∀ i, On Rᶜ (Y i)) : s.upow 𝒰 (ulim 𝒰 Y) = ulim 𝒰 fun i => s (Y i) := by
  unfold upow; exact ((exists_uprod 𝒰 s.countable fun _ => s).choose_spec y).2

end Retraction

open GaussianFoundations.Nullstellensatz Shadow in
theorem shadowOver_le_comap [Complete k] [Complete k'] (e : SitedFieldEmbedding k' k) {f : Mat ι κ} {X Y} (l : X ≤ Lin.Sub.comap f Y) (t) :
    shadowOver e (.ind X) t ≤ (shadowOver e (.ind Y) t).comap f := by
  rw [← map_le_iff]
  refine ge_of_tendsto (GaussianFoundations.Flag.tendsto_lt _ t) (eventually_nhdsWithin_of_forall fun s (p : s < t) => ?_)
  have a := (isShadow_shadowOver e (lawSupportedIn_ind X)).max t (e.range_self (shadowOver e (.ind X) t ⊓ (shadowOver e (.ind Y) s).comap f))
  have b := (isShadow_shadowOver e (lawSupportedIn_ind Y)).max s (e.range_self ((shadowOver e (.ind X) t).map f ⊔ shadowOver e (.ind Y) s))
  rw [← e.le_iff, Hom.map_map]
  have v {ι : Type} [Finite ι] (y : GaussianFoundations.Flag (k'.Sub ι)) (t) : img e.toEmb y t = e (y t) := by simp
  simp only [Flag.meanOn_ind, v, Hom.map_inf, Hom.map_sup, Hom.map_map, Hom.map_comap] at a b
  generalize e (shadowOver e (.ind X) t) = A, e (shadowOver e (.ind Y) s) = B at *
  have m (Z : k.Sub ι) : exc (Z.map f) B = exc Z (B.comap f) := by
    have a := rk_exact f Z; have b := rk_exact f (Z ⊓ B.comap f)
    rw [show Z ⊓ B.comap f ⊓ Lin.Sub.ker f = Z ⊓ Lin.Sub.ker f by ext; simp +contextual, show (Z ⊓ B.comap f).map f = Z.map f ⊓ B by ext; simp; grind] at b
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
  have h := excess_mono₃ (le_inf (map_le_iff.2 (inf_le_left.trans l)) (map_mono f (inf_le_right (a := X) (b := A)))) (le_refl B)
  replace h := h.trans (excess_mono₃ (inf_le_inf_left Y (le_sup_left (b := B))) le_rfl)
  rw [m, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_assoc, inf_eq_right.2 (le_sup_right (b := B))] at h
  have := m A
  rw [excess_eq_rank_sub_rank_inf₂ A] at this
  exact le_sup_left.trans (eq_of_le_of_rk_le (le_sup_right (a := A.map f)) (le_of_mul_le_mul_left (by
    rw [exc] at this; linear_combination a + b + h + t * this) (sub_pos.2 p))).ge

open GaussianFoundations.Nullstellensatz Shadow in
theorem nonempty_retraction [Complete k] [Complete k'] [IsRich k'] (e : SitedFieldEmbedding k' k) (c : R.Countable) (big : R.Infinite) : Nonempty (Retraction e R) := by
  obtain ⟨u, v, i⟩ : ∃ u : Label k' ℝ, u.IsUniform ∧ u.In (On R) := by
    obtain ⟨u, T, v, -, t, -, i⟩ := (rich_top (Ω := k')).packings.exists_isUniform countable_empty
    obtain ⟨g, -, l⟩ := exists_perm_into countable_empty t big (by simp)
    exact ⟨_, v.image (perm g), fun V => On.mono (On.image (i V) g) (by simpa using l)⟩
  have int {ι : Type} [Finite ι] {Y : k.Sub ι} (o : On Rᶜ Y) :=
    u.hasIntegral_flag fun t => i.off (shadowOver_on e (lawSupportedIn_ind Y) ((Flag.isLat_class _).ind o) t)
  refine ⟨⟨fun Y => u.integral (shadowOver e (.ind Y)), fun o => ?_, fun o o' l => (int o).le ((int o').comap _) (shadowOver_le_comap e l)⟩, c,
    fun {_ _ X g} o f => ?_, fun {_ _ X} o => v.eq (int (e.on o)) (u.hasIntegral_on i o) fun t m => ?_⟩
  · rw [v.rk_eq_mean (int o) (lawSupportedIn_shadowOver e (lawSupportedIn_ind _)), mean_shadowOver e (lawSupportedIn_ind _), Flag.mean_ind]
  · have := (int o).copy g
    rw [show u.image (perm g) = u from Label.ext fun V _ => On.fixed (i V) f] at this
    refine v.eq (int (Retraction.off_perm o f)) this fun t _ => ?_
    simpa using DFunLike.congr_fun (shadowOver_perm e (lawSupportedIn_ind X) g) t
  · rw [IsShadow.shadowOver_eq e (E := .ind X) (by simpa [-SitedFieldEmbedding.range_apply] using ⟨(Flag.isLat_class _).ind (e.range_self X), by simp, by simp, by simp⟩)]
    simp [Flag.ind_apply, m.1, m.2.le]

section
variable {F : SubField k} (x : Maass.PPoint F K) (s : Retraction F.incl R) {X : k.Sub ι}

def _root_.Maass.PPoint.through : PSpec (On Rᶜ : Class k) K :=
  ⟨fun X => x.toPoint (s X), fun o => (x.toPoint.rk_eq _).trans (s.rk_eq o), fun a b l => x.toPoint.le_comap (s.le_comap a b l)⟩

theorem _root_.Maass.PPoint.through_apply : x.through s X = x.toPoint (s X) := rfl

theorem _root_.Maass.PPoint.through_eq (m : F X) (o : On Rᶜ X) : x.through s X = x X := by
  obtain ⟨X, rfl⟩ := F.exists_incl m
  rw [x.through_apply, s.fixes (F.incl.on_iff.1 o)]; rfl

theorem _root_.Maass.PPoint.through_on (o : On Rᶜ X) (h : On S X) : On (S ∪ R) (x.through s X) := x.toPoint.on (s.on o h)

theorem _root_.Maass.PPoint.through_perm {g : Equiv.Perm Site} (o : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : x.through s (perm g X) = perm g (x.through s X) := by
  rw [x.through_apply, s.map_perm o f, Galois.Point.map_perm]; rfl

end
end RankTwoForms
