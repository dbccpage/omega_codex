import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TaylorOneVariable
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.StepFunctions
import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.DiagonalWeight
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {x : Point} {ψ φ : Set (Gd × Width)} {u : Gd} {z : Hs₂}
  {t t' : Width} {T T' : Finset Width} {Z Z' : Set LeafGroup} {α : Type*}

instance Cells.smul : SMul Gd (Cell 𝔾) := Cell.instSMulCarrier (G := 𝔾)
instance Cells.action : MulAction Gd (Cell 𝔾) := Cell.instMulActionCarrier (G := 𝔾)
instance Cells.coe : CoeTC (Cell 𝔾) (Set (Gd × Width)) := ⟨fun ψ => SetLike.coe ψ⟩

section
variable {L : Cuts K Hs₂ LeafGroup} {s : L.Fun}

theorem cellUnit_pos (L : Cuts K Hs₂ LeafGroup) : 0 < cellUnit L := div_pos (mul_pos L.unit_pos haarRatio_pos) (by positivity)

variable (L) in
abbrev pointIdeal (z : Hs₂) (t : Width) : L.Sub := L.boxIdeal (fun j y => gap (z j) (y j)) t

variable (L) in
def jetsOn (Z : Set LeafGroup) (z : Hs₂) (T : Finset Width) : L.End := L.only Z * L.app fun i => Lists.expand (Lists.staircaseJets m T i) z

namespace Cells
open SteinbergForms.Lam.Lists
theorem isProjection_stair (T) (z : Hs₂) : IsProjection (fun i : σ => expand (staircaseJets m T i) z) (mass 𝔾 T / m.factorial ^ 2) :=
  (isShape_stair 𝔾 T).isProjection z
theorem isOper_stair (T) (z : Hs₂) : IsOper fun i : σ => expand (staircaseJets m T i) z := (isProjection_stair T z).isOper

theorem expand_expand (A B) (z : Hs₂) (f) : expand A z (expand B z f) = expand (A ∩ B) z f := by
  ext y; rw [expand, taylor_expand]; simp [MvPowerSeries.coeff_monomial, expand]

theorem isAxis_point (z : Hs₂) (j) : (Slot.pi j).IsAxis (fun _ : Hs₂ => z j) fun y => gap (z j) (y j) := by
  refine ⟨(Coef.eventually_has (z j)).exists.imp fun _ => isFn_point, fun _ _ => rfl, fun _ => gap_le_one .., fun R => ?_⟩
  obtain ⟨R', r⟩ := exists_region (z j)
  refine (exists_gap_le (m := m) (R ⊔ R')).imp fun C h y k => ?_
  rw [Slot.pi_get, show ‖coord (y j) - coord (z j)‖₊ = ‖(z j).vec - (y j).vec‖₊ from eq_of_forall_ge_iff fun c => by
    rw [← nnnorm_neg, neg_sub]; simp [pi_nnnorm_le_iff, Fin.forall_fin_succ', Hs.coord_eq]]
  exact h _ (region_mono le_sup_right r) _ (region_mono le_sup_left (mem_region_pi.1 k j))

theorem only_mem_of_split {M : L.Sub} (h : MeasurableSet Z) (k : MeasurableSet Z') (a : L.only (Z ∩ Z') s ∈ M) (b : L.only (Z \ Z') s ∈ M) :
    L.only Z s ∈ M := by
  rw [← inter_union_sdiff Z Z', only_union (h.inter k) (h.diff k) disjoint_inf_sdiff]; exact add_mem a b
end Cells
open Cells SteinbergForms.Lam.Lists

theorem jetsOn_apply (Z z T) (s : L.Fun) : jetsOn L Z z T s = L.only Z (L.app (fun i => expand (staircaseJets m T i) z) s) := rfl

theorem Cells.poly_poly_outer {𝔪} (z : Fin 2 → Hs 𝔪) (a : Fin 2 → ℕ) {f : Fin 2 → Hs 𝔪 → Cl} (k : ∀ j, IsFn ⊥ (f j)) :
    (Slot.pi 1).poly (a 1) (fun _ => z 1) ((Slot.pi 0).poly (a 0) (fun _ => z 0) (outer f)) = expand (piJets fun j => lowJets _ (a j)) z (outer f) := by
  have l (j) {f : Fin 2 → Hs 𝔪 → Cl} (k : IsFn ⊥ (f j)) : (Slot.pi j).poly (a j) (fun _ => z j) (outer f) = outer (update f j (taylorPoly (a j) (z j) (f j))) := by
    obtain ⟨𝕜, l⟩ := (Coef.eventually_has (z j)).exists_forall_of_atTop
    rw [← onFactor_outer (P := fun _ : Fin 2 => Hs 𝔪) (a := j) (fun _ h => isLinear_taylorPoly (l _ h) (a j)) k]
    ext y; simp only [Slot.poly, onFactor, Slot.pi]
  rw [l 0 (k 0), l 1 (by simpa using k 1)]
  ext y; unfold outer; rw [expand_outer k]; simp [expand_low]

theorem Cells.along_along (z : Hs₂) (t : Width) :
    (Slot.pi 1).along L (fun _ => z 1) (t 1) * (Slot.pi 0).along L (fun _ => z 0) (t 0) = L.app fun i => expand (staircaseJets m {t} i) z := by
  have a (j) := (isAxis_point z j).isOper (σ := σ) (t j)
  have o := (a 1).comp (a 0)
  rw [Slot.along, Slot.along, ← Jets.app_comp (a 1) (a 0)]
  refine Jets.app_congr o (isOper_stair {t} z) ((o.ext_outer (isOper_stair {t} z) (.of_forall fun i f k => ?_)).mono fun _ h => h ⊥)
  rw [staircaseJets, Finset.singleton_biUnion]; exact poly_poly_outer z (fun j => expo (t j) i) k

theorem only_mem_pointIdeal (h : MeasurableSet Z) : L.only Z s ∈ pointIdeal L z t ↔ jetsOn L Z z {t} s = 0 := by
  have a := isAxis_point z
  have e := only_univ_cut h s
  rw [jetsOn_apply, only_app _ (isOper_stair ..), pointIdeal, boxIdeal, ← Finset.sup_univ_eq_iSup, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton,
    (a 0).mem_sup_iff (fun s l => (a 0).along_mem_vanishTo l (a 1).le_one (by simp) _) e, (a 1).mem_iff (by rw [(a 0).only_along, e]),
    ← Module.End.mul_apply, along_along]

theorem jetsOn_jetsOn (h : MeasurableSet Z) (k : MeasurableSet Z') (a : Z ⊆ Z') (b : ∀ t ∈ T, ∃ t' ∈ T', t ≤ t') (s) :
    jetsOn L Z z T (jetsOn L Z' z T' s) = jetsOn L Z z T s := by
  have o (T) := isOper_stair (σ := σ) T z
  simp only [jetsOn_apply]
  rw [← only_app _ (o T), only_only h k, inter_eq_left.2 a, ← Module.End.mul_apply (L.app _), ← Jets.app_comp (o T) (o T'),
    Jets.app_congr ((o T).comp (o T')) (o T)]
  choose! v b l using b
  filter_upwards [T.eventually_all.2 fun t h => eventually_all.2 fun j => scaledExponent_mono (σ := σ) (l t h j)] with i l f _
  rw [expand_expand, Finset.inter_eq_left.2 fun d h => let ⟨t, h, k⟩ := mem_staircaseJets.1 h; mem_staircaseJets.2 ⟨_, b t h, fun j => (k j).trans_le (l t h j)⟩]

theorem jetsOn_eq_zero (h : MeasurableSet Z) : jetsOn L Z z T s = 0 ↔ ∀ t ∈ T, L.only Z s ∈ pointIdeal L z t := by
  simp only [only_mem_pointIdeal h]
  refine ⟨fun e t k => by rw [← jetsOn_jetsOn (T' := T) h h le_rfl (by simpa using ⟨t, k, le_rfl⟩), e, map_zero], ?_⟩
  have o (T) := isOper_stair (σ := σ) T z
  simp only [jetsOn_apply, only_app _ (o _)]
  induction T using Finset.induction with
  | empty => simp [staircaseJets, show expand ∅ z = fun _ => 0 from rfl]
  | insert t T _ ih =>
    rw [Finset.forall_mem_insert]; rintro ⟨a, b⟩
    have e : L.app (fun i f => expand (staircaseJets m (insert t T) i) z f + expand (staircaseJets m {t} i) z (expand (staircaseJets m T i) z f)) =
        L.app fun i f => expand (staircaseJets m {t} i) z f + expand (staircaseJets m T i) z f := by
      congr 1; ext i f y
      rw [expand_expand, show staircaseJets m (insert t T) i = staircaseJets m {t} i ∪ staircaseJets m T i by ext; simp [mem_staircaseJets]]
      exact Finset.sum_union_inter
    rw [Jets.app_add (o _) ((o _).comp (o _)), Jets.app_add (o _) (o _), Jets.app_comp (o _) (o _)] at e
    simpa only [LinearMap.add_apply, Module.End.mul_apply, a, ih b, map_zero, add_zero] using LinearMap.congr_fun e (L.only Z s)

theorem comap_pointIdeal (h : MeasurableSet Z) (z t) : (pointIdeal L z t).comap (L.only Z) = LinearMap.ker (jetsOn L Z z {t}) :=
  Submodule.ext fun _ => only_mem_pointIdeal h

theorem mem_cellKer : s ∈ cellKer L x ψ ↔
    ∀ u z, u • x = point z → ∀ t Z, MeasurableSet Z → (∀ g ∈ Z, (onLeaf u g, t) ∈ ψ) → L.only Z s ∈ pointIdeal L z t := by
  simp only [cellKer, Submodule.mem_iInf, Submodule.mem_comap]

theorem cellKer_le (h : ∀ u t, Width.Pos t → (u, t) ∈ ψ → (u, t) ∈ φ) : cellKer L x φ ≤ cellKer L x ψ := fun s k => mem_cellKer.2 fun u z e t Z b l => by
  by_cases! p : ∀ j, 0 < t j
  · exact mem_cellKer.1 k u z e t Z b fun g a => h _ _ p (l g a)
  · exact p.elim fun j l => vanishTo_le_boxIdeal _ _ j (mem_vanishTo_of_nonpos l (only_univ_cut b s))

theorem cellKer_anti (h : ψ ⊆ φ) : cellKer L x φ ≤ cellKer L x ψ := cellKer_le fun _ _ _ k => h k

@[simp] theorem cellKer_empty (x) : cellKer L x ∅ = ⊤ := top_unique fun s _ => mem_cellKer.2 fun u z _ t Z _ l => by
  simp [eq_empty_of_forall_notMem (s := Z) l]

theorem cellKer_union (a : MeasurableSet ψ) (x φ) : cellKer L x (ψ ∪ φ) = cellKer L x ψ ⊓ cellKer L x φ := by
  refine le_antisymm (le_inf (cellKer_anti subset_union_left) (cellKer_anti subset_union_right)) fun s h => mem_cellKer.2 fun u z e t Z b l => ?_
  have c : MeasurableSet {g | (onLeaf u g, t) ∈ ψ} := a.preimage (by fun_prop)
  exact only_mem_of_split b c (mem_cellKer.1 h.1 u z e t _ (b.inter c) fun _ k => k.2)
    (mem_cellKer.1 h.2 u z e t _ (b.diff c) fun g k => (l g k.1).resolve_left k.2)

theorem cellKer_iUnion [Finite α] {ψ : α → Set (Gd × Width)} (a : ∀ k, MeasurableSet (ψ k)) (x) : cellKer L x (⋃ k, ψ k) = ⨅ k, cellKer L x (ψ k) := by
  rw [← biUnion_univ, ← iInf_univ]
  exact finite_univ.induction_on _ (by simp) fun _ _ h => by rw [biUnion_insert, iInf_insert, cellKer_union (a _), h]

theorem cellKer_smul (g : Gd) (x ψ) : cellKer L (g • x) ψ = cellKer L x {p | (p.1 * g⁻¹, p.2) ∈ ψ} := by
  ext; simp only [mem_cellKer]
  exact (Equiv.mulRight g).forall_congr fun u => by simp [mul_smul, onLeaf, mul_assoc]

theorem full_cellKer (x ψ) : SteinbergRankThree.Lam.Full (cellKer L x ψ) := by
  iterate 7 refine .iInf fun _ => ?_
  rw [comap_pointIdeal ‹_›]; exact .ker _
end

variable {L : Label K Hs₂ Γ LeafGroup} {j : Cocycle σ Hs₂ Γ} {s : L.Fun}

theorem act_mem_pointIdeal (h : s ∈ pointIdeal L.toCuts z t) (γ : Γ) : L.act j γ s ∈ pointIdeal L.toCuts (γ • z) t := by
  suffices pointIdeal L.toCuts z t ≤ (pointIdeal L.toCuts (γ • z) t).comap (L.act j γ) from this h
  refine iSup_le fun e => ?_
  rintro s ⟨τ, w, b⟩
  refine vanishTo_le_boxIdeal _ _ e ⟨_, w.translate j γ, Label.le_act b (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (gap_le_one ..) _))
    fun _ => .of_forall fun i g _ _ y _ => ?_⟩
  simp only [Cocycle.translate, mul_assoc]; rw [← gap_smul (unitMat γ.1 e) (z e)]; simp [smul_eq_unitMat]

theorem mem_cellKer_prod (h : s ∈ L.sections j) (e : u • x = point z) (o : MeasurableSet Z) (l : Z ⊆ L.window) :
    s ∈ cellKer L.toCuts x ((onLeaf u '' Z) ×ˢ Iic t) ↔ L.only Z s ∈ pointIdeal L.toCuts z t := by
  rw [mem_cellKer]
  refine ⟨fun k => k u z e t Z o fun g a => ⟨mem_image_of_mem _ a, le_refl t⟩, fun k v y f t' Z' o' b => ?_⟩
  obtain rfl | ⟨g', a⟩ := Z'.eq_empty_or_nonempty
  · simp
  obtain ⟨g, -, d : _ = onLeaf v g'⟩ := (b g' a).1
  obtain ⟨γ, rfl, rfl⟩ := place_eq_iff.1 (show place g z = place g' y by rw [← onLeaf_smul e, d, onLeaf_smul f])
  obtain rfl : v = toTranslationGroup γ * u := by simpa [onLeaf, smul_G, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm] using d
  have k := only_mem_boxIdeal o' (act_mem_pointIdeal (j := j) k γ)
  rw [Label.act_only_of_mem h γ o l, only_only o' (o.const_smul γ), inter_eq_left.2 fun g' a => ?_] at k
  · exact boxIdeal_anti (fun _ _ => gap_le_one ..) (b _ a).2 k
  obtain ⟨g, a, d⟩ := (b g' a).1
  exact ⟨g, a, (isOpenEmbedding_onLeaf _).injective (Eq.trans (by simp [onLeaf, smul_G, mul_assoc]) d)⟩

end SteinbergForms.Lam
