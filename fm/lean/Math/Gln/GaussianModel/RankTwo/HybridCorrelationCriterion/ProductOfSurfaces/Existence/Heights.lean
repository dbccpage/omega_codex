import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.Hulls

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' F' : SubField Ω'} {a : Fin 2 → ℝ} {D u ε : ℝ}

theorem even_of_skew {h : Height k F} {h' : Height k' F'} {N A N' A'} (x : (sys N A).Over k F) (y : (sys N' A').Over k' F') (r : exc N A = exc N' A')
    (same : ∀ s > 0, ∀ t > 0, skewHt s t (h.emb (N ⊓ A)) = skewHt s t (h'.emb (N' ⊓ A'))) (d : D ∈ Set.Ico 0 u) (e : ε ∈ Set.Ioc 0 1)
    (v : h.Even (sys N A) D (ε ^ 2 * u) (ε ^ 2)) : h'.Even (sys N' A') D (66 * ε * u) (10 * ε) := by
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  obtain ⟨n', a', p⟩ := Sys.over_sys.1 y
  refine (h'.even_sys n' a').2 (isEven_of_skew ((h.even_sys n a).1 v) (h.neutral n) (h'.neutral n') d.1 d.2 e.1 e.2 ?_ ?_ ?_)
  · rwa [PartialRankEmbedding.exc_apply_apply _ (h'.le n') a']
  · rwa [PartialRankEmbedding.exc_apply_apply _ (h'.le n') a', PartialRankEmbedding.exc_apply_apply _ (h.le n) a]
  · rwa [← PHom.map_inf _ (h'.le n') a', ← PHom.map_inf _ (h.le n) a]

def Lasts (V : Variety Ω (Fin 2)) (W : Fin 2 → Sys Ω) (a : Fin 2 → ℝ) (t η : ℝ) : Prop :=
  ∃ u, ∃ ε ∈ Set.Ioc 0 1, (∀ i, a i ∈ Set.Ico 0 u) ∧ 66 * ε * u ≤ t ∧ 10 * ε ≤ η ∧ Height.IsBox V.height W a (ε ^ 2 * u) (ε ^ 2)

theorem Lasts.isOver {V : Variety Ω (Fin 2)} {W t η} : Lasts V W a t η → (∏ i, W i).Over V.const V.field := fun ⟨_, _, _, _, _, _, b⟩ => .prod fun i _ => b.over i

theorem exists_lasts (p : ∀ i, 0 ≤ a i) (e : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] {V : Variety Ω (Fin 2)},
    ∀ c > 0, ∀ W, Height.IsBox V.height W (a · * c) (δ * c) δ → Lasts V W (a · * c) (ε * c) ε := by
  obtain ⟨u, u1, big⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_gt_atTop (a i))).exists
  obtain ⟨δ, d, d₁, d₂, d₃⟩ := Slopes.exists_small ((Slopes.small (ε := 1) id).and <| (Slopes.small (ε := ε) (66 * · * u)).and (Slopes.small (ε := ε) (10 * ·)))
  exact ⟨δ ^ 2, by positivity, fun c z W b => ⟨u * c, δ, ⟨d, d₁⟩, fun i => ⟨mul_nonneg (p i) z.le, mul_lt_mul_of_pos_right (big i) z⟩,
    by linear_combination c * d₂, d₃, b.mono (by linear_combination δ ^ 2 * c * u1) le_rfl⟩⟩

end

namespace Multi
variable (A : Multi) {B : Multi} {n : ℕ} {k F : SubField (MultiSurfaceFunctions n A.k)} {s t η : ℝ}

theorem _root_.RankTwoForms.Surf.IsChange.skew_map {E k : Lin} [Tensor E] [Tensor k] [Complete E] [Complete k] {S : Surf E} {T : Surf k} {f} {Y : (Fun E).Sub Unit}
    (h : S.IsChange T f) (i) (y : S.V.field Y) (s0 : 0 < s) (t0 : 0 < t) : skewHt s t ((T.V.height i).emb (Fun.map f Y)) = skewHt s t ((S.V.height i).emb Y) := by
  rw [← h.toChange_apply]; exact h.toChange.skew i y s0 t0

structure AreHeights (h : Fin n × Fin 2 → Height k F) : Prop where
  const_eq : k = (MultiSurfaceFunctions.const n A.k).range
  field_eq : F = A.field n
  skew {B : Multi} {f : A.Hom B} {j : Fin n} {σ} {Y : (MultiSurfaceFunctions n A.k).Sub Unit} {s t : ℝ} : IsSlice f j σ → ∀ i, A.field n Y → 0 < s → 0 < t →
    skewHt s t (((B.S j).V.height i).emb (σ Y)) = skewHt s t ((h (j, i)).emb Y)

theorem exists_heights (n) : ∃ h : _ → Height (MultiSurfaceFunctions.const n A.k).range (A.field n), A.AreHeights h := by
  let h (i : Fin n × Fin 2) := ((A.S i.1).map (A.toOthers i.1).emb).V.height i.2
  refine ⟨fun i => ⟨(h i).L, (h i).emb.comp (A.slice i.1) fun _ _ _ => (A.isSlice i.1).field, le_sup_left,
    fun c => (h i).neutral ((Surf.const_eq ((A.S i.1).map (A.toOthers i.1).emb)).ge ((A.isSlice i.1).others (SubField.sup_left c)))⟩, rfl, rfl, fun z i y p q => ?_⟩
  obtain ⟨g, e⟩ := z.exists_factor
  rw [e y]
  exact (g.change _).skew_map i ((A.isSlice _).field y) p q

namespace AreHeights
variable {A} {h : Fin n × Fin 2 → Height k F} (H : A.AreHeights h) {j : Fin n}
include H

theorem skew_value {Y : (Fun A.k).Sub Unit} (i) (y : (A.S j).V.field Y) (s0 : 0 < s) (t0 : 0 < t) :
    skewHt s t ((h (j, i)).emb (Fun.value A.k j Y)) = skewHt s t (((A.S j).V.height i).emb Y) := by
  rw [← H.skew (A.isSlice j) i (field_value y) s0 t0, (A.isSlice j).same y]
  exact ((A.toOthers j).change j).skew_map i y s0 t0

theorem even_others {X : Sys (MultiSurfaceFunctions n A.k)} {u ε : ℝ} (i) (x : X.Over (MultiSurfaceFunctions.const n A.k).range (A.others j)) (u0 : 0 < u) (e : ε ∈ Set.Ioc 0 1) :
    (h (j, i)).Even X 0 (66 * ε * u) (10 * ε) := by
  obtain ⟨N, C, rfl⟩ := X.exists_rep
  have y := x.mono le_rfl others_le_field
  obtain ⟨a, c, -⟩ := Sys.over_sys.1 (y.mono (k' := A.field n) le_sup_left le_rfl)
  let T := (A.S j).map (A.toOthers j).emb
  have o := x.mono (k' := A.others j) le_sup_left le_rfl |>.map (k' := T.V.const) (F' := T.V.const) ((A.slice j).restrict others_le_field) le_rfl
    (fun _ => T.const_eq ▸ (A.isSlice j).others) fun _ => T.const_eq ▸ (A.isSlice j).others
  replace o : (sys (A.slice j N) (A.slice j C)).Over T.V.const T.V.const := Sys.map_sys (A.slice j).toPPoint a c ▸ o
  obtain ⟨r, z⟩ := Surf.cls_const o
  have e0 := e.1
  obtain ⟨_, v⟩ := ((Varieties.Rational.even_zero r fun i => by rw [← r.cls_fst, z]; rfl).even i (min (ε ^ 2 * u) (ε ^ 2)) (by positivity)).exists
  simp only [Variety.family_unit, mul_one] at v
  exact even_of_skew (o.mono le_rfl T.V.le) (y.mono H.const_eq.ge H.field_eq.ge) (PartialRankEmbedding.exc_apply_apply _ a c)
    (fun s p t q => PHom.map_inf _ a c ▸ H.skew (A.isSlice j) i (Class.inf _ a c) p q) ⟨le_rfl, u0⟩ e (v.mono (min_le_left ..) (min_le_right ..))

theorem isBox {W : Fin n → Fin 2 → Sys (Fun A.k)} {a : Fin n → Fin 2 → ℝ} (b : ∀ j : Fin n, Lasts (A.S j).V (W j) (a j) t η) :
    Height.IsBox h (fun i => (Fun.value A.k i.1).sysMap (W i.1 i.2)) (fun i => a i.1 i.2) t η := by
  choose u ε e d l l' b using b
  have u0 j := (d j 0).1.trans_lt (d j 0).2
  have o {j : Fin n} {X} (x) := (over_value (j := j) (Y := X) x).mono H.const_eq.ge (image_le_field.trans H.field_eq.ge)
  have same {j : Fin n} {i X D} (x : X.Over (A.S j).V.const (A.S j).V.field) (d : D ∈ Set.Ico 0 (u j)) (v : ((A.S j).V.height i).Even X D (ε j ^ 2 * u j) (ε j ^ 2)) :
      (h (j, i)).Even ((Fun.value A.k j).sysMap X) D t η :=
    (even_of_skew (by rwa [X.sys_source]) (o x) ((Fun.value A.k j).excess_hom_eq ..).symm
      (fun s p t q => (H.skew_value i (Class.inf _ ((A.S j).V.le x.source) x.kernel) p q).symm.trans (by rw [Hom.map_inf]; rfl)) d (e j) (by rwa [X.sys_source])).mono (l j) (l' j)
  refine ⟨fun i => o ((b _).over _), fun i => same ((b _).over _) (d _ _) ((b _).same _), @fun ⟨j, i⟩ ⟨j', i'⟩ ne => ?_⟩
  obtain rfl | ne := eq_or_ne j j'
  · exact same ((b _).over _) ⟨le_rfl, u0 j⟩ ((b _).other (by simpa using ne))
  · exact (H.even_others i' ((over_value ((b j).over i)).mono le_rfl fun _ _ _ ⟨_, y, e⟩ => e ▸ others_value ne y) (u0 j) (e j)).mono (l j) (l' j)

end AreHeights

theorem _root_.RankTwoForms.Hybrid.MultiSurfaceFunctions.prod_prod {k : Lin} [Tensor k] (W : Fin n → Fin 2 → Sys (Fun k)) :
    ∏ i : Fin n × Fin 2, (Fun.value k i.1).sysMap (W i.1 i.2) = MultiSurfaceFunctions.prod fun j => ∏ i, W j i := by simp only [Fintype.prod_prod_type, MultiSurfaceFunctions.prod, map_prod]

end Multi
end RankTwoForms.Hybrid
