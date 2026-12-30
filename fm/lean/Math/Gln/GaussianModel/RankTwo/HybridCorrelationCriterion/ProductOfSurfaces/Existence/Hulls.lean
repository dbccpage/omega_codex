import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.GenericFactor
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.Multiplicity
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.Main

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {n : ℕ} {Λ δ ε : ℝ}

abbrev MultiSurfaceFunctions.prod {k : Lin} [Tensor k] (X : Fin n → Sys (Fun k)) : Sys (MultiSurfaceFunctions n k) := ∏ j, (Fun.value k j).sysMap (X j)

theorem MultiSurfaceFunctions.prod_mul {k : Lin} [Tensor k] (X Y : Fin n → Sys (Fun k)) : prod X * prod Y = prod fun j => X j * Y j := by simp [prod, Finset.prod_mul_distrib]

namespace Multi
variable {A B : Multi} {j : Fin n} {X : Fin n → Sys (Fun A.k)} {Y : Sys (Fun A.k)}

theorem Hom.sys_prod (f : A.Hom B) (X : Fin n → Sys (Fun A.k)) : f.sys (MultiSurfaceFunctions.prod X) = MultiSurfaceFunctions.prod fun j => (Fun.map f.emb).sysMap (X j) :=
  (map_prod ..).trans (Finset.prod_congr rfl fun j _ => by obtain ⟨N, C, e⟩ := (X j).exists_rep; simp [← e])

theorem range_value {ι : Type} [Finite ι] {N : (Fun A.k).Sub ι} (c : (A.S j).V.const N) : (MultiSurfaceFunctions.const n A.k).range (Fun.value A.k j N) := by
  rw [Surf.const_eq] at c; obtain ⟨N, -, rfl⟩ := c; simp

theorem over_value (y : Y.Over (A.S j).V.const (A.S j).V.field) : ((Fun.value A.k j).sysMap Y).Over (MultiSurfaceFunctions.const n A.k).range ((A.S j).V.field.image (Fun.value A.k j)) :=
  Sys.over_sys.2 ⟨range_value y.source, ⟨_, y.kernel, rfl⟩, y.pos.trans_eq ((Fun.value A.k j).excess_hom_eq ..).symm⟩

theorem image_le_field : (A.S j).V.field.image (Fun.value A.k j) ≤ A.field n := fun _ _ _ ⟨_, y, e⟩ => e ▸ field_value y

theorem over_prod (x : ∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) : (MultiSurfaceFunctions.prod X).Over (MultiSurfaceFunctions.const n A.k).range (A.field n) :=
  .prod fun j _ => (over_value (x j)).mono le_rfl image_le_field

theorem hull_value (j : Fin n) (Y Λ) : ((Fun.value A.k j).sysMap Y).hull (MultiSurfaceFunctions.const n A.k).range Λ = Y.hull (A.S j).V.const Λ :=
  SitedFieldEmbedding.hull_sysMap _ (by simp [Surf.const_eq])

theorem prod_hull_le' {Λ : Fin n → ℝ} (x : ∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) (l : ∀ j, 0 ≤ Λ j) :
    ∏ j, (X j).hull (A.S j).V.const (Λ j) ≤ (MultiSurfaceFunctions.prod X).hull (MultiSurfaceFunctions.const n A.k).range (∏ j, Λ j) := by
  induction n with
  | zero => simp [MultiSurfaceFunctions.prod, Sys.hull_one]
  | succ n ih =>
    let F := (A.field n).image (MultiSurfaceFunctions.init n A.k)
    let G := (A.S n).V.field.image (Fun.value A.k (.last n))
    have r := (MultiSurfaceFunctions.const (n + 1) A.k).rich_range
    have f : (MultiSurfaceFunctions.const _ A.k).range ≤ F := (SitedFieldEmbedding.range_le _).2 fun _ _ N => ⟨_, field_const N, MultiSurfaceFunctions.init_const N⟩
    have g : (MultiSurfaceFunctions.const _ A.k).range ≤ G := (SitedFieldEmbedding.range_le _).2 fun _ _ N => ⟨_, Surf.const_le _ (SitedFieldEmbedding.range_self _ N), Fun.value_const _ N⟩
    have o : F ≤ A.others (.last n) := (SubField.gc _).l_le (field_le (by simp [others_const]) fun j _ _ _ y => by simpa using others_value j.castSucc_ne_last y)
    have a : KeepsHulls _ F G := ⟨r, isRich_of_le₂ f (o.trans others_le_field), f, by
      rintro _ _ Λ ⟨N, -, rfl⟩ ⟨Y, y, rfl⟩ l
      have s := A.isSlice (.last n)
      refine le_trans ?_ (unnormalisedHull_point_le (A.slice (.last n)).toPPoint (o.trans others_le_field) (fun _ k => s.others (o k)) (field_const N) (field_value (j := .last n) y) l)
      change _ ≤ rawHull _ Λ (A.slice _ _) (A.slice _ _)
      rw [s.const, s.same y, Fun.rawHull_map _ _ _ l, ← Fun.value_const (.last n)]
      exact unnormalisedHull_point_le ((Fun.value A.k _).toPartialFieldEmb ⊤).toPPoint le_top (by rintro _ ⟨K, -, rfl⟩; exact ⟨K, trivial, (Fun.value_const ..).symm⟩) trivial trivial l⟩
    have b : KeepsHulls _ G F := ⟨r, isRich_of_le₂ g (image_le_field (j := .last n)), g, by
      rintro _ _ Λ ⟨N, -, rfl⟩ ⟨Y, -, rfl⟩ l
      refine le_trans ?_ (unnormalisedHull_point_le (k' := (MultiSurfaceFunctions.const n _).range) ((MultiSurfaceFunctions.front n A.k).toPartialFieldEmb ⊤).toPPoint le_top
        (by rintro _ ⟨K, -, rfl⟩; exact ⟨K, trivial, (MultiSurfaceFunctions.curryLast_value_last K).symm⟩) trivial trivial l)
      change _ ≤ rawHull _ Λ (MultiSurfaceFunctions.front n A.k _) (MultiSurfaceFunctions.front n A.k _)
      rw [MultiSurfaceFunctions.curryLast_const, MultiSurfaceFunctions.curryLast_init, MultiSurfaceFunctions.rawHull_map _ _ _ l, ← MultiSurfaceFunctions.init_const]
      exact unnormalisedHull_point_le ((MultiSurfaceFunctions.init n A.k).toPartialFieldEmb ⊤).toPPoint le_top (by rintro _ ⟨K, -, rfl⟩; exact ⟨K, trivial, (MultiSurfaceFunctions.init_const K).symm⟩) trivial trivial l⟩
    have p := over_prod fun j : Fin n => x j.castSucc
    have h := a.hull_mul b (X := (MultiSurfaceFunctions.init n A.k).sysMap (MultiSurfaceFunctions.prod fun j => X j.castSucc))
      (Sys.over_sys.2 ⟨by obtain ⟨N, -, e⟩ := p.source; exact ⟨N, trivial, e ▸ (MultiSurfaceFunctions.init_const N).symm⟩, ⟨_, p.kernel, rfl⟩, p.pos.trans_eq ((MultiSurfaceFunctions.init n A.k).excess_hom_eq ..).symm⟩)
      (over_value (x (.last n))) (Finset.prod_nonneg (s := .univ) fun (j : Fin n) _ => l j.castSucc) (l (.last n))
    rw [hull_value, SitedFieldEmbedding.hull_sysMap (k := (MultiSurfaceFunctions.const n A.k).range) _ (by simp)] at h
    grw [← ih (fun j => x j.castSucc) fun j => l j.castSucc] at h
    exacts [by simpa [MultiSurfaceFunctions.prod, Fin.prod_univ_castSucc] using h, Sys.hull_nonneg (l _)]

theorem hull_prod_le {c : Fin n → ℝ} (x : ∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) (l : 0 ≤ Λ) (p : ∀ j, 0 < c j) (d : 0 < δ)
    (h : ∀ j, (X j).hull (A.S j).V.const (c j / δ) ≤ c j) : (MultiSurfaceFunctions.prod X).hull (MultiSurfaceFunctions.const n A.k).range (Λ * ∏ j, c j) ≤ (1 + n * δ * Λ) * ∏ j, c j := by
  simpa using hull_prod_le_prod (s := .univ) (fun j => (over_value (x j)).top) l p d fun j => (hull_value ..).trans_le (h j)

theorem Hom.exists_covers (f : A.Hom B) {X : Sys (MultiSurfaceFunctions n B.k)} (x : X.Over (MultiSurfaceFunctions.const n B.k).range (B.field n)) (e : 0 < ε) :
    ∃ Z : Fin n → Sys (Fun A.k), (∀ j, (Z j).Over (A.S j).V.const (A.S j).V.field) ∧ Sys.Covers (MultiSurfaceFunctions.const n B.k).range ε (f.sys (MultiSurfaceFunctions.prod Z)) X := by
  obtain ⟨N, Y, rfl⟩ := X.exists_rep
  obtain ⟨c, y, pos⟩ := Sys.over_sys.1 x
  obtain ⟨l, h, _, le, m⟩ := A.exists_flats n
  replace le : B.field n ≤ h.field f.emb := f.fieldOver_eq n ▸
    MultiSurfaceFunctions.fieldOver_le (fun _ _ => h.const) fun _ _ Y y ε e => (le y ε e).mono fun A ⟨C, p⟩ => ⟨f.emb C, by simpa using p.emb f.emb⟩
  obtain ⟨R, cR, oY⟩ := exists_on Y
  have d : 0 < exc N Y * ε / 8 := by positivity
  obtain ⟨P, ⟨-, Z, z, eq⟩, o, ⟨flat, i⟩, C, c₁, c₂⟩ := (m.and <| (h.off cR).and <| (h.eventually f.emb Y d).and (le y _ d)).exists
  have r := (MultiSurfaceFunctions.const n B.k).rich_range
  have r0 := sub_pos.2 flat.pos
  refine (exists_pow_covers (Z := Maass.sys ⊤ (MultiSurfaceFunctions.map n f.emb P)) r x.top (Sys.over_sys.2 ⟨Class.top _, trivial, by simpa using flat.pos⟩) e fun M m Λ l => ?_).elim fun m h =>
    ⟨(Z · ^ m), fun j => (z j).pow m, by simpa only [MultiSurfaceFunctions.prod, Hom.sys, map_pow, Finset.prod_pow, eq, SitedFieldEmbedding.sysMap_sys, Lax.map_top] using h⟩
  have a₀ := Slopes.unnormalizedHull_le_of_presents r m c (SitedFieldEmbedding.range_self _ C) oY ((MultiSurfaceFunctions.map n f.emb).on o) l (MultiSurfaceFunctions.map n f.emb P)
  have a₁ := flat.le C
  have a₂ := dist_eq_two_mul_excess (MultiSurfaceFunctions.const n B.k C ⊔ MultiSurfaceFunctions.map n f.emb P) (Y ⊔ MultiSurfaceFunctions.map n f.emb P)
  rw [Slopes.pow_unit, sup_comm] at c₁
  rw [exc, sup_assoc, sup_of_le_right (le_sup_right (a := Y)), ← exc, i.rk_sup] at a₂
  rw [exc.eq_1 (udiag _ _ C)] at a₁
  rw [Sys.rank_sys]
  rw [sup_comm (MultiSurfaceFunctions.map n f.emb P)] at a₀
  refine le_of_mul_le_mul_left ?_ r0
  linear_combination a₀ + Λ * (a₁ + a₂ + 2 * c₁ + (1 - rk (MultiSurfaceFunctions.map n f.emb P)) * c₂)

end Multi
end RankTwoForms.Hybrid
