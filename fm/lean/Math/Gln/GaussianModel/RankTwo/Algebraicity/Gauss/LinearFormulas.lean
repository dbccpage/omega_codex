import Gln.GaussianModel.RankTwo.BaseChange.Values.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {E k : Lin} [Tensor E] [Tensor k] [Complete k] {ι κ : Type} [Finite ι] [Finite κ] {ε Λ : ℝ} {U : Set Site}

def load (T : Sys (Fun k)) (Λ : ℝ) (Y : (Fun k).Sub Unit) : ℝ := (1 - rk Y) * (T * sys ⊤ Y).hull (Fun.const k).range Λ

theorem load_sys {N : k.Sub Unit} {A Y : (Fun k).Sub Unit} (n : On U N) (a : On U A) (y : On Uᶜ Y) (l : 0 ≤ Λ) :
    load (sys (Fun.const k N) A) Λ Y = rawHull (Fun.const k).range Λ (Fun.const k N) (A ⊔ Y) / exc (Fun.const k N) A := by
  have n := (Fun.const k).on n
  have e := excess_inf_sup_of_on_compl₂ n a (Class.top _) y
  rw [load, sys_mul n a (Class.top _) y, Sys.hull_sys, e, inf_top_eq, excess_of_ge₂ le_top]
  simp only [inf_top_eq, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at e ⊢
  obtain z | z := eq_or_ne (1 - rk Y) 0
  · simp [unnormalisedHull_eq_zero ((Fun.const k).range_self N) l (excess_eq_zero₂.1 (by rw [e, z, mul_zero]))]
  · field_simp

variable [Complete E] (S : Surf E) (f : SitedFieldEmbedding E k)

def formulas : Class (Fun k) where
  Mem Y := ∃ (κ : Type) (_ : Finite κ) (b : k.Sub κ) (R g : _), S.V.field R ∧ (Fun.const k b ⊓ Fun.map f R).map g = Y
  top {ι} _ := ⟨ι, ‹_›, ⊤, ⊤, 1, Class.top _, by simp⟩
  inf := by
    rintro _ _ _ _ ⟨_, _, b, R, g, r, rfl⟩ ⟨_, _, b', R', g', r', rfl⟩
    refine ⟨_, inferInstance, b.prod b' ⊓ ker (g'.comp .snd - g.comp .fst), R.prod R', g.comp .fst, Class.prod _ r r', ?_⟩
    simp only [Hom.map_inf, Lax.map_prod, Hom.map_comap, Lax.map_bot]
    ext; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨_, ⟨⟨b, e⟩, r⟩, h⟩ => ⟨⟨_, ⟨b.1, r.1⟩, h⟩, _, ⟨b.2, r.2⟩, e.trans h⟩,
      fun ⟨⟨x, p, h⟩, y, q, e⟩ => ⟨Sum.elim x y, ⟨⟨⟨p.1, q.1⟩, e.trans h.symm⟩, p.2, q.2⟩, h⟩⟩
  map := by rintro _ _ _ _ p _ ⟨_, _, b, R, g, r, rfl⟩; exact ⟨_, ‹_›, b, R, _, r, (map_map ..).symm⟩
  comap := by
    rintro _ _ _ _ p _ ⟨_, _, b, R, g, r, rfl⟩
    refine ⟨_, inferInstance, b.comap .snd ⊓ ker (g.comp .snd - p.comp .fst), R.comap .snd, .fst, Class.comap _ r, ?_⟩
    simp only [Hom.map_inf, Hom.map_comap, Lax.map_bot]
    ext x; simp only [mem_map, mem_inf, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨_, ⟨⟨b, e⟩, r⟩, h⟩ => ⟨_, ⟨b, r⟩, h ▸ e⟩, fun ⟨y, q, e⟩ => ⟨Sum.elim x y, ⟨⟨q.1, e⟩, q.2⟩, rfl⟩⟩

variable {S f}

theorem exists_formula {Y : (Fun k).Sub ι} (y : S.fieldOver f Y) (e : 0 < ε) :
    ∃ (n : ℕ) (b : k.Sub (Fin n)) (R g : _), S.V.field R ∧ dist Y ((Fun.const k b ⊓ Fun.map f R).map g) ≤ ε := by
  let F : SubField (Fun k) := {
    Mem Y := Y ∈ closure {X | formulas S f X}
    top := subset_closure (formulas S f).top
    inf x y := map_mem_closure₂ continuous_inf x y fun _ a _ b => (formulas S f).inf a b
    map x := map_mem_closure (continuous_map _) x fun _ h => (formulas S f).map h
    comap x := map_mem_closure (continuous_comap _) x fun _ h => (formulas S f).comap h
    closed ι _ := isClosed_closure (s := {X : (Fun k).Sub ι | formulas S f X})
    perm_mem π _ x := map_mem_closure (perm π).continuous x <| by
      rintro _ ⟨_, _, b, R, g, r, rfl⟩
      exact ⟨_, ‹_›, perm π b, perm π R, g, S.V.field.perm_mem π r, by simp only [Hom.map_map, Hom.map_inf, SitedFieldEmbedding.map_perm]⟩ }
  have : F Y := Surf.fieldOver_le S (F := F) (fun ι _ X => subset_closure ⟨ι, ‹_›, X, ⊤, 1, Class.top _, by simp⟩) (fun ι _ R r => subset_closure ⟨ι, ‹_›, ⊤, R, 1, r, by simp⟩) y
  obtain ⟨_, ⟨κ, _, b, R, g, r, rfl⟩, d⟩ := Metric.mem_closure_iff.1 this ε e
  let q := Finite.equivFin κ
  refine ⟨_, b.reindex q, R.reindex q, g.comp (.pull q), Class.reindex _ r, d.le.trans_eq' (congrArg _ ?_)⟩
  rw [Lax.map_reindex, Lax.map_reindex, ← reindex_inf, reindex_eq_map]
  ext; simp

end RankTwoForms.Algebraicity₂.Gauss
