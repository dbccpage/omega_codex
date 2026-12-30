import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.HybridLevel
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions
import Gln.GaussianModel.RankTwo.BaseChange.Values.Defs

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Surf Finset

variable {K L : Ground} {M : Lin} [Tensor M] {α : Type} [Fintype α] {T : α → Set Site} {Y : α → (Fun K.k).Sub Unit} {z : Centre K L}
  {ψ : Spot L.S.V.const L.S.V.field M} {q t u σ δ : ℝ} {J : ℕ} {F : SubField L.k} {X : L.k.Sub Unit} {A : (Fun K.k).Sub Unit}

theorem field_map (f : K.Hom L) (a : K.S.V.field A) : L.S.V.field (Fun.map f.emb A) := by
  obtain ⟨e, h⟩ := f.change
  simpa [h] using e.field a

theorem const_mem (X : L.k.Sub Unit) : L.S.V.const (Fun.const _ X) := L.S.const_eq ▸ SitedFieldEmbedding.range_self ..

variable (z ψ) in
def shareOf (A : (Fun K.k).Sub Unit) (X : L.k.Sub Unit) : ℝ := ψ.share (subsystemClassMk (Fun.const _ X) ⊤ (Fun.map z.emb A))

theorem over_const (f : K.Hom L) (a : K.S.V.field A) (p : rk A < 1) (X) : (subsystemClassMk (Fun.const _ X) ⊤ (Fun.map f.emb A)).Over L.S.V.const L.S.V.field :=
  SubsystemClass.over_subsystemClassMk.2 ⟨const_mem X, le_top, Class.top _, field_map f a, by simpa [exc]⟩

theorem shareOf_mul (a : K.S.V.field A) (p : rk A < 1) (o : On ψ.sitesᶜ A) (x : On ψ.sitesᶜ X) :
    exc (ψ (Fun.const _ X)) (ψ (Fun.map z.emb A)) = shareOf z ψ A X * (1 - rk A) := by
  rw [shareOf, ψ.share_subsys (over_const _ a p X) (SitedFieldEmbedding.on _ x) (Class.top _) (SitedFieldEmbedding.on _ o), top_inf_eq, ← ψ.const (const_mem X) (SitedFieldEmbedding.on _ x),
    show exc ⊤ (Fun.map z.emb A) = 1 - rk A by simp [exc], div_mul_cancel₀ _ (sub_pos.2 p).ne']

variable (z ψ T Y q t) in
structure Steady : Prop where
  one_lt : 1 < q
  disjoint : Pairwise fun i j => Disjoint (T i) (T j)
  countable (i) : (T i).Countable
  on (i) : On (T i) (Y i)
  field (i) : K.S.V.field (Y i)
  rk_le (i) : rk (Y i) ≤ 2 / 3
  le (i) : shareOf z ψ (Y i) (z.value (Y i)) + 3 / (q - 1) ≤ t

namespace Steady
variable (h : Steady T Y z ψ q t)
include h

theorem field_sup : K.S.V.field (univ.sup Y) := Class.finsetSup _ fun i _ => h.field i

theorem indep : Pairwise fun i j => Indep (Y i) (Y j) := fun i j n => On.indep (h.on i) (h.on j) (h.disjoint n)

theorem rk_lt (i) : rk (Y i) < 1 := by linarith [h.rk_le i]

theorem rk_sup : rk (univ.sup Y) < 1 := by
  rw [rk_finsetSup_indep (h.indep.set_pairwise _)]; exact sub_lt_self _ (prod_pos fun i _ => sub_pos.2 (h.rk_lt i))

theorem exists_copy (X : L.k.Sub Unit) : ∃ φ : Spot L.S.V.const L.S.V.field M, Steady T Y z φ q t ∧ (∀ i, Disjoint (T i) φ.sites) ∧ On φ.sitesᶜ (univ.sup Y) ∧
    On φ.sitesᶜ X ∧ shareOf z ψ (univ.sup Y) = shareOf z φ (univ.sup Y) := by
  obtain ⟨U, c, o⟩ := exists_on X
  obtain ⟨φ, d, -, e⟩ := ψ.exists_copy (c.union (Set.countable_iUnion h.countable))
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  exact ⟨φ, { h with le i := by rw [shareOf, e _ (over_const _ (h.field i) (h.rk_lt i) _)]; exact h.le i }, fun i => (d.2 i).symm,
    Class.finsetSup _ fun i _ => On.compl (h.on i) (d.2 i), On.compl o d.1, funext fun X => (e _ (over_const _ h.field_sup h.rk_sup X)).symm⟩

theorem transfer (d : ∀ i, Disjoint (T i) ψ.sites) (u0 : 0 < u) (j : 0 < J) (l : Fintype.card α * t ≤ J * δ) (x : F X) (o : On ψ.sitesᶜ X) {A A'}
    (e : s(A, A') = s(Fun.map z.emb (univ.sup Y), Fun.const _ (z.value (univ.sup Y)))) (c : ψ.cost u A (Fun.const _ X) ≤ σ * (1 - rk A)) :
    ∃ X, F X ∧ On ψ.sitesᶜ X ∧ ψ.cost (u * q ^ J) A' (Fun.const _ X) ≤ (σ + δ) * (1 - rk A') := by
  have le : F.image (Fun.const _) ≤ L.S.V.const := by rintro ι _ _ ⟨X, -, rfl⟩; exact L.S.const_eq ▸ SitedFieldEmbedding.range_self ..
  replace c := Spot.IsOffModuleSubsystem.coded (E := F.image (Fun.const _)) (J := J) ⟨⟨X, x, rfl⟩, L.S.V.le (const_mem X), SitedFieldEmbedding.on _ o⟩ u0 h.one_lt c
  suffices ψ.Coded (F.image (Fun.const _)) u q J A' (J * σ + Fintype.card α * t) by
    obtain ⟨_, ⟨⟨X, x, rfl⟩, -, o⟩, c⟩ := this.exists_isOffModuleSubsystem (t := σ + δ) u0 h.one_lt j (by linarith)
    exact ⟨X, x, (Fun.const _).on_iff.1 o, c⟩
  have y (i) := And.intro (field_map z.toHom (h.field i)) ((Fun.map z.emb).on (h.on i))
  have v (i) : On (T i) (z.value (Y i)) := z.value.toPPoint.on (h.field i) (h.on i)
  have y' (i) := And.intro (L.S.V.le (const_mem (z.value (Y i)))) ((Fun.const _).on (v i))
  have r (i) : rk (Fun.const _ (z.value (Y i))) = rk (Fun.map z.emb (Y i)) := by simpa using z.value.rk_eq (h.field i)
  have near (i) : exc (ψ (Fun.const _ (z.value (Y i)))) (ψ (Fun.map z.emb (Y i))) + (q - 1)⁻¹ ≤ t * (1 - rk (Fun.map z.emb (Y i))) := by
    have := sub_pos.2 (h.rk_lt i); have := sub_pos.2 h.one_lt
    rw [shareOf_mul (h.field i) (h.rk_lt i) (On.compl (h.on i) (d i).symm) (On.compl (v i) (d i).symm), (Fun.map z.emb).rk_eq]
    linear_combination (1 - rk (Y i)) * h.le i + 3 / (q - 1) * h.rk_le i
  rw [show z.value (univ.sup Y) = _ from z.value.toPPoint.map_finsetSup h.field h.indep _, Hom.map_finsetSup, Hom.map_finsetSup] at e
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
  · exact c.steps le u0 h.one_lt h.disjoint fun i => ⟨h.countable i, d i, y' i, y i, (r i).symm, (near i).trans_eq (by rw [← r i])⟩
  refine c.steps le u0 h.one_lt h.disjoint fun i => ⟨h.countable i, d i, y i, y' i, r i, le_of_eq_of_le ?_ (near i)⟩
  simp only [exc, PartialFieldEmb.toPPoint_apply]
  rw [sup_comm, Spot.rk_value (y i).1 (On.compl (y i).2 (d i).symm), Spot.rk_value (y' i).1 (On.compl (y' i).2 (d i).symm), r]

theorem exists_small (u0 : 0 < u) (j : 0 < J) (l : Fintype.card α * t ≤ J * δ) :
    ∃ X, z.value.range X ∧ 1 - rk X ≤ (u⁻¹ + δ) * (1 - rk (univ.sup Y)) * (u * q ^ J) ∧ shareOf z ψ (univ.sup Y) X ≤ u⁻¹ + δ := by
  obtain ⟨φ, h, d, o, -, e⟩ := h.exists_copy ⊤
  have a := h.field_sup; have q0 := one_pos.trans h.one_lt
  obtain ⟨X, x, ox, c⟩ := h.transfer (F := z.value.range) (σ := u⁻¹) (X := z.value (univ.sup Y)) d u0 j l ⟨_, a, rfl⟩ (z.value.toPPoint.on a o) Sym2.eq_swap
    (by simp [Spot.cost, div_eq_inv_mul])
  rw [Spot.cost, (Fun.map z.emb).rk_eq, (Fun.const _).rk_eq] at c
  refine ⟨X, x, (div_le_iff₀ (by positivity)).1 (le_of_add_le_of_nonneg_left c (exc_nonneg ..)), le_of_mul_le_mul_right ?_ (sub_pos.2 h.rk_sup)⟩
  rw [e, ← shareOf_mul a h.rk_sup o ox]
  exact le_of_add_le_of_nonneg_right c (div_nonneg (sub_nonneg.2 (rk_le_one _)) (by positivity))

theorem hull_le (u0 : 0 < u) (j : 0 < J) (l : Fintype.card α * t ≤ J * δ) (g : K.S.Generic z.emb F z.value) (x : F X)
    (r : 1 - rk X ≤ σ * (1 - rk (univ.sup Y)) * u) : (sys ⊤ (univ.sup Y)).hull K.S.V.const (u * q ^ J) ≤ (σ + shareOf z ψ (univ.sup Y) X + δ) * (u * q ^ J) := by
  obtain ⟨φ, h, d, o, ox, e⟩ := h.exists_copy X
  have a := h.field_sup; have q0 := one_pos.trans h.one_lt
  obtain ⟨C, c, oc, le⟩ := h.transfer (σ := σ + shareOf z φ (univ.sup Y) X) d u0 j l x ox rfl (by
    rw [Spot.cost, (Fun.map z.emb).rk_eq, (Fun.const _).rk_eq, shareOf_mul a h.rk_sup o ox]; linarith [(div_le_iff₀ u0).2 r])
  have p := sub_pos.2 h.rk_sup
  have v : 0 < u * q ^ J := by positivity
  rw [e]
  generalize u * q ^ J = Λ at v le ⊢
  generalize univ.sup Y = A at a o p le ⊢
  have val {X : L.k.Sub Unit} (o : On φ.sitesᶜ X) : φ (Fun.const _ X) = φ.base (Fun.const _ X) := φ.const (const_mem X) (SitedFieldEmbedding.on _ o)
  have : exc (φ (Fun.const _ C)) (φ (Fun.const _ (z.value A))) = exc (Fun.const _ C) (Fun.map z.emb A) := by
    rw [val oc, val (X := z.value A) (z.value.toPPoint.on a o), φ.base.exc_apply_apply (const_mem _) (const_mem _), (Fun.const _).excess_hom_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, g.rk_eq c a]; simp
  rw [Spot.cost, this, (Fun.const _).rk_eq, (Fun.const _).rk_eq, z.value.rk_eq a] at le
  obtain ⟨f, ef⟩ := z.change
  have b := f.rawHull (Class.top _) a v.le
  simp only [ef, SitedFieldEmbedding.toPartialFieldEmb_apply, Lax.map_top] at b
  rw [Sys.hull_sys, show exc ⊤ A = 1 - rk A by simp [exc], div_le_iff₀ p, ← b]
  grw [rawHull_le v.le (const_mem C), show exc ⊤ (Fun.const _ C) = 1 - rk C by simp [exc]]
  linear_combination Λ * le - (1 - rk C) * mul_inv_cancel₀ v.ne'

end Steady
end RankTwoForms.Balls
