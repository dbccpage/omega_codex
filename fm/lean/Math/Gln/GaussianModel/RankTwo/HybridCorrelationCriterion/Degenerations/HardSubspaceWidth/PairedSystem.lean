import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.SectionRatio
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.ProductMaps

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub Filter
variable {A₀ A : Multi} {n : ℕ} {u : ℕ → ℕ} {Y J : Type}

@[simps] def lift [NeZero n] (L : Ideals A₀ u n Y) (f : A₀.Hom A) : Ideals A u n Y where
  kernel i := MultiSurfaceFunctions.map n f.emb (L.kernel i)
  whole i := MultiSurfaceFunctions.map n f.emb (L.whole i)
  source y i := MultiSurfaceFunctions.map n f.emb (L.source y i)
  rational := by simpa using (f.arrow u n).rational L.rational
  const y i := by
    obtain ⟨X, -, e⟩ := A₀.var_const n ▸ L.const y i
    rw [A.var_const, ← e]; exact ⟨f.emb X, trivial, by simp⟩
  le y i := Lax.mono _ (L.le y i)
  generate y i := (Lax.mono _ (L.generate y i)).trans_eq (Hom.map_sup ..)
  sites := L.sites
  countable := L.countable
  «on» i := by simpa only [SitedFieldEmbedding.on_iff] using L.on i

@[simps] def move (L : Ideals A u n Y) (g : Equiv.Perm Site) (y : J → Y) : Ideals A u n J where
  kernel i := perm g (L.kernel i)
  whole i := perm g (L.whole i)
  source j i := perm g (L.source (y j) i)
  rational := by simpa using L.rational
  const _ _ := SubField.perm_mem _ g (L.const ..)
  le _ _ := Lax.mono _ (L.le _ _)
  generate _ _ := (Lax.mono _ (L.generate _ _)).trans_eq (Hom.map_sup ..)
  sites := g '' L.sites
  countable := L.countable.image g
  «on» i := ⟨On.image (L.on i).1 g, On.image (L.on i).2.1 g, fun _ => On.image ((L.on i).2.2 _) g⟩

theorem source_sup (L : Ideals A u n Y) (y i) : L.source y i ⊔ L.kernel i = L.whole i ⊔ L.kernel i :=
  (sup_le_sup_right (L.le y i) _).antisymm (sup_le (L.generate y i) le_sup_right)

theorem excess_source_eq_whole (L : Ideals A u n Y) (y i) : exc (L.source y i) (L.kernel i) = exc (L.whole i) (L.kernel i) := by simp only [exc, source_sup]

theorem rational_source (L : Ideals A u n Y) (y) : (A.scaled u n).Rational (L.sys y) :=
  (L.rational.of_share one_pos (.of_forall fun i => ⟨Sys.isSub_sys (L.const y i) (L.le y i) _, by simp [Ideals.sys, excess_source_eq_whole]⟩)).1

def pair (Z L : Ideals A u n Y) (y y' : Y) (i : ℕ) : Sys (MultiSurfaceFunctions n A.k) := sys (Z.source y i ⊓ L.source y' i ⊔ Z.source y' i ⊓ L.source y i) (Z.kernel i ⊔ L.kernel i)

variable {Z L : Ideals A u n Y} (d : Disjoint L.sites Z.sites) (y y' : Y)
include d

theorem rank_pair (i) : (pair Z L y y' i).rank = exc (Z.whole i) (Z.kernel i) * exc (L.whole i) (L.kernel i) := by
  have ⟨a, b, c⟩ := Z.on i; have ⟨a', b', c'⟩ := L.on i
  rw [pair, Sys.rank_sys]
  apply le_antisymm
  · rw [← excess_inf_sup_of_on_compl₂ b a (On.compl b' d.symm) (On.compl a' d.symm)]
    exact excess_mono₃ (sup_le (inf_le_inf (Z.le y i) (L.le y' i)) (inf_le_inf (Z.le y' i) (L.le y i))) le_rfl
  · rw [← excess_source_eq_whole Z y, ← excess_source_eq_whole L y', ← excess_inf_sup_of_on_compl₂ (c _) a (On.compl (c' _) d.symm) (On.compl a' d.symm)]
    exact excess_mono₃ le_sup_left le_rfl

theorem rational_pair : (A.scaled u n).Rational (pair Z L y y') := by
  refine ((Z.rational.mul L.rational).of_share one_pos (.of_forall fun i => ⟨?_, by simp [rank_pair d]⟩)).1
  rw [Pi.mul_apply, sys_mul_of_disjoint d.symm (Z.on i).2.1 (Z.on i).1 (L.on i).2.1 (L.on i).1]
  exact Sys.isSub_sys (Class.sup _ (Class.inf _ (Z.const ..) (L.const ..)) (Class.inf _ (Z.const ..) (L.const ..)))
    (sup_le (inf_le_inf (Z.le y i) (L.le y' i)) (inf_le_inf (Z.le y' i) (L.le y i))) _

theorem pair_move {g : Equiv.Perm Site} (d' : Disjoint (g '' L.sites) Z.sites) (i) : pair Z (move L g id) y y' i = pair Z L y y' i := by
  obtain ⟨f, l, z⟩ := Site.exists_glue₂ L.countable Z.countable g 1 d (by simpa)
  refine (sys_eq_iff.2 ⟨f, ?_⟩).symm
  simp only [Hom.map_sup, Hom.map_inf, On.congr (L.on i).1 l, On.congr ((L.on i).2.2 _) l, On.fixed (Z.on i).1 z, On.fixed ((Z.on i).2.2 _) z]
  exact ⟨rfl, rfl⟩

variable {y y'} in
theorem IsRatio.pairedSystem_le_excess_mul {S : Set Site} {g h : Equiv.Perm Site} {i φ} (r : IsRatio (A.var n).const (A.var n).field S (Z.source y i) (Z.source y' i) (Z.whole i) (Z.kernel i) φ)
    (sub : Z.sites ⊆ S) (d' : Disjoint (h '' L.sites) (g '' S)) (field : (A.var n).field (L.kernel i)) (o : (pair Z L y y' i).Over (A.var n).const (A.var n).field)
    (c : Cost (A.var n).const (A.var n).field) :
    c ((perm h (L.source y' i)).prod (perm h (L.source y i)) ⊓ (perm g φ.1.graph ⊔ .prod ⊥ (perm h (L.kernel i)))) ≤ exc (L.whole i) (L.kernel i) * c.sys (pair Z L y y' i) := by
  obtain ⟨h, rfl⟩ := mul_left_surjective g h
  rw [Equiv.Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff g.injective] at d'
  let M := move L h id
  have p := o.pos
  have e := rank_pair d y y' i
  rw [e] at p
  rw [← pair_move d y y' (d'.mono_right sub)] at o e ⊢
  obtain ⟨k, a, -⟩ := Sys.over_sys.1 o
  have z := pos_of_mul_pos_left p (exc_nonneg ..)
  have l := pos_of_mul_pos_right p z.le
  have := r.cost c (M.const y' i) (M.const y i) (On.compl ((M.on i).2.2 _) d'.symm) (On.compl ((M.on i).2.2 _) d'.symm) (On.compl (M.on i).1 d'.symm) (Class.inf _ (c.le k) a)
  rw [← c.map_perm g (Class.inf _ (c.le (Class.prod _ (M.const y' i) (M.const y i))) (Class.sup _ r.field (Class.prod _ (Class.bot _) (show (A.var n).field (M.kernel i) from SubField.perm_mem _ h field))))] at this
  rw [pair, c.sys_eq k a, (Sys.rank_sys ..).symm.trans e, mul_comm (exc (Z.whole i) _), ← mul_div_assoc, mul_div_mul_left _ _ l.ne', le_div_iff₀' z]
  simpa only [M, move_source, move_kernel, id, Hom.map_inf, Hom.map_sup, Lax.map_prod, Lax.map_bot, perm_mul] using this

end RankTwoForms.Hybrid.Narrow
