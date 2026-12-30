import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.Generic
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.Proportional
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree.Constants Filter Topology
variable {L Ω Ω' k K : Lin} [World L] [Tensor Ω] [Tensor Ω'] [Tensor k] [Complete k] [Tensor K] {Z : GaussianFoundations.Flow}
  {Θ : GaussianFoundations.Integers.Theta L} {N : GaussianFoundations.Integers.Cover Θ Z} {ι κ : Type} [Finite ι] [Finite κ] {A : L.Sub ι} (𝓔 : Enlargement N k K)

namespace Valuations

def Kernels.images (P : Kernels K) : Class K :=
  let M {ι : Type} [Finite ι] (B : K.Sub ι) := ∃ (κ : Type) (_ : Finite κ) (X : K.Sub κ) (f : Mat κ ι), P.Mem X ∧ X.map f = B
  have top {ι : Type} [Finite ι] : M (⊤ : K.Sub ι) := ⟨_, _, _, 1, P.comap (0 : Mat ι ι) P.bot, by ext; simp⟩
  have inf {ι κ : Type} [Finite ι] [Finite κ] (h : Mat ι κ) {B C} : M B → M C → M (B ⊓ C.comap h) := by
    rintro ⟨_, _, X, f, x, rfl⟩ ⟨_, _, Y, g, y, rfl⟩
    refine ⟨_, _, X.prod Y ⊓ Lin.Sub.ker ((h.comp f).comp .fst - g.comp .snd), f.comp .fst, P.inf (P.inf (P.comap _ x) (P.comap _ y)) (P.comap _ P.bot), ?_⟩
    rw [← Lin.Sub.map_map, ← Lin.Sub.map_inf_comap]; congr 1
    ext u; rw [Lin.Sub.mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero, and_assoc, eq_comm (a := h.app _)]
  ⟨M, top, fun a b => by simpa using inf 1 a b, fun {_ _ _ _ g _} ⟨_, _, X, f, x, e⟩ => ⟨_, _, X, g.comp f, x, by rw [← e, Lin.Sub.map_map]⟩,
    fun {_ _ _ _ f _} a => by simpa using inf f top a⟩

def kernels : Kernels K where
  Mem B := ∃ A Y, N.field A ∧ 𝓔.old A ⊓ 𝓔.const Y = B
  bot := ⟨⊤, ⊥, by simp⟩
  inf := by rintro _ _ _ _ ⟨A, X, a, rfl⟩ ⟨B, Y, b, rfl⟩; exact ⟨_, X ⊓ Y, N.field.inf a b, by rw [𝓔.old.map_inf a b, Hom.map_inf, inf_inf_inf_comm]⟩
  comap f := by rintro _ ⟨A, X, a, rfl⟩; exact ⟨A.comap f, X.comap f, N.field.comap a, by simp [a, Lin.Sub.comap_inf]⟩
  perm g := by rintro _ ⟨A, X, a, rfl⟩; exact ⟨_, perm g X, N.field.perm_mem g a, by simp [𝓔.old.map_perm g a]⟩

theorem induction {p : K.Sub ι → Prop} (c : IsClosed {B | p B})
    (h : ∀ (κ : Type) [Finite κ] (A : L.Sub κ) Y f, N.field A → p ((𝓔.old A ⊓ 𝓔.const Y).map f)) (B) : p B := by
  have m : (⨆ b, cond b 𝓔.const.range 𝓔.old.range) B := by rw [← sup_eq_iSup, 𝓔.generate]; trivial
  rw [SubField.iSup_toClass] at m
  refine Class.closure_induction (Class.closure_mono (Q := (kernels 𝓔).images) (iSup_le ?_) m) c ?_
  · rintro (_ | _) _ _ _ ⟨X, x, rfl⟩
    exacts [⟨_, _, _, 1, ⟨X, ⊤, x, rfl⟩, by simp⟩, ⟨_, _, _, 1, ⟨⊤, X, Class.top _, rfl⟩, by simp⟩]
  · rintro _ ⟨_, _, _, f, ⟨A, Y, a, rfl⟩, rfl⟩; exact h _ A Y f a

theorem rk_map_le (y : Galois.Point K Ω) (const : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) Y, rk (Y.map f) ≤ rk ((y (𝓔.const Y)).map f))
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄ Y, N.field A → exc (𝓔.old A) (𝓔.const Y) ≤ exc (y (𝓔.old A)) (y (𝓔.const Y))) (g : Mat ι κ) :
    ∀ B, rk (B.map g) ≤ rk ((y B).map g) := induction 𝓔 (isClosed_le (by fun_prop) (by fun_prop)) fun μ _ A Y f a => by
  grw [← y.map_le _ f, Lin.Sub.map_map, Lin.Sub.map_map]
  generalize g.comp f = f
  have e : y (𝓔.const (Y ⊓ Lin.Sub.ker f)) = y (𝓔.const Y) ⊓ Lin.Sub.ker f := y.eq_of_le (by simpa using y.inf_ker_le f (𝓔.const Y)) (by
    linarith [rk_exact f Y, rk_exact f (y (𝓔.const Y)), const f Y, y.rk_eq (𝓔.const Y), 𝓔.const.rk_eq Y, 𝓔.const.rk_eq (Y ⊓ Lin.Sub.ker f)])
  have := h (Y ⊓ Lin.Sub.ker f) a
  rw [e] at this
  simp only [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, Hom.map_inf, Hom.map_comap, Lax.map_bot, ← inf_assoc] at this
  linarith [rk_exact f (𝓔.old A ⊓ 𝓔.const Y), rk_exact f (y (𝓔.old A ⊓ 𝓔.const Y)), y.rk_eq (𝓔.old A ⊓ 𝓔.const Y),
    rk_mono (inf_le_inf_right (Lin.Sub.ker f) (y.inf_le (𝓔.old A) (𝓔.const Y)))]

variable [GaussianFoundations.Integers.Large L] {ξ : PartialFieldEmb N.field k}

section
variable {𝓔} {y : Galois.Point K Ω} {y' : Galois.Point K Ω'} {j : SitedFieldEmbedding k Ω} {j' : SitedFieldEmbedding k Ω'} (e : y.Over 𝓔.const j) (e' : y'.Over 𝓔.const j')
  (h : ∀ ⦃X : L.Sub Unit⦄, N.field X → y (𝓔.old X) = j (ξ X)) (h' : ∀ ⦃X : L.Sub Unit⦄, N.field X → y' (𝓔.old X) = j' (ξ X))
include e h

theorem Cell.abs_excess_inf_sub_le₂ {S ε} {X : L.Sub Unit} {Y U : k.Sub Unit} (c : Cell N S X ε) (x : N.field X) (o : On S X) (a : On S Y) (b : On S U) :
    |exc (y (𝓔.old X ⊓ 𝓔.const Y)) (j U) * (1 - rk c.K) - exc (ξ c.Γ ⊓ Y ⊔ ξ c.K) (U ⊔ ξ c.K)| ≤ 4 * ε * (1 - rk c.K) := by
  have g : ξ c.Γ = 𝓔.base c.Γ := j.eq_iff.1 (by rw [← h (N.act.constants_le c.neutral), 𝓔.eq_const_base c.neutral, e.eq])
  have on : On S (𝓔.old X ⊓ 𝓔.const Y) := Class.inf _ (𝓔.old.toPPoint.on x o) (𝓔.const.on a)
  have off : On Sᶜ (j (ξ c.K)) := j.on (ξ.toPPoint.on c.mem c.off)
  have up := (y.excess_spec_le ..).trans (c.excess_sections_inf_le 𝓔.old x o (𝓔.const.on a))
  rw [y.map_sup_of_indep (Q' := 𝓔.old c.K) (On.indep_compl on (𝓔.old.toPPoint.on c.mem c.off)), h c.mem, 𝓔.eq_const_base c.neutral, ← Hom.map_inf, e.eq, ← g] at up
  have large := mul_le_mul_of_nonneg_left (g ▸ c.rk_inf_le 𝓔 x o a) c.pos.le
  have low := c.mul_rank_le_excess_sections ξ a
  rw [← y.rk_eq (𝓔.old X ⊓ _)] at large
  rw [← j.excess_hom_eq] at low; rw [← j.excess_hom_eq (_ ⊔ _), Hom.map_sup, Hom.map_sup]
  have u := excess_sup_sup_eq_mul_one_sub_rank (y.on on) (j.on b) off; have v := excess_sup_sup_eq_mul_one_sub_rank (y.on on) (Class.bot _) off
  simp only [Emb.rk_eq, ξ.rk_eq c.mem, bot_sup_eq, excess_bot₂] at u v
  have := mul_pos (c.pos.trans_le c.small) c.pos
  generalize y (𝓔.old X ⊓ 𝓔.const Y) = B, j (ξ c.K) = T, j (ξ c.Γ ⊓ Y) = C at up low large u v ⊢
  replace up := (excess_sup_right_le _ _ T).trans up
  rw [sup_right_idem] at up; rw [exc] at low; rw [exc, sup_right_idem] at v
  rw [abs_le]; constructor <;>
    linarith [excess_swap₂ (C ⊔ T) (B ⊔ T), excess_triangle₄ (C ⊔ T) (B ⊔ T) (j U ⊔ T), excess_triangle₄ (B ⊔ T) (C ⊔ T) (j U ⊔ T)]

theorem excess_pack_eq_div_card₂ {S} {Ψ : k.Sub (ι ⊕ Unit)} (p : IsPacking Ψ) (o : On Sᶜ Ψ) {B U} (b : On S B) (u : On S U) :
    exc (y (pack (𝓔.const Ψ) B)) (j (pack Ψ U)) = exc (y B) (j U) / Nat.card ι := by
  obtain ⟨σ, s⟩ := e.toPPoint.exists_extends
  have := s.map_pack (𝓔.const.range_self Ψ) (p.hom _) trivial (On.indep_compl b (𝓔.const.on o))
  rw [← s.eq (𝓔.const.range_self Ψ), Point.toPPoint_apply, Point.toPPoint_apply, Point.toPPoint_apply, e.eq] at this
  rw [this, Hom.map_pack, (p.hom _).excess_pack_eq_div_card (On.indep_compl (y.on b) (j.on o)) (On.indep_compl (j.on u) (j.on o))]

include e' h' in
theorem excess_inf_value_le (a : N.field A) (Y U : k.Sub ι) : exc (y (𝓔.old A ⊓ 𝓔.const Y)) (j U) ≤ exc (y' (𝓔.old A ⊓ 𝓔.const Y)) (j' U) := by
  have unit {X : L.Sub Unit} (x : N.field X) (Y U) : exc (y (𝓔.old X ⊓ 𝓔.const Y)) (j U) ≤ exc (y' (𝓔.old X ⊓ 𝓔.const Y)) (j' U) :=
    le_of_forall_pos_le_add fun ε p => by
      obtain ⟨S, s, o, a, b⟩ := Site.exists_large ((eventually_on X).and ((eventually_on Y).and (eventually_on U)))
      obtain ⟨c⟩ := nonempty_cell N (ε := ε / 8) x s o (by positivity)
      exact le_of_mul_le_mul_right (by linarith [abs_le.1 (c.abs_excess_inf_sub_le₂ e h x o a b), abs_le.1 (c.abs_excess_inf_sub_le₂ e' h' x o a b)]) c.pos
  cases isEmpty_or_nonempty ι
  · exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
  obtain ⟨S, s, o, u⟩ := Site.exists_large ((eventually_on (𝓔.old A ⊓ 𝓔.const Y)).and (eventually_on U))
  obtain ⟨Φ, Ψ, p, off, n, eq⟩ := exists_pack (ι := ι) 𝓔 s
  have := unit (N.field.pack (N.act.constants_le n) a) (pack Ψ Y) (pack Ψ U)
  rwa [map_pack _ n a, 𝓔.eq_const_base n, eq, 𝓔.const.map_pack, ← (p.hom _).packs.pack_inf, excess_pack_eq_div_card₂ e h p off o u, excess_pack_eq_div_card₂ e' h' p off o u,
    div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at this
end
end Valuations

variable [ValuedField Ω] [ValuedField Ω']

structure IsDiagonal (ξ : PartialFieldEmb N.field k) (x : SitedFieldEmbedding K Ω) : Prop where
  trivialValuation : IsTrivialValuationOn (x.comp 𝓔.const)
  red_eq_red_const {ι : Type} [Finite ι] {A : L.Sub ι} : N.field A → red (x (𝓔.old A)) = red (x (𝓔.const (ξ A)))

theorem Valuations.exists_residue {j : SitedFieldEmbedding k Ω} (h : IsTrivialValuationOn j) : ∃ i : SitedFieldEmbedding k Ω.Res, ∀ {ι : Type} [Finite ι] (X : k.Sub ι), red (j X) = i X :=
  ⟨(red.comp j.toPoint).toSitedFieldEmbedding fun _ _ X Y => by
    simpa [← Lin.Sub.sup_eq_map] using
      ge_of_tendsto (tendsto_test_zero _ _) (eventually_nhdsWithin_of_forall fun _ p => (h p (.fst + .snd) (X.prod Y)).ge), fun _ => rfl⟩

open Valuations in
theorem IsDiagonal.proportional [GaussianFoundations.Integers.Large L] {𝓔 : Enlargement N k K} {ξ} {x : SitedFieldEmbedding K Ω} {x' : SitedFieldEmbedding K Ω'} (h : IsDiagonal 𝓔 ξ x) (h' : IsDiagonal 𝓔 ξ x') :
    ∃ c > 0, ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, test θ f (x' X) = test (θ * c) f (x X) := by
  obtain ⟨j, r⟩ := exists_residue h.1
  obtain ⟨j', r'⟩ := exists_residue h'.1
  have e : (red.comp x.toPoint).Over 𝓔.const j := ⟨r⟩
  have e' : (red.comp x'.toPoint).Over 𝓔.const j' := ⟨r'⟩
  have s : Same (kernels 𝓔) ⟨Ω, x⟩ ⟨Ω', x'⟩ := by
    rintro ι κ _ _ f _ ⟨A, Y, a, rfl⟩
    have u ⦃X : L.Sub Unit⦄ (m : N.field X) := (h.2 m).trans (r _); have v ⦃X : L.Sub Unit⦄ (m : N.field X) := (h'.2 m).trans (r' _)
    have {F : Lin} [Ranked F] (B : F.Sub ι) : exc B (Lin.Sub.ker f) = rk (B.map f) := by rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f B]
    simpa only [Hom.map_comap, Lax.map_bot, this, Point.comp_apply, SitedFieldEmbedding.toPoint_apply] using
      (excess_inf_value_le e' e v u a Y (Lin.Sub.ker f)).antisymm (excess_inf_value_le e e' u v a Y _)
  have p : Packed (kernels 𝓔) ⟨Ω, x⟩ := fun ι _ _ => by
    obtain ⟨-, Ψ, p, -⟩ := exists_pack (ι := ι) 𝓔 Set.countable_empty
    refine ⟨𝓔.const Ψ, p.hom _, ⟨⊤, Ψ, by simp⟩, fun _ _ f => ?_⟩
    erw [r, ← Hom.map_map, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq]
  obtain ⟨c, z, e⟩ := Same.exists_factor (P := ⊤) (v := ⟨Ω, x⟩) (w := ⟨Ω', x'⟩) (fun ι κ _ _ g B _ =>
    induction 𝓔 (p := fun B => rk ((red (x' B)).map g) = rk ((red (x B)).map g)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ _ A Y f a =>
      (s.symm.rk_image_le (s.packed p) ⟨A, Y, a, rfl⟩ f g).antisymm (s.rk_image_le p ⟨A, Y, a, rfl⟩ f g)) B)
    fun ι _ _ => let ⟨Φ, a, _, b⟩ := p ι; ⟨Φ, a, trivial, b⟩
  exact ⟨c, z, fun _ z _ _ _ _ f _ => e z f trivial⟩

end SteinbergForms.Sheets
