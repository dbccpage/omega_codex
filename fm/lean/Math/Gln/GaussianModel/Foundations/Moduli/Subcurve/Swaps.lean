import Gln.GaussianModel.Foundations.Moduli.Defs
import Gln.GaussianModel.Foundations.Galois.NormalBasis.FactorExchange

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Sheaf
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

namespace Subcurve

theorem class_turn (P : Class L) {Θ} {X : L.Sub ι} (t : P Θ) (h : P X) : P (turn Θ X) := P.pack (P.packAlong t) (P.left h)

theorem turn_eq (Θ) (X : L.Sub ι) : turn Θ X = (packAlong ι Θ ⊓ X.comap (.pull fun i => .inl (i, ()))).map .snd := by
  unfold turn pack; congr 2; ext; simp [Unique.forall_iff]

variable [Tensor L] {Θ : L.Sub (Unit ⊕ Unit)}

def turnHom (h : IsPacking Θ) : Hom L L := .mk' (turn Θ)
  (fun X Y => by rw [turn, turn, turn, ← (h.along _).pack_inf]; congr 1; ext; simp [forall_and])
  (fun {ι κ} _ _ f X => by
    rw [← (h.along κ).pack_unpack ((turn Θ X).map f), h.unpack_map, unpack_turn h, turn]; congr 1
    simpa [tens] using map_tens (Indep.top_right (X := X) (κ := Unit)) f)
  fun f X => by rw [turn, turn, ← h.pack_comap]; congr 1; ext; simp

@[simp] theorem turnHom_apply (h : IsPacking Θ) (X : L.Sub ι) : turnHom h X = turn Θ X := rfl

theorem swaps_of_gen {k F : SubField L} {I : Type*} {σ : I → Type} [∀ i, Finite (σ i)] (A : ∀ i, L.Sub (σ i))
    (le : F.toClass ≤ (Class.gen A).closure)
    (h : ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ (α : Type) [Finite α] (i : α → I), ∀ ε > 0,
      ∃ Θ, k Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ a, dist (turn Θ (A (i a))) (perm g (A (i a))) ≤ ε) : k.Swaps F := by
  intro g R r fix ι _ X x ε pos
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 (le x) (ε / 3) (by positivity)
  obtain ⟨e, rfl⟩ := Class.adjoin_iff_expr.1 (Class.bot_adjoin (A := A) ▸ y)
  have := Fintype.ofFinite e.α
  obtain ⟨Θ, t, o, p, near⟩ := h g R r fix e.α e.g (ε / 3 / (Fintype.card e.α + 1)) (by positivity)
  have ev (φ : Hom L L) : φ (e.eval (.id ⊥) A) = e.eval (.id ⊥) fun i => φ (A i) := by
    have : φ e.K = e.K := bot_le (a := Class.equalizer φ (.id L)) e.const
    simp [Expr.eval, relImage, this]
  have mid := e.dist_eval (.id ⊥) (.id ⊥) (fun i => turnHom p (A i)) fun i => perm g (A i)
  rw [← ev, ← ev (perm g).toHom, dist_self, zero_add] at mid
  replace mid := mid.trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => near a)
  have small : Fintype.card e.α * (ε / 3 / (Fintype.card e.α + 1)) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have tri := dist_triangle4 (turn Θ X) (turn Θ (e.eval (.id ⊥) A)) (perm g (e.eval (.id ⊥) A)) (perm g X)
  rw [dist_turn p, Emb.dist_eq, dist_comm _ X] at tri
  simp only [turnHom_apply, Finset.card_univ, nsmul_eq_mul] at mid
  exact ⟨Θ, t, o, p, by linarith⟩

end Subcurve

open Subcurve
namespace SmoothCurve
variable [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {Θ : L.Sub (Unit ⊕ Unit)} {X : L.Sub ι} {Ω : Lin} [Tensor Ω]

theorem hasPackings : c.consts.HasPackings := c.C.ample.packing

theorem turn_Γ_le (t : c.C Θ) (ot : On c.σ.sitesᶜ Θ) (x : c.Reg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (k) :
    turn Θ (c.σ.Γ k (sheaf X)) ≤ c.σ.Γ k (sheaf (turn Θ X)) := by
  have ct := c.C.packAlong (κ := ι) t
  have ot' := (On _).packAlong (κ := ι) ot
  have d := c.σ.dom_sheaf x o
  have d' := c.σ.Dom.comap (f := .pull fun i => (.inl (i, ()) : ι × Unit ⊕ ι)) d
  have d₂ := c.σ.Dom.inf d' (c.σ.dom_const ct ot')
  refine le_trans ?_ ((c.σ.map_Γ_le .snd d₂).trans (c.σ.Γ_mono (c.σ.Dom.map d₂)
    (c.σ.dom_sheaf (class_turn _ (c.reg_of_alg (c.alg_of_const t)) x) (class_turn _ ot o)) ?_))
  · rw [c.σ.Γ_inf_const d' ct ot', c.σ.Γ_comap _ _ d]
    intro y m
    obtain ⟨z, m, e⟩ := mem_turn.1 m
    refine mem_map.2 ⟨fun p => p.2.elim (fun i => z (p.1, i.1)) fun i => y (p.1, i), mem_inf.2 ⟨by simpa using m, mem_right.2 fun a => ?_⟩, by simp⟩
    exact (mem_packAlong (x := fun i => z (a, i.1)) (y := fun i => y (a, i))).2 fun i => e (a, i)
  · exact le_sheaf (class_turn _ (c.finiteHeight_of_const t) b) (by simp [b, c.finiteHeight_of_const ct, turn_eq, inf_comm])

theorem swaps_field : c.consts.Swaps c.field := by
  intro g R r fix ι _ X x ε pos
  obtain ⟨B, b, d⟩ := Class.closure_iff.1 x (ε / 3) (by positivity)
  obtain ⟨S, s, o⟩ := exists_on B
  obtain ⟨u, far⟩ := Site.exists_disjoint ((s.union r).union ((s.union r).image g)) c.σ.countable
  rw [image_union, disjoint_union_right] at far
  obtain ⟨g', e₁, e₂⟩ := Site.exists_glue₂ c.σ.countable ((s.union r).image u) 1 (u * g * u⁻¹) far.1 (by simpa [image_image] using far.2)
  have e : perm g' (perm u B) = perm u (perm g B) := by
    rw [On.congr (On.image (On.inl o) u) e₂]; simp [perm_mul]
  have reg := c.reg_of_alg ((c.alg_perm (g := u)).2 (c.alg_of_expr b))
  have off : On c.σ.sitesᶜ (perm u B) := On.compl (On.image (On.inl o) u) far.1
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 ((height (sheaf (perm u B)) + 1) / (ε / 6)))
  obtain ⟨Θ, t, ot, p, near⟩ := c.swaps g' (c.σ.sites ∪ u '' R) (c.σ.countable.union (r.image u))
    (by rintro _ (m | ⟨a, m, rfl⟩); exacts [e₁ _ m, by simp [e₂ _ ⟨a, .inr m, rfl⟩, fix a m]]) (c.σ.const_Γ k (sheaf (perm u B))) 1 one_pos
  refine ⟨perm u⁻¹ Θ, c.const_perm.2 t, on_perm.2 (On.mono ot fun a m n => m (.inr ⟨_, n, by simp⟩)), p.perm _, ?_⟩
  replace ot : On c.σ.sitesᶜ Θ := On.mono ot (compl_subset_compl.2 subset_union_left)
  have d₁ := c.σ.dom_sheaf (class_turn _ (c.reg_of_alg (c.alg_of_const t)) reg) (class_turn _ ot off)
  have d₂ := c.σ.dom_move (c.σ.dom_sheaf reg off) e₁
  have lower := c.σ.le_rk_Γ (k := k) (c.σ.dom_sheaf reg off)
  have upper := c.σ.rk_Γ_le (k := k) (c.σ.Dom.inf d₁ d₂)
  have bdl := Invariant.bdl_perm u (c.isBundle_of_expr b)
  rw [c.σ.Γ_inf k d₁ d₂, c.σ.Γ_move k _ e₁, move_sheaf, Hom.map_inf, sat_sheaf (class_turn _ (c.finiteHeight_of_const t) bdl),
    sat_sheaf (Invariant.bdl_perm g' bdl), e] at upper
  replace upper := (rk_mono (inf_le_inf_right _ (c.turn_Γ_le t ot reg bdl off k))).trans upper
  replace near := (excess_le_dist₂ _ _).trans_lt near
  rw [excess_eq_rank_sub_rank_inf₂, rk_turn p] at near
  rw [sat_sheaf bdl] at lower
  rw [max_lt_iff, div_lt_iff₀ (by positivity)] at hk
  have mid : dist (turn (perm u⁻¹ Θ) B) (perm g B) ≤ ε / 3 := by
    rw [← (perm u).dist_eq, map_turn, perm_perm_inv, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, rk_turn p]
    simp only [Emb.rk_eq] at lower ⊢
    refine le_of_mul_le_mul_left ?_ hk.1; linarith
  have tri := dist_triangle4 (turn (perm u⁻¹ Θ) X) (turn (perm u⁻¹ Θ) B) (perm g B) (perm g X)
  rw [dist_turn (p.perm _), Emb.dist_eq, dist_comm _ X] at tri
  linarith

theorem rich {F : SubField L} (l : c.consts ≤ F) (l' : F ≤ c.field) : F.Rich := ⟨c.hasPackings.mono l, c.swaps_field.mono l l'⟩

theorem isPacking_value (x : c.Valued Ω) {Φ : L.Sub (ι ⊕ Unit)} (t : c.C Φ) (p : IsPacking Φ) : IsPacking (x Φ) where
  source := ⟨x (packBase Φ), by rw [← x.map_map _ t, p.packs.map_fst, x.map_pow (c.alg_of_const (c.C.packBase t))]⟩
  target := by rw [← x.map_map _ t, p.target, x.map_top]
  functional := by simpa [x.map_inf t (c.C.comap c.C.bot), x.map_comap _ c.C.bot] using congrArg (x ·) p.functional
  injective := by simpa [x.map_inf t (c.C.comap c.C.bot), x.map_comap _ c.C.bot] using congrArg (x ·) p.injective

theorem value_turn (x : c.Valued Ω) (t : c.C Θ) (p : IsPacking Θ) (h : c.Alg X) : x (turn Θ X) = turn (x Θ) (x X) := by
  have ct := c.C.packAlong (κ := ι) t
  let G := packAlong ι Θ ⊓ X.comap (.pull fun i => .inl (i, ()))
  have a : c.Alg G := c.Alg.inf (c.alg_of_const ct) (c.Alg.comap h)
  have e : x (packAlong ι Θ) = packAlong ι (x Θ) := by
    refine (x.const.map_inter fun _ => c.C.comap t).trans ?_
    simp [packAlong, x.map_comap _ t]
  have le : x G ≤ packAlong ι (x Θ) ⊓ (x X).comap (.pull fun i => .inl (i, ())) :=
    (x.inf_le (c.alg_of_const ct) (c.Alg.comap h)).trans (inf_le_inf e.le (x.comap_le _ h))
  have p' := c.isPacking_value x t p
  have r : rk X ≤ rk ((x G).map .snd) := by
    rw [rk_map_eq, x.rk_eq a, ← rk_turn p X, turn_eq]; exact rk_map_le ..
    intro z m n
    have := ((p'.along ι).zero_iff (x := z ∘ .inl) (y := z ∘ .inr) (by simpa using (le m).1)).2 (by simpa [Function.comp_def] using n)
    ext (i | i); exacts [congrFun this i, by simpa using congrFun n i]
  rw [← eq_of_le_of_rk_le (b := turn (x Θ) (x X)) ((map_mono .snd le).trans (turn_eq ..).ge) (by rwa [rk_turn p', x.rk_eq h])]
  exact (eq_of_le_of_rk_le (turn_eq Θ X ▸ x.map_le .snd a) (by rwa [x.rk_eq (class_turn _ (c.alg_of_const t) h), rk_turn p])).symm

theorem exists_swap {g : Equiv.Perm Site} {R : Set Site} (r : R.Countable) (fix : ∀ s ∈ R, g s = s) {α : Type} [Finite α] {σ : α → Type}
    [∀ a, Finite (σ a)] {X : ∀ a, L.Sub (σ a)} (h : ∀ a, c.Alg (X a)) {ε} (pos : 0 < ε) : ∃ Θ, c.C Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧
      ∀ {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) (a), dist (turn (x Θ) (x (X a))) (perm g (x (X a))) ≤ ε := by
  obtain ⟨Θ, t, o, p, d⟩ := c.swaps_field g R r fix (c.Alg.sigma h) ε pos
  refine ⟨Θ, t, o, p, fun x a => ?_⟩
  rw [← c.value_turn x t p (h a), ← x.map_perm g (h a)]
  refine (x.dist_le (class_turn _ (c.alg_of_const t) (h a)) (c.alg_perm.2 (h a))).trans (le_trans ?_ d.le)
  have := Fintype.ofFinite α
  rw [← turnHom_apply p (sigma X), Lax.map_sigma, Lax.map_sigma, dist_sigma]
  exact Finset.single_le_sum (f := fun a => dist (turn Θ (X a)) (perm g (X a))) (fun _ _ => dist_nonneg) (Finset.mem_univ a)

theorem swaps_values {I : Type} (x : I → c.Valued Ω) (x₀ : c.Valued Ω) (agree : ∀ i ⦃ι : Type⦄ [Finite ι] (C : L.Sub ι), c.C C → x i C = x₀ C)
    {k F : SubField Ω} (const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃C : L.Sub ι⦄, c.C C → k (x₀ C))
    (gen : ∀ N : SubField Ω, (∀ i ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.Alg X → N (x i X)) → F ≤ N) : k.Swaps F := by
  let J := I × Σ ι : {ι : Type // Finite ι}, {X : L.Sub ι // @Class.Mem _ c.Alg ι ι.2 X}
  have (ι : {ι : Type // Finite ι}) : Finite ι := ι.2
  let A (j : J) : Ω.Sub j.2.1 := x j.1 j.2.2.1
  have self i {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Alg X) : (Class.gen A).closure (x i X) :=
    Class.le_closure _ (Class.gen_self A (i, ⟨⟨ι, ‹_›⟩, X, h⟩))
  refine swaps_of_gen A (gen ⟨_, Class.closed_closure _, fun g _ h => ?_⟩ fun i _ _ _ => self i) fun g R r fix α _ j ε pos => ?_
  · refine ((Class.closed_closure _).preimage (perm g)).closure_le.2 (Class.gen_le.2 fun j => ?_) h
    simpa [A, (x j.1).map_perm g j.2.2.2] using self j.1 ((c.alg_perm (g := g)).2 j.2.2.2)
  obtain ⟨Θ, t, o, p, d⟩ := c.exists_swap r fix (fun a => (j a).2.2.2) pos
  exact ⟨x₀ Θ, const t, x₀.on (c.alg_of_const t) o, c.isPacking_value x₀ t p, fun a => agree (j a).1 Θ t ▸ d _ a⟩

end SmoothCurve
end GaussianFoundations.Moduli
