import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.IdempotentRanks.MaximisingSubmodule
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.Main

namespace FormsAsCovers.Tuples
open GaussianFoundations Lin.Sub Pairs
open GaussianFoundations.Galois (SitedFieldEmbedding SubField)
open GaussianFoundations.Nullstellensatz (Rich SeparablyClosed FlatExt)

variable {k L : Lin} [Tensor k] [Tensor L] {j : SitedFieldEmbedding k L} {S S' V W W' : Set Site} {I K Z Z' : k.Sub Unit} {X X' : L.Sub Unit}

theorem Pairs.split_iff (d : I ⊓ K = ⊥) : Split (j I) (j K) X ↔ X ≤ X ⊓ j I ⊔ X ⊓ j K := by
  rw [Split, ← rk_sup_add_inf, ← inf_inf_distrib_left, ← j.map_inf, d, j.map_bot, inf_bot_eq, rk_bot, add_zero]
  exact ⟨fun h => (eq_of_le_of_rk_le (sup_le inf_le_left inf_le_left) h).ge, rk_mono⟩

variable [Complete k] [Complete L] (rich : Rich k) (closed : SeparablyClosed k)
include rich closed

theorem Pairs.le_of_flat (flat : FlatExt j) (c : S.Countable) (d : I ⊓ K = ⊥) (top : Split I K ⊤) (x : X ∈ subs (j I) (j K) S)
    (x' : X' ∈ subs (j I) (j K) Sᶜ) (z : Z ∈ subs I K S) (dom : Dominates j W X Z) (w : W ⊆ S) (oI : On Wᶜ I) :
    rk (X ⊓ X' ⊓ j I) ≤ rk (j Z ⊓ X' ⊓ j I) := by
  obtain ⟨Y, best, few⟩ := exists_best (fun ι _ _ => let ⟨Φ, p, _⟩ := rich.packings ι; ⟨j Φ, p.hom j.toHom, trivial⟩) j c d top x z
  exact sub_nonpos.1 <| (best.le x').trans <| sub_nonpos.2 <| few.rk_le rich closed flat best.mem.1 (by simpa using x.1) dom (c.mono w)
    (Set.disjoint_compl_left_iff_subset.2 w) oI (disjoint_iff.2 d) ((split_iff d).1 x.2) ((split_iff d).1 best.mem.2)

theorem Pairs.le_of_closed (c : S.Countable) (c' : S'.Countable) (apart : Disjoint S S') (d : I ⊓ K = ⊥) (top : Split I K ⊤) (o : On S X) (o' : On S' X')
    (x : Split (j I) (j K) X) (x' : Split (j I) (j K) X') (oZ' : On S' Z') (dom' : Dominates j V X' Z') (v : V ⊆ S') (vI : On Vᶜ I) (vK : On Vᶜ K) :
    rk (X ⊓ X' ⊓ j I) ≤ rk (X ⊓ j Z' ⊓ j I) := by
  obtain ⟨U, cU, oI, oK⟩ := Site.exists_large ((eventually_on I).and (eventually_on K))
  obtain ⟨W, cW, iW, w⟩ := exists_fresh ((c.union c').union cU)
  obtain ⟨W', cW', iW', w'⟩ := exists_fresh (((c.union c').union cU).union cW)
  obtain ⟨R, cR, iR, r⟩ := exists_fresh ((((c.union c').union cU).union cW).union cW')
  obtain ⟨E, Y, Y', flat, oY, oY', e, e', l, l', both⟩ := exists_flat_pair rich j o o' (((c.union c').union cW).union cW') iW iW' apart (by sites) (by sites)
  have m : Meets j E.j W _ X Y := ⟨rk_nonneg _, e, l⟩
  have m' : Meets j E.j W' _ X' Y' := ⟨rk_nonneg _, e', l'⟩
  replace both := both I K (by sites) (by sites) (disjoint_iff.2 d) ((split_iff d).1 x) ((split_iff d).1 x')
  clear l l'
  obtain ⟨Z, oZ, dom⟩ := exists_dominates rich.packings E.j oY (c.union cW) iR (by sites)
  have y := m.split (by sites) (by sites) x
  have y' := m'.split (by sites) (by sites) x'
  have z : Split I K Z := dom.meets.split (by sites) (by sites) y
  have z' : Split I K Z' := dom'.meets.split vI vK x'
  have := calc rk X * rk X' * rk (X ⊓ X' ⊓ j I)
    _ ≤ _ := both
    _ ≤ _ := le_of_flat rich closed flat ((c.union cW).union cR) d top ⟨by sites, y⟩ ⟨by sites, y'⟩ ⟨oZ, z⟩ dom (by sites) (by sites)
    _ = rk X * rk (X' ⊓ j Z ⊓ j I) := by rw [inf_comm _ Y']; apply m'.pair d x' z oZ <;> sites
    _ = rk X * rk (Z ⊓ Z' ⊓ I) := by rw [inf_comm Z, dom'.pair_eq d x' z oZ] <;> sites
    _ = rk X * (rk X' * rk (X ⊓ j Z' ⊓ j I)) := by rw [dom.pair_eq d y z' oZ', m.pair d x z' oZ'] <;> sites
  obtain rfl | n := eq_or_ne X ⊥; · simp
  obtain rfl | n' := eq_or_ne X' ⊥; · simp
  exact le_of_mul_le_mul_left (this.trans_eq (mul_assoc ..).symm) (mul_pos ((rk_nonneg _).lt_of_ne' (by simpa)) ((rk_nonneg _).lt_of_ne' (by simpa)))

theorem Pairs.eq_of_closed (c : S.Countable) (c' : S'.Countable) (apart : Disjoint S S') (d : I ⊓ K = ⊥) (top : Split I K ⊤) (o : On S X) (o' : On S' X')
    (x : Split (j I) (j K) X) (x' : Split (j I) (j K) X') (oZ' : On S' Z') (dom' : Dominates j V X' Z') (v : V ⊆ S') (vI : On Vᶜ I) (vK : On Vᶜ K) :
    rk (X ⊓ X' ⊓ j I) = rk (X ⊓ j Z' ⊓ j I) := by
  have a := le_of_closed rich closed c c' apart d top o o' x x' oZ' dom' v vI vK
  have b := le_of_closed rich closed c c' apart (inf_comm I K ▸ d) top.symm o o' x.symm x'.symm oZ' dom' v vK vI
  have d' : j I ⊓ j K = ⊥ := by rw [← j.map_inf, d, j.map_bot]
  have l := parts_le d' (X ⊓ j Z')
  rw [(On.indep o (j.on oZ') apart).rk_inf, Emb.rk_eq, dom'.rk_eq] at l
  linarith [(x.inf d' x').eq d', (On.indep o o' apart).rk_inf]

theorem theorem_B (e : IsCompl I K) (c : S.Countable) (c' : S'.Countable) (apart : Disjoint S S') (o : On S X) (o' : On S' X')
    (x : X ≤ X ⊓ j I ⊔ X ⊓ j K) (x' : X' ≤ X' ⊓ j I ⊔ X' ⊓ j K) (oZ : On S Z) (oZ' : On S' Z') (dom : Dominates j W X Z) (dom' : Dominates j W' X' Z')
    (w : W ⊆ S) (w' : W' ⊆ S') (oI : On (W ∪ W')ᶜ I) (oK : On (W ∪ W')ᶜ K) : rk (X ⊓ X' ⊓ j I) = rk (Z ⊓ Z' ⊓ I) := by
  have d := e.inf_eq_bot
  rw [← split_iff d] at x x'
  have top : Split I K ⊤ := by simpa [Split, d, e.sup_eq_top] using (rk_sup_add_inf I K).le
  have z' : Split I K Z' := dom'.meets.split (by sites) (by sites) x'
  rw [eq_of_closed rich closed c c' apart d top o o' x x' oZ' dom' w', dom.pair_eq d x z' oZ'] <;> sites

end FormsAsCovers.Tuples
