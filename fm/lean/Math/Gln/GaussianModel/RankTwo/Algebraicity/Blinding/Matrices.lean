import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Matrices
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz MatrixExtension Maass Set Lin.Sub

variable {L M : Lin} [Tensor L] [Complete L] [IsRich L] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ]

theorem exists_swap {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (X : (MatrixExtension (FieldUltrapower 𝒰 L)).Sub ι) (g) :
    ∃ Θ, IsPacking Θ ∧ turn (scalar _ Θ) X = perm g X := by
  classical
  obtain ⟨S, c, x⟩ := exists_on (down X); obtain ⟨S', c', y⟩ := exists_on (down (perm g X))
  replace c := c.union c'
  obtain ⟨Θ, -, ⟨T, l, t, f⟩, p, e⟩ := SubField.Rich.exists_swap_countable (F := fun _ => ⊤) (by rw [SubField.uprod_top]; exact rich_top) (X := fun _ : Unit => down X) (by simp [SubField.uprod_top])
    (g.viaEmbedding vis) (c.mono (sdiff_subset (t := range vis))) fun s m => via_off m.2
  obtain ⟨q, d⟩ := Site.exists_disjoint t (c.preimage vis.injective)
  have (s) (m : s ∈ T) : vis (q s) ∉ S ∪ S' := disjoint_right.1 d ⟨s, m, rfl⟩
  obtain ⟨k, h⟩ := Site.exists_extend (f := fun s => if s ∈ S ∪ S' then s else vis (q s)) (c.union t) fun a _ b _ => by
    have := (vis.injective.comp q.injective).eq_iff (a := a) (b := b); grind
  obtain ⟨Φ, s⟩ := (isShift vis).exists_eq (On.mono (On.image (X := Θ) ⟨T, subset_rfl, t, f⟩ k) (image_subset_iff.2 fun s m => by
    have := l m; rw [mem_preimage, h s (.inr m)]; split_ifs; exacts [by grind, ⟨_, rfl⟩]))
  refine ⟨Φ, ?_, down.eq_iff.1 ?_⟩
  · simpa only [isPacking_iff_rk, ← Hom.map_map, Emb.rk_eq] using (s ▸ p.hom (perm k).toHom : IsPacking (shift vis Φ))
  rw [← On.fixed y (g := k) (by grind), map_turn, ← On.fixed x (g := k) (by grind), down_perm, ← e ()]; simp [scalar_apply, s]

theorem exists_spectator (g : SitedFieldEmbedding L M) (X : (MatrixExtension L).Sub ι) {E : (MatrixExtension L).Sub Unit} (o : On ∅ E) (e : 0 < rk E) {R S : Set Site} (s : S.Countable)
    (l : R ⊆ S) (x : On Rᶜ X) : ∃ Y : L.Sub ι, On Rᶜ Y ∧
      ∀ Z, On S Z → rk (g (Y.right κ) ⊓ Z) = rk (MatrixExtension.map g (X.right κ) ⊓ scalar M Z ⊓ (MatrixExtension.map g E).pow _) / rk E := by
  obtain ⟨T, t, hid, o⟩ := on_down o
  obtain ⟨U, u, off, x⟩ := on_down x
  obtain ⟨k, h⟩ := Site.exists_extend s vis.injective.injOn
  obtain ⟨c, d⟩ := exists_cancel (bot_lt_iff_ne_bot.2 fun h => e.ne' (by simpa [rk_bot] using congrArg rk h)) t (Class.bot _) o (u.union (s.image vis))
  refine ⟨perm k⁻¹ (c.down (down X)), On.mono (On.image (c.on_down x) _) ?_, fun Z z => ?_⟩
  · rintro _ ⟨a, m, rfl⟩ r
    obtain ⟨a, rfl⟩ := k.surjective a; replace r : a ∈ R := by simpa using r
    obtain (m | m) | m := h a (l r) ▸ m
    exacts [hid m, disjoint_left.1 d m (.inr ⟨a, l r, rfl⟩), off m r]
  have z' := on_shift vis z; have x' := g.on (Class.right (κ := κ) _ x)
  have r : (perm k⁻¹ (c.down (down X))).right κ = perm k⁻¹ (c.down ((down X).right κ)) := by
    rw [← Lax.map_right]; congr 1; ext; simp [Cancel.mem_down]; exact forall_comm
  have : Disjoint (vis '' S) T := disjoint_left.2 (forall_mem_image.2 fun _ _ m => hid m)
  rw [← (perm k).rk_eq, Hom.map_inf, ← (isShift vis).congr (isShift_perm k) z (fun s m => (h s m).symm), r, g.map_perm, ← perm_mul, mul_inv_cancel, perm_one,
    c.map_down, ← Cancel.down_inf_off, Cancel.rk_down, ← down.rk_eq (_ ⊓ _)]
  · simp [MatrixExtension.map_apply, scalar_apply, rk_bot]
  all_goals first | (rw [c.map_new]; sites) | simp

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
