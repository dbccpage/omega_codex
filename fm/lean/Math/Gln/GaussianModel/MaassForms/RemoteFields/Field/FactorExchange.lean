import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Limit.Swaps
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Substructure

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology
variable {L : Lin} [World L] [HasCopies L]

theorem exists_exact_swap (g : Equiv.Perm Site) {R : Set Site} (r : R.Countable) (f : ∀ s ∈ R, g s = s) {σ : ℕ → Type} [∀ n, Finite (σ n)]
    (X : ∀ n, L.Sub (σ n)) : ∃ Θ, Neutral Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n, turn Θ (X n) = perm g (X n) := by
  choose G b o p d using fun m : ℕ => (Integers.rich (L := L) le_rfl).exists_swap_family (X := fun n : Fin m => X n)
    (fun _ => exchangeable_of_constants_le le_rfl _) g r f (Nat.one_div_pos_of_nat (n := m))
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  choose S c e using fun n => Sited.exists_fixed (X n)
  choose S' c' e' using fun n => Sited.exists_fixed (perm g (X n))
  obtain ⟨k, H, q, t⟩ := Λ.exists_lim_perm (X := G) (.of_ht_le (C := 0) (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩))
    (r.union (Set.countable_iUnion fun n => (c n).union (c' n)))
  have neutral : Neutral H := Λ.strict_le ⟨_, t, by simpa using b⟩
  have off : On Rᶜ H := Λ.on_of_to t fun n => on_perm.2 (On.mono (o n) fun s m e => m (by rwa [← (k n).injective (q n _ (.inl e))]))
  have eq {ι : Type} [Finite ι] {X Y} {A B : L'.Sub ι} (x : Λ.To X A) (y : Λ.To Y B) (e : ∀ n, X n = Y n) := (x.congr (.of_forall e)).unique y
  have pk : IsPacking H := ⟨⟨H.map .fst, by simp⟩,
    eq (t.map _) Λ.to_top fun n => by simpa using congrArg (perm (k n) ·) (p n).target,
    eq (t.inf (Λ.to_bot.comap _)) Λ.to_bot fun n => by simpa using congrArg (perm (k n) ·) (p n).functional,
    eq (t.inf (Λ.to_bot.comap _)) Λ.to_bot fun n => by simpa using congrArg (perm (k n) ·) (p n).injective⟩
  have swaps n : turn H (Λ.emb (X n)) = Λ.emb (perm g (X n)) := by
    have u : Λ.To (fun m => turn (perm (k m) (G m)) (X n)) (turn H (Λ.emb (X n))) :=
      .map (.inf (.inter fun _ => t.comap _) (.comap (.left (Λ.to_emb _) _) _)) _
    refine u.unique ((Λ.to_emb _).congr_dist (.mono_left (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
      Nat.hyperfilter_le_atTop))
    filter_upwards [eventually_gt_atTop n] with m l
    have := (d m ⟨n, l⟩).le
    rwa [← (perm (k m)).dist_eq, map_turn, e n _ fun s h => q m s (.inr (Set.mem_iUnion_of_mem n (.inl h))),
      e' n _ fun s h => q m s (.inr (Set.mem_iUnion_of_mem n (.inr h)))] at this
  have := Λ.emb.neBot_copies Λ.keeps (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨c, m, h⟩ := ((Λ.emb.eventually_dom H).and (eventually_countable_forall.2 fun n =>
    (Λ.emb.eventually_dom (Λ.emb (X n))).and ((Λ.emb.eventually_fix (X n)).and (Λ.emb.eventually_fix (perm g (X n)))))).exists
  let τ : PartialFieldEmb ⟨c.dom, c.closed, c.dom_perm⟩ L := ⟨c.emb, c.map_perm⟩
  refine ⟨c H, c.neutral m neutral, τ.toPPoint.on m off, (Large.isPacking_iff c.emb m).2 pk, fun n => ?_⟩
  have := (h n).1
  have e : c (turn H (Λ.emb (X n))) = turn (c H) (c (Λ.emb (X n))) := by
    simp (disch := in_class) [turn, pack, packAlong, c.emb.map_inter fun _ => c.dom.comap m]
  rwa [swaps, (h n).2.1, (h n).2.2, eq_comm] at e

end Maass.Remote
