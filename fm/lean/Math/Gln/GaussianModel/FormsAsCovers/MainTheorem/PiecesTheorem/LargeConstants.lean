import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.CommonConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ClosedConstants

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Maass
open Lift (Swaps exists_room)
open Grand (Arith)
open GaussianFoundations.Galois (turn)

theorem exists_inside {S T W : Set Site} (s : S.Countable) (w : W.Countable) (sub : S ⊆ T) (room : (T \ S).Infinite) : ∃ p : Laurent.Sym, (∀ t ∈ S, p t = t) ∧ p '' W ⊆ T := by
  classical
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 (s.union w)
  obtain ⟨b, one, m⟩ : ∃ b : ℕ → Site, b.Injective ∧ ∀ n, b n ∈ T \ S := ⟨_, Subtype.val_injective.comp (room.natEmbedding _).injective, (room.natEmbedding _ · |>.2)⟩
  obtain ⟨p, q⟩ := Site.exists_extend (s.union w) (f := fun t => if t ∈ S then t else b (f t)) fun _ u _ v => by have := inj u v; clear * - this one m; grind
  exact ⟨p, fun t m => by simp [q t (.inl m), m], by clear * - q m sub; grind⟩

theorem exists_closed_swaps (K : Lin) [Tensor K] [Complete K] [Products K] (closed : Nullstellensatz.SeparablyClosed K) (κ : Cardinal.{0}) :
    ∃ (L : Type) (_ : OpField L) (_ : Op K →ₒ L), Nullstellensatz.SeparablyClosed (lin L) ∧ Swaps κ (.id L) := by
  classical
  let I := Finset (κ.out ⊕ ℕ) × ℕ
  obtain ⟨U, le⟩ := Ultrafilter.exists_le (atTop : Filter I)
  have : GaussianFoundations.Unbounded (U : Filter I) := ⟨Prod.snd, tendsto_atTop.2 fun n => le ((eventually_ge_atTop (∅, n)).mono fun _ l => l.2)⟩
  have key (g : Laurent.Sym) {R S : Set Site} {N : Type} [Nonempty N] (j : N ↪ κ.out ⊕ ℕ) {ι : N → Type} [∀ n, Finite (ι n)] (X : ∀ n, (FieldUltrapower U K).Sub (ι n)) (r : R.Countable)
      (s : S.Countable) (l : ∀ n, On S (X n)) (fix : ∀ s ∈ R, g s = s) : ∃ Θ, On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n, GaussianFoundations.Galois.turn Θ (X n) = perm g (X n) := by
    obtain ⟨T, t, sub, room⟩ := exists_room s
    have each n : ∃ a : I → K.Sub _, (∀ i, On T (a i)) ∧ ulim U a = X n := by
      obtain ⟨a, lim, e⟩ := exists_ultralimit_eq (X n)
      obtain ⟨W, w, o⟩ := lim.out
      obtain ⟨p, q, into⟩ := exists_inside s w sub room
      exact ⟨(perm p <| a ·), fun i => On.mono (On.image (o i) p) into, by rw [ultralimit_perm, e, On.fixed (l n) q]⟩
    choose a o rep using each
    have few := r.union (t.union (t.image g))
    obtain ⟨V, v, sub, room⟩ := exists_room few
    have each (i : I) : ∃ Θ, On V Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n, j n ∈ i.1 → GaussianFoundations.Galois.turn Θ (a n i) = perm g (a n i) := by
      obtain ⟨y, all⟩ := Set.countable_iff_exists_subset_range.1 (i.1.countable_toSet.preimage j.injective)
      obtain ⟨Θ, -, off, unit, e⟩ := (Products.out (L := K)).swaps g R (fun n => a (y n) i) r fix fun _ => trivial
      obtain ⟨W, -, w, on⟩ := On.exists_countable off
      obtain ⟨p, q, into⟩ := exists_inside few w sub room
      refine ⟨perm p Θ, On.mono (On.image on p) into, On.mono (On.image off p) fun _ ⟨_, n, e⟩ m => n (p.injective ((q _ (.inl m)).trans e.symm) ▸ m), unit.hom _, fun n m => ?_⟩
      obtain ⟨k, rfl⟩ := all m
      simpa only [Galois.map_turn, On.fixed (o (y k) i) fun s m => q s (.inr (.inl m)), On.fixed (On.image (o (y k) i) g) fun s m => q s (.inr (.inr m))] using congrArg (perm p ·) (e k)
    choose Θ on off unit e using each
    have : HasLim Θ := ⟨_, v, on⟩
    refine ⟨ulim U Θ, on_ultralimit (.of_forall off), isPacking_ultralimit unit, fun n => ?_⟩
    have : HasLim (a n) := ⟨T, t, o n⟩
    rw [← rep, ← ultralimit_turn, ← ultralimit_perm]
    exact ultralimit_congr₄ (le ((eventually_ge_atTop ({j n}, 0)).mono fun i l => e i n (l.1 (Finset.mem_singleton_self _))))
  have : Products (FieldUltrapower U K) := ⟨fun ι _ _ => let ⟨_, p, _⟩ := (Products.out (L := K)).packings ι; ⟨_, p.hom (udiag U K).toHom, trivial⟩, fun g R ι _ X r fix _ => by
    choose S s l using (Sited.exists_fixed <| X ·)
    exact (key g .inr X r (Set.countable_iUnion s) (fun n => ⟨_, Set.subset_iUnion S n, s n, l n⟩) fix).imp fun _ => .intro trivial⟩
  refine ⟨Op (FieldUltrapower U K), inferInstance, .ofFEmb (udiag U K), Closed.closed_of_onto (Nullstellensatz.theorem89Closed U _ (fun _ => Products.out.rich) _ (FieldUltraproduct.ultra U fun _ => K)
    fun _ => closed) (.id _) Function.surjective_id, fun g R S N x card r s l fix => ?_⟩
  obtain ⟨j⟩ : Nonempty (N ↪ κ.out) := (Cardinal.le_def ..).1 (by simpa)
  obtain ⟨Θ, off, unit, e⟩ := key g (j.sumMap (.refl ℕ)) (Sum.elim (x · |>.graph) fun _ => ⊤) r s (Sum.rec (Op.lies_iff.1 <| l ·) fun _ => Class.top _) fix
  obtain ⟨w, inv, rfl⟩ := Op.exists_unit unit
  exact ⟨w, inv, Op.lies_iff.2 off, fun n => (Op.turn_graph inv).1 ((e (.inl n)).trans (Op.graph_smul ..).symm)⟩

theorem exists_roomy {L : Lin} [World L] [Arith L] {K : Type} [OpField K] (i : Op (Grand.Far.Const L) →ₒ K) (κ : Cardinal.{0}) :
    ∃ (E : Type) (_ : OpField E) (j : K →ₒ E), Yoneda.IsLarge (j.comp i) ∧ Swaps κ (.id E) :=
  let ⟨R, _, j, large⟩ := Yoneda.exists_isLarge i
  let ⟨E, _, f, closed, swaps⟩ := exists_closed_swaps _ large.closed κ
  ⟨E, _, (f.comp (toOp R)).comp j, large.comp (f.comp (toOp R)) closed, swaps⟩

end FormsAsCovers.Summit.Prime
