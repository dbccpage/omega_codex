import Gln.GaussianModel.RationalPoints.HardConstants.Maass.Setting
import Gln.GaussianModel.RationalPoints.HardConstants.Maass.Isomorphism
import Gln.GaussianModel.RationalPoints.Scalars.Field

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Lin.Sub Maass Set Function Equiv
variable {L : Lin} [World L] {ι : Type} [Finite ι] {A M N S : Set Site} {X Y : L.Sub ι}

theorem room_diff (a : ¬A.Countable) (n : N.Countable) : ¬(A \ N).Countable := fun h => a (h.of_sdiff n)

theorem exists_into (a : ¬A.Countable) (m : M.Countable) (n : N.Countable) : ∃ g : Perm Site, (∀ s ∈ M, g s = s) ∧ ∀ s ∈ N \ M, g s ∈ A := by
  have := (n.mono (sdiff_le (b := M))).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat ↥(N \ M)
  let u := Set.Infinite.natEmbedding _ fun h => room_diff a m h.countable
  obtain ⟨g, hg⟩ := Site.exists_perm (u := Subtype.val) (v := fun s => (u (e s)).1) (by simp [Subtype.val_inj, he.eq_iff])
  have k (s) (h : s ∈ N \ M) : g s ∈ A \ M := (hg ⟨s, h⟩).symm ▸ (u _).2
  obtain ⟨g', f, e⟩ := Site.exists_glue₂ m (n.mono (sdiff_le (b := M))) 1 g disjoint_sdiff_right 
    (disjoint_right.2 (forall_mem_image.2 fun s h => by simpa using (k s h).2))
  exact ⟨g', f, fun s h => e s h ▸ (k s h).1⟩

theorem exists_move (a : ¬A.Countable) (m : M.Countable) (o : On S X) (l : M ∩ S ⊆ A) : ∃ g : Perm Site, (∀ s ∈ M, g s = s) ∧ On A (perm g X) := by
  obtain ⟨N, k, n, o⟩ := On.exists_countable o
  obtain ⟨g, f, h⟩ := exists_into a m n
  exact ⟨g, f, On.mono (On.image o g) (by grind)⟩

theorem exists_move₂ (a : ¬A.Countable) (x : On A X) (y : On A Y) {κ : Type} [Finite κ] (Z : L.Sub κ) :
    ∃ g : Perm Site, perm g X = X ∧ perm g Y = Y ∧ On A (perm g Z) := by
  obtain ⟨M, l, m, x⟩ := On.exists_countable x
  obtain ⟨N, k, n, y⟩ := On.exists_countable y
  obtain ⟨g, f, h⟩ := exists_move a (m.union n) (on_univ Z) (by grind)
  exact ⟨g, On.fixed (On.inl x) f, On.fixed (On.inr y) f, h⟩

theorem exists_packing (a : ¬A.Countable) (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ On A Φ :=
  let ⟨Φ, p, _⟩ := World.exists_packing (L := L) ι
  let ⟨g, _, h⟩ := exists_move a countable_empty (on_univ Φ) (by simp)
  ⟨_, p.perm g, h⟩

variable (sw : (Neutral : Class L).HasSwaps) (a : ¬A.Countable)
include sw a

theorem exists_compl (x : On A X) (y : On A Y) : ∃ E, On A E ∧ IsCompl X E ∧ dist E Y ≤ rk (X ⊓ Y) + exc ⊤ (X ⊔ Y) := by
  obtain ⟨E, -, c, d⟩ := (isRich_of_hasSwaps sw).out.exists_isCompl_near (X := X) (D := Y) auxiliaryOperator_top trivial
  obtain ⟨g, e, e', o⟩ := exists_move₂ a x y E
  exact ⟨_, o, e ▸ isCompl_hom c _, by rwa [← (perm g).dist_eq, e'] at d⟩

theorem exists_auto (x : On A X) (y : On A Y) (r : rk X = rk Y) :
    ∃ θ : L.Map ι ι, (On A).HasMap θ ∧ Injective θ ∧ θ.image X = Y ∧ rk (θ - 1).range ≤ exc X Y := by
  obtain ⟨θ, -, b, i, -, d⟩ := (isRich_of_hasSwaps sw).out.exists_auto (X := X) (Y := Y) trivial trivial r
  obtain ⟨g, e, e', o⟩ := exists_move₂ a x y θ.graph
  refine ⟨(perm g).onMap θ, by rwa [Class.HasMap, ← Hom.map_graph], ?_, by rw [← e, ← Hom.map_image, i, e'], ?_⟩
  · rw [Lin.Map.injective_iff]; simpa using congr(perm g $(θ.injective_iff.1 b.1))
  · rw [← (perm g).rk_eq, Hom.map_image] at d; simpa using d

theorem exists_swap (n : N.Countable) {σ : Type} [Fintype σ] {B : σ → Set Site} {X : σ → L.Sub Unit} (o : ∀ t, On (A ∪ B t) (X t)) {ε : ℝ} (pos : 0 < ε) :
    ∃ θ : L.Map Unit Unit, (On A).HasMap θ ∧ Injective θ ∧ ∀ t, ∃ Y, On (B t ∪ A \ N) Y ∧ rk Y = rk (X t) ∧ dist (θ.image (X t)) Y ≤ ε := by
  obtain ⟨M, m, x⟩ := exists_on_family X
  obtain ⟨g, f, k⟩ := exists_into (room_diff a n) (m.mono (sdiff_le (b := A))) m
  obtain ⟨e, G, Y, -, oG, hG, hY, d⟩ := sw g _ (m.mono sdiff_le) f (.pi X) ε pos
  let θ : L.Map Unit Unit := ⟨fun x i => e (x i), G, by simp [Lin.Sub.Rel, hG, funext_iff, Unique.forall_iff, eq_comm]⟩
  have eG : θ.graph = G := by ext; simp [Lin.Map.mem_graph, hG, funext_iff, Unique.forall_iff]; exact eq_comm
  obtain rfl : Y = .pi fun t => θ.image (X t) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective.comp_left y
    exact (hY x).symm.trans <| Lin.Sub.mem_pi.trans <| .symm <| Lin.Sub.mem_pi.trans <| forall_congr' fun t =>
      Lin.Map.mem_image.trans (e.injective.comp_left.mem_set_image (a := fun i => x (t, i)))
  obtain ⟨g', f', o'⟩ := exists_move a (m.union (m.image g)) oG (by grind)
  refine ⟨(perm g').onMap θ, by rwa [Class.HasMap, ← Hom.map_graph, eG], ?_, fun t =>
    ⟨perm g (X t), On.mono (On.image (On.inter (x t) (o t)) g) (by grind), by simp, ?_⟩⟩
  · rw [Lin.Map.injective_iff]; simpa using congr(perm g' $(θ.injective_iff.1 e.injective.comp_left))
  · have := (perm g').dist_eq (θ.image (X t)) (perm g (X t))
    rw [Hom.map_image, On.fixed (On.inl (x t)) f', On.fixed (On.inr (On.image (x t) g)) f'] at this
    rw [Lax.map_pi, dist_pi] at d
    exact this ▸ (Finset.single_le_sum (fun t _ => dist_nonneg (x := θ.image (X t)) (y := perm g (X t))) (Finset.mem_univ t)).trans d.le

theorem exists_idempotents {T : L.Map Unit Unit} (o : (On A).HasMap T) :
    ∃ e : Fin 4 → L.Map Unit Unit, (∀ s, (On A).HasMap (e s) ∧ e s * e s = e s) ∧ T = (e 0 - e 1) * (e 2 - e 3) := by
  obtain ⟨N, n, t⟩ := exists_on T.graph
  have a' := room_diff a n
  obtain ⟨Φ, p, oΦ⟩ := exists_packing (L := L) a' Bool
  obtain ⟨E, oE, c, -⟩ := exists_compl sw a' ((On _).packBase oΦ) (On _).top
  obtain ⟨θ, oθ, i, rfl, -⟩ := exists_auto sw a' ((On _).packBase oΦ) oE (by have := rk_add_of_isCompl c; simp [p.rk_base] at *; linarith)
  have b : Bijective θ := ⟨i, (θ.injective_iff_surjective rfl).1 i⟩
  have oe := hasMap_projAlong c ((On _).packBase oΦ) oE
  have h₁ (x) : projAlong c (θ (projAlong c x)) = 0 := (projAlong_eq_zero c).2 (Lin.Map.mem_image.2 ⟨_, projAlong_mem c x, rfl⟩)
  have h₂ (x) : projAlong c (θ.inv b (x - projAlong c x)) = θ.inv b (x - projAlong c x) := by
    obtain ⟨y, m, e⟩ := Lin.Map.mem_image.1 (sub_projAlong_mem c x); simpa [← e]
  have h₃ (x) : projAlong c (projAlong c x) = projAlong c x := by simp
  generalize projAlong c = e at *
  have up {f : L.Map Unit Unit} (h : (On (A \ N)).HasMap f) : (On A).HasMap f := On.mono h sdiff_le
  obtain ⟨w, ow, ew, ww⟩ : ∃ w : L.Map Unit Unit, (On A).HasMap w ∧ (∀ x, e (w x) = w x - w (e x)) ∧ w * w = 1 :=
    ⟨θ * e + θ.inv b * (1 - e), up ((oθ.comp oe).add ((oθ.inv b).comp (.sub .one oe))), by simp [-map_sub, h₁, h₂, h₃],
      Lin.Map.ext (by simp [-map_sub, h₁, h₂])⟩
  have k (x) : e (T x) = T (e x) := congr($((Lin.Map.commute_of_indep (On.indep oe t disjoint_sdiff_left)).eq) x)
  have odd {w : L.Map Unit Unit} (o : (On A).HasMap w) (h : ∀ x, e (w x) = w x - w (e x)) :
      ∃ p q : L.Map Unit Unit, ((On A).HasMap p ∧ p * p = p) ∧ ((On A).HasMap q ∧ q * q = q) ∧ p - q = w :=
    ⟨e + e * w, e - w * e, ⟨(up oe).add ((up oe).comp o), Lin.Map.ext (by simp [h, h₃])⟩,
      ⟨(up oe).sub (o.comp (up oe)), Lin.Map.ext (by simp [h, h₃])⟩, Lin.Map.ext (by simp [h])⟩
  obtain ⟨p, q, hp, hq, e₁⟩ := odd (o.comp ow) (by simp [k, ew])
  obtain ⟨p', q', hp', hq', e₂⟩ := odd ow ew
  exact ⟨![p, q, p', q'], fun s => by fin_cases s <;> assumption, by simp [e₁, e₂, ← Lin.Map.mul_eq_comp, mul_assoc, ww]⟩

end GaussianFoundations.Points.Construction.Recording
