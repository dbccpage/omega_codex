import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.Blocks

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice Matrix FontaineMazurTheory.Model FontaineMazurTheory.System.Constants FontaineMazurTheory.Release
open Fintype (card)
open Products (cols rows meet)

namespace FontaineMazurTheory.Format

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

abbrev Wide.Family (T : Tower) (α : ℕ → Type) [∀ k, Fintype (α k)] (ι : Type) [Fintype ι] :=
  ∀ k, (T.model k).M.Sub (α k × ι)

open Wide in
structure Wide (T : Tower) where
  W : RankModule ℚ
  lim : ∀ {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] {ι : Type} [Fintype ι],
    (∀ k, Slot (α k)) → Family T α ι → W.Sub ι
  exists_lim : ∀ {ι : Type} [Fintype ι] (S : W.Sub ι), ∃ (K : ℕ → Finset Site) (A : _), lim (fun k => .std (K k)) A = S
  lim_part : ∀ {α β : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] [∀ k, Fintype (β k)]
    [∀ k, AddCommGroup (β k)] {ι : Type} [Fintype ι] (p : ∀ k, Slot (β k)) (r : ∀ k, Summand (α k) (β k))
    (A : Family T α ι), lim (fun k => (p k).part (r k)) A = lim p fun k => pad (r k) (A k)
  mapSup_lim : ∀ {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] {ι κ : Type} [Fintype ι] [Fintype κ]
    (p) (A : Family T α ι) (t : Matrix κ ι ℚ) (B : Family T α κ),
    (lim p A).mapSup t (lim p B) = lim p fun k => (A k).mapSup (block _ _ t) (B k)
  infComap_lim : ∀ {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] {ι κ : Type} [Fintype ι] [Fintype κ]
    (p) (A : Family T α ι) (t : Matrix κ ι ℚ) (B : Family T α κ),
    (lim p A).infComap t (lim p B) = lim p fun k => (A k).infComap (block _ _ t) (B k)
  tendsto_val : ∀ {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] {ι : Type} [Fintype ι]
    (p) (A : Family T α ι), Tendsto (fun k => val (A k) / card (α k)) 𝒰 (𝓝 (val (lim p A)))
  act : Move → W.toValuedModule.Hom W.toValuedModule
  act_lim : ∀ {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] {ι : Type} [Fintype ι] (m p)
    (A : Family T α ι), (act m).app (lim p A) = lim (fun k => (p k).map (names m)) fun k => (move _ m).app (A k)

namespace Wide

instance instNonempty (T : Tower) : Nonempty (Wide T) := by
  choose M r using fun k => exists_rationalModule (T.model k).M
  replace r := fun k => (r k).some
  choose N U using fun k => exists_amplification (M := M k)
  replace U := fun k => (U k).some
  choose ψ hψ using fun m k => (U k).exists_hom (names m) ((r k).hom (move _ m))
  have same {ι κ : Type} (t : Matrix κ ι ℚ) : t.map (Rat.castHom ℚ) = t := by ext; simp
  refine ⟨ultraproduct N, fun p A => ulim N fun k => (U k).up (p k) ((r k).app (A k)), fun {ι} _ S => ?_, fun p s A => ?_,
    fun p A t B => ?_, fun p A t B => ?_, fun p A => (tendsto_val_ultralimit _).congr fun k => ?_, fun m => ultralimitHom₃ (ψ m), fun m p A => ?_⟩
  · obtain ⟨B, mem, rfl⟩ := exists_ultralimit_eq_of_dense (fun k => (U k).dense ι) S
    choose K C hC using mem
    choose A hA using fun k => (r k).onto (C k)
    exact ⟨K, A, by simp only [hA, hC]⟩
  · simp only [Amplification.up_part, pad, tile, (r _).isLax.map_pi]; rfl
  · simp only [← ultralimit_mapSup, same, block, Rational.app_mapSup, Amplification.up_mapSup]
  · simp only [← ultralimit_infComap, same, block, Rational.app_infComap, Amplification.up_infComap]
  · rw [Amplification.val_up, Rational.val_app]
  · simp only [ultralimitHom₃_app, hψ, Rational.hom_app]

variable {T : Tower} (V : Wide T) {α β : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] [∀ k, Fintype (β k)]
  [∀ k, AddCommGroup (β k)] {J ι κ : Type} [Fintype J] [Fintype ι] [Fintype κ] (p : ∀ k, Slot (α k)) (q : ∀ k, Slot (β k))

theorem exists_common : ∃ (K : ℕ → Finset Site) (r : ∀ k, Summand (α k) (Pattern (K k))) (s : ∀ k, Summand (β k) (Pattern (K k))),
    (fun k => (Slot.std (K k)).part (r k)) = p ∧ (fun k => (Slot.std (K k)).part (s k)) = q := by
  choose K r s hr hs using fun k => (p k).exists_parts (q k)
  exact ⟨K, r, s, funext hr, funext hs⟩

theorem inf_lim (A B : Family T α ι) : V.lim p A ⊓ V.lim p B = V.lim p fun k => A k ⊓ B k := by
  classical simpa [block_one] using V.infComap_lim p A 1 B

theorem sup_lim (A B : Family T α ι) : V.lim p A ⊔ V.lim p B = V.lim p fun k => A k ⊔ B k := by
  classical simpa [block_one] using V.mapSup_lim p A 1 B

theorem tendsto_dist (A B : Family T α ι) :
    Tendsto (fun k => dist (A k) (B k) / card (α k)) 𝒰 (𝓝 (dist (V.lim p A) (V.lim p B))) := by
  simp only [MetricLattice.dist_eq, sub_div, inf_lim, sup_lim]
  exact (V.tendsto_val p _).sub (V.tendsto_val p _)

theorem lim_congr {A B : Family T α ι} (h : ∀ᶠ k in 𝒰, A k = B k) : V.lim p A = V.lim p B :=
  dist_eq_zero.1 <| tendsto_nhds_unique (V.tendsto_dist p A B) <| tendsto_nhds_of_eventually_eq <| h.mono fun k h => by simp [h]

theorem lim_bot : V.lim (ι := ι) p (fun _ => ⊥) = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos <|
  le_of_tendsto' (V.tendsto_val p _) fun k => by simp [RankModule.valuation_bot]

theorem lim_top : V.lim (ι := ι) p (fun _ => ⊤) = ⊤ := eq_of_le_of_val_le le_top <|
  ge_of_tendsto' (V.tendsto_val p _) fun k => by simp [RankModule.val_top]

theorem exists_nested {S' S : V.W.Sub ι} (le : S' ≤ S) : ∃ (K : ℕ → Finset Site) (A' A : Family T (fun k => Pattern (K k)) ι),
    A' ≤ A ∧ V.lim (fun k => .std (K k)) A' = S' ∧ V.lim (fun k => .std (K k)) A = S := by
  obtain ⟨K', A', rfl⟩ := V.exists_lim S'
  obtain ⟨K, A, rfl⟩ := V.exists_lim S
  obtain ⟨L, r, s, hr, hs⟩ := exists_common (fun k => .std (K' k)) fun k => .std (K k)
  rw [← hr, ← hs, lim_part, lim_part] at le ⊢
  exact ⟨L, _, _, fun _ => le_sup_left, rfl, (V.sup_lim ..).symm.trans (sup_eq_right.2 le)⟩

theorem tile_lim (e : J × ι ≃ κ) {A : J → Family T α ι} {B : Family T α κ}
    (h : ∀ k x, x ∈ B k ↔ ∀ j, (fun q => x (q.1, e (j, q.2))) ∈ A j k) : (tile e fun j => V.lim p (A j)) = V.lim p B := by
  refine (eq_of_le_of_val_le (Sub.le_def.2 fun y hy => (mem_tile e).2 fun j => ?_) ?_).symm
  · have : (V.lim p B).infComap (selectionMatrix ℚ fun i => e (j, i)) (V.lim p (A j)) = V.lim p B := by
      rw [infComap_lim]
      refine congrArg _ (funext fun k => Sub.ext fun x => ?_)
      simp only [Sub.mem_infComap, onTuples_block, selectionMatrix_map, onTuples_selectionMatrix]
      exact and_iff_left_of_imp fun hx => (h k x).1 hx j
    rw [← this, Sub.mem_infComap, onTuples_selectionMatrix] at hy
    exact hy.2
  · rw [val_tile]
    refine le_of_tendsto_of_tendsto' (tendsto_finset_sum _ fun j _ => V.tendsto_val p (A j)) (V.tendsto_val p B) fun k => ?_
    let swap : J × α k × ι ≃ α k × J × ι := ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
    have : B k = tile (swap.trans (.prodCongr (.refl _) e)) (A · k) := Sub.ext fun x => by rw [h, mem_tile]; rfl
    rw [this, val_tile, Finset.sum_div]

theorem laws : Move.Laws fun m (S : V.W.Sub ι) => (V.act m).app S := by
  refine ⟨fun S => ?_, fun f g S => ?_, fun S => ?_, fun g h S => ?_, fun f g S => ?_, fun g S => ?_⟩ <;>
    obtain ⟨K, A, rfl⟩ := V.exists_lim S <;> simp only [act_lim, names, Slot.map_refl] <;> (try simp only [Slot.map_map]) <;>
    refine congrArg _ (funext fun k => ?_) <;> have h := move_laws (ι := Pattern (K k) × ι) (T.model k)
  exacts [h.rename_refl _, h.rename_rename .., h.perm_one _, h.perm_perm .., h.rename_perm .., h.perm_odd ..]

instance : Small.{0} (V.W.Sub ι) :=
  small_of_surjective (f := fun A : Σ K : ℕ → Finset Site, Family T (fun k => Pattern (K k)) ι => V.lim (fun k => .std (A.1 k)) A.2)
    fun S => let ⟨K, A, h⟩ := V.exists_lim S; ⟨⟨K, A⟩, h⟩

def mul (S : V.W.Sub ι) (U : V.W.Sub κ) : V.W.Sub (ι × κ) :=
  onFst κ ((V.act (.rename IndexRelabelling.even)).app S) ⊓ onSnd ι ((V.act (.rename IndexRelabelling.odd)).app U)

variable (ι κ) in
theorem exists_mul_lim : ∃ s : ∀ k, Slot (α k × β k), ∀ (A : Family T α ι) (B : Family T β κ),
    V.mul (V.lim p A) (V.lim q B) = V.lim s fun k => reindex (.prodProdProdComm ..) (meet (T.model k).action (A k) (B k)) := by
  choose s hp hq using fun k => (p k).exists_prod (q k)
  refine ⟨s, fun A B => ?_⟩
  have even (k : ℕ) : move (T.model k) (.rename IndexRelabelling.even) = (T.model k).action (.copy 0) := rename_indexCopy _ 0
  have odd (k : ℕ) : move (T.model k) (.rename IndexRelabelling.odd) = (T.model k).action (.copy 1) := rename_indexCopy _ 1
  simp only [mul, act_lim, names, ← hp, ← hq, lim_part, meet, Products.cross, ← reindex_inf, even, odd]
  rw [← inf_lim]
  refine congrArg₂ _ (V.tile_lim s (.prodComm κ ι) fun k x => ?_) (V.tile_lim s (.refl (ι × κ)) fun k x => ?_)
  · simp only [mem_reindex, Products.mem_cols, mem_pad_inl, Prod.forall]; exact forall_comm
  · simp only [mem_reindex, Products.mem_rows, mem_pad_inr, Prod.forall]; exact forall_comm

theorem val_mul (S : V.W.Sub ι) (U : V.W.Sub κ) : val (V.mul S U) = val S * val U := by
  obtain ⟨K, A, rfl⟩ := V.exists_lim S
  obtain ⟨L, B, rfl⟩ := V.exists_lim U
  obtain ⟨s, eq⟩ := V.exists_mul_lim ι κ (fun k => .std (K k)) fun k => .std (L k)
  rw [eq]
  refine tendsto_nhds_unique ((V.tendsto_val _ _).congr fun k => ?_) ((V.tendsto_val _ A).mul (V.tendsto_val _ B))
  rw [val_reindex, div_mul_div_comm, Fintype.card_prod, Nat.cast_mul]
  exact congrArg (· / _) ((T.isGood k).dims _ _)

end Wide

end FontaineMazurTheory.Format
