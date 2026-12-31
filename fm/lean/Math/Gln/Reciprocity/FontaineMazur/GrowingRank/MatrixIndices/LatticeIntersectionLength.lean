import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.Blocks

noncomputable section

open ValuedModule RankModule MetricLattice Matrix FontaineMazurTheory.Model Finset

namespace FontaineMazurTheory.Format.Wide

variable {α ι O K R : Type} [Fintype α] [Fintype ι] [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R]

def spread {M : ValuedModule R} (S : ι → M.Sub α) (Z : M.Sub α) : M.Sub (α × ι) :=
  Z.mapSup (selectionMatrix R Prod.fst) (tile (.prodComm ι α) S)

variable [Nonempty ι]

theorem val_spread {M : ValuedModule R} (S : ι → M.Sub α) (Z : M.Sub α) :
    val (spread S Z) + val (Z ⊓ univ.inf' univ_nonempty S) = val Z + val (tile (.prodComm ι α) S) := by
  have : Z ⊓ univ.inf' univ_nonempty S = Z.infComap (selectionMatrix R Prod.fst) (tile (.prodComm ι α) S) :=
    eq_of_forall_le_iff fun Y => by
      rw [le_inf_iff, Sub.le_infComap_iff, le_inf'_iff, Sub.mem_hom]
      simp only [onTuples_selectionMatrix, mem_tile]
      exact and_congr_right' ⟨fun h x hx i => Sub.le_def.1 (h i (mem_univ i)) x hx, fun h i _ => Sub.le_def.2 fun x hx => h x hx i⟩
  rw [this, spread, val_mapSup_add_val_infComap]

theorem inf'_option {L : Type*} [SemilatticeInf L] (f : Option ι → L) (h : ∀ i, f (some i) ≤ f none) :
    univ.inf' univ_nonempty f = univ.inf' univ_nonempty fun i => f (some i) := eq_of_forall_le_iff fun x => by
  simp only [le_inf'_iff, mem_univ, forall_true_left, Option.forall]
  exact and_iff_right_of_imp fun H => (H (Classical.arbitrary ι)).trans (h _)

variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)

theorem lattice_le_of_val {S U : M.Sub α} {m n : ℕ} (h : val (L.lattice U m) = 0) : L.lattice S n ≤ L.lattice U m := by
  have le (S : M.Sub α) (n : ℕ) : L.lattice S n ≤ L.lattice ⊤ 0 :=
    (le_sup_left.trans (L.lattice_sup_ball S n.zero_le).le).trans ((L.isLax_lattice 0).monotone le_top)
  exact (le S n).trans (eq_of_le_of_val_le (le U m) (by rw [h, L.val_lattice]; simp)).ge

theorem volume_spread (S : ι → M.Sub α) (i₀ : ι) (bot : S i₀ = ⊥) (n : ι → ℕ) :
    volume L (fun q : α × ι => -(n q.2 : ℝ)) (spread S ⊤) - volume L (fun q : α × ι => -(n q.2 : ℝ)) (spread S ⊥) =
      val (univ.inf' univ_nonempty fun i => L.lattice (S i) (n i)) := by
  obtain ⟨N, le⟩ := Finite.exists_le n
  have lax := L.isLax_lattice N
  have tiles : L.lattice (tile (.prodComm ι α) S) N = tile (.prodComm ι α) fun i => L.lattice (S i) N := lax.map_pi ..
  have zero : val (L.lattice (⊤ : M.Sub α) N) = 0 := by simp [L.val_lattice, dim_top]
  have whole : spread (fun i => L.lattice (S i) N) (L.lattice ⊤ N) = L.lattice (spread S ⊤) N := by
    refine eq_of_le_of_val_le ?_ ?_
    · simpa only [selectionMatrix_map, tiles, spread] using lax.mapSup_le ⊤ (selectionMatrix O Prod.fst) (tile (.prodComm ι α) S)
    · have h₁ := val_spread S ⊤
      have h₂ := val_spread (fun i => L.lattice (S i) N) (L.lattice ⊤ N)
      have h₃ := val_mono (inf_le_of_right_le (a := L.lattice ⊤ N) (inf'_le (fun i => L.lattice (S i) N) (mem_univ i₀)))
      rw [le_bot_iff.1 ((inf'_le S (mem_univ i₀)).trans bot.le), inf_bot_eq] at h₁
      simp only [val_eq_dim, dim_top, dim_bot] at h₁
      rw [← tiles, zero, L.val_lattice] at h₂
      rw [L.val_lattice, bot, dim_bot] at h₃
      rw [L.val_lattice]
      linear_combination N * h₁ - h₂ + h₃
  have balls : (tile (.prodComm ι α) fun i => L.lattice (S i) N) ⊔ (Sub.box fun q : α × ι => P.ball (n q.2) Unit) =
      tile (.prodComm ι α) fun i => L.lattice (S i) (n i) := by
    rw [← funext fun i => L.lattice_sup_ball (S i) (le i), ← tile_sup]
    refine congrArg _ (Sub.ext fun x => ?_)
    simp only [PlaceModule.ball_eq_box (ι := α), mem_tile, Sub.mem_box, Prod.forall]
    exact forall_comm
  have key := val_spread (fun i => L.lattice (S i) (n i)) (L.lattice ⊤ N)
  rw [inf_eq_right.2 ((inf'_le _ (mem_univ i₀)).trans (lattice_le_of_val L zero)), zero, spread] at key
  have length (U : M.Sub (α × ι)) : volume L (fun q : α × ι => -(n q.2 : ℝ)) U =
      -relVal (L.lattice U N) (Sub.box fun q : α × ι => P.ball (n q.2) Unit) := by
    rw [volume_neg_natCast L fun q : α × ι => n q.2, Volume.length_eq_relVal L U fun q => le q.2]
  rw [length, length, ← whole, show spread S ⊥ = tile (.prodComm ι α) S by simp [spread, Sub.mapSup_eq], tiles,
    relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, spread, Sub.mapSup_sup, balls]
  linarith

end FontaineMazurTheory.Format.Wide
