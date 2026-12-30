import Gln.Reciprocity.FontaineMazur.Model.Limit.Degree

noncomputable section

open Filter Topology ValuedModule RankModule MetricLattice NumberField Matrix FontaineMazurTheory.Model
open Fintype (card)

namespace FontaineMazurTheory.Format

variable {J ι κ : Type} [Fintype J] [Fintype ι] [Fintype κ]

section Tile

variable {R : Type} [CommRing R] {M : ValuedModule R} (e : J × ι ≃ κ)

def tile (S : J → M.Sub ι) : M.Sub κ := Sub.pi ((Equiv.sigmaEquivProd J ι).trans e) S

@[simp] theorem mem_tile {S : J → M.Sub ι} {x} : x ∈ tile e S ↔ ∀ j, (fun i => x (e (j, i))) ∈ S j := Sub.mem_pi

theorem tile_inf (S T : J → M.Sub ι) : tile e S ⊓ tile e T = tile e fun j => S j ⊓ T j := by
  ext; simp [forall_and]

theorem tile_sup (S T : J → M.Sub ι) : tile e S ⊔ tile e T = tile e fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (Sub.pi_mono fun _ => le_sup_left) (Sub.pi_mono fun _ => le_sup_right))
    (Sub.le_def.2 fun x hx => ?_)
  simp only [mem_tile, Sub.mem_sup] at hx ⊢
  choose y hy z hz eq using hx
  exact ⟨fun k => y (e.symm k).1 (e.symm k).2, by simpa, fun k => z (e.symm k).1 (e.symm k).2, by simpa,
    funext fun k => by simpa using congrFun (eq (e.symm k).1) (e.symm k).2⟩

theorem dim_tile {M : RankModule R} (S : J → M.Sub ι) : dim (tile e S) = ∑ j, dim (S j) := dim_pi ..

end Tile

variable {K : Type} [Field K] [NumberField K] {X : AdelicModel K} {S S' : X.M.Sub ι} {U : X.M.Sub κ} {a b R : ℝ}

structure DegAtLeast (X : AdelicModel K) (S : X.M.Sub ι) (a : ℝ) : Prop where
  mem : S ∈ X.definableSubspaces ι
  le : a ≤ X.degree.boxDeg 1 S

theorem DegAtLeast.mono (h : DegAtLeast X S a) (le : b ≤ a) : DegAtLeast X S b := ⟨h.mem, le.trans h.le⟩

theorem boxDeg_le (h : S ∈ X.definableSubspaces ι) : X.degree.boxDeg 1 S ≤ 4 * card ι := by
  refine (SubspaceHeight.boxDeg_le_sum (ϱ := 1) h (by simp)).trans ((Finset.sum_le_sum (g := fun _ => 4) fun _ _ => ?_).trans (by simp [mul_comm]))
  rw [Pi.one_apply]
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + 1 by norm_num)]

theorem degAtLeast_bot : DegAtLeast X (⊥ : X.M.Sub ι) 0 := ⟨X.degree.isClosedUnderMatrices.bot ι, by simp⟩

theorem degAtLeast_top : DegAtLeast X (⊤ : X.M.Sub ι) (-card ι) :=
  have mem := X.degree.isClosedUnderMatrices.top X.degree.top_mem ι
  ⟨mem, (neg_le_neg ((X.degree.top_le ι).trans (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_two_lt_d9])))).trans (SubspaceHeight.neg_le_boxDeg mem)⟩

theorem slope_of_rowNorm {t : Matrix κ ι (𝓞 K)} (one : 1 ≤ R) (rows : ∀ j, t.rowNorm j + 1 ≤ R) (s : Finset _)
    (a : _ → ι → ℝ) (b : _ → κ → ℝ) (le : ∀ 𝔭 j i, t j i ≠ 0 → a 𝔭 i ≤ b 𝔭 j) (hS : S ∈ X.definableSubspaces ι)
    (hU : U ∈ X.definableSubspaces κ) :
    letI d {ι} [Fintype ι] (a : _ → ι → ℝ) (S : X.M.Sub ι) := X.degree.boxDeg 1 S +
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * volume (X.lattices 𝔭).toIntegralStructure (a 𝔭) S
    d a S + d b U ≤ d a (S.infComap (t.mapAlgebraMap K) U) + d b (S.mapSup (t.mapAlgebraMap K) U) + Real.log R * card κ := by
  have := X.degree.slope_inequality (s := s) hS hU (ϱ := 1) (υ := 1) (τ := R • 1) (by simp) (by simp)
    (t := t) (fun j => by simpa [rowNorm] using rows j)
    (c := 1) (x := fun 𝔭 => Volume.weights (a 𝔭) X.M) (z := fun 𝔭 => Volume.weights (b 𝔭) X.M)
    ⟨t, by simp, fun 𝔭 _ => Volume.mapsReesLattice_weights _ _ (le 𝔭)⟩
  rw [SubspaceHeight.boxDeg_smul (X.degree.isClosedUnderMatrices.mapSup hS _ hU) (by simp) (by linarith)] at this
  have bound := mul_le_mul_of_nonneg_left
    ((dim_mono (le_top (a := S.mapSup (t.mapAlgebraMap K) U))).trans_eq dim_top) (Real.log_nonneg one)
  have one : meanLogAbs ((1 : 𝓞 K) : K) = 0 := by simp [meanLogAbs]
  simp only [GlobalLattices.degreeChange, ← Volume.volume_def, one] at this
  linarith

theorem DegAtLeast.ops (hS : DegAtLeast X S a) (hU : DegAtLeast X U b) {t : Matrix κ ι (𝓞 K)} (one : 1 ≤ R)
    (rows : ∀ j, t.rowNorm j + 1 ≤ R) :
    DegAtLeast X (S.infComap (t.mapAlgebraMap K) U) (a + b - (Real.log R + 4) * card κ) ∧
      DegAtLeast X (S.mapSup (t.mapAlgebraMap K) U) (a + b - Real.log R * card κ - 4 * card ι) := by
  have := slope_of_rowNorm one rows ∅ 0 0 (by simp) hS.mem hU.mem
  have h1 := X.degree.isClosedUnderMatrices.infComap hS.mem (t.mapAlgebraMap K) hU.mem
  have h2 := X.degree.isClosedUnderMatrices.mapSup hS.mem (t.mapAlgebraMap K) hU.mem
  simp only [Finset.sum_empty] at this
  exact ⟨⟨h1, by linarith [hS.le, hU.le, boxDeg_le h2]⟩, h2, by linarith [hS.le, hU.le, boxDeg_le h1]⟩

theorem DegAtLeast.inf_sup (hS : DegAtLeast X S a) (hS' : DegAtLeast X S' b) :
    DegAtLeast X (S ⊓ S') (a + b - 5 * card ι) ∧ DegAtLeast X (S ⊔ S') (a + b - 5 * card ι) := by
  classical
  have := hS.ops hS' (t := 1) (R := Real.exp 1) (by simp) fun j => le_trans
    (by rw [rowNorm, Finset.sum_eq_single j] <;> simp +contextual [house, one_apply_ne']) (Real.add_one_le_exp 1)
  rw [show (1 : Matrix ι ι (𝓞 K)).mapAlgebraMap K = 1 by simp, Sub.infComap_one, Sub.mapSup_one, Real.log_exp] at this
  exact ⟨this.1.mono (by linarith), this.2.mono (by linarith)⟩

theorem DegAtLeast.tile (e : J × ι ≃ κ) {S : J → X.M.Sub ι} {a : J → ℝ} (h : ∀ j, DegAtLeast X (S j) (a j)) :
    DegAtLeast X (tile e S) (∑ j, a j) := by
  classical
  let V (s : Finset J) := Format.tile e fun j => if j ∈ s then S j else ⊥
  have key (s) : V s ∈ X.definableSubspaces κ ∧ ∀ τ : κ → ℝ, (∀ j i, (if j ∈ s then 1 else 0) < τ (e (j, i))) →
      ∑ j ∈ s, a j ≤ X.degree.boxDeg τ (V s) := by
    induction s using Finset.induction with
    | empty => simp [V, Format.tile, (degAtLeast_bot (X := X)).mem]
    | insert j s hj ih =>
      let t : Matrix κ ι (𝓞 K) := .of fun k i => if k = e (j, i) then 1 else 0
      have act (x : ι → X.M.Carrier) (j' i) :
          (t.mapAlgebraMap K).onTuples _ x (e (j', i)) = if j' = j then x i else 0 := by
        by_cases c : j' = j <;> simp [t, onTuples_apply, c, apply_ite]
      have ker : (S j).infComap (t.mapAlgebraMap K) (V s) = ⊥ := le_bot_iff.1 <| Sub.le_def.2 fun x hx => by
        simpa only [act, hj, ite_true, ite_false] using (mem_tile e).1 (Sub.mem_infComap.1 hx).2 j
      have image : (S j).mapSup (t.mapAlgebraMap K) (V s) = V (insert j s) := by
        refine eq_of_le_of_dim_le (Sub.mapSup_le_iff.2 ⟨Sub.mem_hom.2 fun x hx => (mem_tile e).2 fun j' => ?_,
          Sub.pi_mono fun j' => by by_cases c : j' ∈ s <;> simp [c]⟩) ?_
        · simp only [act]
          by_cases c : j' = j
          · simpa [c]
          · simp only [c, ite_false]; exact zero_mem _
        have sum (s) : dim (V s) = ∑ j ∈ s, dim (S j) := by simp [V, dim_tile, apply_ite, dim_bot]
        have := dim_infComap (S j) (t.mapAlgebraMap K) (V s)
        rw [ker, ← Sub.mapSup_eq, sum, dim_bot] at this
        rw [sum, Finset.sum_insert hj]
        linarith
      refine ⟨image ▸ X.degree.isClosedUnderMatrices.mapSup (h j).mem _ ih.1, fun τ lt => ?_⟩
      let υ (k) := τ k - if (e.symm k).1 = j then 1 else 0
      have lt' (j' i) : (if j' ∈ s then 1 else 0) < υ (e (j', i)) := by
        by_cases c : j' = j <;> simpa [υ, c, hj] using lt j' i
      have := X.degree.slope_inequality (s := ∅) (h j).mem ih.1 (ϱ := 1) (υ := υ) (τ := τ) (by simp)
        (e.surjective.forall.2 fun p => (lt' p.1 p.2).trans_le' (by positivity)) (t := t)
        (e.surjective.forall.2 fun ⟨j', i⟩ => by
          rw [Finset.sum_eq_single i (fun _ _ ne => by simp [t, house, ne.symm]) (by simp)]
          by_cases c : j' = j <;> simp [t, υ, c, house])
        (c := 1) (x := 0) (z := 0) ⟨t, by simp, by simp⟩
      have one : meanLogAbs ((1 : 𝓞 K) : K) = 0 := by simp [meanLogAbs]
      simp only [GlobalLattices.degreeChange, one, ker, image, Finset.sum_empty, SubspaceHeight.boxDeg_bot] at this
      rw [Finset.sum_insert hj]
      linarith [ih.2 υ lt', (h j).le]
  obtain ⟨mem, le⟩ := key .univ
  simp only [V, Finset.mem_univ, ite_true] at mem le
  refine ⟨mem, ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => X.degree.boxDeg 1 (Format.tile e S) + ε * dim (Format.tile e S))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (eventually_nhdsWithin_of_forall fun ε (pos : 0 < ε) => ?_)⟩
  have := le (Real.exp ε • 1) (by simp [pos])
  rwa [SubspaceHeight.boxDeg_smul mem (by simp) (Real.exp_pos ε), Real.log_exp] at this

end FontaineMazurTheory.Format
