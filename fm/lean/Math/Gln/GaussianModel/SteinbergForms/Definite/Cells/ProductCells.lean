import Gln.GaussianModel.SteinbergForms.Definite.Cells.Defs
import Gln.GaussianModel.SteinbergForms.Definite.Cells.StableSubspacePairing

noncomputable section

namespace SteinbergForms.Definite.Cells

open Function Finset
open scoped MatrixGroups symmDiff

variable [Datum] {x : LocalSL} {c : Facet} {k : ℕ} {σ : Fin 2 → Set Lat}

def chains (c : Facet) (i : Fin 2) : Set Lat := chain (c.1 i) (c.2.out i)

theorem coset_eq {S} {g h : LocalSL} : (g : LocalSL ⧸ parahoric S) = h ↔ ∀ i, chain (S i) (g i) = chain (S i) (h i) := by
  rw [QuotientGroup.eq]; simp [parahoric, Minors.mem_faceStabiliser, chain_eq_iff]

theorem chains_mk (S) (g : LocalSL) (i) : chains ⟨S, g⟩ i = chain (S i) (g i) := coset_eq.1 (QuotientGroup.out_eq' _) i

theorem types_chains (c i) : types (chains c i) = c.1 i := types_chain ..

theorem chains_smul (x : LocalSL) (c : Facet) (i) : chains (x • c) i = move (x i) '' chains c i := by
  obtain ⟨S, g⟩ := c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [chains_mk, ← chain_mul]; exact chains_mk S (x * g) i

theorem chains_injective : Injective chains := fun ⟨S, g⟩ ⟨T, h⟩ e => by
  obtain rfl : S = T := funext fun i => by simpa only [types_chains] using congr(types ($e i))
  rw [← QuotientGroup.out_eq' g, coset_eq.2 (congrFun e), QuotientGroup.out_eq']

theorem exists_chains (h : ∀ i, IsCell (σ i)) : ∃ c, chains c = σ := by
  choose g e using fun i => (h i).exists_chain
  exact ⟨_, funext fun i => (chains_mk (fun i => types (σ i)) g i).trans (e i)⟩

def fixedPairs (s : ℤ) (x : LocalSL) : Set (Fin 2 → Set Lat) := {σ | (∀ i, σ i ∈ fixed (x i)) ∧ ∏ i, sign (σ i) = s}

theorem chain_mem {S} {x g : SL(n, ℚ_[ℓ])} : chain S g ∈ fixed x ↔ S.Nonempty ∧ move x '' chain S g = chain S g :=
  and_congr ⟨fun h => by simpa using h.types_nonempty, (isCell_chain · g)⟩ (by rw [← chain_mul, chain_eq]; simp [chain])

theorem fixedCells_eq (lt : k < 2) : fixedCells k x = chains ⁻¹' fixedPairs ((-1) ^ k) x := Set.ext fun c => by
  have e (j : ℕ) : (-1 : ℤ) ^ j = (-1) ^ k ↔ j % 2 = k := by
    rw [neg_one_pow_eq_pow_mod_two]
    obtain e | e := j.mod_two_eq_zero_or_one <;> interval_cases k <;> simp [e]
  have f (i) : chains c i ∈ fixed (x i) ↔ (c.1 i).Nonempty ∧ chains (x • c) i = chains c i := by rw [chains_smul]; exact chain_mem
  simp only [fixedCells, fixedPairs, Set.preimage, Set.mem_ofPred, f, forall_and, ← funext_iff, chains_injective.eq_iff, sign, types_chains, prod_pow_eq_pow_sum, e,
    faces, mem_filter, mem_univ, true_and]
  exact and_right_comm

theorem bijOn_chains (lt : k < 2) (x) : Set.BijOn chains (fixedCells k x) (fixedPairs ((-1) ^ k) x) := by
  rw [fixedCells_eq lt]
  exact ⟨fun _ => id, chains_injective.injOn, fun σ h => (exists_chains fun i => (h.1 i).1).imp fun _ e => ⟨by rwa [Set.mem_preimage, e], e⟩⟩

theorem pairing {W i} (w : IsProper W) (h : ∀ y, Commute y (x i) → move y W = W) :
    ∃ f, Set.BijOn f (fixedCells 0 x) (fixedCells 1 x) ∧ ∀ δ, Commute δ x → ∀ c ∈ fixedCells 0 x, f (δ • c) = δ • f c := by
  let T (σ : Fin 2 → Set Lat) := update σ i (σ i ∆ first W (σ i))
  have inv : Involutive T := fun σ => by simpa [T] using involutive_toggle W (σ i)
  have maps (s) : Set.MapsTo T (fixedPairs s x) (fixedPairs (-s) x) := fun σ p => by
    have t := w.toggle (h _ (.refl _)) (p.1 i)
    refine ⟨(forall_update_iff σ fun i σ => σ ∈ fixed (x i)).2 ⟨t.1, fun j _ => p.1 j⟩, ?_⟩
    simp [← p.2, Fin.prod_univ_succAbove _ i, T, t.2, -Fin.prod_univ_two]
  have b := (Set.InvOn.bijOn ⟨fun σ _ => inv σ, fun σ _ => inv σ⟩ (maps 1) (maps (-1))).comp (bijOn_chains two_pos x)
  have e {c} (p : c ∈ fixedCells 0 x) : chains (invFun chains (T (chains c))) = T (chains c) := invFun_eq (exists_chains fun i => ((b.1 p).1 i).1)
  refine ⟨invFun chains ∘ T ∘ chains, ?_, fun δ k c p => chains_injective (funext fun j => ?_)⟩
  · exact ((bijOn_chains one_lt_two x).symm ⟨fun _ p => invFun_eq (exists_chains fun i => (p.1 i).1), fun c _ => leftInverse_invFun chains_injective c⟩).comp b
  have q : δ • c ∈ fixedCells 0 x := ⟨p.1, by rw [smul_smul, ← k.eq, mul_smul, p.2]⟩
  simp only [comp_apply, e q, chains_smul, e p]
  obtain rfl | z := eq_or_ne j i
  · simp only [T, update_self, chains_smul, first_move (h (δ j) (congrFun k.eq j)), Set.image_symmDiff (move _).injective]
  · simp only [T, update_of_ne z, chains_smul]

theorem fixedPairs_eq (h : ∀ i, (fixed (x i)).Finite) (s) :
    fixedPairs s x = (Fintype.piFinset fun i => (h i).toFinset).filter fun σ => ∏ i, sign (σ i) = s := by ext; simp [fixedPairs]

theorem finite (h : ∀ i, (fixed (x i)).Finite) (k) : (fixedCells k x).Finite := by
  obtain e | ⟨c, p, -⟩ := (fixedCells k x).eq_empty_or_nonempty
  · simp [e]
  simp only [faces, mem_filter] at p
  rw [(bijOn_chains (by omega) x).finite_iff_finite, fixedPairs_eq h]; exact finite_toSet _

theorem ncard_eq (h : ∀ i, (fixed (x i)).Finite) (e : ∀ i, ∑ σ ∈ (h i).toFinset, sign σ = -1) : (fixedCells 0 x).ncard = (fixedCells 1 x).ncard + 1 := by
  have s := prod_univ_sum (fun i => (h i).toFinset) fun _ => sign
  have t (σ : Fin 2 → Set Lat) : ∏ i, sign (σ i) = (if ∏ i, sign (σ i) = (-1) ^ 0 then 1 else 0) - if ∏ i, sign (σ i) = (-1) ^ 1 then 1 else 0 := by
    obtain e | e : ∏ i, sign (σ i) = 1 ∨ ∏ i, sign (σ i) = -1 := by simpa only [sign, prod_pow_eq_pow_sum] using neg_one_pow_eq_or ℤ _
    all_goals rw [e]; rfl
  rw [sum_congr rfl fun σ _ => t σ, sum_sub_distrib, sum_boole, sum_boole, Fin.prod_univ_two, e, e] at s
  rw [(bijOn_chains two_pos x).ncard_eq, (bijOn_chains one_lt_two x).ncard_eq, fixedPairs_eq h, fixedPairs_eq h, Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

end SteinbergForms.Definite.Cells
