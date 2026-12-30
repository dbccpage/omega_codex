import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter Finset
open scoped NNReal Pointwise

variable [Datum] {𝕜 : Coef} {P ι : Type} [Leaf P] [Fintype ι] [Nonempty ι] {Y : Set P} {𝓡 : Finset (P → ℝ≥0)} {ω : ι → P → ℝ≥0}

theorem span_pow_le_iSup {s : Set (P → Cl)} (h : ∀ g ∈ s, ∃ a, g ∈ Sec 𝕜 Y (ω a)) (n : ℕ) :
    Submodule.span 𝕜.int s ^ (Fintype.card ι * n) ≤ ⨆ a, Sec 𝕜 Y (univ.sup ω ^ (Fintype.card ι * n - n) * ω a ^ n) := by
  classical
  rw [Submodule.span_pow, Submodule.span_le]
  intro f m
  obtain ⟨g, rfl⟩ := Set.mem_pow.1 m
  choose b k using fun i => h _ (g i).2
  obtain ⟨a, l⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := b) (n := n) (by simp)
  obtain ⟨t, u, e⟩ := exists_subset_card_eq l
  rw [List.prod_ofFn]
  refine Submodule.mem_iSup_of_mem a ⟨mem_Fn.1 (prod_mem fun i _ => mem_Fn.2 (k i).1), fun z y => ?_⟩
  rw [Finset.prod_apply, nnnorm_prod, ← prod_compl_mul_prod t]
  refine (mul_le_mul' (prod_le_pow_card _ _ (univ.sup ω z) fun i _ => ((k i).2 z y).trans (le_sup (f := ω) (mem_univ _) z))
    (prod_le_pow_card _ _ (ω a z) fun i m => (mem_filter.1 (u m)).2 ▸ (k i).2 z y)).trans_eq ?_
  simp [card_compl, e]

theorem sec_sup_le (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) (k : ∀ a, NefOn 𝕜 Y (ω a)) : ∀ᶠ n : ℕ in atTop,
    ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ ε > (0 : ℝ≥0), Sec 𝕜 Y (σ * univ.sup ω ^ ((Fintype.card ι + 1) * n)) ≤
      (⨆ a, Sec 𝕜 Y (σ * univ.sup ω ^ (Fintype.card ι * n) * ω a ^ n)) ⊔ Sec 𝕜 Y (ε • (σ * univ.sup ω ^ ((Fintype.card ι + 1) * n))) := by
  classical
  choose s i e using k
  have E : Set.EqOn (maxNorm (univ.biUnion s)) (univ.sup ω) Y := fun z m => by
    rw [maxNorm, sup_biUnion, Finset.sup_apply]; exact sup_congr rfl fun a _ => e a m
  have S (g) (m : g ∈ univ.biUnion s) : ∃ a, g ∈ Sec 𝕜 Y (ω a) := by
    obtain ⟨a, -, m⟩ := mem_biUnion.1 m
    exact ⟨a, i a g m, fun z y => e a y ▸ le_sup (f := (‖· z‖₊)) m⟩
  filter_upwards [d.generate (τ := 1) h (fun g m => (S g m).choose_spec.1) E ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩] with n G σ m ε p
  replace G := G σ m (Fintype.card ι * n) ε p
  rw [one_mul, add_comm n, ← add_one_mul] at G
  refine G.trans (sup_le_sup_right ?_ _)
  grw [span_pow_le_iSup S, Submodule.iSup_mul]
  refine iSup_mono fun a => Submodule.mul_le.2 fun f x g y => ?_
  convert mul_mem_Sec x y using 2
  rw [← pow_sub_mul_pow _ (Nat.le_mul_of_pos_left n (Fintype.card_pos (α := ι)))]; ring

end SteinbergRankThree.CoordinateGeneration
