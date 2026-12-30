import Gln.GaussianModel.RationalPoints.Statement.Examples
import Gln.GaussianModel.RationalPoints.Scalars.SeparablyClosed
import Gln.GaussianModel.Foundations.Integers.Main

namespace GaussianFoundations.Points
open Integers Lin.Sub

theorem isExample {L : Lin} [World L] [Integers.Large L] (Θ : Integers.Theta L) (h : ∀ (n : ℕ) (x : L.M), n ≠ 0 → n • x = 0 → x = 0) : IsExample L := by
  obtain ⟨x, ne⟩ : ∃ x : L.M, x ≠ 0 := by
    by_contra! e
    simpa using congrArg rk (show (⊤ : L.Sub Unit) = ⊥ from bot_unique fun _ _ => funext fun _ => e _)
  obtain ⟨k, _, g, _, s, -⟩ := exists_ground L ⟨x, mt (h 2 x two_ne_zero) ne⟩
  exact ⟨inferInstance, inferInstance, ‹_›, k, _, g,
    charZero_of_inj_zero fun n e => by_contra fun p => ne (h n x p (by rw [← Nat.cast_smul_eq_nsmul k, e, zero_smul])), _, s, Θ, _, Θ.cover, Flow.line.lie, rfl⟩

theorem exampleExists : ExampleExists := by
  obtain ⟨L₀, _, 𝓜, C, H, swaps⟩ := ChargedBitModelsWithSwapsExist.out ℚ
  obtain ⟨_, L, _, Λ, Z, q, c, lie, lip, -⟩ := GaussianFoundations.Theta.exists_code 𝓜 H one_ne_zero GaussianFoundations.Theta.ratPrimes
  have := GaussianFoundations.Theta.finite_ker q lie
  obtain ⟨L', _, φ, -, large⟩ := GaussianFoundations.Large.exists_large (P := Nat.Primes) c.toPrimeDivisors (Λ.hasSwaps_neutral fun _ => swaps _ fun _ => id)
  obtain ⟨B, u, h, ne⟩ := exists_invariant c lip
  refine ⟨L', _, isExample (Integers.Theta.map ⟨c.toPrimeDivisors, B, u, h.ht_le.imp fun _ k t => by simpa using And.intro (h.bdl (Z.real t)) (k (Z.real t)),
    h.congruent.imp fun _ k h p => (k h p).mono fun p k t j l => ?_, _, _, ne⟩ φ.weak) fun n x p z => ?_⟩
  swap
  · have e := GaussianFoundations.Theta.pos_ratPrimes q p
    dsimp only at e
    simpa only [Z.pos_mul, Z.pos_pow, e, Z.pos_real, Z.exp_real] using k (Z.real t) j l
  obtain ⟨D, d⟩ := GaussianFoundations.Theta.Bubble.admissible_of_terms (a := fun m => .diagonal fun _ : Unit × Fin m.factorial => (n : ℚ)⁻¹)
      (fun _ : Unit => (n : ℚ)⁻¹) 1 fun m i j => by
    obtain rfl | e := eq_or_ne i j
    exacts [⟨(), 0, 0, 0, 1, by simp [Nat.one_le_iff_ne_zero, m.factorial_ne_zero]⟩, ⟨(), 0, 0, 1, 0, by simp [e]⟩]
  let a : GaussianFoundations.Large ℚ := ⟨fun _ => .diagonal fun _ => (n : ℚ)⁻¹, D, fun v m i j => by simpa [Matrix.diagonal] using d v m ((), i) ((), j)⟩
  have one : n • 𝓜.act a = 1 := by
    rw [← map_nsmul, show n • a = 1 by ext m i j; change n • Matrix.diagonal _ i j = (1 : Matrix _ _ ℚ) i j; simp [Matrix.diagonal, Matrix.one_apply, p], 𝓜.act.map_one]
  have e : (ker (n • 1 : Mat Unit Unit) : L₀.Sub Unit) ≤ ⊥ := fun x m => funext fun i => by
    rw [← show n • 𝓜.act a (x i) = x i from congr($one _), ← map_nsmul, show n • x i = 0 by simpa using congrFun (mem_bot.1 (mem_comap.1 m)) i]; simp
  have e := φ.mono ((Λ.to_bot.comap (n • 1)).le Λ.to_bot fun _ => e)
  rw [Hom.map_comap, Lax.map_bot] at e
  exact congrFun (@e (fun _ => x) (by simpa [funext_iff] using z)) ()

end GaussianFoundations.Points
