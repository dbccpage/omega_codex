import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TestProducts
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.LargeDeviations

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Finset

theorem exists_amplify {d : ℝ} (pos : 0 < d) : ∃ ρ > 0, ∀ {L : Lin} [Tensor L] [ValuedField L] {N : Type} [Finite N] {G a b} {X : N → L.Sub Unit},
    SeparatedByTest G a b d X → 0 ≤ a → 0 ≤ b → ∀ α, (∀ i, α ≤ rk (X i) ∧ rk (X i) ≤ α + ρ) → ∀ S : Set Site, S.Countable → (∀ i, On S (X i)) →
      ∀ (m k : ℕ) (g : Fin m → Equiv.Perm Site), 0 < m → Pairwise (fun p q => Disjoint (g p '' S) (g q '' S)) → (1 - ρ) * m ≤ k →
        Parted G (m * a) (ρ * m * b) (Real.exp (-ρ * m) * α ^ m) fun i => atLeast univ (fun p => perm (g p) (X i)) k := by
  obtain ⟨δ, rfl⟩ : ∃ δ, d = 3 * δ := ⟨d / 3, by ring⟩
  have pδ : 0 < δ := by linarith
  obtain ⟨ρ₀, p₀, dev⟩ := exists_deviations pδ one_pos
  obtain ⟨ρ, pρ, l⟩ := exists_between (show 0 < min ρ₀ (min δ (δ ^ 2 / 4)) by positivity)
  simp only [lt_min_iff] at l
  obtain ⟨l₀, l₁, l₂⟩ := l
  refine ⟨ρ, pρ, fun {L} _ _ N _ G a b X ⟨Λ, n, θ, lθ, h⟩ pa pb α r S cS oS m k g pm dg lk => ?_⟩
  choose! M lM Z low Z' up gap using h
  obtain ⟨T, cT, ST, oΛ, o⟩ := Site.exists_large <| (Site.eventually_subset cS).and <| (eventually_lies Λ).and <| Filter.eventually_all.2 fun i =>
    (eventually_lies (M i)).and <| (eventually_on (Z i)).and (Filter.eventually_all.2 fun j => eventually_on (Z' i j))
  obtain ⟨f, c, -⟩ := exists_copies (Fin m) Set.countable_empty cT Set.countable_empty (by simp)
  obtain ⟨e, -, conj⟩ := (c.mono le_rfl ST).exists_perm (g' := g) ⟨by simp, by simp, dg⟩ Set.countable_empty cS
  suffices h : Parted G (m * a) (ρ * m * b) (Real.exp (-ρ * m) * α ^ m) fun i => atLeast univ (fun p => perm (f p) (X i)) k by
    simpa [conj _ (On.inr (oS _))] using h.copy e
  obtain ⟨Λ', n', -, h⟩ := exists_threshold univ c.pairwise fun p => ⟨n.copy (f p), Lies.image oΛ _⟩
  have pm : (0 : ℝ) < m := mod_cast pm
  have ce := Nat.le_ceil (δ * m)
  refine ⟨Λ', n', ⌈δ * m⌉₊ * θ, mul_lt_mul' (by nlinarith) lθ pb (by nlinarith), fun i gi => ?_⟩
  have big : 3 * δ ≤ rk (X i ⊓ Z i) := gi.elim fun j g => by linarith [gap i gi j g, exc_nonneg (X j) (Z' i j)]
  have small := (rk_mono (inf_le_left (b := Z i))).trans (r i).2
  have lα : δ ≤ α := by linarith
  have pα := pδ.trans_le lα
  have uα := (r i).1.trans (rk_le_one _)
  have tail (j A x) (px : 0 ≤ x) (oA : On T A) (h : (x + δ) * α ≤ rk (X j ⊓ A)) :
      exc (atLeast univ (fun p => perm (f p) (X j)) k) (atLeast univ (fun p => perm (f p) A) ⌈x * m⌉₊) ≤ Real.exp (-ρ * m) * α ^ m := by
    refine ((dev L m k _ α lα uα (fun _ => by rw [Emb.rk_eq]; linarith [(r j).2]) (le_trans (by gcongr) lk)).2 _ _ x _ c.pairwise
      (fun p => ⟨On.image (On.mono (oS j) ST) _, On.image oA _, by rwa [← Hom.map_inf, Emb.rk_eq]⟩) (Nat.ceil_lt_add_one (by positivity)).le).trans ?_
    gcongr
  obtain ⟨x, ex⟩ : ∃ x, rk (X i ⊓ Z i) = (x + δ) * α := ⟨rk (X i ⊓ Z i) / α - δ, by field_simp; ring⟩
  have px : 0 ≤ x := le_of_mul_le_mul_right (by linarith [mul_le_of_le_one_right pδ.le uα]) pα
  have ux : 0 ≤ 1 + δ - x := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left lα pδ.le]) pα
  obtain ⟨M', l, -, h⟩ := h (fun p => move (f p) (M i)) (fun p => ⟨(move _).mono (lM i gi), Lies.image (o i).1 _⟩) ⌈x * m⌉₊
  refine ⟨M', l, _, ?_, tail i _ x px (o i).2.1 ex.ge, fun j g => ⟨_, ?_, tail j _ _ ux ((o i).2.2 j) ?_⟩⟩
  · simpa using (h _ fun p => On.image (o i).2.1 _).1 (fun _ => a) fun p => ⟨pa, low_copy (low i gi) _⟩
  · refine (h _ fun p => On.image ((o i).2.2 j) _).2 θ (pb.trans lθ.le) (fun p => up_copy (up i gi j g) _) _ _ (le_trans ?_ (Nat.ceil_add_le _ _))
    rw [show (1 + δ - x) * m + x * m = δ * m + m by ring, Nat.ceil_add_natCast (by positivity)]; simp [add_comm]
  · linarith [gap i gi j g, excess_eq_rank_sub_rank_inf₂ (X j) (Z' i j), (r j).1, mul_le_of_le_one_right pδ.le uα]

end SteinbergRankThree.Separation
