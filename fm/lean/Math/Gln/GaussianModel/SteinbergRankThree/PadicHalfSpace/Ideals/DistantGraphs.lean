import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.Schwarz

noncomputable section
namespace SteinbergRankThree.Half.Ideals
open scoped NNReal
open Function Set Filter

variable [Datum]

theorem schwarz_tube : ∃ C : ℝ≥0, ∀ {𝕜} {Q : Type} [Leaf Q] {φ : Q → Hs} {B : Q → ℝ≥0} {R n : ℕ} {c},
    ∀ H ∈ Sec 𝕜 {z ∈ region (Q × Hs) R | gap (φ z.1) z.2 < 1} fun z => c * (B z.1 * canon z.2) ^ n,
    (∀ z ∈ region _ R, gap (φ z.1) z.2 = 0 → H z = 0) →
    ∀ z ∈ region _ R, gap (φ z.1) z.2 < 1 → ‖H z‖₊ ≤ c * (B z.1 * canon z.2) ^ n * (C * gap (φ z.1) z.2) ^ 1 := by
  refine schwarz_near.imp fun C ⟨_, h⟩ {𝕜 Q _ φ B R n c} H ⟨f, b⟩ o ⟨q, z⟩ m g => ?_
  obtain l | l := le_total 1 (C * gap (φ q) z)
  · exact le_mul_of_le_of_one_le (b _ ⟨m, g⟩) (one_le_pow₀ l)
  obtain ⟨s, h⟩ := h _ _ l
  obtain ⟨k, f⟩ := f.exists_slice q
  have r {y} (t : spread (φ q) y = 1) : (q, y) ∈ region _ R := by
    rw [mem_region_prod, mem_region_iff_height (P := Hs)] at m ⊢
    rwa [← height_congr t, height_congr s]
  simp only [Prod.forall, mem_ofPred] at o b ⊢
  refine h k (fun y => H (q, y)) 1 (c * (B q * canon z) ^ n) f (f.zeroAt_one.2 (o q (φ q) (r (spread_self _)) (gap_self _))) fun y t g => ?_
  rw [← canon_congr s, canon_congr t]; exact b q y ⟨r t, g⟩

theorem nef_family : ∃ ε > (0 : ℝ≥0), ∀ L : ℝ≥0, ∃ K : ℝ≥0, ∀ {𝕜} {Q ι : Type} [Leaf Q] {κ : Q → ℝ≥0} (φ : ι → Q → Hs) {n}, 3 ≤ n → Nef 𝕜 κ →
    (∀ q, 0 < κ q) → (∀ i, IsFn 𝕜 (φ i)) → (∀ i, ∃ j : Q → Cl, IsFn 𝕜 j ∧ ∀ q, κ q = ‖j q‖₊ * canon (φ i q)) →
    (∀ p, ∃ θ ∈ Sec 𝕜 univ (κ ^ 2), ‖θ p‖₊ = κ p ^ 2 ∧ ∀ q, ε * κ q ^ 2 < ‖θ q‖₊ → ∀ i, spread (φ i p) (φ i q) ≤ L) →
    (∀ R, ∃ M, ∀ p ∈ region Q R, ∀ q ∈ region Q R, ∀ i, spread (φ i p) (φ i q) ≤ M) →
    (∀ i j q, spread (φ i q) (φ j q) ≤ K → i = j) →
    Extends 𝕜 (fun z : Q × Hs => (κ z.1 * canon z.2) ^ n) (fun i => {z | φ i z.1 = z.2}) →
    Nef 𝕜 fun z : Q × Hs => (κ z.1 * canon z.2) ^ n * ∏ᶠ i, gap (φ i z.1) z.2 := by
  obtain ⟨C, schwarz⟩ := schwarz_tube
  obtain ⟨e, big⟩ := pow_unbounded_of_one_lt C one_lt_ell
  have ε0 := pow_pos (inv_pos.2 ell_pos) (e + 1)
  obtain ⟨A, pk⟩ := exists_peak ε0
  refine ⟨_, ε0, fun L => ⟨(L * (ℓ ^ 4 * A)) ^ 2 ⊔ ℓ ^ 4, fun {𝕜 Q ι _ κ} φ n l N p fφ unit peak bdd sep ext => ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  let w (z : Q × Hs) := κ z.1 * canon z.2
  have W : Nef 𝕜 w := (N.comp isFn_fst).mul ((nef_canon 𝕜).comp isFn_snd)
  have w0 (z) : 0 < w z := mul_pos (p _) (canon_pos _)
  have eq : w ^ 2 * w ^ (n + 1) = fun z => (κ z.1 * canon z.2) ^ (3 + n) := by ext1; simp only [w, Pi.mul_apply, Pi.pow_apply]; ring
  suffices h : Apart 𝕜 (w ^ 2) (w ^ (n + 1)) e fun i z => gap (φ i z.1) z.2 by simpa only [← Pi.mul_apply, eq] using h.nef_prod
  refine ⟨W.pow _, W.pow _, fun z => ⟨pow_pos (w0 z) _, pow_pos (w0 z) _⟩, fun i => ?_, fun _ _ => gap_le_one .., fun R => ?_,
    fun i => ⟨fun z => (z.1, φ i z.1), isFn_fst.prodMk ((fφ i).comp isFn_fst), by simp +contextual⟩, by simpa only [eq, gap_eq_zero], fun y => ?_, ?_⟩
  · obtain ⟨j, f, h⟩ := unit i
    convert ((W.pow n).mul (f.comp isFn_fst).nef).mul ((nef_gap 𝕜).comp (((fφ i).comp isFn_fst).prodMk isFn_snd)) using 1
    ext1 z; simp only [w, Pi.mul_apply, Pi.pow_apply, h]; ring
  · obtain o | ⟨q, m⟩ := (region Q R).eq_empty_or_nonempty
    · simp [o]
    obtain ⟨M, h⟩ := bdd R
    obtain ⟨S, s⟩ := pow_unbounded_of_one_lt (M * (ℓ ^ 4 * ℓ ^ R)) one_lt_ell
    refine (finite_apart (x := (φ · q)) (fun i j l => sep i j q (le_sup_of_le_right l)) S).subset fun i ⟨z, r, g⟩ => mem_region_iff_height.2 ?_
    rw [mem_region_prod] at r
    grw [height_le_spread (φ i z.1), h _ r.1 q m, height_le_spread z.2, spread_comm, spread_le_of_gap g, mem_region_iff_height.1 r.2, s]
  · obtain ⟨⟨u, fu, eu, du⟩, v, fv, ev, dv⟩ := And.intro (peak y.1) (pk 𝕜 y.2)
    have a (z) : ‖u z‖₊ ≤ κ z ^ 2 := fu.2 z trivial
    have b (z) : ‖v z‖₊ ≤ canon z ^ 2 := fv.2 z trivial
    refine ⟨fun z => u z.1 * v z.2, ⟨(fu.1.comp isFn_fst).mul (fv.1.comp isFn_snd), fun z _ => ?_⟩, ?_, ?_⟩ <;>
      simp only [nnnorm_mul, Pi.pow_apply, w, mul_pow, eu, ev]
    · grw [a, b]
    suffices h : ∀ i (z : Q × Hs), gap (φ i z.1) z.2 < 1 → (ℓ : ℝ≥0)⁻¹ ^ (e + 1) * (κ z.1 ^ 2 * canon z.2 ^ 2) < ‖u z.1‖₊ * ‖v z.2‖₊ →
        spread (φ i y.1) y.2 ≤ L * (ℓ ^ 4 * A) from fun i ⟨x, a, b⟩ j ⟨z, c, d⟩ => sep i j y.1 (le_sup_of_le_left (by
      grw [spread_triangle _ y.2, h i x a b, spread_comm, h j z c d, sq]))
    intro i z g l
    grw [spread_triangle _ (φ i z.1), du z.1 (lt_of_not_ge fun h => l.not_ge (by grw [h, b, mul_assoc])), spread_triangle _ z.2, spread_le_of_gap g,
      spread_comm, dv z.2 (lt_of_not_ge fun h => l.not_ge (by grw [h, a, mul_left_comm]))]
  · intro i R H b o z m g
    rw [eq] at b
    refine (schwarz (φ := φ i) (B := κ) (n := 3 + n) (c := (ℓ : ℝ≥0)⁻¹ ^ (e + 1)) H b o z m g).trans ?_
    have := ell_pos
    grw [big]; exact le_of_eq (by simp only [w, Pi.pow_apply, inv_pow]; field_simp; ring)

end SteinbergRankThree.Half.Ideals
