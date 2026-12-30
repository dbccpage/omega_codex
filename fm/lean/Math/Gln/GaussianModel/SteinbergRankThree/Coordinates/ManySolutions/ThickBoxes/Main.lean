import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.IntegerSites
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Binomials.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.SpecialSites

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Half NumberField

variable [Datum] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ} {K : Lin} [Tensor K] [Complete K] [AdicAction (τ.outer 𝒱) K]

def Tilts {α : Type} (A : α → Addr → ℝ) (Y : α → L.Sub Unit) (r R : ℕ) (c ε : ℝ) : Prop := ∀ (u₀ : Addr) (u : Fin r → Addr),
  ∃ X, Neutral X ∧ rk X = c ∧ ∀ n : Fin r → ℤ, (∀ i, |n i| ≤ R) → ∀ a, 0 < A a (u₀ + ∑ i, n i • u i) → exc X (Y a) ≤ ε * c

theorem Tilts.triple {α F : Type} [AddCommGroup F] {A : α → Addr → ℝ} {Y : α → L.Sub Unit} {d R : ℕ} {c ε : ℝ} (h : Tilts A Y (3 * d) R c ε)
    (Φ : (Fin 3 → F) →+ Addr) (x : Fin 3 → F) (u : Fin d → F) : ∃ X, rk X = c ∧ ∀ y : Fin 3 → F,
      (∀ j, ∃ k : Fin d → ℤ, (∀ i, |k i| ≤ R) ∧ y j - x j = ∑ i, k i • u i) → ∀ a, 0 < A a (Φ y) → exc X (Y a) ≤ ε * c := by
  obtain ⟨X, -, r, near⟩ := h (Φ x) ((fun p => Φ (Pi.single p.1 (u p.2))) ∘ finProdFinEquiv.symm)
  refine ⟨X, r, fun y hy a p => ?_⟩
  choose k l e using hy
  refine near (k.uncurry ∘ finProdFinEquiv.symm) (fun _ => l ..) a (p.trans_eq (congrArg _ ?_))
  rw [← finProdFinEquiv.sum_comp]; simp only [Function.comp, Equiv.symm_apply_apply, ← map_zsmul, ← map_sum, ← map_add]
  congr 1; ext j; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Fintype.sum_prod_type_right]
  simp [← e]

theorem exists_thick (𝔇 : Deep W 𝒱 K) : ∃ (z₀ : Hs) (r : ℕ), ∀ {V : Set Addr} {𝒞 : Set G} (H : ℝ) {w : ℝ} (b : Fin 3 → D),
    IsCompact V → IsCompact 𝒞 → 0 < w → ∃ ε > 0, ∃ κ > 0, ∀ c > 0, ∀ T > 0, ∃ R, ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ {α : Type} [Finite α] {A : α → Addr → ℝ} {Y : α → L.Sub Unit}, Window V H A → (∀ a a' u, 0 < A a u → 0 < A a' u → a' = a) →
        (∀ a, Neutral (Y a)) → Tilts A Y r R c ε → ∀ g ∈ 𝒞, κ * c ≤ passing 𝕜 (fun a => 𝔇.hat (udiag 𝒱 L (Y a)))
          (thick z₀.vec (fun k => site z₀.vec (matL (b k))) T (fun _ : τ.outer 𝒱 => m) w (seen g A)) := by
  let x := Classical.arbitrary Special
  refine ⟨x.pt, 3 * Module.finrank ℚ x.F, fun {V 𝒞} H w b hV h𝒞 pw => ?_⟩
  obtain ⟨C, pC, coords⟩ := Thick.exists_coords x ((hV.prod h𝒞).image (f := fun p => p.1 * p.2⁻¹.1.1) (by fun_prop)) b
  obtain ⟨ε, pε, plain⟩ := Thick.exists_plain 𝔇 x.eig ⌈H⌉₊ (v := w / (4 * C)) (by positivity)
  refine ⟨ε, pε, (4 * C)⁻¹ ^ 3 / 2, by positivity, fun c pc T pT => ?_⟩
  obtain ⟨n, plain⟩ := plain c pc T pT
  obtain ⟨R, prog⟩ := Thick.exists_progression x.F n
  have one : 1 < ℓ := Nat.Prime.one_lt Fact.out
  refine ⟨R, coords.mono fun 𝕜 ⟨mem, vec, coords⟩ => ?_⟩
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt one).comp (tendsto_id.const_mul_atTop' three_pos)).eventually plain]
    with m plain α _ A Y win uniq hY tilts g hg
  obtain ⟨B, ξ, M, lo, hi, det, hM, eq, small⟩ := coords m
  let S := {p : α × D // matL p.2 ∈ matricesWithRowsInSubgroup m ∧ 0 < seen g A p.1 (addr p.2)}
  have small (s : S) := small s.1.2 s.2.1 ⟨(_, g), ⟨(win _ _ s.2.2).2, hg⟩, by simp⟩
  have lift {y : x.F} (h : IsIntegral ℤ y ∧ house y ≤ B) : ∃ z : 𝓞 x.F, algebraMap _ x.F z = y ∧ house (z : x.F) ≤ B := ⟨⟨y, h.1⟩, rfl, h.2⟩
  choose pos ep hp using fun s j => lift (small s 1 (.inl rfl) j)
  choose vel ev hv using fun s k j => lift (small s (b k) (.inr ⟨k, rfl⟩) j)
  simp only [mul_one] at ep
  have inj : pos.Injective := fun s t e => by
    have : s.1.2 = t.1.2 := ξ.injective (funext fun j => by rw [← ep, ← ep, e])
    exact Subtype.ext (Prod.ext (uniq _ _ _ t.2.2 (this ▸ s.2.2)) this)
  obtain ⟨X₀, -, r₀, -⟩ := tilts 0 0
  obtain ⟨_, ρ, nρ, le⟩ := plain lo (by simpa [r₀] using rk_le_card X₀) mem (Y := fun s : S => Y s.1.1) inj hp hv
    (fun _ => hY _) fun p l a => by
      by_cases! h : ∀ s, Ideal.Quotient.mk p.asIdeal ∘ pos s ≠ a
      · exact ⟨X₀, r₀, fun s e => (h s e).elim⟩
      obtain ⟨t, rfl⟩ := h
      obtain ⟨u, hu⟩ := prog B p l
      let Φ := (AddMonoidHom.mulRight g.1.1).comp (addr.toAddMonoidHom.comp ξ.symm.toAddMonoidHom)
      obtain ⟨X, r, near⟩ := tilts.triple Φ (ξ t.1.2) u
      refine ⟨X, r, fun s e => near (ξ s.1.2) (fun j => ?_) _ (by simpa [Φ, seen] using s.2.2)⟩
      rw [← ep, ← ep, ← map_sub]; refine hu _ (Ideal.Quotient.eq.1 congr($e j)) ?_
      rw [house, RingOfIntegers.val, map_sub, map_sub, two_mul]; exact norm_sub_le_of_le (hp s j) (hp t j)
  generalize hB : B ^ Module.finrank ℚ x.F = h at lo le
  rw [← Nat.cast_pow, hB] at hi
  have ph : 0 < h := lo.trans_lt' (by positivity)
  have key := fun d v => Thick.plain_le_thick ⟨pos, vel, ρ⟩ (x.eig.comp (algebraMap (𝓞 x.F) x.F)) (fun _ => by rw [RingHom.comp_apply]; exact mem _) (by simpa)
    x.pt vec b det hM (fun s : S => s.1.2) (fun s => s.1.1) (by simp only [eq, Function.comp_def, RingHom.comp_apply, ep, implies_true])
    (by simp only [eq, Function.comp_def, RingHom.comp_apply, ev, implies_true]) pT (m := m) (A := seen g A)
    (fun a δ i p => ⟨(win _ _ p).1.trans (Nat.le_ceil H), ⟨(a, δ), i, p⟩, rfl, rfl⟩) (fun a => 𝔇.hat (udiag 𝒱 L (Y a))) (d := d) (v := v) (w := w)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left le (by positivity)).trans
    (key (fun i => h * ⌈w / (4 * C) * τ.N i.2⌉₊) (h * (w / (4 * C))) (by positivity) ?_ ?_))
  · grw [← lo]; apply le_of_eq; push_cast; field
  · simpa only [Nat.cast_mul, mul_div_assoc, Function.comp] using
      ((tendsto_nat_ceil_mul_div_atTop (a := w / (4 * C)) (by positivity)).comp (τ.outer 𝒱).tendsto_cast).const_mul (h : ℝ)
  · grw [hi]; field_simp; norm_num

end SteinbergRankThree.Coordinates.Many
