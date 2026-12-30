import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.Main

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell
open SteinbergRankThree.Pads (tower Mild exists_absorbs)

variable (M : Type*) [CommMonoid M] in
theorem exists_narrow_pad (c : ℕ) (f : Polynomial ℕ) {δ : ℝ} (d : 0 < δ) : ∃ g, ∀ T : Finset ℕ, ∃ θ > 0, ∀ {e e' : M → ℝ} {Z : ℝ → M} {F c'},
    (∀ A B, A ∣ B → e' A ≤ e' B) → (∀ w, Mild e c (Z w)) → (∀ w, Mild e' c (Z w)) → Mild e c' F → Mild e' c' F →
      (∀ᶠ w in atTop, ∀ Y, e' (Z w * Y) ≤ e' Y + θ) → ∃ L : ℕ, ∀ᶠ w in atTop, ∀ I, ∃ V P, P ∣ tower Z w (I \ T) g * F ^ L ∧
        e (tower Z w I f * F * V) ≤ e V + δ ∧ e' (tower Z w I f * F * V * P) ≤ e' P + δ := by
  obtain ⟨g, G⟩ := exists_absorbs M c f d
  obtain ⟨h, H⟩ := exists_absorbs M c (f + g) (half_pos d)
  refine ⟨h, fun T => ?_⟩
  obtain ⟨θ, p, small⟩ := exists_pos_mul_lt (half_pos d) (∑ i ∈ T, (((f + g).eval i : ℕ) : ℝ))
  refine ⟨θ, p, fun {e e' Z F c'} mono z z' a a' still => ?_⟩
  obtain ⟨K, G⟩ := G z a
  obtain ⟨L, H⟩ := H z' (a'.pow (K + 1))
  use (K + 1) * L
  filter_upwards [(eventually_all_finset T).2 fun i _ => (tendsto_id.atTop_div_const (pow_pos two_pos i)).eventually still] with w still I
  have top : ∀ Y, e' (tower Z w T (f + g) * Y) ≤ e' Y + (∑ i ∈ T, (((f + g).eval i : ℕ) : ℝ)) * θ := by
    clear small
    intro Y
    induction T using Finset.cons_induction with
    | empty => simp [tower]
    | cons i T _ ih =>
      rw [forall_mem_cons] at still
      rw [tower, prod_cons, sum_cons]
      induction (f + g).eval i with
      | zero => simpa [tower] using ih still.2
      | succ m ih => rw [_root_.pow_succ', mul_assoc, mul_assoc]; grw [show e' (Z (w / 2 ^ i) * _) ≤ _ from still.1 _, ← mul_assoc, ih]; push_cast; linarith
  obtain ⟨V, v, G⟩ := G w I
  obtain ⟨P, q, H⟩ := H w (I \ T)
  refine ⟨V, P, by rwa [pow_mul], G, ?_⟩
  refine (mono _ _ ?_).trans ((top (tower Z w (I \ T) (f + g) * F ^ (K + 1) * P)).trans (by linarith))
  calc _ ∣ tower Z w I f * F * (tower Z w I g * F ^ K) * P := by gcongr
    _ = tower Z w I (f + g) * F ^ (K + 1) * P := by simp only [tower, Polynomial.eval_add, _root_.pow_add, prod_mul_distrib, _root_.pow_one]; ac_rfl
    _ ∣ tower Z w (T ∪ I \ T) (f + g) * F ^ (K + 1) * P := by gcongr; exact prod_dvd_prod_of_subset _ _ _ (by simp)
    _ = _ := by simp only [tower, prod_union disjoint_sdiff, mul_assoc]


variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {𝒯 : Set (Fn.Sub Unit)} {ε a w : ℝ} {α : Cell G}

namespace Functions

theorem Realisation.within_of_dvd {ρ : 𝓕.Realisation} {X Y : FullSys Fn} (h : ρ.v.Within ε a (push ρ.emb X)) (d : Y ∣ X) :
    ρ.v.Within ε a (push ρ.emb Y) := by
  obtain ⟨Z, rfl⟩ := d
  rw [Submonoid.coe_mul, map_mul] at h
  simpa using h.of_covers (ρ.over_full Y) (Sys.covers_mul ρ.v.rich (ρ.over_full Y) (ρ.over_full Z))

omit [Complete Fn] in
@[simp] theorem level_one (X : FullSys Fn) : 𝓕.level X 1 = X := Subtype.ext (by obtain ⟨_, A, -, -, rfl⟩ := X; simp)

variable [IsRich E] {I : Type} [Finite I] {ρ : I → 𝓕.Realisation} (τ : I → Scaling G) (r : ∀ i, (ρ i).HasRates 𝒯) (b : HasBalls G)
include r b

theorem exists_tame_has (c : ∀ i, (ρ i).S.IsCell ((τ i).app α)) (p : 0 < w) (l : ∀ i, (ρ i).S.bound • α.peak ≤ fun _ => w) (e : 0 < ε) :
    ∃ X ∈ 𝓕.tame 𝒯, ∀ i, ∀ s > 0, (ρ i).v.Has ε (s • w • (τ i).scale) (s • (τ i).app α) (push (ρ i).emb (𝓕.level X s)) := by
  have one i : ∃ X ∈ 𝓕.tame 𝒯, ∀ s > 0, (ρ i).v.Has ε (s • w • (τ i).scale) (s • (τ i).app α) (push (ρ i).emb (𝓕.level X s)) := by
    obtain ⟨A, h⟩ := (ρ i).exists_fraction ((τ i).scale_pos.smul p) (c i).ne_zero (c i).small (fun j => by
      simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right (l i j) ((τ i).scale_pos j).le) (half_pos e)
    obtain ⟨B, q, d, X, x, eq⟩ := (r i).exists_tame (A := A) b (by simpa [exc] using (h 1 (by simp)).over.pos) (half_pos (half_pos e))
    refine ⟨X, x, fun s s0 => ?_⟩
    rw [coe_conj, ← eq, push_sys, push_sys, Lax.map_top, Lax.map_top]
    exact ((h (fun _ => s) fun _ => s0).move (δ := ε / 2 / 2) ((ρ i).mem _) (by simpa [exc] using q) (by simpa [exc] using d)).mono (by linarith)
  choose X x h using one
  have := Fintype.ofFinite I
  refine ⟨∏ i, X i, prod_mem fun i _ => x i, fun i s s0 => ?_⟩
  obtain ⟨Y, eq⟩ := dvd_prod_of_mem X (mem_univ i)
  rw [eq, level, map_mul, Submonoid.coe_mul, map_mul]
  exact (h i s s0).mul_right ((ρ i).over_full _)

theorem exists_wide (k : ∀ i, (ρ i).v.Corrects) : ∃ N ∈ 𝓕.tame 𝒯, ∀ᶠ r : ℕ in atTop, ∀ᶠ β in G.thin, ∃ F ∈ 𝓕.tame 𝒯, ∀ i J, ∀ c > (0 : ℝ),
    (ρ i).v.Has (9 * 2⁻¹ ^ r) ((c * 2 ^ J) • (τ i).scale) (c • (τ i).app β)
      (push (ρ i).emb ↑(tower (𝓕.level N) (c * 2 ^ J) (range (J + 1)) ((.C r + .X) ^ 2) * 𝓕.level F c)) := by
  have cells := eventually_all.2 fun i => (τ i).tendsto_app_thin.eventually (ρ i).S.thin_isCell
  have low : ∀ᶠ α : Cell G in G.thin, ∀ i, (ρ i).S.bound • α.peak ≤ fun _ => 1 := eventually_all.2 fun i =>
    (thin_peak_le (Width.pos_one.smul (inv_pos.2 (ρ i).S.bound_pos))).mono fun _ h j => (le_inv_mul_iff₀ (ρ i).S.bound_pos).1 (h j)
  obtain ⟨ε₀, h, e⟩ := ((eventually_all.2 fun i => (k i).has_tower (τ i)).and self_mem_nhdsWithin).exists
  obtain ⟨γ, h, c, l⟩ := ((eventually_all.2 h).and (cells.and low)).exists
  obtain ⟨N, n, z⟩ := exists_tame_has τ r b c one_pos l e
  refine ⟨N, n, (eventually_all.2 h).mono fun m h => ?_⟩
  filter_upwards [eventually_all.2 h, cells, low] with β h c l
  obtain ⟨F, f, y⟩ := exists_tame_has (w := m + 1) (ε := 2⁻¹ ^ m) τ r b c (by positivity) (fun i => (l i).trans fun _ => by simp) (by positivity)
  exact ⟨F, f, fun i J c p => by simpa [tower] using h i p (by simpa using z i) (y i c p) J⟩

end Functions
end SteinbergForms
