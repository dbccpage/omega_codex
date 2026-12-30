import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.DiagonalWeight

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs Function Set Filter Ideals
open scoped NNReal MatrixGroups Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {ρ σ τ κ ω : P → ℝ≥0} {ι : Type} [Fintype ι]

def SemiNef (𝕜 : Coef) (Y : Set P) (ρ : P → ℝ≥0) : Prop := ∃ N > 0, NefOn 𝕜 Y (ρ ^ N)

namespace SemiNef
theorem of_nefOn (h : NefOn 𝕜 Y ρ) : SemiNef 𝕜 Y ρ := ⟨1, one_pos, h.pow 1⟩
theorem mul : SemiNef 𝕜 Y ρ → SemiNef 𝕜 Y σ → SemiNef 𝕜 Y (ρ * σ) := fun ⟨M, p, a⟩ ⟨N, q, b⟩ =>
  ⟨M * N, mul_pos p q, by convert (a.pow N).mul (b.pow M) using 1; ring⟩
theorem of_pow {n : ℕ} (p : 0 < n) : SemiNef 𝕜 Y (ρ ^ n) → SemiNef 𝕜 Y ρ := fun ⟨N, q, h⟩ => ⟨n * N, mul_pos p q, by rwa [pow_mul]⟩
theorem congr (h : SemiNef 𝕜 Y ρ) (e : EqOn ρ σ Y) : SemiNef 𝕜 Y σ := h.imp fun N h => ⟨h.1, h.2.congr fun _ y => congrArg (· ^ N) (e y)⟩
end SemiNef

theorem eventually_between (d : Domain 𝕜 Y) (h : NefOn 𝕜 Y κ) (p : ∀ z ∈ Y, 0 < κ z) :
    ∀ᶠ b : ℕ in atTop, ∀ z ∈ Y, (ℓ : ℝ≥0)⁻¹ ^ b ≤ κ z ∧ (ℓ : ℝ≥0)⁻¹ ^ b * κ z ≤ 1 := by
  obtain ⟨⟨B, u⟩, c, q, l⟩ := And.intro (d.exists_le h) (d.exists_pos h p)
  have t := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one inv_lt
  filter_upwards [t.eventually_le_const q, (t.mul_const B).eventually_le_const (u := 1) (by simp)] with n a b z y
  exact ⟨a.trans (l z y), by grw [u z y, b]⟩

variable (𝕜 Y ω) in
structure UnitCover (θ : ι → P → Cl) : Prop where
  isFn (i) : IsFn 𝕜 (θ i)
  isInv (i) : IsInv 𝕜 (θ i)
  ne_zero (i z) : θ i z ≠ 0
  le (i z) : ‖θ i z‖₊ ≤ ω z
  exists_eq : ∀ z ∈ Y, ∃ i, ‖θ i z‖₊ = ω z

namespace UnitCover
variable {θ : ι → P → Cl}
def part (_ : UnitCover 𝕜 Y ω θ) (i : ι) : Set P := {z ∈ Y | (ℓ : ℝ≥0)⁻¹ * ω z ≤ ‖θ i z‖₊}

theorem sup_eq (c : UnitCover 𝕜 Y ω θ) (z) (y : z ∈ Y) : Finset.univ.sup (‖θ · z‖₊) = ω z :=
  let ⟨i, e⟩ := c.exists_eq z y; (Finset.sup_le fun i _ => c.le i z).antisymm (Finset.le_sup_of_le (Finset.mem_univ i) e.ge)

theorem step (c : UnitCover 𝕜 Y ω θ) (d : Domain 𝕜 Y) (s : SemiNef 𝕜 Y σ) {b : ℕ} (w : ∀ z ∈ Y, (ℓ : ℝ≥0)⁻¹ ^ b ≤ ω z ∧ (ℓ : ℝ≥0)⁻¹ ^ b * ω z ≤ 1)
    (t : ∀ z ∈ Y, (ℓ : ℝ≥0)⁻¹ ^ b * τ z ≤ σ z ∧ (ℓ : ℝ≥0)⁻¹ ^ b * σ z ≤ τ z)
    (h : ∀ y ∈ Y, ∃ (f : P → Cl) (I : Set ι), IsFn 𝕜 f ∧ ‖f y‖₊ = τ y ∧ (∃ i ∈ I, ‖θ i y‖₊ = ω y) ∧
      ∀ i ∈ I, ∀ z ∈ c.part i, ‖f z‖₊ ≤ τ z ∧ ∀ j ∉ I, z ∈ c.part j → ‖f z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (4 * b + 1) * τ z) : SemiNef 𝕜 Y τ := by
  classical
  obtain ⟨N, p, s⟩ := s
  obtain ⟨n, glue⟩ := (d.glue (𝓡 := {σ ^ N}) (by simpa) c.isFn c.isInv c.ne_zero c.sup_eq inv_lt).exists
  specialize glue _ (pow_mem (Submonoid.subset_closure (Finset.mem_singleton_self _)) (n + 1))
  obtain ⟨B, bd⟩ := d.exists_le (s.pow (n + 1))
  rw [← pow_mul] at glue bd
  have l : n < N * (n + 1) := Nat.le_mul_of_pos_left _ p
  generalize N * (n + 1) = M at glue bd l
  have q := ell_pos
  have k (z) (y : z ∈ Y) : (ℓ : ℝ≥0)⁻¹ ^ (2 * b * M) * τ z ^ M ≤ σ z ^ M * ω z ^ n ∧ (ℓ : ℝ≥0)⁻¹ ^ (2 * b * M) * (σ z ^ M * ω z ^ n) ≤ τ z ^ M := by
    have a := pow_le_pow_right_of_le_one' (pow_le_one' inv_lt.le b) l.le
    constructor
    · grw [← (t z y).1, ← (w z y).1, ← a]; exact le_of_eq (by ring)
    · grw [← mul_le_of_le_one_right' (a := τ z ^ M) (pow_le_one' (w z y).2 n), ← (t z y).2, mul_pow _ (ω z), ← a]; exact le_of_eq (by ring)
  have o : 2 * (2 * b * M) + 1 ≤ (4 * b + 1) * M := by linarith [l.pos]
  generalize 2 * b * M = e at k o
  refine ⟨M, l.pos, d.nefOn_of_sup ⟨B / ((ℓ : ℝ≥0)⁻¹ ^ b) ^ M, forall_mem_image.2 fun z y => ?_⟩ fun x r C hC => ?_⟩
  · grw [le_div_iff₀' (by positivity), Pi.pow_apply, ← mul_pow, (t z y).1]; exact bd z y
  obtain ⟨f, I, fn, top, ⟨i₀, mem, eq⟩, h⟩ := h x r
  have far {i j z} (a : i ∈ I) (b : j ∉ I) (u : z ∈ c.part i) (v : z ∈ c.part j) :
      ‖ℓ ^ e * f z ^ M‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (2 * e + 1) * (σ z ^ M * ω z ^ n) := by
    grw [nnnorm_mul, nnnorm_pow, nnnorm_pow, nnnorm_ell, (h i a z u).2 j b v, ← (k z u.1).1, ← pow_le_pow_right_of_le_one' inv_lt.le o]
    exact le_of_eq (by ring)
  obtain ⟨g, ⟨gn, -⟩, near⟩ := glue (2 * e + 1) (fun i z => ℓ ^ e * if i ∈ I then f z ^ M else 0)
    (fun i => by
      split_ifs with a
      · exact ⟨by is_fn, fun z u => by grw [nnnorm_mul, nnnorm_pow, nnnorm_pow, nnnorm_ell, (h i a z u).1]; exact (k z u.1).1⟩
      · exact ⟨by is_fn, by simp⟩)
    fun i j => by
      refine ⟨.sub (by split_ifs <;> is_fn) (by split_ifs <;> is_fn), fun z u => ?_⟩
      rw [Pi.sub_apply]; split_ifs with a b b
      exacts [by simp, by rw [mul_zero, sub_zero]; exact far a b u.1 u.2, by rw [mul_zero, zero_sub, nnnorm_neg]; exact far b a u.2 u.1, by simp]
  replace near {i z} (y : z ∈ Y) (a : ‖θ i z‖₊ = ω z) : ‖g z / ℓ ^ e - if i ∈ I then f z ^ M else 0‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * τ z ^ M := by
    grw [div_sub' (pow_ne_zero e ell_ne), nnnorm_div, nnnorm_pow, nnnorm_ell, div_le_iff₀ (by positivity), ← (k z y).2]
    exact ((near i).2 z ⟨y, by simp [a]⟩).trans_eq (by simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply]; ring)
  specialize hC (g · / ℓ ^ e) ⟨by is_fn, fun z y => ?_⟩
  · obtain ⟨i, a⟩ := c.exists_eq z y
    refine le_of_eq_of_le (congrArg _ (sub_add_cancel ..).symm) (add_le ((near y a).trans (inv_mul_le _)) ?_)
    split_ifs with b
    exacts [by grw [nnnorm_pow, (h i b z ⟨y, a ▸ inv_mul_le _⟩).1, Pi.pow_apply], by simp]
  · have k := Ideals.sub_le (le_sup_of_le_left hC) (le_sup_of_le_right (near r eq))
    exact le_of_le_sup (by simpa only [mem, ite_true, sub_sub_cancel, nnnorm_pow, top, Pi.pow_apply] using k)

theorem semiNef (c : UnitCover 𝕜 Y ω θ) (d : Domain 𝕜 Y) (n : NefOn 𝕜 Y κ) (p : ∀ z ∈ Y, 0 < κ z) (s : NefOn 𝕜 Y (ρ * κ))
    (h : ∀ y ∈ Y, ∃ f : P → Cl, IsFn 𝕜 f ∧ ‖f y‖₊ = ρ y ∧ ∀ i j, y ∈ c.part i → (c.part i ∩ c.part j).Nonempty → ∀ z ∈ c.part j, ‖f z‖₊ ≤ ρ z) :
    SemiNef 𝕜 Y (ρ * ω) := by
  have w : NefOn 𝕜 Y ω := (NefOn.finsetSup fun i _ => (c.isFn i).nefOn).congr fun z y => (Finset.sup_apply ..).trans (c.sup_eq z y)
  obtain ⟨b, u, v⟩ := ((eventually_between d n p).and
    (eventually_between d w fun z y => (c.exists_eq z y).elim fun i e => e ▸ nnnorm_pos.2 (c.ne_zero i z))).exists
  suffices ∀ q ≤ 4 * b + 1, SemiNef 𝕜 Y ((ρ * ω) ^ (4 * b + 1) * κ ^ q) from .of_pow (4 * b).succ_pos (by simpa using this 0)
  intro q l
  induction l using Nat.decreasingInduction with
  | self => rw [← mul_pow, mul_right_comm]; exact .of_nefOn ((s.mul w).pow _)
  | of_succ q _ ih =>
    refine c.step d ih v (fun z y => ?_) fun y r => ?_
    · rw [pow_succ' κ, mul_left_comm _ κ, Pi.mul_apply κ, ← mul_assoc]
      exact ⟨mul_le_mul' (u z y).1 le_rfl, mul_le_of_le_one_left' (u z y).2⟩
    obtain ⟨f, fn, a, h⟩ := h y r
    obtain ⟨k, ⟨kn, l⟩, e⟩ := attains n r
    obtain ⟨i, t⟩ := c.exists_eq y r
    have o : y ∈ c.part i := ⟨r, t ▸ inv_mul_le _⟩
    refine ⟨fun z => (f z * θ i z) ^ (4 * b + 1) * k z ^ q, {j | (c.part i ∩ c.part j).Nonempty}, ((fn.mul (c.isFn i)).pow _).mul (kn.pow _),
      by simp [a, e, t], ⟨i, ⟨y, o, o⟩, t⟩, fun j a z x => ⟨?_, fun j' a' x' => ?_⟩⟩ <;> simp only [nnnorm_mul, nnnorm_pow, Pi.mul_apply, Pi.pow_apply]
    · grw [h i j o a z x, l z x.1, c.le]
    · grw [h i j o a z x, l z x.1, le_of_not_ge fun k => a' ⟨z, ⟨x.1, k⟩, x'⟩, mul_left_comm (ρ z), mul_pow, mul_assoc]
end UnitCover

variable {φ : ι → P → Hs m}

theorem exists_unitCover (d : Domain 𝕜 Y) (f : ∀ j, IsFn 𝕜 (φ j)) : ∃ (α : Type) (_ : Fintype α) (θ : α → P → Cl)
    (c : UnitCover 𝕜 Y (fun z => ∏ j, canon (φ j z) ^ peakDeg m) θ), ∀ i, ∀ y ∈ c.part i, ∀ z ∈ c.part i, ∀ j, spread (φ j y) (φ j z) ≤ ℓ ^ 8 := by
  classical
  obtain ⟨R, l⟩ : ∃ R, Y ⊆ region P R := d.imp fun _ ⟨_, _, e⟩ => e ▸ sep_subset ..
  obtain ⟨A, into⟩ := (isFn_pi f).exists_mapsTo R
  obtain ⟨T, h⟩ := exists_crests (m := m) A
  have u (γ j) : IsFn 𝕜 fun z => slash (peakDeg m) γ peak (φ j z) := (isFn_slash isFn_peak _ γ).comp (f j)
  have v (γ j) : IsInv 𝕜 fun z => slash (peakDeg m) γ peak (φ j z) := (isInv_slash isInv_peak (peakDeg m) γ).isFn.comp (f j)
  refine ⟨ι → T, inferInstance, fun γ z => ∏ j, slash (peakDeg m) (γ j).1 peak (φ j z), ⟨fun γ => .prod fun j _ => u (γ j).1 j,
    fun γ => .prod fun j _ => v (γ j).1 j, fun γ z => ?_, fun γ z => ?_, fun z y => ?_⟩, fun γ y a z b j => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun j _ => by simp [slash, (γ j).1.det_ne_zero]
  · rw [nnnorm_prod]; exact Finset.prod_le_prod fun _ _ => slash_peak_le ..
  · choose γ t e using fun j => h _ (mem_region_pi.1 (into (l y)) j)
    exact ⟨fun j => ⟨γ j, t j⟩, (nnnorm_prod ..).trans (Finset.prod_congr rfl fun j _ => mem_crest.1 (e j))⟩
  have k {z} (a : (ℓ : ℝ≥0)⁻¹ * ∏ j, canon (φ j z) ^ peakDeg m ≤ ‖∏ j, slash (peakDeg m) (γ j) peak (φ j z)‖₊) :
      (ℓ : ℝ≥0)⁻¹ ≤ ‖slash (peakDeg m) (γ j) peak (φ j z)‖₊ / canon (φ j z) ^ peakDeg m := by
    rw [← le_div_iff₀ (Finset.prod_pos (by simp)), nnnorm_prod, ← Finset.prod_div_distrib] at a
    exact a.trans ((Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {j}) fun _ _ _ => div_le_one_of_le₀ (slash_peak_le ..) zero_le).trans_eq
      (Finset.prod_singleton ..))
  simp only [UnitCover.part, mem_ofPred] at a b
  have p := ell_pos
  have s := peak_pow_mul_spread (γ j).1 (φ j y) (φ j z)
  grw [← k a.2, ← k b.2, ← le_div_iff₀' (by positivity)] at s
  exact s.trans_eq (by field_simp)

theorem semiNef_of_local (d : Domain 𝕜 Y) (f : ∀ j, IsFn 𝕜 (φ j)) (n : NefOn 𝕜 Y κ) (p : ∀ z ∈ Y, 0 < κ z) (s : NefOn 𝕜 Y (ρ * κ))
    (h : ∀ y ∈ Y, NefOn 𝕜 {z ∈ Y | ∀ j, spread (φ j y) (φ j z) ≤ ℓ ^ 16} ρ) : SemiNef 𝕜 Y fun z => ρ z * ∏ j, canon (φ j z) := by
  obtain ⟨α, _, θ, c, l⟩ := exists_unitCover d f
  refine .of_pow (peakDeg_pos m) <| (c.semiNef (ρ := ρ ^ peakDeg m) d (n.pow (peakDeg m)) (fun z y => pow_pos (p z y) _) (mul_pow ρ κ _ ▸ s.pow _)
    fun y r => ?_).congr fun z _ => by simp [mul_pow, Finset.prod_pow]
  obtain ⟨g, a, e⟩ := attains (h y r) ⟨r, by simp [one_le_pow₀ one_lt_ell.le]⟩
  refine ⟨_, a.1.pow (peakDeg m), by simp [e], fun i k u ⟨x, v, w⟩ z t => ?_⟩
  grw [nnnorm_pow, a.2 z ⟨t.1, fun j => by grw [spread_triangle _ (φ j x), l i y u x v, l k x w z t, ← pow_add]⟩, Pi.pow_apply]

theorem semiNef_finprod {S : Type*} {g : S → P → ℝ≥0} (d : Domain 𝕜 Y) (f : ∀ j, IsFn 𝕜 (φ j)) (n : NefOn 𝕜 Y ω) (p : ∀ z ∈ Y, 0 < ω z)
    (s : ∀ i, NefOn 𝕜 Y (ω * g i)) (h : ∀ i k, ∀ y ∈ Y, ∀ z ∈ Y, g i y ≠ 1 → g k z ≠ 1 → (∀ j, spread (φ j y) (φ j z) ≤ ℓ ^ 32) → i = k) :
    SemiNef 𝕜 Y fun z => (ω z * ∏ᶠ i, g i z) * ∏ j, canon (φ j z) := by
  obtain ⟨T, t⟩ : ∃ T : Finset S, ∀ z ∈ Y, mulSupport (g · z) ⊆ T := by
    obtain ⟨α, _, θ, c, l⟩ := exists_unitCover d f
    have F (a) : {i | ∃ z ∈ c.part a, g i z ≠ 1}.Finite := Subsingleton.finite fun i ⟨y, u, v⟩ k ⟨z, w, x⟩ =>
      h i k y u.1 z w.1 v x fun j => (l a y u z w j).trans (pow_le_pow_right' one_lt_ell.le (by simp))
    exact ⟨(finite_iUnion F).toFinset, fun z y i k => (Finite.mem_toFinset _).2 <| mem_iUnion.2 <|
      (c.exists_eq z y).imp fun a e => ⟨z, ⟨y, (inv_mul_le _).trans e.ge⟩, k⟩⟩
  refine semiNef_of_local d f (n.pow T.card) (fun z y => pow_pos (p z y) _) ((n.mul (.prod (s := T) fun i _ => s i)).congr fun z y => ?_) fun y r => ?_
  · simp [finprod_eq_prod_of_mulSupport_subset _ (t z y), Finset.prod_mul_distrib]; ring
  by_cases! k : ∃ i, ∃ x ∈ Y, (∀ j, spread (φ j y) (φ j x) ≤ ℓ ^ 16) ∧ g i x ≠ 1
  · obtain ⟨i, x, u, l, v⟩ := k
    refine ((s i).subset (sep_subset ..)).congr fun z w => congrArg (ω z * ·) (finprod_eq_single (g · z) i fun k => not_imp_comm.1 fun o => ?_).symm
    exact h k i z w.1 x u o v fun j => by grw [spread_triangle _ (φ j y), l, spread_comm, w.2, ← pow_add]
  · exact (n.subset (sep_subset ..)).congr fun z w => by simp [k _ z w.1 w.2]

end SteinbergForms.Lam
