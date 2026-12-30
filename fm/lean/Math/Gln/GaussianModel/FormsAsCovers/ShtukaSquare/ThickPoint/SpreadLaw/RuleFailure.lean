import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.FreeBox
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.PairValues

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss Lines GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (Op)
open FormsAsCovers.Blur.Dense (legFunctions)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {σ ι : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] [Nonempty σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C D δ : ℝ}

local notation "m" => Fintype.card σ

theorem excess_null_le_one {K : Lin} [Ranked K] (a : ι → Op K) : exc ⊤ (Op.null fun _ : Unit => a) ≤ 1 ∧ (1 ∈ Set.range a → exc ⊤ (Op.null fun _ : Unit => a) = 1) := by
  classical
  obtain ⟨f, eq⟩ : ∃ f : K.Map ι Unit, ∀ x u, f x u = ∑ j, a j (x j) :=
    ⟨⟨fun x _ => ∑ j, a j (x j), Op.null fun _ : Unit => Sum.elim a (-1), fun u w => by simp [Lin.Sub.Rel, funext_iff, add_neg_eq_zero, Unique.forall_iff]⟩, fun _ _ => rfl⟩
  have := f.rk_ker_add_range
  rw [show f.ker = Op.null fun _ : Unit => a from SetLike.ext fun x => by simp [funext_iff, eq]] at this
  rw [exc, top_sup_eq, rk_top, ← this, add_sub_cancel_left]
  refine ⟨by simpa using rk_mono (le_top (a := f.range)), fun ⟨i, e⟩ => ?_⟩
  have onto (x) : ∃ y, f y = x := ⟨Pi.single i (x ()), funext fun _ => (eq ..).trans ((Fintype.sum_eq_single i fun j n => by simp [n]).trans (by simp [e]))⟩
  simp [show f.range = ⊤ from top_unique fun x _ => by simpa using onto x]

omit [DecidableEq σ] in
theorem exists_excess_le_inv_pow {T 𝒢 q D h K} {Z : (σ → Motives.Qbar) → L.Sub Unit} {G : ℕ} (G0 : 0 < G) (D0 : 0 < D) (K1 : 1 ≤ K) (t : Thin (matrices L) T 𝒢 (q * (G : ℝ)⁻¹ ^ m) (K * D) (h * G / D) (1 / (128 * m)) Z)
    (h1 : 1 ≤ h) (ample : IsAmple 𝒢) {α : Type} [Finite α] [Nonempty α] (x : α → _) (good : ∀ i, x i ∈ 𝒢) :
    ∃ X, On T X ∧ exc ⊤ X ≤ (8192 * m ^ 2 * h * K) ^ m * q ∧ ∀ i, exc X (Z (x i)) ≤ q * (G : ℝ)⁻¹ ^ m / 16 := by
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 Fintype.card_pos; have q0 := t.nonneg.1
  obtain ⟨X, o, few, zero⟩ := t.exists_grid ample (G := ⌈4096 * m ^ 2 * h * K⌉₊ * G) (θ := D / (128 * m * h * G)) (by positivity) (by positivity) x good
  refine ⟨X, o, few.trans ?_, fun i => (zero i).trans ?_⟩ <;> rw [Nat.cast_mul]
  · grw [Nat.ceil_le_two_mul (by grw [← m1, ← h1, ← K1]; norm_num)]
    rw [mul_comm q, ← mul_assoc, ← mul_pow]; gcongr ?_ ^ _ * _
    exacts [(pos_of_mul_pos_left q0 (by positivity)).le, le_of_eq (by field_simp; ring)]
  generalize q * (G : ℝ)⁻¹ ^ m = r at q0
  grw [← Nat.le_ceil]; exact le_of_eq (by field_simp; ring)

open Classical in
set_option maxHeartbeats 1600000 in
theorem exists_fails (card : m + 1 = frank n) (𝓖 : Setting L n) (lin : γ ∈ linearGL n) (det : absDet γ = 1) (C0 : 0 < C) (pos : 0 < δ) (D0 : 0 ≤ D) :
    ∃ c > 0, ∀ (θ : Pos), ∀ R ≥ 1, ∀ k ≥ (1 : ℝ), ∀ (ι : Type) [Fintype ι] (row : ι → Op (Sht (matrices L) n)) (N N' X P), ∀ Λ > 0, 1 ∈ Set.range row → Sized 𝓖 c (θ * R ^ n) (.range row) →
      legFunctions _ n N ∧ legFunctions _ n N' ∧ legFunctions _ n X ∧ legFunctions _ n P → (∀ X, legFunctions _ n X → exc N X ≤ Λ → 1 - c ≤ exc X (Op.null fun _ : Unit => row)) →
      N ⊓ Lin.Sub.pow ι P ≤ X ⊔ N' → rk N' * (k * R ^ n) ^ m ≤ c * Λ → ∀ V : Set Site, V.Countable → On Vᶜ (Op.null fun _ : Unit => row) ∧ On Vᶜ N ∧ On Vᶜ N' ∧ On V P →
      ∃ f g e, Sht.HasValues (Op.null fun _ : Unit => row) f ∧ Sht.HasValues X g ∧ Sht.HasValues P e ∧ ∀ h > 0, ∀ r > 0, ∀ᶠ b in batchFilter L σ β γ C R, ∀ 𝒢 B, ∀ q ≥ r, IsAmple 𝒢 → (∀ ω, right b ω ∈ 𝒢) →
        Thin (matrices L) V 𝒢 q (D * k * θ * ((b.S.p : ℕ) * (b.S.p : ℕ) ^ b.v.level)) (h / ((b.S.p : ℕ) ^ b.v.level * b.S.X ^ n)) (1 / (128 * m)) B →
        ∀ G : Pair b → Prop, δ < (𝔼 ω, if G ω then 1 else 0) → ∃ ω, G ω ∧ 0 ≤ cost (b.v.depth θ).red (1 / 2) (b.value f ω.1) (b.value g ω.1) (b.value e ω.1) (B (right b ω)) := by
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨c, c0, estimate⟩ := exists_estimate (β := β) (δ := δ / 48) (card ▸ Nat.succ_le_succ Fintype.card_pos) card 𝓖 lin det C0 (by positivity)
  obtain ⟨η, η0, η1, η2⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 20 ∧ η ≤ δ / (48 * 70 * m) := ⟨_ ⊓ _, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨a, ea⟩ : ∃ a, a = η ^ 3 / (2 * C * 2 ^ n * m) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ea]; positivity
  obtain ⟨c', z, le, le'⟩ : ∃ c' > 0, c' ≤ c ∧ c' ≤ c * δ / (48 * 64) / (8192 * m ^ 2 * (1 + 2 * m) * (D / a + m)) ^ m := ⟨_ ⊓ _, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨c', z, fun θ R R1 k k1 ι _ row N N' X P Λ Λ0 one size ⟨kN, kN', kX, kP⟩ many sub few V count ⟨oA, oN, oN', oP⟩ => ?_⟩
  have θ0 := θ.2
  obtain ⟨f, S₁, vA, c₁, d₁, o₁⟩ := exists_reading_disjoint_sites σ β γ C R count oA
  obtain ⟨u, S₂, vN, c₂, d₂, o₂⟩ := exists_reading_disjoint_sites σ β γ C R count oN
  obtain ⟨u', S₃, vN', c₃, d₃, o₃⟩ := exists_reading_disjoint_sites σ β γ C R count oN'
  have cS := c₁.union (c₂.union c₃); have dS := d₁.union_right (d₂.union_right d₃)
  obtain ⟨e, S₄, vP, c₄, d₄, o₄⟩ := exists_reading_disjoint_sites σ β γ C R cS (On.mono oP dS.subset_compl_right)
  obtain ⟨g, S₅, vX, c₅, -, o₅⟩ := exists_reading_disjoint_sites σ β γ C R (X := X) Set.countable_empty (On.mono (exists_on X).choose_spec.2 (by simp))
  obtain ⟨S₆, c₆, estimate⟩ := estimate θ R (by positivity) ι row N Λ Λ0 one (Powers.Smallness.TinySet.mono le size) kN (fun X a b => by grw [← le, many X a b]) f u vA vN
  refine ⟨f, g, e, vA, vX, vP, fun h h0 r r0 => ?_⟩
  obtain ⟨ρ, eρ⟩ : ∃ ρ : ℝ, ρ = (8192 * m ^ 2 * (1 + 2 * m) * ((D / a + m) * (k * R ^ n))) ^ m := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [eρ]; positivity
  replace few : rk N' * ρ < c * δ / (48 * 32) * Λ := by
    grw [eρ, ← mul_assoc _ (D / a + m), mul_pow _ (k * _), mul_left_comm, few, le', ← mul_assoc, mul_div_cancel₀ _ (by positivity)]; gcongr; norm_num
  have tiny : 0 < r * (c * δ / (48 * 64) * Λ) := by positivity
  filter_upwards [o₁, o₂, o₃, o₄, o₅, estimate, eventually_const card lin kX vX (ε := r / 32) (by positivity), eventually_const card lin kP vP (ε := r / 32) (by positivity),
    eventually_exact card lin kX kN' vX vN' θ tiny, eventually_box ι (a := a * θ / R ^ n) θ C0 (by positivity) (by positivity) h0 η0 η1 (le_of_eq (by rw [ea, mul_pow]; field_simp))
      (cS.union (count.union (c₄.union (c₅.union c₆)))),
    eventually_pair card (P := fun z => dist (exc ⊤ (z.read f)) 1 < 1 / 16 ∧ (Nat.card ι - exc ⊤ (z.read u')) * ρ < c * δ / (48 * 32) * Λ ∧
      exc (z.read u ⊓ (z.read e).pow ι) (z.read g ⊔ z.read u') + exc (z.read g) (z.read u') ≤ exc X N' + r * (c * δ / (48 * 64) * Λ)) fun 𝒰 t => by
      have top {Y f} (v : Sht.HasValues (ι := ι) Y f) := Tends.top.exc (tends_read (z := id) t v)
      simp only [exc, top_sup_eq, Emb.rk_eq, rk_top] at top
      have k := (excess_null_le_one row).2 one
      simp only [exc, top_sup_eq, rk_top] at k
      refine .and ?_ (.and ?_ (((((tends_read (z := id) t vN).inf (tends_read t vP).pow).exc ((tends_read t vX).sup (tends_read t vN'))).add
        ((tends_read (z := id) t vX).exc (tends_read t vN'))).eventually_le_const ?_))
      · simpa only [exc, top_sup_eq, rk_top, k] using! Metric.tendsto_nhds.1 (top vA) (1 / 16) (by simp)
      · simpa only [exc, top_sup_eq, rk_top] using! (((top vN').const_sub (Nat.card ι : ℝ)).mul_const ρ).eventually_lt_const (by rwa [sub_sub_cancel])
      rwa [← Lax.map_pow, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, excess_eq_zero₂.2 sub, zero_add, Emb.excess_hom_eq, lt_add_iff_pos_right]]
    with b o₁ o₂ o₃ o₄ o₅ estimate sameX sameP exact ⟨T, K, E, M, M0, off, eE, thick, cells, free, box⟩ limits 𝒢 B q big ample good thin G likely
  by_contra! no
  have := b.S.p.2.pos; have q0 := r0.trans_le big; have u1 := one_le_mul_of_one_le_of_one_le k1 (one_le_pow₀ (n := n) R1)
  have E0 : 0 < E := by rw [eE]; positivity
  have ⟨tS, off⟩ := Set.disjoint_union_right.1 off
  simp only [Set.disjoint_union_right] at off
  have ⟨tV, t₄, t₅, t₆⟩ := off
  obtain ⟨X₀, o₀, small, zero⟩ := exists_excess_le_inv_pow (K := (D / a + m) * (k * R ^ n)) (h := 1 + 2 * m) M0 E0 (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_of_le (by positivity) m1) u1)
    ((thin.sup (cells.mono le_rfl le_top le_rfl le_rfl le_rfl) tV.symm).mono le_rfl le_rfl
      (by rw [add_mul]; grw [← le_mul_of_one_le_right (m).cast_nonneg u1]; exact le_of_eq (by rw [eE]; field_simp)) (by grw [thick]; exact le_of_eq (by ring)) (by simp))
    (by simp) ample (right b) good
  obtain ⟨ω₀⟩ : Nonempty b.Dir := inferInstance
  have unit (X : L.Sub Unit) : 1 - rk X = Gauss.corank₃ X := by simp [Gauss.corank₃]
  have rK (x) : Gauss.corank₃ (K x) = (M : ℝ)⁻¹ ^ m := by simpa [unit] using cells.rank (x := x) trivial
  have rA (ω : b.Dir) : |Gauss.corank₃ (b.value f ω) - 1| ≤ 1 / 16 := corank_eq_exc_top (b.value f ω) ▸ (limits (ω, Classical.arbitrary _)).1.le
  have key := siegel (b.v.depth θ) (α := {ω // G ω}) (A := (b.value f ·.1.1)) (B := (B <| right b ·)) (K := (K <| right b ·)) (Λ := c * δ / 48 * Λ) tS.symm (fun _ => On.inl (o₁ _))
    (On.inr (On.inl (o₂ ω₀))) (On.inr (On.inr (o₃ ω₀))) (fun _ => cells.on _) (fun _ => On.mono (thin.on _) (dS.union_right tV.symm).subset_compl_right)
    (On.mono (o₄ ω₀) (d₄.union_left t₄).subset_compl_left) (On.mono (o₅ ω₀) t₅.subset_compl_left) (On.mono o₀ (dS.union_left tS).subset_compl_right) q0 (by positivity)
    (fun ω => ⟨rA _, rK _, by have := thin.rank (good ω); rw [unit] at this; exact ⟨le_trans (by grw [← m1]; linarith) this.1, this.2⟩⟩) small (zero ·) (fun Y l => ?_) fun ω => ?_
  · obtain ⟨-, x, y⟩ := limits (ω₀, Classical.arbitrary _)
    have w := neg_le_of_abs_le (exact ω₀)
    change (_ - exc ⊤ (b.value u' ω₀)) * _ < _ at x
    change exc (b.value u ω₀ ⊓ (b.value e ω₀).pow ι) (b.value g ω₀ ⊔ b.value u' ω₀) + exc (b.value g ω₀) (b.value u' ω₀) ≤ _ at y
    grw [excess_triangle₄ _ ((b.v.depth θ).red (b.value g ω₀ ⊔ b.value u' ω₀)), Spec.excess_spec_le, le_sub_iff_add_le.2 y, excess_of_ge₂ (sup_le (Lax.mono _ le_sup_left) (Lax.mono _ le_sup_right)), ← eρ] at key
    simp only [exc, Spec.rk_eq, top_sup_eq, rk_top, sub_sub_cancel] at key w x
    linarith [mul_lt_mul_of_pos_left x q0, mul_le_mul_of_nonneg_right big (pos_of_mul_pos_right tiny r0.le).le]
  · by_contra! large
    refine (mul_lt_mul_of_pos_left likely (a := (M : ℝ)⁻¹ ^ m / 16) (by positivity)).not_ge ?_
    calc _ ≤ 𝔼 ω : Pair b, (b.v.depth θ).miss (b.value f ω.1 ⊔ (K (right b ω)).pow ι) Y := by
          rw [mul_expect]; refine expect_le_expect fun ω _ => ?_
          split_ifs with x
          exacts [(mul_one _).trans_le (large ⟨ω, x⟩).le, (mul_zero _).trans_le (Depth.miss_nonneg _)]
      _ = 𝔼 ω : b.Dir, 𝔼 k, 𝔼 i, (b.v.depth θ).miss (b.value f ω ⊔ (K (b.S.right b.v b.Λ ω.1 k i)).pow ι) Y := by simp only [← univ_product_univ, expect_product, right]
      _ ≤ _ := expect_le_expect fun ω _ => box _ Y ω.1 (On.inl (On.inl (o₁ ω))) (rA ω)
      _ ≤ δ / 48 * (M : ℝ)⁻¹ ^ m + (M : ℝ)⁻¹ ^ m * (c * δ / 48 * Λ) / (c * Λ) + 70 * m * η * (M : ℝ)⁻¹ ^ m := by
          rw [expect_add_distrib, Fintype.expect_const, add_le_add_iff_right, expect_comm]
          refine expect_le univ_nonempty fun i _ => ?_
          rw [expect_comm]
          refine (expect_le_expect fun x _ => estimate _ (On.mono (cells.on _) t₆.subset_compl_right) Y ω₀).trans ?_
          simp only [rK, expect_add_distrib, ← expect_div, Fintype.expect_const, sup_comm _ ((b.v.depth θ).red Y)]
          grw [free _ _ _ _ (Motives.on_redAt (On.mono (On.inr (On.inl (o₂ ω₀))) tS.subset_compl_left)), Spec.excess_spec_le, l]
      _ ≤ _ := by grw [η2]; exact le_of_eq (by field_simp; ring)
  have x := no ω ω.2
  rw [cost, ← corank_eq_exc_top (B _), ← unit] at x
  grw [Depth.miss, corank_eq_exc_top, sup_comm ((b.v.depth θ).red _), excess_top_map_sup, excess_triangle₄ _ ((b.v.depth θ).red (b.value g ω.1.1)), Spec.excess_spec_le _ (b.value g ω₀), excess_le_dist₂ (b.value g ω₀), sameX]
  have y := excess_triangle₄ ((b.v.depth θ).red (b.value e ω.1.1)) ((b.v.depth θ).red (b.value e ω₀)) ((b.v.depth θ).red (B (right b ω)))
  grw [Spec.excess_spec_le _ _ (b.value e ω₀), excess_le_dist₂ (b.value e _), sameP] at y
  rw [excess_top_map_sup] at x
  linarith [(thin.rank (good ω)).2]

end FormsAsCovers.Blur.Thick.Slides
