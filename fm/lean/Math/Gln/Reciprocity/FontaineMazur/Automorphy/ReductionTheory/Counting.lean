import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.LatticeReduction

noncomputable section

open NumberField Matrix Filter Real
open LocalHarmonicAnalysis.FlathNumberField (φK)
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy

open Geometry

variable (K : Type) [Field K] [NumberField K] (n k l : ℕ)

theorem Geometry.count_numbers : ∃ C : ℕ, ∀ N ≥ (2 : ℕ), ∃ s : Finset K, s.card ≤ N ^ C ∧
    ∀ q, ∀ D > 0, D ≤ N → ‖(φK K q).1‖ ≤ N → (∀ v, ‖at_ v (D • φK K q)‖ ≤ 1) → q ∈ s := by
  classical
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Unit)
  obtain ⟨c, r, -, h⟩ := LocalHarmonicAnalysis.FlathNumberField.lattice (LocalHarmonicAnalysis.FlathNumberField.adK χ) AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt c one_lt_two
  refine ⟨1 + (e + 2 * r), fun N hN => ?_⟩
  have two : (2 : ℝ) ≤ N := mod_cast hN
  obtain ⟨fin, card⟩ := h (N ^ 2) (by nlinarith)
  refine ⟨Finset.image₂ (fun (D : ℕ) q => q / D) (.Icc 1 N) fin.toFinset, (Finset.card_image₂_le ..).trans ?_,
    fun q D pos le arch int => Finset.mem_image₂.2 ⟨D, Finset.mem_Icc.2 ⟨pos, le⟩, D • q, fin.mem_toFinset.2 ?_, by
      simp [pos.ne']⟩⟩
  · rw [pow_add, ← Set.ncard_eq_toFinset_card _ fin]
    refine Nat.mul_le_mul (by simp) (Nat.cast_le.1 (card.trans ?_))
    rw [Nat.cast_pow, pow_add, pow_mul]
    gcongr
    exact he.le.trans (by gcongr)
  · change ‖(φK K (D • q)).1‖ ≤ _ ∧ ∀ v, ‖at_ v (φK K (D • q))‖ ≤ 1
    rw [map_nsmul]
    exact ⟨by grw [Prod.smul_fst, norm_nsmul_le, arch, le, sq], int⟩

theorem count_rat_mul_mem_ball : ∃ C : ℕ, ∀ N ≥ (2 : ℕ), ∀ g : G K n, ∃ s : Finset (GL (Fin n) K), s.card ≤ N ^ C ∧
    ∀ γ, ∀ D > 0, D ≤ N → rat K γ * g ∈ ball K n D → γ ∈ s := by
  classical
  obtain ⟨C, h⟩ := count_numbers K
  refine ⟨2 * C * n * n, fun N hN g => ?_⟩
  by_cases! none : ∀ γ, ∀ D > 0, D ≤ N → rat K γ * g ∉ ball K n D
  · exact ⟨∅, by simp, fun γ D pos le mem => (none γ D pos le mem).elim⟩
  obtain ⟨γ₀, D₀, pos₀, le₀, mem₀⟩ := none
  obtain ⟨s, card, hs⟩ := h (N ^ 2) (by nlinarith)
  have inj : (fun (γ : GL (Fin n) K) i j => (γ * γ₀⁻¹).val i j).Injective := fun _ _ e => mul_right_cancel (Units.ext e)
  refine ⟨(Fintype.piFinset fun _ => Fintype.piFinset fun _ => s).preimage _ inj.injOn,
    (Finset.card_le_card_of_injOn _ (fun _ => Finset.mem_preimage.1) inj.injOn).trans ?_, fun γ D pos le mem => ?_⟩
  · simp only [Fintype.card_piFinset_const, pow_mul]; gcongr
  have small : rat K (γ * γ₀⁻¹) ∈ ball K n (D * D₀) := by
    simpa only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left, map_mul, map_inv] using mul_mem_ball mem (inv_mem_ball mem₀)
  have le' : D * D₀ ≤ N ^ 2 := by nlinarith
  simp only [Finset.mem_preimage, Fintype.mem_piFinset]
  exact fun i j => hs _ _ (by positivity) le' (((le_archNorm _ i j).trans small.1.2).trans (Nat.cast_le.2 le'))
    fun v => small.1.1 v i j

theorem count_unipotent_cosets : ∃ C : ℕ, ∀ N ≥ (2 : ℕ), ∀ g : G K n, ∃ s : Finset (GL (Fin n) K ⧸ unipotent n K),
    s.card ≤ N ^ C ∧ ∀ (γ : GL (Fin n) K) x, ∀ D > 0, D ≤ N → upper x * (rat K γ⁻¹ * g) ∈ ball K n D → ↑γ ∈ s := by
  classical
  obtain ⟨C, h⟩ := count_rat_mul_mem_ball K n
  obtain ⟨N₀, red, pos₀⟩ := ((eventually_unipotent_mem_ball K n).and (eventually_ge_nat 1)).exists
  refine ⟨(N₀ + 1) * C, fun N hN g => ?_⟩
  obtain ⟨s, card, hs⟩ := h (N ^ (N₀ + 1)) (hN.trans (Nat.le_self_pow (by simp) N)) g
  refine ⟨s.image fun γ => QuotientGroup.mk γ⁻¹, Finset.card_image_le.trans (by rwa [pow_mul]), fun γ x D pos le mem => ?_⟩
  obtain ⟨δ, hδ, small⟩ := red _ (inv_mem (upper_mem x))
  refine Finset.mem_image.2 ⟨δ * γ⁻¹, hs _ (N₀ * D) (by positivity) (Nat.mul_le_mul (Nat.lt_pow_self hN).le le) ?_,
    QuotientGroup.eq.2 (by simpa)⟩
  simpa only [mul_assoc, inv_mul_cancel_left, map_mul] using mul_mem_ball small mem

variable {K k l}

theorem Geometry.levi_entry {R : Type} [CommRing R] (m : GL (Fin k) R × GL (Fin l) R) (i j : Fin k ⊕ Fin l) :
    (levi m).val (finSumFinEquiv i) (finSumFinEquiv j) = fromBlocks m.1.val 0 0 m.2.val i j :=
  congrFun₂ (levi_blocks m) i j

theorem Geometry.rat_of_levi (γ : GL (Fin k) K) (δ : GL (Fin l) K) : rat K (levi (γ, δ)) = levi (rat K γ, rat K δ) := by
  refine Units.ext (Matrix.ext (finSumFinEquiv.surjective.forall₂.2 fun i j => ?_))
  change φK K ((levi (γ, δ)).val _ _) = _
  rw [levi_entry, levi_entry]
  cases i <;> cases j <;> first | exact map_zero _ | rfl

theorem Geometry.levi_of_balls {N : ℕ} {a : G K k} {b : G K l} (ha : a ∈ ball K k N) (hb : b ∈ ball K l N) :
    levi (a, b) ∈ ball K (k + l) N := by
  have key {a : G K k} {b : G K l} (ha : SizeLE N a.val) (hb : SizeLE N b.val) : SizeLE N (levi (a, b)).val := by
    refine ⟨fun v => finSumFinEquiv.surjective.forall₂.2 fun i j => ?_,
      (archNorm_le_iff N.cast_nonneg).2 (finSumFinEquiv.surjective.forall.2 fun i => ?_)⟩
    · rw [Matrix.smul_apply, levi_entry]
      rcases i with i | i <;> rcases j with j | j
      exacts [ha.1 v i j, by simp, by simp, hb.1 v i j]
    · rw [← finSumFinEquiv.sum_comp]
      simp only [levi_entry]
      rcases i with i | i
      · simpa using (sum_le_archNorm _ i).trans ha.2
      · simpa using (sum_le_archNorm _ i).trans hb.2
  exact ⟨key ha.1 hb.1, key ha.2 hb.2⟩

variable (K k l)

theorem eventually_parabolic_reduced : ∀ᶠ N in divisible, ∀ x (m : G K k × G K l), ∃ γ ∈ parabolic K (k + l) k,
    ∃ u ∈ unipotent (k + l) (Adele K), u ∈ ball K (k + l) N ∧ ∃ κ ∈ ball K (k + l) N,
      rat K γ * (radical k x * levi m) = u * lines K (Fin.append (slopes m.1) (slopes m.2)) * κ := by
  filter_upwards [eventually_reduced K k, eventually_reduced K l, eventually_unipotent_mem_ball K (k + l)]
    with N h₁ h₂ h x m
  obtain ⟨γ₁, κ₁, hκ₁, e₁⟩ := h₁ m.1
  obtain ⟨γ₂, κ₂, hκ₂, e₂⟩ := h₂ m.2
  have mem : rat K (levi (γ₁, γ₂)) * radical k x * (rat K (levi (γ₁, γ₂)))⁻¹ ∈ unipotent (k + l) (Adele K) := by
    rw [rat_of_levi, conj_radical (levi_mem_parabolic _)]; exact radical_mem _ _
  obtain ⟨δ, hδ, small⟩ := h _ mem
  refine ⟨δ * levi (γ₁, γ₂), mul_mem (rowGroup_le_parabolic (unipotent_le_rowGroup hδ)) (levi_mem_parabolic _), _,
    mul_mem (show rat K δ ∈ _ from map_mem_unipotent _ hδ) mem, small, _, levi_of_balls hκ₁ hκ₂, ?_⟩
  rw [mul_assoc _ (lines K _), lines_append, ← levi.map_mul, Prod.mk_mul_mk, ← e₁, ← e₂, ← Prod.mk_mul_mk, levi.map_mul,
    ← rat_of_levi, map_mul]
  group

theorem count_parabolic_cosets (c : ℕ) : ∃ C : ℕ, ∀ᶠ N : ℕ in divisible, ∀ g : G K (k + l),
    ∃ s : Finset (GL (Fin (k + l)) K ⧸ parabolic K (k + l) k), s.card ≤ N ^ C ∧
      ∀ (γ : GL (Fin (k + l)) K) x (m : G K k × G K l), ∀ κ ∈ ball K (k + l) N, rat K γ⁻¹ * g = radical k x * levi m * κ →
        SlopesLE (c * log N) m.1 → SlopesGE (-(c * log N)) m.1 → SlopesLE (c * log N) m.2 → SlopesGE (-(c * log N)) m.2 →
        ↑γ ∈ s := by
  classical
  obtain ⟨C, h⟩ := count_rat_mul_mem_ball K (k + l)
  refine ⟨(c + 4) * C, ?_⟩
  filter_upwards [eventually_parabolic_reduced K k l, eventually_ge_nat 2, Geometry.eventually_le_log (slack K k),
    Geometry.eventually_le_log (slack K l)] with N red hN big₁ big₂ g
  obtain ⟨s, card, hs⟩ := h (N ^ (c + 4)) (hN.trans (Nat.le_self_pow (by simp) N)) g
  refine ⟨s.image fun γ => QuotientGroup.mk γ⁻¹, Finset.card_image_le.trans (by rwa [pow_mul]),
    fun γ x m κ hκ eq le₁ ge₁ le₂ ge₂ => ?_⟩
  obtain ⟨δ, hδ, u, -, hu, y, hy, e⟩ := red x m
  refine Finset.mem_image.2 ⟨δ * γ⁻¹, hs _ (N * N ^ (c + 1) * N * N) (by positivity) (le_of_eq (by ring)) ?_,
    QuotientGroup.eq.2 (by simpa)⟩
  rw [map_mul, mul_assoc (rat K δ), eq, ← mul_assoc (rat K δ), e]
  refine mul_mem_ball (mul_mem_ball (mul_mem_ball hu (lines_mem_ball (by positivity)
    (Fin.addCases (fun i => ?_) fun i => ?_))) hy) hκ
  all_goals simp only [Fin.append_left, Fin.append_right, Nat.cast_pow, log_pow, abs_le]; push_cast
  · constructor <;> linarith [le₁.slopes_le i, ge₁.le_slopes i]
  · constructor <;> linarith [le₂.slopes_le i, ge₂.le_slopes i]

theorem slopes_of_extension (c : ℕ) : ∃ C : ℕ, ∀ᶠ N : ℕ in divisible, ∀ (g : G K n) (q : G K k) (s : G K l),
    IsExtension g q s → SlopesLE (c * log N) g → SlopesGE (-(c * log N)) g → -(c * log N) ≤ degree s →
      SlopesLE (C * log N) q ∧ SlopesGE (-(C * log N)) q ∧ SlopesLE (C * log N) s ∧ SlopesGE (-(C * log N)) s := by
  refine ⟨(n + k + l + 1) * c + 2, ?_⟩
  filter_upwards [Geometry.eventually_le_log (n * slack K n), Geometry.eventually_le_log (k * slack K k),
    Geometry.eventually_le_log (l * slack K l)] with N hn hk hl g q s ext le ge deg
  have sub := ext.slopesLE_sub le
  have quot := ext.slopesGE_quotient ge
  have pos (a : ℕ) : 0 ≤ a * (c * log N) := by positivity
  have one : 0 ≤ c * log N := by positivity
  refine ⟨quot.slopesLE.mono ?_, quot.mono ?_, sub.mono ?_, sub.slopesGE.mono ?_⟩ <;> push_cast <;>
    linarith [pos n, pos k, pos l, log_natCast_nonneg N, le.degree_le, ext.degree_eq]

theorem count_sublattices (c : ℕ) : ∃ C : ℕ, ∀ᶠ N : ℕ in divisible, ∀ g : G K (k + l), SlopesLE (c * log N) g →
    SlopesGE (-(c * log N)) g → ∃ s : Finset (GL (Fin (k + l)) K ⧸ parabolic K (k + l) k), s.card ≤ N ^ C ∧
      ∀ (γ : GL (Fin (k + l)) K) x (m : G K k × G K l), ∀ κ ∈ ball K (k + l) N, rat K γ⁻¹ * g = radical k x * levi m * κ →
        -(c * log N) ≤ degree m.2 → ↑γ ∈ s := by
  obtain ⟨c', h⟩ := slopes_of_extension K (k + l) k l (c + 3 * dK K)
  obtain ⟨C, count⟩ := count_parabolic_cosets K k l c'
  refine ⟨C, ?_⟩
  filter_upwards [h, count, eventually_ge_nat (k + l)] with N h count hN g le ge
  refine (count g).imp fun s hs => ⟨hs.1, fun γ x m κ hκ eq deg => ?_⟩
  rw [← slopesLE_rat_mul γ⁻¹, eq] at le
  rw [← slopesGE_rat_mul γ⁻¹, eq] at ge
  have : 0 ≤ dK K * log N := by positivity
  obtain ⟨a, b, c, d⟩ := h _ _ _ (isExtension_radical_mul_levi x m) ((le.of_mul_ball hκ hN).mono (by push_cast; linarith))
    ((ge.of_mul_ball hκ hN).mono (by push_cast; linarith)) (by push_cast; linarith)
  exact hs.2 γ x m κ hκ eq a b c d

end FontaineMazurTheory.Automorphy
