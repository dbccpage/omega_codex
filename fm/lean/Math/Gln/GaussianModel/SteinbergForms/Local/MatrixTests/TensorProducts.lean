import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.SmallCorank

noncomputable section

namespace SteinbergForms.Local

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Function
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J S α β : Type} {θ D r : ℝ}
  {κ κ' : β → σ → Type} {ρ ρ' : β → J → σ → Type} {μ : σ → Type} {b : β} {i : σ}

theorem IsInt.onFactor {a : ∀ i, Matrix (μ i) (κ b i) Cl} (h : IsInt a) : IsInt (onFactor κ b a) := h.imp fun _ h i u v => by
  rw [Local.onFactor, of_apply]; split_ifs; exacts [h .., zero_mem _]

theorem PolyMat.IsInt.onFactor {a : PolyMat σ α μ (κ b)} (h : a.IsInt) : PolyMat.IsInt (onFactor κ b a) := h.imp fun _ h i u v d => by
  rw [Local.onFactor, of_apply]; split_ifs; exacts [h .., by simp]

theorem PolyMat.eval_onFactor (a : PolyMat σ α μ (κ b)) (w) : PolyMat.eval (onFactor κ b a) w = onFactor κ b (a.eval w) := by
  ext; simp only [PolyMat.eval, onFactor, map_apply, of_apply]; split_ifs <;> simp

variable [Fintype β] [DecidableEq β] [∀ b i, Fintype (κ b i)] [∀ b i, Fintype (κ' b i)]

instance hasChart_pi [h : ∀ b, HasChart (κ b)] : HasChart fun i => ∀ b, κ b i :=
  ⟨by simpa [← Finset.prod_fn] using Finset.prod_induction (s := .univ) _ σ.Poly (fun _ _ => .mul) (.const 1) fun b _ => (h b).poly,
    (eventually_all.2 fun b => (h b).nonempty).mono fun _ _ => inferInstance⟩

namespace Lengths

section
variable {l m n : β → Type} {M : ∀ b, Matrix (m b) (n b) Cl} {𝕜 : Coef}

def kron (M : ∀ b, Matrix (m b) (n b) Cl) : Matrix (∀ b, m b) (∀ b, n b) Cl := .of fun u v => ∏ b, M b (u b) (v b)

theorem entries_kron (h : ∀ b, Entries 𝕜.int (M b)) : Entries 𝕜.int (kron M) := fun _ _ => prod_mem fun b _ => h b _ _

theorem isInt_kron {κ κ' : β → σ → Type} {M : ∀ b i, Matrix (κ b i) (κ' b i) Cl} (h : ∀ b, IsInt (M b)) : IsInt fun i => kron (M · i) :=
  (eventually_all.2 fun b => eventually_entries (h b)).exists.imp fun _ h i => entries_kron (h · i)

theorem kron_one [∀ b, DecidableEq (n b)] : kron (fun b => (1 : Matrix (n b) (n b) Cl)) = 1 := by
  ext; simp [kron, Matrix.one_apply, Finset.prod_boole, funext_iff]

theorem kron_split (b : β) (M : ∀ b, Matrix (m b) (n b) Cl) :
    kron M = (M b ⊗ₖ kron fun c : {c // c ≠ b} => M c).submatrix (Equiv.piSplitAt b m) (Equiv.piSplitAt b n) :=
  Matrix.ext fun _ _ => Fintype.prod_eq_mul_prod_subtype_ne _ b

variable [∀ b, Fintype (n b)] [∀ b, Fintype (m b)]

theorem norm_kron (h : ∀ b, Entries 𝕜.int (M b)) (e : ∀ b v, ‖M b *ᵥ v‖ = ‖v‖) (v) : ‖kron M *ᵥ v‖ = ‖v‖ := by
  have _ (b) := Classical.decEq (n b)
  choose ψ k e using fun b => exists_left_inverse (h b).coef (e b)
  have : kron ψ * kron M = 1 := by
    rw [← kron_one, ← funext e]; ext; simp [kron, mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  exact (mulVec_le (entries_kron h).norm_le v).antisymm (by simpa [this] using mulVec_le (entries_kron k).norm_le (kron M *ᵥ v))

end

theorem onFactor_eq [DecidableEq (Rest (κ · i) b)] (a : ∀ i, Matrix (μ i) (κ b i) Cl) : onFactor κ b a i = (a i ⊗ₖ 1).submatrix id (Equiv.piSplitAt b (κ · i)) := by
  ext; simp [onFactor, Matrix.one_apply]

theorem onFactor_mulVec (a : ∀ i, Matrix (μ i) (κ b i) Cl) (v u) :
    (onFactor κ b a i *ᵥ v) u = (a i *ᵥ fun k => v ((Equiv.piSplitAt b (κ · i)).symm (k, u.2))) u.1 := by
  classical
  rw [onFactor_eq, submatrix_mulVec_equiv]; simp [Adic.kronecker_mulVec_apply, dotProduct, Matrix.one_apply]

theorem approxKernel_onFactor_iff {a : ∀ i, Matrix (μ i) (κ b i) Cl} {v} : ApproxAnnihilates (onFactor κ b a i) r v ↔ ∀ x, ApproxAnnihilates (a i) r fun k => v ((Equiv.piSplitAt b (κ · i)).symm (k, x)) := by
  simp only [ApproxAnnihilates, onFactor_mulVec, Prod.forall]; exact forall_comm

theorem approxKernel_onFactor_kronecker_mulVec_iff {𝕜 : Coef} {a : ∀ i, Matrix (μ i) (κ b i) Cl} {M : ∀ b, Matrix (κ b i) (κ' b i) Cl} (h : ∀ b, Entries 𝕜.int (M b))
    (e : ∀ b v, ‖M b *ᵥ v‖ = ‖v‖) (p : 0 ≤ r) {v} :
    ApproxAnnihilates (onFactor κ b a i) r (kron M *ᵥ v) ↔ ∀ x, ApproxAnnihilates (a i) r (M b *ᵥ fun k => v ((Equiv.piSplitAt b (κ' · i)).symm (k, x))) := by
  classical
  simp only [← approxKernel_mul_iff]
  rw [onFactor_eq, kron_split b, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, ApproxAnnihilates]
  simp only [submatrix_mulVec_equiv]
  refine approxKernel_kronecker_iff_right.trans ((forall_congr' fun u => ?_).trans forall_comm)
  rw [approxAnnihilates_iff p, norm_kron (fun _ => h _) (fun _ => e _), pi_norm_le_iff_of_nonneg p]; rfl

theorem approxKernel_onFactor_blocks_iff {δ : β → Type} [∀ b, Fintype (δ b)] {a : ∀ i, Matrix (μ i) (κ b i) Cl} {v : (∀ b, δ b × κ b i) → Cl} :
    (∀ d : ∀ b, δ b, ApproxAnnihilates (onFactor κ b a i) r fun k => v fun c => (d c, k c)) ↔
      ApproxAnnihilates (onFactor (fun b i => δ b × κ b i) b (fun i => blocks fun _ : δ b => a i) i) r v := by
  have e (d k) (x : Rest (fun b => δ b × κ b i) b) : (Equiv.piSplitAt b fun b => δ b × κ b i).symm ((d, k), x) =
      fun c => ((Equiv.piSplitAt b δ).symm (d, fun c => (x c).1) c, (Equiv.piSplitAt b (κ · i)).symm (k, fun c => (x c).2) c) := by
    funext c; obtain rfl | n := eq_or_ne c b <;> simp [*]
  rw [approxKernel_onFactor_iff (κ := fun b i => δ b × κ b i) (μ := fun i => δ b × μ i)]
  simp only [approxKernel_onFactor_iff, approxKernel_blocks_iff, e]
  refine ⟨fun h _ _ => h _ _, fun h d x => ?_⟩
  obtain ⟨d, rfl⟩ := (Equiv.piSplitAt b δ).symm.surjective d
  exact h (fun c => (d.2 c, x c)) d.1

theorem exists_chart_kron [∀ b i, DecidableEq (κ b i)] (R : ∀ b, Chart (κ b)) (d : Pairwise fun b c => Disjoint (R b).sites (R c).sites) :
    ∃ T : Chart fun i => ∀ b, κ b i, (∀ s ∈ T.sites, ∃ b, s ∈ (R b).sites) ∧ ∀ M : ∀ b i, Matrix (κ b i) (κ b i) Cl, (∀ b, IsInt (M b)) →
      ((∀ c, ordOp K (R c) (M c) = 1) → (ordOp K T fun i => kron (M · i)) = 1) ∧
        ∀ b, (∀ c ≠ b, ordOp K (R c) (M c) = 1) → (ordOp K T fun i => kron (M · i)) = ordOp K (R b) (M b) := by
  induction n : card β using Nat.strong_induction_on generalizing β with | _ _ ih
  obtain _ | ⟨⟨b⟩⟩ := isEmpty_or_nonempty β
  · refine ⟨(Chart.unit σ).comap fun i => (Equiv.ofUnique _ Unit).toEmbedding, by simp, fun M _ => ⟨fun _ => ?_, isEmptyElim⟩⟩
    rw [← ordOp_unit, ← ordOp_reindex (.unit σ) fun i => Equiv.ofUnique (∀ b, κ b i) Unit]
    congr 1; ext; simp [kron]
  obtain ⟨T, s, h⟩ := ih _ (n ▸ Fintype.card_subtype_lt (p := (· ≠ b)) (x := b) (by simp)) (fun c : {c // c ≠ b} => R c) (d.comp_of_injective Subtype.val_injective) rfl
  have o : Disjoint (R b).sites T.sites := Finset.disjoint_right.2 fun x m => let ⟨c, m⟩ := s x m; Finset.disjoint_left.1 (d c.2) m
  refine ⟨((R b).tens T o).comap fun i => (Equiv.piSplitAt b (κ · i)).toEmbedding,
    fun x m => (Finset.mem_union.1 m).elim (⟨b, ·⟩) fun m => let ⟨c, m⟩ := s x m; ⟨c, m⟩, fun M k => ?_⟩
  specialize h (M ·) (k ·)
  rw [funext fun i => kron_split b (M · i), ordOp_reindex, ordOp_kronecker _ _ _ (ordinary (k b)) (ordinary (isInt_kron fun c : {c // c ≠ b} => k c))]
  refine ⟨fun e => by rw [h.1 (e ·), e, mul_one], fun c e => ?_⟩
  obtain rfl | n := eq_or_ne c b
  · rw [h.1 fun c => e c c.2, mul_one]
  · rw [h.2 ⟨c, n⟩ fun c n => e c fun e => n (Subtype.ext e), e b n.symm, one_mul]

theorem approxKernel_kronecker_single_iff [∀ b i, DecidableEq (κ b i)] {M : ∀ b i, Matrix (κ b i) (κ b i) Cl} (h : ∀ c ≠ b, M c = fun _ => 1) {v} :
    ApproxAnnihilates (kron (M · i)) r v ↔ ∀ x, ApproxAnnihilates (M b i) r fun k => v ((Equiv.piSplitAt b (κ · i)).symm (k, x)) := by
  rw [kron_split b, ApproxAnnihilates]
  simp only [submatrix_mulVec_equiv, fun c : {c // c ≠ b} => h c c.2, kron_one]
  refine (Equiv.piSplitAt b (κ · i)).forall_congr_left.trans ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Adic.kronecker_mulVec_apply, Prod.forall]
  simpa [dotProduct, Matrix.one_apply, ApproxAnnihilates] using forall_comm

omit [SteinbergRankThree.Datum] [Fintype β] in
theorem prod_le_prod {ε : β → ℝ} {f g : β → ℕ} (p : ∀ b, 0 ≤ ε b) (h : ∀ b, (1 - ε b) * f b ≤ g b) (s : Finset β) :
    (1 - ∑ b ∈ s, ε b) * ∏ b ∈ s, (f b : ℝ) ≤ ∏ b ∈ s, (g b : ℝ) := by
  induction s using Finset.induction with
  | empty => simp
  | insert b s n ih =>
    simp only [Finset.sum_insert n, Finset.prod_insert n]
    have q : 0 ≤ ∑ b ∈ s, ε b := Finset.sum_nonneg fun b _ => p b
    obtain l | l := le_total (1 - ∑ b ∈ s, ε b) 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [p b]) (by positivity)).trans (by positivity)
    · grw [← ih, ← h b, mul_mul_mul_comm]; gcongr; nlinarith [p b]

end Lengths

open Lengths

theorem SlowAt.onFactor {a : S → ∀ i, Matrix (μ i) (κ b i) Cl} {l} (h : SlowAt a l θ) : SlowAt (fun y => onFactor κ b (a y)) l θ := fun ε p => by
  obtain ⟨U, m, h⟩ := h ε p
  refine ⟨U, m, h.mono fun i h y m y' m' => ?_⟩
  obtain ⟨E, c, h⟩ := h y m y' m'
  refine ⟨E ×ˢ .univ, ?_, fun t l v n d u m => ?_⟩
  · grw [Fintype.card_congr (Equiv.piSplitAt b (κ · i)), Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, c, mul_assoc, Finset.card_univ]
  · rw [onFactor_mulVec]; exact h t l _ (comp_le n _) (approxKernel_onFactor_iff.1 d _) _ (by simpa using m)

theorem Cong.tensor {a : ∀ b j i, Matrix (ρ b j i) (κ b i) Cl} {a' : ∀ b j i, Matrix (ρ' b j i) (κ' b i) Cl} {ε : β → ℝ}
    (h : ∀ b, Cong θ D (ε b) (a b) (a' b)) (p : ∀ b, 0 ≤ ε b) : Cong θ D (∑ b, ε b) (tensor a) (tensor a') := by
  choose δ δ' _ _ _ _ μ _ T T' x y h using h
  obtain ⟨𝕜, k⟩ := (eventually_all.2 fun b => (eventually_entries (x b)).and (eventually_entries (y b))).exists
  have key {f g : β → ℕ} := prod_le_prod (f := f) (g := g) p
  have o {δ κ : β → Type} [∀ b, Fintype (δ b)] [∀ b, Fintype (κ b)] (v : (∀ b, δ b × κ b) → Cl) :
      ‖fun u : (∀ b, δ b) × ∀ b, κ b => v fun b => (u.1 b, u.2 b)‖ = ‖v‖ := (Equiv.arrowProdEquivProdArrow β δ κ).symm.surjective.pi_norm_comp v
  have m {δ κ : β → Type} {i} (M : ∀ b, Matrix (δ b × κ b) (μ b i) Cl) (v) :
      (kron M).submatrix (fun (u : (∀ b, δ b) × ∀ b, κ b) b => (u.1 b, u.2 b)) id *ᵥ v = fun u => (kron M *ᵥ v) fun b => (u.1 b, u.2 b) := rfl
  refine ⟨∀ b, δ b, ∀ b, δ' b, inferInstance, inferInstance, inferInstance, inferInstance, fun i => ∀ b, μ b i, inferInstance,
    fun i => (kron (T · i)).submatrix (fun u b => (u.1 b, u.2 b)) id, fun i => (kron (T' · i)).submatrix (fun u b => (u.1 b, u.2 b)) id,
    ⟨𝕜, fun i _ _ => entries_kron (fun b => (k b).1 i) _ _⟩, ⟨𝕜, fun i _ _ => entries_kron (fun b => (k b).2 i) _ _⟩, (eventually_all.2 h).mono fun i h => ?_⟩
  simp only [m]
  choose e e' c c' h using h
  refine ⟨fun v => (o _).trans (norm_kron (fun b => (k b).1 i) e v), fun v => (o _).trans (norm_kron (fun b => (k b).2 i) e' v),
    by simpa [Finset.prod_mul_distrib] using key c .univ, by simpa [Finset.prod_mul_distrib] using key c' .univ, fun j v n d => ?_⟩
  have d := (approxKernel_onFactor_kronecker_mulVec_iff (fun b => (k b).1 i) e (small_gt ..).le).1 ((approxKernel_onFactor_blocks_iff (v := kron (T · i) *ᵥ v)).1 d)
  exact (approxKernel_onFactor_blocks_iff (v := kron (T' · i) *ᵥ v)).2 ((approxKernel_onFactor_kronecker_mulVec_iff (fun b => (k b).2 i) e' (small_gt ..).le).2 fun x =>
    approxKernel_blocks_iff.2 (h j.1 j.2 _ (comp_le n _) (approxKernel_blocks_iff.1 (d x))))

end SteinbergForms.Local
