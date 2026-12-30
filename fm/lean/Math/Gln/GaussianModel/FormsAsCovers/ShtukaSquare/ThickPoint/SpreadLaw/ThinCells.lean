import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.FunctionCount

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass RankTwoForms.Planes Finset Filter Lin.Sub FormsAsCovers.Blur.Gauss
open scoped BigOperators Classical

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {G : ℕ}

theorem sum_excess_cells_le {Q : Width τ} [Q.Linear] (F : Frame W Q) (d : Depth W p) {U : Finset Qbar} (s : Spaced W p 0 U) {N} (o : On F.sitesᶜ N) (X) :
    ∑ c ∈ U, exc N (X ⊔ (d.red (cells F (#U)⁻¹ {c})).pow ι) ≤ exc N X := by
  let A (V) := (d.red (cells F (#U)⁻¹ V)).pow ι
  have span (c) (m : c ∈ U) : N ≤ A {c} ⊔ N ⊓ A (U.erase c) := by
    have z : (0 : ℝ) < #U := Nat.cast_pos.2 (card_pos.2 ⟨c, m⟩)
    obtain ⟨w, f, w', e⟩ := s c m
    have top := d.corank_cells_le F (κ := (#U)⁻¹) e (by positivity) (notMem_erase c U) (by simp [cast_card_erase_of_mem m, z.ne']) w (fun u k => (s u (mem_of_mem_erase k)).1) w' rfl
    have r V := rk_inf_pow_redAt (Q := cells F (#U)⁻¹ V) o (by simpa using on_cells F)
    have sum : rk (cells F (#U)⁻¹ {c}) + rk (cells F (#U)⁻¹ (U.erase c)) = 1 := by
      simp [rk_cells F (inv_nonneg.2 z.le), cast_card_erase_of_mem m, sub_mul, z.ne', Nat.cast_inv_le_one]
    have zero : rk (A {c} ⊓ A (U.erase c)) ≤ 0 := by
      simp only [Gauss.corank₃, rk_sup_eq, Spec.rk_eq, sum] at top
      simp only [A, ← pow_inf, rk_pow]; exact mul_nonpos_of_nonneg_of_nonpos (by simp) (by simpa using top)
    refine (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))).trans (sup_le_sup_right (inf_le_right (a := N)) _)
    rw [excess_of_ge₂ (by simp), rk_sup_eq, r, r, ← mul_add, sum]
    linarith [rk_mono (inf_le_inf (inf_le_right (a := N) (b := A {c})) (inf_le_right (a := N) (b := A (U.erase c))))]
  have key (V) (l : V ⊆ U) : ∑ c ∈ V, exc N (X ⊔ A {c}) ≤ exc N (X ⊔ N ⊓ A V) := by
    induction V using Finset.induction with
    | empty => simp [exc_nonneg]
    | insert c V out ih =>
      have anti {V V'} (l : V ⊆ V') : A V' ≤ A V := by simp only [A]; gcongr Lin.Sub.pow ι ?_; exact d.red.mono (cells_anti F l)
      have ⟨m, l⟩ := insert_subset_iff.1 l
      have le : X ⊔ N ⊓ A (insert c V) ≤ (X ⊔ N ⊓ A V) ⊓ (X ⊔ A {c}) :=
        le_inf (by grw [anti (subset_insert c V)]) (sup_le_sup_left (inf_le_right.trans (anti (by simp))) _)
      have : exc N (X ⊔ A {c}) ≤ exc (N ⊓ (X ⊔ N ⊓ A V)) (X ⊔ A {c}) := (excess_mono₃ (span c m) le_rfl).trans <| (excess_sup_le₂ ..).trans <| by
        rw [excess_eq_zero₂.2 le_sup_right, zero_add]
        exact excess_mono₃ (le_inf inf_le_left (le_sup_of_le_right (inf_le_inf_left _ (anti (subset_erase.2 ⟨l, out⟩))))) le_rfl
      grw [sum_insert out, ih l, this, ← excess_mono₃ (le_refl N) le]
      simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc]; linarith
  exact (key U le_rfl).trans (excess_mono₃ le_rfl le_sup_left)

variable (W p) in
def IsFree (T : Set Site) (q : ℝ) (Z : (σ → Qbar) → L.Sub Unit) : Prop := ∀ (d : Depth W p) (a : σ → ℤ) {ι : Type} [Finite ι] (N X), On Tᶜ N →
  𝔼 x : σ → ZMod p, exc N (X ⊔ (d.red (Z fun j => ((x j).val + (p : ℕ) * a j : ℤ))).pow ι) ≤ q * exc N X

variable (W σ) in
theorem exists_cells {S : Set Site} (c : S.Countable) {D : ℝ} (D0 : 0 < D) (G0 : 0 < G) (l : G ≤ p) : ∃ T, ∃ Z : (σ → Qbar) → _, T.Countable ∧ Disjoint T S ∧
    Thin W T .univ ((G : ℝ)⁻¹ ^ Fintype.card σ) (Fintype.card σ * D) (Fintype.card σ * (2 * G / D)) 0 Z ∧ IsFree W p T ((G : ℝ)⁻¹ ^ Fintype.card σ) Z := by
  suffices ∀ J : Finset σ, ∃ T, ∃ Z : (σ → Qbar) → _, (∀ x y, (∀ j ∈ J, x j = y j) → Z x = Z y) ∧ T.Countable ∧ Disjoint T S ∧
    Thin W T .univ ((G : ℝ)⁻¹ ^ #J) (#J * D) (#J * (2 * G / D)) 0 Z ∧ IsFree W p T ((G : ℝ)⁻¹ ^ #J) Z from let ⟨T, Z, h⟩ := this univ; ⟨T, Z, h.2⟩
  intro J
  induction J using Finset.induction with
  | empty => exact ⟨∅, fun _ => ⊥, by simp, by simp, by simp, by simpa using Thin.bot, fun _ _ _ _ _ _ _ => by simp⟩
  | insert j J out ih =>
    obtain ⟨T, Z, dep, count, off, thin, free⟩ := ih
    obtain ⟨V, fresh⟩ := Levels.exists_fresh W (c.union count)
    replace fresh : Disjoint V.sites S ∧ Disjoint V.sites T := by first | simpa using fresh | simpa using fresh.symm
    have sc := V.scale_width D0
    have one : Thin W V.sites .univ (G : ℝ)⁻¹ D (2 * G / D) 0 fun x : σ → Qbar => cells (V.frame D) (G : ℝ)⁻¹ {x j} := by
      have r (c) : 1 - rk (cells (V.frame D) (G : ℝ)⁻¹ {c}) = (G : ℝ)⁻¹ := by simp [rk_cells, Nat.cast_inv_le_one]
      refine ⟨⟨by positivity, D0.le, by positivity, le_rfl⟩, fun _ => V.on_model, fun _ => by simp [r], fun {x} _ d => ?_⟩
      obtain ⟨Y, m, -⟩ := Gauss.exists_member (V.frame D) (D0.trans_eq sc.symm) 1 {()} (fun _ => x j) (fun _ => d j) fun _ => (G : ℝ)⁻¹
      have e (c) : (V.frame D).model 1 {()} (fun _ => c) (fun _ => (G : ℝ)⁻¹) = cells (V.frame D) (G : ℝ)⁻¹ {c} := by simp only [cells, Acts.model]; congr 1
      simp only [e, sc] at m
      exact ⟨Y, On.mono m.on (V.sites_frame _).le, m.bdl, by simpa [mul_comm] using m.ht_le, by rw [m.rk_eq 0, r], fun c _ θ z => (m.dist_le c z).trans_eq (by simp; field_simp)⟩
    refine ⟨V.sites ∪ T, fun x => cells (V.frame D) (G : ℝ)⁻¹ {x j} ⊔ Z x, fun x y e => by simp only [e j (by simp), dep x y fun i m => e i (by simp [m])],
      V.finite.countable.union count, fresh.1.union_left off, ?_, fun d a ι _ N X o => ?_⟩
    · convert one.sup thin fresh.2 using 1 <;> (try simp only [card_insert_of_notMem out, Nat.cast_succ]) <;> ring
    have := NeZero.of_pos G0
    grw [card_insert_of_notMem out, pow_succ', mul_assoc, ← free d a N X (On.mono o (by simp)), mul_expect, ← Fintype.expect_const (ι := Fin G) (𝔼 _, _)]
    have shift (f : (σ → ZMod p) → ℝ) : 𝔼 _ : Fin G, 𝔼 x, f x = 𝔼 k : Fin G, 𝔼 x : σ → ZMod p, f (x + (Pi.single j ((k : ℕ) : ZMod p) : σ → ZMod p)) :=
      expect_congr rfl fun k _ => (Fintype.expect_equiv (.addRight (Pi.single j ((k : ℕ) : ZMod p) : σ → ZMod p)) _ f fun _ => rfl).symm
    rw [shift, expect_comm]
    refine expect_le_expect fun x _ => ?_
    let z (k : Fin G) : ℤ := (x j + k.1).val + (p : ℕ) * a j
    have inj (k k' : Fin G) (e : (z k : ZMod p) = z k') : k = k' := Fin.ext <|
      (show k.1 ≡ k'.1 [MOD p] from (ZMod.natCast_eq_natCast_iff ..).1 (by simpa [z] using e)).eq_of_lt_of_lt (k.2.trans_le l) (k'.2.trans_le l)
    obtain ⟨card, spaced⟩ := Root.spaced (p := p) W ⟨_, 1, one_ne_zero, pow_one _⟩ (S := univ) (a := z) (b := 0) (k := 0) (fun _ _ _ _ n e => (n (inj _ _ e)).elim)
      fun k _ => by simpa using fun k' n e => n (inj k k' e).symm
    rw [Nat.cast_zero, zero_mul] at spaced
    have := sum_excess_cells_le (V.frame D) d spaced (N := N) (On.mono o (by simp [V.sites_frame])) (X ⊔ (d.red (Z fun j => ((x j).val + (p : ℕ) * a j : ℤ))).pow ι)
    rw [sum_image (card_image_iff.1 card), card, card_fin] at this
    grw [← this, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul]
    refine le_of_eq (congrArg _ (sum_congr rfl fun k _ => ?_))
    have sup (κ U y) : d.red (cells (V.frame D) κ U ⊔ Z y) = d.red (cells (V.frame D) κ U) ⊔ d.red (Z y) := redAt_sup_indep (On.indep V.on_model (thin.on _) fresh.2)
    dsimp only
    rw [sup, pow_sup, ← sup_assoc, sup_right_comm,
      dep _ (fun j => ((x j).val + (p : ℕ) * a j : ℤ)) fun i m => by simp [ne_of_mem_of_not_mem m out]]
    simp [z]

end FormsAsCovers.Blur.Thick.Slides
