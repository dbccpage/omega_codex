import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.Semicontinuity
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.PencilRanks
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.Schwarz
import Gln.GaussianModel.AllRanks.ShtukaField.GenericDirections

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Finset Filter Topology FormsAsCovers.Blur.Gauss Far 𝔸
open GaussianFoundations.Motives (Qbar)

variable {ι σ α : Type} [Finite ι] [Finite σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] {D N H h δ ε κ : ℝ} {T : Set Site}

theorem exists_greedy {X : α → L.Sub ι} {G : α → Prop} (k0 : 0 < κ) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20)
    (h : ∀ S : Finset α, (∀ a ∈ S, G a) → Gauss.corank₃ (S.inf X) ≤ 1 + δ ^ 2 + #S * κ * (2 * δ ^ 2)) :
    ∃ S : Finset α, Gauss.corank₃ (S.inf X) ≤ 1 + 2 * δ ∧ ∀ a, G a → exc (S.inf X) (X a) ≤ κ * (7 * δ) := by
  classical
  by_contra! no
  have small {S : Finset α} (g : ∀ a ∈ S, G a) (l : #S * (κ * (7 * δ)) ≤ Gauss.corank₃ (S.inf X)) : Gauss.corank₃ (S.inf X) ≤ 1 + 2 * δ := by
    have := h S g; have := mul_le_mul_of_nonneg_left l d0.le
    by_contra! big; nlinarith
  have (k : ℕ) : ∃ S : Finset α, #S = k ∧ (∀ a ∈ S, G a) ∧ #S * (κ * (7 * δ)) ≤ Gauss.corank₃ (S.inf X) := by
    induction k with
    | zero => exact ⟨∅, by simp [Gauss.corank_nonneg₃]⟩
    | succ k ih =>
      obtain ⟨S, rfl, g, l⟩ := ih
      obtain ⟨a, m, big⟩ := no S (small g l)
      have out : a ∉ S := fun m => big.not_ge (by rw [excess_eq_zero₂.2 (Finset.inf_le m)]; positivity)
      refine ⟨cons a S out, card_cons _, (forall_mem_cons ..).2 ⟨m, g⟩, ?_⟩
      rw [excess_eq_rank_sub_rank_inf₂] at big; rw [card_cons, inf_cons, inf_comm]; simp only [Gauss.corank₃, Nat.cast_succ] at l ⊢; linarith
  obtain ⟨k, big⟩ := exists_lt_nsmul (show 0 < κ * (7 * δ) by positivity) (1 + 2 * δ)
  obtain ⟨S, rfl, g, l⟩ := this k
  exact big.not_ge (by simpa using l.trans (small g l))

variable {V : (Fin n → Qbar) → L.Sub σ} {R : L.Sub (σ ⊕ ι)} {g : GL (Fin n) 𝔸} (m : ∀ a b, ∃ Y, (axis W).Member T H h (fun c => V (a + c • b)) Y) (on : On T R)
include m

theorem exists_exceptions (p : 0 < ε) (a b : Fin n → Qbar) : ∃ B : Finset Qbar, #B ≤ 8 * H * h / ε ^ 2 ∧ ∀ c ∉ B, counts R (V (a + c • b)) ≤ counts R (V a) + 2 * ε := by
  classical
  obtain ⟨Y, m⟩ := m a b
  have this (C : L.Sub σ) : ∃ B : Finset Qbar, #B ≤ 4 * H * h / ε ^ 2 ∧ ∀ c ∉ B, rk (V (a + c • b) ⊓ C) ≤ rk (V a ⊓ C) + ε := by
    let B := {c : Qbar | rk (V a ⊓ C) + ε ≤ rk (V (a + c • b) ⊓ C)}
    have few (s : Finset Qbar) (l : ↑s ⊆ B) : #s ≤ 4 * H * h / ε ^ 2 := (le_div_iff₀ (by positivity)).2 (m.card_le_of_point C p 0 fun c k => by simpa using! l k)
    have fin : B.Finite := Set.not_infinite.1 fun i => let ⟨s, l, e⟩ := i.exists_subset_card_eq (⌊4 * H * h / ε ^ 2⌋₊ + 1); (few s l).not_gt (by simpa [e] using Nat.lt_floor_add_one _)
    exact ⟨fin.toFinset, few _ (by simp), fun c k => le_of_not_ge (mt fin.mem_toFinset.2 k)⟩
  obtain ⟨B, k, x⟩ := this (R.map .fst); obtain ⟨B', k', y⟩ := this (R.comap .inl)
  refine ⟨B ∪ B', by grw [card_union_le, Nat.cast_add, k, k']; exact le_of_eq (by ring), fun c k => ?_⟩
  rw [notMem_union] at k; unfold counts; linarith [x c k.1, y c k.2]

include on in
theorem directions_joint {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) (off : T ⊆ F.sitesᶜ) (k : κ ∈ Set.Icc 0 1) (S) {a b} (ma : a ∈ linearAt g) (mb : b ∈ linearAt g) {r : ℝ}
    (l : r < (joint F κ S fun c => R.relImage (V (a + c • b))) - κ * ∑ c ∈ S, counts R (V (a + c • b))) :
    ∀ᶠ a in directions g, ∀ᶠ b in directions g, r < (joint F κ S fun c => R.relImage (V (a + c • b))) - κ * ∑ c ∈ S, counts R (V (a + c • b)) := by
  let Φ (a b : Fin n → Qbar) := (joint F κ S fun c => R.relImage (V (a + c • b))) - κ * ∑ c ∈ S, counts R (V (a + c • b))
  have key {a b} (l : r < Φ a b) (a' b') : ∀ᶠ t : Qbar in cofinite, r < Φ (a + t • a') (b + t • b') := by
    filter_upwards [eventually_joint R (fun c : Qbar => m (a + c • b) (a' + c • b')) on (K := fun c => cells F κ {c}) (κ := κ) (fun _ => On.mono (on_cells F) (Set.subset_compl_comm.1 off))
      (fun _ => by simp [rk_cells F k.1, k.2]) k.1 S 0 (sub_pos.2 l)] with t h
    have e (c : Qbar) : a + c • b + t • (a' + c • b') = a + t • a' + c • (b + t • b') := by module
    simp only [zero_smul, add_zero, e] at h
    change Φ a b < Φ _ _ + _ at h; linarith
  exact (LineOpen.eventually (P := (r < Φ · b)) (fun a l d => by simpa using key l d 0) ma l).mono fun a =>
    LineOpen.eventually (P := (r < Φ a ·)) (fun b l d => by simpa using key l 0 d) mb

include on in
theorem obeys_of_general (count : T.Countable) (D0 : 0 < D) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20) {N' r : ℝ} (N1 : 1 ≤ N')
    (beam : ∃ᶠ a in directions g, ∃ᶠ b in directions g, IsAxisPencil W 1 (D * δ ^ 2 / 16) N' (δ ^ 2 / 4) fun c => R.relImage (V (a + c • b)))
    (many : (3 + Nat.card ι) * N' ≤ (δ ^ 2 / 4) ^ 4 * N) (many' : 8 * H * h / (δ ^ 2 / 16) ^ 2 ≤ N) (low : ∀ a ∈ linearAt g, r - δ ^ 2 / 16 ≤ counts R (V a))
    (rank : ∀ a ∈ linearAt g, counts R (V a) ≤ r + δ ^ 2 → |Gauss.corank₃ (R.relImage (V a)) - 1| ≤ δ) {a b} (ma : a ∈ linearAt g) (mb : b ∈ linearAt g)
    (good : counts R (V a) ≤ r + δ ^ 2 / 16) {K : L.Sub Unit} (off : On Tᶜ K) (q0 : 0 < Gauss.corank₃ K) (p) : Obeys W p (Gauss.corank₃ K) D N δ fun c => R.relImage (V (a + c • b)) ⊔ K.pow ι := by
  have sq : δ ^ 2 / 4 ≤ 1 / 20 := by nlinarith
  have s0 : 0 < δ ^ 2 / 4 := by positivity
  have s4 : (δ ^ 2 / 4) ^ 4 ≤ δ ^ 2 / 4 := pow_le_of_le_one s0.le (by linarith) (by simp)
  have N0 : 0 < N := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) many) (by positivity)
  have i0 : (0 : ℝ) ≤ Nat.card ι * N' := by positivity
  have N2 : 1 ≤ N := by grw [s4, sq] at many; linarith
  obtain ⟨B, few, out⟩ := exists_exceptions m (R := R) (show 0 < δ ^ 2 / 16 by positivity) a b
  have oZ (c : Qbar) : On T (R.relImage (V (a + c • b))) := by sites [(m a b).choose_spec.on_value c]
  have prod {X : L.Sub ι} (o : On T X ∨ Indep X K) : Gauss.corank₃ (X ⊔ K.pow ι) = Gauss.corank₃ K * Gauss.corank₃ X := (Gauss.corank_sup_pow (o.elim (fun _ => by sites) id)).trans (by simp [Gauss.corank₃])
  have lin {a b} (ma : a ∈ linearAt g) (mb : b ∈ linearAt g) (c : Qbar) := add_mem ma (Submodule.smul_mem _ c mb)
  obtain ⟨T₁, c₁, o₁⟩ := exists_on K
  choose T₂ c₂ bound using fun x : {x : (Fin n → Qbar) × (Fin n → Qbar) // IsAxisPencil W 1 (D * δ ^ 2 / 16) N' (δ ^ 2 / 4) fun c => R.relImage (V (x.1 + c • x.2))} =>
    x.2.joint_le one_pos (by positivity) N1 s0 sq
  refine obeys_of (T := (T ∪ T₁) ∪ ⋃ x, T₂ x) ((count.union c₁).union (Set.countable_iUnion c₂)) (fun c => On.inl (by sites [oZ c])) q0 D0 N2 d0 d1 (few.trans many')
    (fun {c} k => ?_) fun F sc fresh k big => ?_
  · have := abs_le.1 (rank _ (lin ma mb c) (by linarith [out c k]))
    rw [prod (.inl (oZ c))]; constructor <;> gcongr <;> linarith
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff] at fresh
  have k0 : (0 : ℝ) < k := N0.trans_le big
  grw [big] at many
  obtain ⟨S, x, y⟩ := exists_greedy (X := fun c => R.relImage (V (a + c • b)) ⊔ (cells F (k : ℝ)⁻¹ {c}).pow ι) (G := (· ∉ B)) (inv_pos.2 k0) d0 d1 fun S all => by
    obtain ⟨a', h, ma', e⟩ := (beam.and_eventually ((directions_mem g).and
      (directions_joint m on F fresh.1.1 ⟨(inv_pos.2 k0).le, inv_le_one_of_one_le₀ (N2.trans big)⟩ S ma mb (sub_lt_self _ s0)))).exists
    obtain ⟨b', h, mb', e⟩ := (h.and_eventually ((directions_mem g).and e)).exists
    have j := bound ⟨(a', b'), h⟩ F (by rw [sc]; field_simp; norm_num) (fresh.2 _) k (by linarith) S
    have tail : (k : ℝ)⁻¹ * (N' * Nat.card ι) ≤ δ ^ 2 / 4 := by grw [s4] at many; rw [inv_mul_le_iff₀ k0]; linarith
    have sum := mul_le_mul_of_nonneg_left (sum_le_sum (s := S) (f := fun c => counts R (V (a + c • b))) (g := fun c => counts R (V (a' + c • b')) + δ ^ 2 / 4)
      fun c k => by linarith [out c (all c k), low _ (lin ma' mb' c)]) (inv_pos.2 k0).le
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, joint] at sum j e; linarith
  have oX (c : Qbar) : On (T ∪ F.sites) (R.relImage (V (a + c • b)) ⊔ (cells F (k : ℝ)⁻¹ {c}).pow ι) := Class.sup _ (On.inl (oZ c)) (Class.pow _ (On.inr (on_cells F)))
  have oS : On (T ∪ F.sites) (S.inf fun c => R.relImage (V (a + c • b)) ⊔ (cells F (k : ℝ)⁻¹ {c}).pow ι) := by
    clear x y
    induction S using Finset.cons_induction with
    | empty => exact Class.top _
    | cons c S _ ih => rw [inf_cons]; exact Class.inf _ (oX c) ih
  have oK : On (T ∪ F.sites)ᶜ K := Set.compl_union .. ▸ On.inter off (On.mono o₁ fresh.1.2)
  generalize (S.inf fun c => R.relImage (V (a + c • b)) ⊔ (cells F (k : ℝ)⁻¹ {c}).pow ι) = A at x y oS
  refine ⟨A ⊔ K.pow ι, by grw [prod (.inr (by sites)), x], fun c out => ?_⟩
  have e (X Y : L.Sub ι) : exc X Y = Gauss.corank₃ Y - Gauss.corank₃ (X ⊔ Y) := by simp [exc, Gauss.corank₃]
  have := oX c; have y := y c out
  rw [sup_right_comm]
  generalize R.relImage (V (a + c • b)) ⊔ _ = X at this y
  generalize T ∪ F.sites = U at *
  grw [e, ← sup_sup_distrib_right, prod (.inr (by sites)), prod (.inr (by sites)), ← mul_sub, ← e, y]; exact le_of_eq (by ring)

end FormsAsCovers.Blur.Thick.Lines
