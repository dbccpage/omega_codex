import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.HallQuiver
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.DefinableShadow
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ZassenhausChain
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.MatrixPowersWords

noncomputable section

namespace FormsAsCovers.Tuples.Stable
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {k : Lin} [Tensor k] [Complete k] [Products k] {M : Mod k} {f : Op k} {r ε : ℝ} {N : ℕ} {X Y : k.Sub Unit} {B C : ℕ → k.Sub Unit}

def Good (M : Mod k) (X : k.Sub Unit) : Prop := Definable M.ring X ∧ ∀ a ∈ M.ring, Keeps a X

omit [Complete k] [Products k] in
theorem Good.lattice (x : Good M X) (y : Good M Y) : Good M (X ⊓ Y) ∧ Good M (X ⊔ Y) :=
  ⟨⟨x.1.inf y.1, fun a m => (x.2 a m).inf (y.2 a m)⟩, x.1.sup y.1, fun a m => (x.2 a m).sup (y.2 a m)⟩

theorem Good.lies (x : Good M X) : On M.sites X := ⟨_, le_rfl, M.countable, fun g h => by
  obtain ⟨p, -, rfl, -⟩ := Op.exists_proj (exists_isCompl X).choose_spec
  obtain ⟨θ, u, l, e⟩ := OpField.swaps g _ (fun _ => p) M.countable h
  have := x.2 θ (M.mem_of_lies l)
  rw [Keeps, img_range, e 0, ← img_range, Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 u).2, img_top, Op.range_smul] at this
  exact eq_of_le_of_rk_le this (by simp)⟩

theorem exists_span (d : Definable M.ring X) (h : ∀ a ∈ M.ring, img a X ≤ Y) : ∃ Z, Good M Z ∧ X ≤ Z ∧ Z ≤ Y := by
  have s : Maass.Supermodular (fun X => Definable M.ring X ∧ ∀ a ∈ M.ring, X ≤ pre a Y) rk :=
    ⟨⟨⊥, .bot, by simp⟩, fun x y => ⟨x.1.sup y.1, fun a m => sup_le (x.2 a m) (y.2 a m)⟩,
      fun x y => ⟨x.1.inf y.1, fun a m => inf_le_left.trans (x.2 a m)⟩, fun _ _ => (rk_sup_add_inf ..).ge,
      fun c => ((isClosed_definable _).and (by simp only [Set.ofPred_forall]; exact isClosed_biInter fun _ _ => isClosed_Iic)).and
        (isClosed_le continuous_const continuous_rk), 1, fun _ _ => rk_le_one _⟩
  obtain ⟨Z, z⟩ := s.exists_isMaximiser
  have le {X} (d : Definable M.ring X) (h : ∀ a ∈ M.ring, img a X ≤ Y) : X ≤ Z :=
    right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right (z.le (s.sup ⟨d, fun a m => img_le_iff.1 (h a m)⟩ z.mem)))
  have b a (m : a ∈ M.ring) := img_le_iff.2 (z.mem.2 a m)
  exact ⟨Z, ⟨z.mem.1, fun a m => le (z.mem.1.img m) fun _ n => img_mul.ge.trans (b _ (mul_mem n m))⟩, le d h, img_one.ge.trans (b 1 (one_mem _))⟩

theorem exists_finite_cut (h : ∀ γ : ℕ → Op k, (∀ i, γ i ∈ M.ring) → ‖word γ f (N + 1)‖ ≤ r) (pos : 0 < ε) (F : Finset M.ring) :
    ∃ B C : ℕ → k.Sub Unit, (∀ i, ∀ a ∈ F, img (a.1 * f) (B i) ≤ C i) ∧ (∀ i < N, B (i + 1) ≤ C i) ∧
      1 + ∑ i ∈ range (N + 1), (rk (C i) - rk (B i)) ≤ r + ε := by
  let a (i : Fin (N + 1)) (x : Option F) : Op k := x.elim (if i < N then 1 else 0) (·.1.1 * f)
  obtain ⟨S, s, t, l⟩ : ∃ S : Set Site, S.Countable ∧ M.sites ⊆ S ∧ Lies S (a, f) :=
    let ⟨_, s, l⟩ := exists_lies (a, f); ⟨_, M.countable.union s, Set.subset_union_left, l.mono Set.subset_union_right⟩
  obtain ⟨l, o⟩ := lies_prod.1 l
  obtain ⟨c, u, B, C, lc, lu, le, H⟩ := exists_hall 0 s (fun i x => x.elim (.ofNat _ (i + 1)) fun _ => i) (a := a) (fun i => (l.apply i).apply)
    (ε := ε / 2 / (N + 1)) (by positivity)
  have lt {i} (h : i < N + 1) : Fin.ofNat (N + 1) i = ⟨i, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  refine ⟨fun i => B (.ofNat _ i), fun i => C (.ofNat _ i), fun i x m => le _ (some ⟨x, m⟩), fun i b => ?_, ?_⟩
  · dsimp only; rw [lt (i := i) (by omega)]; simpa [a, b, -Fin.ofNat_eq_cast] using le ⟨i, by omega⟩ none
  let b i := ∑ x : F, x.1.1 * c i (some x)
  let γ (i : ℕ) := -(u (.ofNat _ i) none * b (.ofNat _ i))
  have off {x} (h : Lies Sᶜ x) (t : M.sites ⊆ S) : x ∈ M.ring := M.mem_of_lies (h.mono (Set.compl_subset_compl.2 t))
  have h := h γ fun i => neg_mem (mul_mem (off (lu ..).1 t) (sum_mem fun x _ => mul_mem x.1.2 (off (lc ..) t)))
  have key (i : Fin (N + 1)) : ‖c i none * word γ f (i + 1) + b i * f * word γ f i‖ ≤ ε / 2 / (N + 1) := by
    refine le_trans (le_trans (congrArg norm ?_).le (rank_mul_le_left _ (b i * f * word γ f i))) (lu i none).2
    rw [word]; generalize word γ f i = w; simp only [γ, lt i.2]; noncomm_ring
  have e i w : ∑ x : F, a i (some x) * c i (some x) * w = b i * f * w := by
    simp only [b, sum_mul]; exact sum_congr rfl fun x _ => congrArg (· * w) ((Apart.commute ⟨S, o, lc ..⟩).right_comm _)
  have H := H (word γ f ·) rfl
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, e] at H
  grw [sum_le_sum (g := fun i => ε / 2 / (N + 1) + if i = Fin.last N then r else 0) (f := fun _ => ‖_‖)] at H
  · simp only [sum_range, Fin.ofNat_val_eq_self, sum_sub_distrib]
    simp [sum_add_distrib] at H; field_simp at H; linarith
  intro i _
  cases i using Fin.lastCases with
  | last =>
    have := norm_le_add_norm_add' (c (.last N) none * word γ f (N + 1)) (b (.last N) * f * word γ f N)
    have key := key (.last N); simp [a] at key ⊢; linarith [rank_mul_le_right (c (.last N) none) (word γ f (N + 1))]
  | cast i => rw [lt (by simp)]; simpa [a] using key i.castSucc

omit [Products k] in
theorem exists_level {I : Type*} (A : Set (Op k)) (𝒰 : Ultrafilter I) {B C : ℕ → I → k.Sub Unit}
    (w : ∀ F, ∑ i ∈ range N, (rk (C i F) - rk (B i F)) ≤ r) (pos : 0 < ε) :
    ∃ t, ∑ i ∈ range N, (rk (level A 𝒰 (C i) t) - rk (level A 𝒰 (B i) t)) ≤ r + ε := by
  obtain ⟨n, b⟩ := exists_nat_gt (4 * N / ε)
  have p : 0 < n := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) b)
  obtain ⟨F, H⟩ := ((range N).eventually_all.2 fun i _ => (sum_level A 𝒰 (B i) p).and (sum_level A 𝒰 (C i) p)).exists
  by_contra! h
  have u := sum_le_sum fun s (_ : s ∈ range n) => (h (s / n)).le
  have v i (m : i ∈ range N) : ∑ s ∈ range n, (rk (level A 𝒰 (C i) (s / n)) - rk (level A 𝒰 (B i) (s / n))) ≤ n * (rk (C i F) - rk (B i F)) + 4 := by
    rw [sum_sub_distrib]; linear_combination (abs_lt.1 (H i m).1).1.le + (abs_lt.1 (H i m).2).2.le
  have u := (u.trans_eq sum_comm).trans (sum_le_sum v)
  rw [sum_add_distrib (s := range N), ← mul_sum] at u; simp only [sum_const, card_range, nsmul_eq_mul] at u
  refine lt_irrefl (0 : ℝ) ?_; linear_combination u + (n : ℝ) * w F + (div_lt_iff₀ pos).1 b

theorem exists_cut (m : f ∈ M.ring) (h : ∀ γ : ℕ → Op k, (∀ i, γ i ∈ M.ring) → ‖word γ f (N + 1)‖ ≤ r) (pos : 0 < ε) :
    ∃ B C : ℕ → k.Sub Unit, (∀ i, Definable M.ring (B i)) ∧ (∀ i, ∀ a ∈ M.ring, img (a * f) (B i) ≤ C i) ∧ (∀ i < N, B (i + 1) ≤ C i) ∧
      1 + ∑ i ∈ range (N + 1), (rk (C i) - rk (B i)) ≤ r + ε := by
  choose B C u v w using exists_finite_cut h (half_pos pos)
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop : Filter (Finset M.ring))
  obtain ⟨t, le⟩ := exists_level M.ring 𝒰 (B := fun i F => B F i) (C := fun i F => C F i) (fun F => le_sub_iff_add_le'.2 (w F)) (half_pos pos)
  refine ⟨fun i => level M.ring 𝒰 (B · i) t, fun i => level M.ring 𝒰 (C · i) t, fun _ => (level_spec ..).mem, fun i a k => ?_, fun i b => ?_,
    by linear_combination le⟩
  · exact img_level _ (mul_mem k m) <| Eventually.filter_mono l ((eventually_ge_atTop {⟨a, k⟩}).mono fun F b => u F i ⟨a, k⟩ (singleton_subset_iff.1 b))
  · exact img_one.ge.trans (img_level _ (one_mem M.ring) (.of_forall fun F => img_one.trans_le (v F i b)))

theorem exists_chain_of_word (m : f ∈ M.ring) (h : ∀ γ : ℕ → Op k, (∀ i, γ i ∈ M.ring) → ‖word γ f (N + 1)‖ ≤ r) (pos : 0 < ε) :
    ∃ c, Chain M.ring (Good M) ⊥ ⊤ c ∧ c f ≤ r + ε := by
  obtain ⟨B, C, d, u, v, w⟩ := exists_cut m h pos
  have step i {Y c} (y : Good M Y) (h : Chain M.ring (Good M) Y ⊤ c) :
      ∃ Z c', Good M Z ∧ Z ≤ C i ∧ Chain M.ring (Good M) Z ⊤ c' ∧ c' f ≤ exc Y (B i) + c f := by
    obtain ⟨Z, z, a, b⟩ := exists_span ((d i).img m) fun a k => img_mul.ge.trans (u i a k)
    refine ⟨_, _, (y.lattice z).1, inf_le_right.trans b, (Chain.single (y.lattice z).1 y inf_le_left).trans h, ?_⟩
    linarith [excess_inf_le₂ (img f Y) Y Z, excess_eq_zero₂.2 (y.2 f m), excess_mono₃ (le_refl (img f Y)) a, exc_img_img_le f Y (B i)]
  have all i (l : i ≤ N) : ∃ Z c, Good M Z ∧ Z ≤ C i ∧ Chain M.ring (Good M) Z ⊤ c ∧
      c f + rk (C i) ≤ 1 + ∑ i ∈ range (i + 1), (rk (C i) - rk (B i)) := by
    induction i with
    | zero =>
      obtain ⟨Z, c, z, a, h, b⟩ := step 0 ⟨.top, by simp⟩ (.nil (c := 0) ⟨.top, by simp⟩ (by simp))
      exact ⟨Z, c, z, a, h, by simp [excess_of_ge₂] at b ⊢; linarith⟩
    | succ i ih =>
      obtain ⟨Y, c, y, k, h, e⟩ := ih (by omega)
      obtain ⟨Z, c', z, a, h, b⟩ := step (i + 1) y h
      exact ⟨Z, c', z, a, h, by rw [sum_range_succ]; linarith [excess_mono₃ k (le_refl (B (i + 1))), excess_of_ge₂ (v i l)]⟩
  obtain ⟨Z, c, z, a, h, b⟩ := all N le_rfl
  exact ⟨_, (Chain.single ⟨.bot, by simp⟩ z bot_le).trans h, by simp only [excess_bot₂]; linarith [rk_mono ((z.2 f m).trans a)]⟩

theorem exists_chain_of_mem (m : f ∈ M.ring) (pos : 0 < ε) :
    ∃ c, Chain M.ring (Good M) ⊥ ⊤ c ∧ ∀ n : ℕ, ∃ γ ∈ M.ring, c f ≤ ‖(γ * f) ^ n‖ + ε := by
  by_contra! H
  have all (i : ℕ) : ∃ c, Chain M.ring (Good M) ⊥ ⊤ c ∧ c f ≤ 1 - i * (ε / 3) := by
    induction i with
    | zero => exact ⟨_, .single ⟨.bot, by simp⟩ ⟨.top, by simp⟩ bot_le, by simpa using rank_le_one f⟩
    | succ i ih =>
      obtain ⟨c, h, b⟩ := ih
      obtain ⟨n, h⟩ := H c h
      obtain ⟨N, h⟩ := exists_word_le (fun γ m => le_sub_iff_add_le.2 (h γ m).le) (ε := ε / 3) (by positivity)
      obtain ⟨c', h, l⟩ := exists_chain_of_word m h (ε := ε / 3) (by positivity)
      exact ⟨c', h, by push_cast; linarith⟩
  obtain ⟨i, b⟩ := exists_lt_nsmul (show 0 < ε / 3 by positivity) 1
  obtain ⟨c, h, l⟩ := all i
  obtain ⟨n, h⟩ := H c h
  rw [nsmul_eq_mul] at b; linarith [h 1 (one_mem _), norm_nonneg ((1 * f) ^ n)]

theorem exists_chain {F : Finset (Op k)} (m : ∀ f ∈ F, f ∈ M.ring) (pos : 0 < ε) :
    ∃ c, Chain M.ring (Good M) ⊥ ⊤ c ∧ ∀ f ∈ F, ∀ n : ℕ, ∃ γ ∈ M.ring, c f ≤ ‖(γ * f) ^ n‖ + ε := by
  induction F using Finset.cons_induction with
  | empty => exact ⟨_, .single ⟨.bot, by simp⟩ ⟨.top, by simp⟩ bot_le, by simp⟩
  | cons f F _ ih =>
    simp only [forall_mem_cons] at m ⊢
    obtain ⟨c, h, a⟩ := exists_chain_of_mem m.1 pos
    obtain ⟨c', h', b⟩ := ih m.2
    exact ⟨_, h.refine (·.2) Good.lattice h', fun n => (a n).imp fun _ => .imp_right min_le_of_left_le,
      fun f m n => (b f m n).imp fun _ => .imp_right min_le_of_right_le⟩

end FormsAsCovers.Tuples.Stable
