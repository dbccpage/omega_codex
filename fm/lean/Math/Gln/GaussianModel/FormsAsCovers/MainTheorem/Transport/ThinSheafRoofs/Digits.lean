import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Subquotients.Vandermonde

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations.Laurent QuaternionForms Finset Rate.Seed

variable {K V V' ι β : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] [Module.Finite Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V']

theorem dim_finsetSup_le (s : Finset ι) (X : ι → Sub K V) (Y) : dim (s.sup X) Y ≤ ∑ i ∈ s, dim (X i) Y := by
  induction s using cons_induction with
  | empty => simp [dim_eq_zero]
  | cons a s _ ih => grw [sup_cons, sum_cons, dim_sup_le, ih]

theorem dim_eq_sub {X Y : Sub K V} (h : Y ≤ X) : dim X Y = dim X ⊥ - dim Y ⊥ := by rw [dim_of_le h ⊥]; simp

def defect (U : Sub K (Bool → V)) : ℝ := dim (U ⊓ (LinearMap.proj true).ker) ⊥

theorem defect_eq (U : Sub K (Bool → V)) : defect U = dim U ⊥ - dim (U.map (.proj true)) ⊥ := by
  have := dim_inf U (LinearMap.proj true).ker ⊥
  rw [inf_bot_eq] at this; rw [dim_map, this]; simp [defect]

theorem defect_mono : Monotone (defect (K := K) (V := V)) := fun _ _ h => dim_mono (inf_le_inf_right _ h) le_rfl

theorem sum_dim_le (s : Finset ι) {X : ι → Sub K V} {W} (f : ι → Module.End Kᵐᵒᵖ V) (l : ∀ i ∈ s, X i ≤ W) (same : ∀ i ∈ s, ∀ v ∈ X i, f i v = v)
    (other : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∀ v ∈ X j, f i v = 0) : ∑ i ∈ s, dim (X i) ⊥ ≤ dim W ⊥ := by
  rw [← sum_coe_sort, ← dim_pi]
  refine le_trans (dim_mono (fun v m => ?_) le_rfl) (dim_map_le (f := .pi fun i : s => f i) bot_le W)
  refine ⟨∑ i, v i, sum_mem fun i _ => l i i.2 (m i trivial), funext fun i => ?_⟩
  rw [LinearMap.pi_apply, map_sum, Fintype.sum_eq_single i fun j n => other i i.2 j j.2 (Subtype.coe_ne_coe.2 n) _ (m j trivial), same i i.2 _ (m i trivial)]

variable (V) in
abbrev left [Module K V] [SMulCommClass K Kᵐᵒᵖ V] : K →+* Module.End Kᵐᵒᵖ V := Module.toModuleEnd _ _

theorem dim_range (s : K) : dim (left K s).range ⊥ = ‖s‖ := by
  rw [dim, show (left K s).range = img s from Submodule.ext fun _ => by simp [mem_img, Dvd.dvd, eq_comm], Rk_img]; simp

theorem dim_top : dim (⊤ : Sub K K) ⊥ = 1 := by simpa only [map_one, Module.End.one_eq_id, LinearMap.range_id, OpField.norm_one] using dim_range (1 : K)

theorem dim_push_le [Module K V] [SMulCommClass K Kᵐᵒᵖ V] [Fintype ι] [Fintype β] [DecidableEq β] {E : β → β → K}
    (mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (o : β) (t : ι → V →ₗ[Kᵐᵒᵖ] V') (fix : ∀ l v, t l (E o o • v) = t l v) {W W' : Sub K V}
    (h : ∀ a b, ∀ v ∈ W, E a b • v ∈ W) (h' : ∀ a b, ∀ v ∈ W', E a b • v ∈ W') :
    Fintype.card β * dim (⨆ l, W.map (t l)) (⨆ l, W'.map (t l)) ≤ Fintype.card ι * dim W W' := by
  have one : ∑ _ : β, dim (W.map (left V (E o o))) (W'.map (left V (E o o))) ≤ dim W W' := by
    rw [← dim_pi]
    refine le_trans (dim_mono (fun v m => ?_) le_rfl) (dim_map_le (f := .pi fun b => left V (E o b)) (by exact fun v m b _ => ⟨_, h' o b v m, by simp [smul_smul, mul]⟩) W)
    choose w k e using fun b => m b trivial
    exact ⟨∑ b, E b o • w b, sum_mem fun b _ => h _ _ _ (k b), funext fun b => by simp [smul_smul, mul, ← e]⟩
  have two : dim (⨆ l, W.map (t l)) (⨆ l, W'.map (t l)) ≤ ∑ _ : ι, dim (W.map (left V (E o o))) (W'.map (left V (E o o))) := by
    rw [← sup_univ_eq_iSup]
    refine (dim_finsetSup_le ..).trans (sum_le_sum fun l _ => (dim_mono ?_ le_rfl).trans (dim_map_le (f := t l) ?_ _))
    · rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, fix l v⟩
    · rintro _ ⟨v, m, rfl⟩; exact Submodule.mem_iSup_of_mem l ⟨v, m, (fix l v).symm⟩
  grw [two, ← one]; simp [mul_left_comm]

theorem exists_typical {s w : Finset ι} {f : ι → ℝ} {η : ℝ} (l : w ⊆ s) (n : w.Nonempty) (p : ∀ i, 0 ≤ f i) (h : ∑ i ∈ s, f i ≤ η) : ∃ i ∈ w, #w * f i ≤ η :=
  exists_le_of_sum_le n (by grw [← mul_sum, sum_le_sum_of_subset_of_nonneg l fun i _ _ => p i, h]; simp)

def both (c : Bool → K) : Module.End Kᵐᵒᵖ (Bool → K) := .pi fun b => left K (c b) ∘ₗ .proj b

variable (K) in
structure Graded (I ρ : ℕ) where
  e : (ℕ → ℤ) →+* K
  z : (Fin ρ → ℕ) → K
  total : ∑ i ∈ range I, e (Pi.single i 1) = 1
  zero : z 0 = 1
  add (a b) : z (a + b) = z a * z b
  shift (f a) : e f * z a = z a * e fun i => f (i + ∑ v, a v)

namespace Graded
variable {I ρ : ℕ} (G : Graded K I ρ) {η : ℝ} {N : Set (Bool → K)} {w₁ w₂ : Finset ℕ}

abbrev pr (i : ℕ) : K := G.e (Pi.single i 1)

theorem e_mul_pr (f i) : G.e f * G.pr i = f i • G.pr i := by
  rw [← map_mul, ← map_zsmul]; congr 1; ext j; by_cases h : j = i <;> simp [h]

theorem pr_mul_pr₂ (i j) : G.pr i * G.pr j = if j = i then G.pr j else 0 := by rw [e_mul_pr]; simp [Pi.single_apply]

def word (a : Option (Fin ρ) → ℕ) : K := G.z (a ∘ some) * G.e fun i => (2 ^ i) ^ a none

theorem word_mul (a b) : G.word a * G.word b = (2 ^ ∑ v, b (some v)) ^ a none • G.word (a + b) := by
  rw [word, word, word, mul_assoc, ← mul_assoc (G.e _), G.shift, ← mul_smul_comm, ← map_nsmul, show (a + b) ∘ some = a ∘ some + b ∘ some from rfl, G.add]
  simp only [mul_assoc, ← map_mul]; congr 3; ext; simp; ring

def Grows (N : Set (Bool → K)) (n₀ : K) (w₁ w₂ : Finset ℕ) (η : ℝ) : Prop := ∃ i ∈ w₁, ∃ j ∈ w₂, ∃ Z Z' A : Sub K (Bool → K),
  (∀ b, #w₁ * dim (left K (G.pr i)).range (Z.map (.proj b)) ≤ η) ∧ #w₂ * (dim A ⊥ - ‖G.pr j‖) ≤ η ∧
    #w₂ * dim (left K (G.pr j)).range ((Z'.map (.proj true)).map (left K n₀)) ≤ η ∧ (∀ n ∈ N, ∀ x ∈ Z', n * x ∈ A) ∧ ∀ a, i + ∑ v, a v = j → ∀ x ∈ Z, G.z a • x ∈ Z'

theorem le_sum (P : Sub K K) : dim P ⊥ ≤ ∑ i ∈ range I, dim (P.map (left K (G.pr i))) ⊥ := (dim_mono (fun x m => by
  rw [← one_mul x, ← G.total, sum_mul]
  exact sum_mem fun i k => le_sup (f := fun i => P.map (left K (G.pr i))) k ⟨x, m, rfl⟩) le_rfl).trans (dim_finsetSup_le ..)

theorem sum_le [Module K V] [SMulCommClass K Kᵐᵒᵖ V] (W : Sub K V) : ∑ i ∈ range I, dim (W ⊓ (left V (G.pr i)).range) ⊥ ≤ dim W ⊥ :=
  sum_dim_le _ (fun i => left V (G.pr i)) (fun _ _ => inf_le_left) (by rintro i - _ ⟨-, v, rfl⟩; simp [smul_smul, G.pr_mul_pr₂])
    (by rintro i - j - n _ ⟨-, v, rfl⟩; simp [smul_smul, G.pr_mul_pr₂, n])

theorem sum_corank (P : Sub K K) : ∑ i ∈ range I, dim (left K (G.pr i)).range (P.map (left K (G.pr i))) ≤ dim ⊤ P := by
  have := G.sum_le (⊤ : Sub K K)
  simp only [top_inf_eq] at this
  simp only [dim_eq_sub LinearMap.map_le_range, sum_sub_distrib]
  rw [dim_eq_sub le_top (Y := P)]; linarith [G.le_sum P]

set_option maxHeartbeats 500000 in
theorem grows [Algebra ℚ K] (l₁ : w₁ ⊆ range I) (l₂ : w₂ ⊆ range I) (n₁ : w₁.Nonempty) (n₂ : w₂.Nonempty) (pos : 0 < η) (small : η ≤ 1 / 4) {t : ℕ} {k : ℝ}
    (big : I ≤ 2 ^ t) (k0 : 0 < k) (few : (ρ + 1) * t ≤ k) (com : ∀ n ∈ N, ∀ b, (∀ f, Commute (n b) (G.e f)) ∧ ∀ a, Commute (n b) (G.z a)) {n₀} (mem : n₀ ∈ N)
    (unit : 1 - η ≤ ‖n₀ true‖) {X A : Sub K (Bool → K)} (onto : ∀ b, 1 - η ≤ dim (X.map (.proj b)) ⊥) (graph : dim A ⊥ ≤ 1 + η) (into : ∀ n ∈ N, ∀ x ∈ X, n * x ∈ A)
    (keep : ∀ v, ∀ s < t, dim (X.map (left _ (G.word (Pi.single v (2 ^ s))))) X ≤ η ^ 3 / k ^ 2) : G.Grows N (n₀ true) w₁ w₂ (18 * η) := by
  let S (X : Sub K (Bool → K)) := ⨆ n : N, X.map (both n)
  have inS {X n x} (m : n ∈ N) (k : x ∈ X) : n * x ∈ S X := Submodule.mem_iSup_of_mem ⟨n, m⟩ ⟨x, k, rfl⟩
  have swap {n : Bool → K} {s : K} (h : ∀ b, Commute (n b) s) (x) : n * s • x = s • (n * x) := funext fun b => (h b).left_comm _
  have acts : Acts (fun a => left (Bool → K) (G.word a)) S ⊥ ⊥ := by
    refine ⟨?_, fun a b X => ?_, fun _ _ => by simp only [S, Submodule.map_sup, iSup_sup_eq], fun a X => ?_, by simp, by simp, by simp [S]⟩
    · rw [word, show (0 : Option (Fin ρ) → ℕ) ∘ some = 0 from rfl, G.zero]; exact LinearMap.ext (by simp [← Pi.one_def])
    · rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, word_mul, map_nsmul, map_nsmul_eq _ _ (by positivity)]
    · refine (iSup_congr fun n => ?_).trans (Submodule.map_iSup ..).symm
      have e : both n.1 ∘ₗ left _ (G.word a) = left _ (G.word a) ∘ₗ both n.1 :=
        LinearMap.ext (swap (s := G.word a) fun b => ((com n.1 n.2 b).2 _).mul_right ((com n.1 n.2 b).1 _))
      rw [← Submodule.map_comp, e, Submodule.map_comp]
  replace graph : dim (S X) ⊥ ≤ 1 + η := le_trans (dim_mono (iSup_le fun n : N => Submodule.map_le_iff_le_comap.2 (into n.1 n.2)) le_rfl) graph
  obtain ⟨Z, -, W, all, near, -, size⟩ := acts.petridis (X := X) (fun p : Option (Fin ρ) × Fin t => 2 ^ p.2.1 • Pi.single p.1 1) k0 (by simpa using few) one_pos pos small
    (by linarith) fun p => by simpa only [← Pi.single_smul, smul_eq_mul, mul_one, sup_bot_eq] using keep p.1 p.2 p.2.2
  simp only [sup_bot_eq, mul_one] at near size
  have part {i a x} (l : i + ∑ v, a v < I) (m : x ∈ Z) : G.z a • G.pr i • x ∈ W := by
    refine mem_of_powers (v := fun i : Fin I => G.z a • G.pr i • x) (fun n k => ?_) ⟨i, by omega⟩
    obtain ⟨s, e⟩ := exists_digits (Pi.single · 1 : _ → Option (Fin ρ) → ℕ) (t := t) (a := (·.elim n a)) <| Option.rec (k.trans_le big) fun v =>
      (single_le_sum (f := a) (by simp) (mem_univ v)).trans_lt (by omega)
    convert all s ⟨x, m, rfl⟩
    rw [e, ← pi_eq_sum_univ', word, ← mul_one (G.e _), ← G.total, mul_sum, mul_sum, sum_range]
    simp only [G.e_mul_pr, mul_smul_comm]
    exact (sum_smul.trans (sum_congr rfl fun i _ => by rw [smul_assoc, mul_smul]; norm_cast)).symm
  have corank b : dim ⊤ (Z.map (.proj b)) ≤ 4 * η := by
    have := dim_le_add (X.map (.proj b)) (Z.map (.proj b)) ⊥
    grw [sup_bot_eq, dim_map_le (Submodule.le_comap_map _ Z) X, near] at this
    rw [dim_eq_sub le_top, dim_top]; linarith [onto b]
  obtain ⟨i, m, first⟩ := exists_typical (f := fun i => ∑ b, dim (left K (G.pr i)).range ((Z.map (.proj b)).map (left K (G.pr i)))) (η := 18 * η) l₁ n₁
    (fun _ => sum_nonneg fun _ _ => dim_nonneg ..) (by rw [sum_comm]; grw [G.sum_corank, corank]; simp; linarith)
  let P := (Z.map (.proj true)).map (left K (n₀ true))
  have large : 1 - 5 * η ≤ dim P ⊥ := by
    have := (dim_map_le (f := left K (n₀ true)) (Submodule.le_comap_map ..) ⊤).trans (corank true)
    rw [Submodule.map_top, dim_eq_sub LinearMap.map_le_range, dim_range] at this; linarith
  obtain ⟨j, n, last⟩ := exists_typical (f := fun i => dim (S W ⊓ (left _ (G.pr i)).range) ⊥ - min (dim (S W ⊓ (left _ (G.pr i)).range) ⊥) ‖G.pr i‖ +
      dim (left K (G.pr i)).range (P.map (left K (G.pr i)))) (η := 18 * η) l₂ n₂ (fun _ => add_nonneg (by simp) (dim_nonneg ..)) (by
      have := (G.le_sum P).trans <| sum_le_sum fun i k => le_min ((dim_mono (by
        rintro _ ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, rfl⟩
        have e := swap (fun b => (com _ mem b).1 (Pi.single i 1)) x
        exact ⟨G.pr i • (n₀ * x), ⟨e ▸ inS mem (by simpa [G.zero] using part (a := 0) (by simpa using k) m), _, rfl⟩, rfl⟩) le_rfl).trans
          (dim_map_le (f := .proj true) bot_le (S W ⊓ (left _ (G.pr i)).range))) ((dim_mono LinearMap.map_le_range le_rfl).trans (dim_range _).le)
      rw [sum_add_distrib, sum_sub_distrib]; linarith [G.sum_le (S W), G.sum_corank P, dim_eq_sub (le_top (a := P)), dim_top (K := K)])
  refine ⟨i, m, j, n, Z.map (left _ (G.pr i)), W ⊓ (left _ (G.pr j)).range, S W ⊓ (left _ (G.pr j)).range, fun b => le_trans ?_ first, le_trans ?_ last, le_trans ?_ last, ?_, ?_⟩
  · grw [← single_le_sum (fun _ _ => dim_nonneg ..) (mem_univ b), ← Submodule.map_comp, ← Submodule.map_comp]; rfl
  · exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (sub_le_sub_left (min_le_right ..) _) (dim_nonneg ..)) (by simp)
  · refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by simp) (dim_mono le_rfl ?_)) (by simp)
    rintro _ ⟨_, ⟨_, ⟨x, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨G.pr j • x, ⟨by simpa [G.zero] using part (a := 0) (by simpa using l₂ n) k, _, rfl⟩, rfl⟩, ((com _ mem true).1 _).left_comm _⟩
  · rintro c k _ ⟨h, x, rfl⟩; exact ⟨inS k h, c * x, (swap (fun b => (com c k b).1 _) _).symm⟩
  rintro a rfl _ ⟨x, h, rfl⟩
  refine ⟨part (mem_range.1 (l₂ n)) h, G.z a • x, ?_⟩
  change G.pr _ • G.z a • x = G.z a • G.pr i • x
  rw [smul_smul, smul_smul, G.shift]; congr 3; ext; simp [Pi.single_apply]

end Graded
end FormsAsCovers.Summit.Transport.Seeds
