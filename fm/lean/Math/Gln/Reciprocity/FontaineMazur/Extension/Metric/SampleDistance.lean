import Gln.Reciprocity.FontaineMazur.Extension.Metric.Defs
import Gln.Reciprocity.FontaineMazur.Extension.Symmetry
import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.JointGrading
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open MeasureTheory Set MetricLattice

namespace FontaineMazurTheory.Naming

open IndexRelabelling

section Mean

variable {L Ω : Type*} [CompleteMetricLattice L] [MeasurableSpace Ω] {μ : Measure Ω}

theorem commute_of_indep {γ γ' : Grading L μ} (one : val (⊤ : L) = 1)
    (h : ∀ {A B}, MeasurableSet A → MeasurableSet B → val (γ A ⊓ γ' B) = val (γ A) * val (γ' B)) :
    γ.Commute γ' := fun B hB => (γ.splits_iff_val).2 fun A hA => by
  have := γ.splits_top.val_add hA
  simp only [top_inf_eq, one] at this
  rw [inf_comm, h hA hB, inf_comm, h hA.compl hB, ← add_mul, this, one_mul]

theorem val_inf_of_exchangeable (one : val (⊤ : L) = 1) (γ : ℕ → Grading L μ) (comm : ∀ i j, (γ i).Commute (γ j))
    {A : Set Ω} (hA : MeasurableSet A) (indep : ∀ i j, i ≠ j → val (γ i A ⊓ γ j A) = μ.real A * μ.real A)
    {V : L} (hV : ∀ i, (γ i).Splits V) {v : ℝ} (hv : ∀ i, val (V ⊓ γ i A) = v) : v = val V * μ.real A := by
  let Q (n : ℕ) (c : ℝ) (V : L) := c ^ 2 * val V + 2 * c * ∑ i ∈ .range n, val (V ⊓ γ i A) +
    ∑ i ∈ .range n, ∑ j ∈ .range n, val (V ⊓ γ i A ⊓ γ j A)
  have step (n c) {V} (h : (γ n).Splits V) : Q (n + 1) c V = Q n (c + 1) (V ⊓ γ n A) + Q n c (V ⊓ γ n Aᶜ) := by
    have h₁ (i) := h.inf (comm n i hA)
    have e {W} (h : (γ n).Splits W) := eq_sub_of_add_eq' (h.val_add hA)
    have e₁ (i) : val (V ⊓ γ n Aᶜ ⊓ γ i A) = val (V ⊓ γ i A) - val (V ⊓ γ n A ⊓ γ i A) := by
      rw [inf_right_comm, e (h₁ i), inf_right_comm]
    have e₂ (i j) : val (V ⊓ γ n Aᶜ ⊓ γ i A ⊓ γ j A) = val (V ⊓ γ i A ⊓ γ j A) - val (V ⊓ γ n A ⊓ γ i A ⊓ γ j A) := by
      rw [inf_right_comm V, inf_right_comm, e ((h₁ i).inf (comm n j hA)), inf_right_comm V (γ n A),
        inf_right_comm (V ⊓ γ i A)]
    have e₃ : ∑ i ∈ .range n, val (V ⊓ γ i A ⊓ γ n A) = ∑ i ∈ .range n, val (V ⊓ γ n A ⊓ γ i A) :=
      Finset.sum_congr rfl fun _ _ => by rw [inf_right_comm]
    simp only [Q, Finset.sum_range_succ, e h, e₁, e₂, Finset.sum_add_distrib, Finset.sum_sub_distrib, inf_right_idem, e₃]
    ring
  have mono (n c) {V W} (le : V ≤ W) (hV : ∀ i, (γ i).Splits V) (hW : ∀ i, (γ i).Splits W) : Q n c V ≤ Q n c W := by
    induction n generalizing c V W with
    | zero => simpa [Q] using mul_le_mul_of_nonneg_left (val_mono le) (sq_nonneg c)
    | succ n ih =>
      rw [step n c (hV n), step n c (hW n)]
      have (c) {B} (hB : MeasurableSet B) := ih c (inf_le_inf_right (γ n B) le) (fun i => (hV i).inf (comm i n hB))
        fun i => (hW i).inf (comm i n hB)
      exact add_le_add (this _ hA) (this _ hA.compl)
  set p := μ.real A with hp
  have bound (n : ℕ) : (n * (v - val V * p)) ^ 2 ≤ n := by
    have h₁ := mono n (-(n * p) - n * (v - val V * p)) bot_le (by simp) hV
    have h₂ := mono n (-(n * p)) le_top hV (by simp)
    have e (i j) : val (γ i A ⊓ γ j A) = p * p + if i = j then p - p * p else 0 := by
      split_ifs with h
      · simp [h, Grading.val_eq _ hA, p]
      · simp [indep i j h]
    have e' : ∑ i ∈ .range n, ∑ j ∈ .range n, val (γ i A ⊓ γ j A) = ∑ _ ∈ Finset.range n, (n * (p * p) + (p - p * p)) :=
      Finset.sum_congr rfl fun i hi => by simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, hi]; simp
    simp only [Q, bot_inf_eq, top_inf_eq, CompleteMetricLattice.val_bot, hv, e', one, Grading.val_eq _ hA, ← hp,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁ h₂
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left ((val_mono (le_top (a := V))).trans one.le) (sq_nonneg (n * (v - val V * p))),
      mul_nonneg hn (sq_nonneg (p - 1 / 2))]
  by_contra ne
  have pos : 0 < (v - val V * p) ^ 2 := by have := sub_ne_zero.2 ne; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (v - val V * p) ^ 2)
  have : (0 : ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ pos] at hn
  nlinarith [bound n, mul_lt_mul_of_pos_left hn this]

end Mean

variable {f g h f' g' u w : ℕ ↪ ℕ}

def Apart (f g : ℕ ↪ ℕ) : Prop := ∀ m n, f m ≠ g n

theorem Apart.symm (a : Apart f g) : Apart g f := fun m n => (a n m).symm

theorem Apart.map (a : Apart f g) (w : ℕ ↪ ℕ) : Apart (f.trans w) (g.trans w) := fun m n => w.injective.ne (a m n)

theorem Apart.left (a : Apart f g) (w : ℕ ↪ ℕ) : Apart (w.trans f) g := fun _ _ => a _ _

theorem Apart.right (a : Apart f g) (w : ℕ ↪ ℕ) : Apart f (w.trans g) := fun _ _ => a _ _

theorem apart_even_odd : Apart even odd := fun _ _ => by simp; omega

theorem apart_factor {ι : Type*} [Countable ι] {i j : ι} (ne : i ≠ j) : Apart (factor i) (factor j) := by
  simp [Apart, ne]

theorem Apart.join (a : Apart f u) (b : Apart g u) (c : Apart f g) : Apart (join f g c) u := fun m n => by
  rw [join_apply _ _ c]; split_ifs; exacts [a _ _, b _ _]

theorem exists_triple (a : Apart f g) (b : Apart f h) (c : Apart g h) : ∃ w : ℕ ↪ ℕ,
    (factor (0 : ℕ)).trans w = f.trans even ∧ (factor (1 : ℕ)).trans w = g.trans even ∧
      (factor (2 : ℕ)).trans w = h.trans even := by
  obtain ⟨w, hw, -⟩ := exists_glue (α := Fin 3 × ℕ) (a := fun x => factor x.1.1 x.2)
    (b := fun x => even (![f, g, h] x.1 x.2)) (fun x y e => by simpa [Prod.ext_iff, Fin.ext_iff] using e)
    (by
      rintro ⟨i, m⟩ ⟨j, n⟩
      fin_cases i <;> fin_cases j <;> simp [a m n, b m n, c m n, a.symm m n, b.symm m n, c.symm m n])
    odd fun _ _ => apart_even_odd _ _
  exact ⟨w, by ext n; exact hw (0, n), by ext n; exact hw (1, n), by ext n; exact hw (2, n)⟩

theorem exists_within (g x : ℕ ↪ ℕ) : ∃ w : ℕ ↪ ℕ, g.trans w = x.trans g ∧ ∀ f, Apart f g → f.trans w = f := by
  have h₁ := g.injective.extend_apply (g ∘ x) id
  have h₂ := Function.extend_apply' (f := g) (g ∘ x) id
  refine ⟨⟨Function.extend g (g ∘ x) id, fun m n e => ?_⟩, by ext n; exact h₁ n,
    fun f a => by ext n; exact h₂ _ fun ⟨_, e⟩ => a _ _ e.symm⟩
  obtain ⟨m, rfl⟩ | hm := em (∃ k, g k = m) <;> obtain ⟨n, rfl⟩ | hn := em (∃ k, g k = n)
  · simpa [h₁] using e
  · rw [h₁, h₂ _ hn] at e; exact (hn ⟨_, e⟩).elim
  · rw [h₁, h₂ _ hm] at e; exact (hm ⟨_, e.symm⟩).elim
  · rwa [h₂ _ hm, h₂ _ hn] at e

variable {Λ : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} (D : Grading G.Sub μ) {A B C : Set ℝ} {V : G.Sub}

open Classical in
def between (f g : ℕ ↪ ℕ) : Grading G.Sub μ :=
  D.read (G.rename (if a : Apart f g then join f g a else .refl ℕ)).sub

theorem between_apply (a : Apart f g) (A) : between D f g A = (G.rename (join f g a)).sub (D A) := by
  simp [between, a]

theorem rename_between (a : Apart f g) (w A) :
    (G.rename w).sub (between D f g A) = between D (f.trans w) (g.trans w) A := by
  rw [between_apply D a, between_apply D (a.map w), G.rename_rename_sub]
  exact congrArg (fun w => (G.rename w).sub (D A)) (ext_even_odd (by simp [join_even _ _ a, join_even _ _ (a.map w)])
    (by simp [join_odd _ _ a, join_odd _ _ (a.map w)]))

theorem between_even_odd (A) : between D even odd A = D A := by
  rw [between_apply D apart_even_odd, show join even odd apart_even_odd = .refl ℕ from sides_refl]; simp

theorem copy₂_eq {i j : ℕ} (ne : i ≠ j) (A) : (G.copy₂ ne).sub (D A) = between D (factor i) (factor j) A :=
  (between_apply D (apart_factor ne) A).symm

theorem splits_rename_iff (a : Apart f g) (w) :
    (between D (f.trans w) (g.trans w)).Splits ((G.rename w).sub V) ↔ (between D f g).Splits V := by
  simp only [Grading.Splits, ← rename_between D a, ← map_inf, ← map_sup, Embedding.sub_le_sub]

theorem splits_of_apart (c : Apart f g) (a : Apart f u) (b : Apart g u) (S) :
    (between D f g).Splits ((G.rename u).sub S) :=
  G.tensorOn_right _ _ (a.join b c) S ▸ Grading.splits_right _
    (fun A _ => ⟨D A, (G.tensorOn_left ..).trans (between_apply D c A).symm⟩) S

structure Triangle (A B C : Set ℝ) : Prop where
  hA : MeasurableSet A
  hB : MeasurableSet B
  hC : MeasurableSet C
  le : ∀ {f g h}, Apart f g → Apart f h → Apart g h → between D f g A ⊓ between D f h B ≤ between D g h C

def Avoids (g : ℕ ↪ ℕ) (V : G.Sub) : Prop := ∀ w, (∀ f, Apart f g → f.trans w = f) → (G.rename w).sub V = V

theorem avoids_rename (a : Apart f g) (S : G.Sub) : Avoids g ((G.rename f).sub S) := fun w hw => by
  rw [G.rename_rename_sub, hw f a]

variable {D} (hD : G.IsDistance D)

include hD

theorem degGE_between (f g) (hA : MeasurableSet A) : (between D f g A).DegGE 0 :=
  (G.rename _).degGE_sub (hD.degGE hA)

theorem measure_pos {r : ℝ} (pos : 0 < r) : 0 < μ.real (Iic r) := by
  rw [← D.val_eq measurableSet_Iic, ← G.val_bot]
  exact val_strictMono ((hD.pos r pos).bot_lt.trans_le (D.mono measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self))

theorem between_symm (a : Apart f g) (hA : MeasurableSet A) : between D f g A = between D g f A := by
  obtain ⟨w, h₀, h₁, -⟩ := exists_triple (a.map even) (apart_even_odd.left f) (apart_even_odd.left g)
  have := congrArg (G.rename w).sub (hD.symm hA)
  rw [copy₂_eq, copy₂_eq, rename_between D (apart_factor (by decide)), rename_between D (apart_factor (by decide)),
    h₀, h₁] at this
  apply (G.rename (even.trans even)).isometry_sub.injective
  rwa [rename_between D a, rename_between D a.symm]

theorem splits_symm (a : Apart f g) (s : (between D f g).Splits V) : (between D g f).Splits V := fun A hA => by
  rw [← between_symm hD a hA, ← between_symm hD a hA.compl]; exact s hA

theorem val_between_inf (a : Apart f g) (b : Apart f h) (c : Apart g h) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    val (between D f g A ⊓ between D f h B) = μ.real A * μ.real B := by
  obtain ⟨w, h₀, h₁, h₂⟩ := exists_triple a b c
  have := ((G.rename w).val_sub _).trans (hD.indep hA hB)
  rwa [map_inf, copy₂_eq, copy₂_eq, rename_between D (apart_factor (by decide)),
    rename_between D (apart_factor (by decide)), h₀, h₁, h₂, ← rename_between D a, ← rename_between D b, ← map_inf,
    Embedding.val_sub, D.val_eq hA, D.val_eq hB] at this

theorem commute_between (a : Apart f g) (b : Apart f h) (c : Apart g h) : (between D f g).Commute (between D f h) :=
  commute_of_indep G.dim_eq fun hA hB => by rw [val_between_inf hD a b c hA hB, Grading.val_eq _ hA, Grading.val_eq _ hB]

theorem commute_of_pairwise {S : Set (ℕ ↪ ℕ)} (hS : S.Pairwise Apart) (hf : f ∈ S) (hg : g ∈ S) (hf' : f' ∈ S)
    (hg' : g' ∈ S) (a : Apart f g) (a' : Apart f' g') : (between D f g).Commute (between D f' g') := by
  have same {f g h} (hg : g ∈ S) (hh : h ∈ S) (a : Apart f g) (b : Apart f h) :
      (between D f g).Commute (between D f h) := by
    obtain rfl | ne := eq_or_ne g h
    exacts [Grading.commute_self _, commute_between hD a b (hS hg hh ne)]
  intro B hB
  obtain rfl | n₁ := eq_or_ne f f'
  · exact same hg hg' a a' hB
  obtain rfl | n₂ := eq_or_ne g f'
  · exact splits_symm hD a.symm (same hf hg' a.symm a' hB)
  rw [between_symm hD a' hB]
  obtain rfl | n₃ := eq_or_ne f g'
  · exact same hg hf' a a'.symm hB
  obtain rfl | n₄ := eq_or_ne g g'
  · exact splits_symm hD a.symm (same hf hf' a.symm a'.symm hB)
  rw [between_apply D a'.symm]
  exact splits_of_apart D a ((hS hf hg' n₃).symm.join (hS hf hf' n₁).symm _).symm
    ((hS hg hg' n₄).symm.join (hS hg hf' n₂).symm _).symm _

theorem triangle_upper (x y : ℝ) : Triangle D (Iic x) (Iic y) (Iic (x + y)) := by
  refine ⟨measurableSet_Iic, measurableSet_Iic, measurableSet_Iic, fun a b c => ?_⟩
  obtain ⟨w, h₀, h₁, h₂⟩ := exists_triple a b c
  have := (G.rename w).sub_le_sub.2 (hD.triangle x y)
  rwa [map_inf, copy₂_eq, copy₂_eq, copy₂_eq, rename_between D (apart_factor (by decide)),
    rename_between D (apart_factor (by decide)), rename_between D (apart_factor (by decide)), h₀, h₁, h₂,
    ← rename_between D a, ← rename_between D b, ← rename_between D c, ← map_inf, Embedding.sub_le_sub] at this

theorem triangle_lower (x y : ℝ) : Triangle D (Iic x) (Ioi (x + y)) (Ioi y) := by
  refine ⟨measurableSet_Iic, measurableSet_Ioi, measurableSet_Ioi, fun {f g h} a b c => ?_⟩
  have s₁ := commute_between hD c a.symm b.symm (measurableSet_Iic (a := x))
  have s₂ := splits_symm hD c.symm (commute_between hD c.symm b.symm a.symm (measurableSet_Ioi (a := x + y)))
  rw [between_symm hD b.symm measurableSet_Ioi] at s₂
  rw [between_symm hD a measurableSet_Iic]
  refine (s₁.inf s₂ (measurableSet_Ioi (a := y))).trans (sup_le inf_le_right ?_)
  rw [compl_Ioi, inf_right_comm]
  refine (inf_le_inf_right _ ((triangle_upper hD x y).le a.symm c b)).trans ?_
  rw [← Grading.map_inter _ measurableSet_Iic measurableSet_Ioi]
  simp [Iic_inter_Ioi]

theorem val_inf_between (a : Apart g f) (s : (between D g f).Splits V) (new : Avoids g V) (hA : MeasurableSet A) :
    val (V ⊓ between D g f A) = val V * μ.real A := by
  choose w hw fix using fun i : ℕ => exists_within g (factor i)
  have b (i : ℕ) := a.symm.right (factor i)
  rw [between_symm hD a hA]
  refine val_inf_of_exchangeable G.dim_eq (fun i => between D f ((factor i).trans g)) (fun i j => ?_) hA
    (fun i j ne => val_between_inf hD (b i) (b j) ((apart_factor ne).map g) hA hA) (fun i => ?_) fun i => ?_
  · obtain rfl | ne := eq_or_ne i j
    exacts [Grading.commute_self _, commute_between hD (b i) (b j) ((apart_factor ne).map g)]
  · have := (splits_rename_iff D a.symm (w i)).2 (splits_symm hD a s)
    rwa [new _ (fix i), hw, fix i f a.symm] at this
  · have := (G.rename (w i)).val_sub (V ⊓ between D f g A)
    rwa [map_inf, new _ (fix i), rename_between D a.symm, hw, fix i f a.symm] at this

end FontaineMazurTheory.Naming
