import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Slabs
import Gln.GaussianModel.Foundations.Moduli.Germ.Limit

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Lin.Sub Filter Topology Set
variable {α : Type} [Lattice α] {δ : ℝ}

theorem exists_mesh {T η : ℝ} (h : 0 ≤ T) (p : 0 < η) : ∃ s : Finset ℝ, (∀ a ∈ s, a ∈ Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∃ a ∈ s, ∃ b ∈ s, a ≤ t ∧ t ≤ b ∧ b ≤ a + η := by
  refine ⟨(Finset.range (⌊T / η⌋₊ + 2)).image fun k : ℕ => min (k * η) T, Finset.forall_mem_image.2 fun k _ => ⟨by positivity, min_le_right ..⟩, fun t m => ?_⟩
  have l : ⌊t / η⌋₊ ≤ ⌊T / η⌋₊ := by gcongr; exact m.2
  have a := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg m.1 p.le))
  have b := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (t / η))
  refine ⟨_, Finset.mem_image_of_mem _ (a := ⌊t / η⌋₊) (by simp; omega), _, Finset.mem_image_of_mem _ (a := ⌊t / η⌋₊ + 1) (by simp; omega),
    min_le_of_left_le a, le_min (by simpa using b.le) m.2, ?_⟩
  rw [← min_add_add_right]; exact min_le_min (by simp [add_mul]) (by linarith)

theorem cross_le [IsModularLattice α] {A B X Y : α} (p : A ≤ X) (q : B ≤ Y) : (X ⊔ (A ⊔ B)) ⊓ (Y ⊔ (A ⊔ B)) ≤ X ⊓ Y ⊔ (A ⊔ B) :=
  calc _ ≤ (B ⊔ X) ⊓ (A ⊔ Y) := inf_le_inf (by order) (by order)
    _ = B ⊔ (A ⊔ Y ⊓ X) := by rw [sup_inf_assoc_of_le _ (le_sup_of_le_right q), inf_comm, sup_inf_assoc_of_le _ p]
    _ ≤ _ := by order

namespace Slabs

structure Anti (V : Slabs α) : Prop where
  unit : 0 ≤ V.unit
  x : Antitone V.x
  y : Antitone V.y
  u : Antitone V.u

variable {V V' : Slabs α}

theorem induce_mono (i) : Monotone (V.induce i) := fun _ _ l => inf_le_inf_right _ (sup_le_sup_right l _)
theorem Anti.A (h : V.Anti) (i) : Monotone (V.A i) := fun _ _ l => induce_mono i (h.y (sub_le_sub_left l _))
theorem Anti.X (h : V.Anti) (i) : Antitone (V.X i) := (induce_mono i).comp_antitone h.x
theorem Anti.M (h : V.Anti) (i) : Antitone (V.M i) := (induce_mono i).comp_antitone h.u

theorem Anti.map {β : Type} [Lattice β] {f : α → β} {r : ℝ} (h : V.Anti) (m : Monotone f) (p : 0 ≤ r) : (V.map f r).Anti :=
  ⟨V.unit_map f ▸ mul_nonneg p h.unit, m.comp_antitone h.x, m.comp_antitone h.y, m.comp_antitone h.u⟩

variable [BoundedOrder α] [RankLattice α]

def rank (V : Slabs α) (t a c : ℝ) : ℝ := (∑ i ∈ .range V.n, exc (V.A i t ⊓ V.X i a ⊓ V.M i c) (V.zero i)) / V.unit

theorem Anti.rank (h : V.Anti) {t a c t' a' c'} (l : t ≤ t') (k : a' ≤ a) (j : c' ≤ c) : V.rank t a c ≤ V.rank t' a' c' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => excess_mono₃ (inf_le_inf (inf_le_inf (h.A i l) (h.X i k)) (h.M i j)) le_rfl) h.unit

theorem Anti.excess (h : V.Anti) (h' : V'.Anti) {Y Z Y' Z' : ℕ → ℕ → α} (l : ∀ i < V.n, ∀ j < V'.n, Y i j ≤ Y' i j ∧ Z' i j ≤ Z i j) :
    V.excess V' Y Z ≤ V.excess V' Y' Z' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i m => Finset.sum_le_sum fun j k =>
    have l := l i (Finset.mem_range.1 m) j (Finset.mem_range.1 k); excess_mono₃ l.1 (sup_le_sup_right l.2 _)) (mul_nonneg h.unit h'.unit)

variable [CompleteSpace α] {y z : ℝ → α} {s t : ℝ}

theorem plus_le_of_monotone (h : Monotone z) (l : s ≤ t) : plus y z s ≤ plus y z t := Flag.lub_le fun a =>
  le_trans (inf_le_inf_left _ (h (sub_le_sub_right l _))) (Flag.le_lub (fun a : Icc 0 t => y a ⊓ z (t - a)) ⟨a, a.2.1, a.2.2.trans l⟩)

theorem plus_le_of_antitone (h : Antitone y) (h' : Antitone z) (p : 0 ≤ s) (l : s ≤ t) : plus y z t ≤ plus y z s := Flag.lub_le fun a =>
  le_trans (inf_le_inf (h (min_le_left a.1 s)) (h' (by have := a.2.2; grind))) 
    (Flag.le_lub (fun a : Icc 0 s => y a ⊓ z (s - a)) ⟨min a s, le_min a.2.1 p, min_le_right ..⟩)

end Slabs

variable [BoundedOrder α] [RankLattice α] {I : Type} {𝒰 : Ultrafilter I} {Ω : I → Lin} [∀ n, Tensor (Ω n)]
  {K K₁ K₂ X Y : ∀ n, (Ω n).Sub Unit} {V V' : Slabs (∀ n, (Ω n).Sub Unit)} {i : ℕ}

def Above (K₁ K₂ X : ∀ n, (Ω n).Sub Unit) : Prop := ∀ n, K₁ n ≤ X n ∧ Indep (X n) (K₂ n)

theorem Above.inf (h : Above K₁ K₂ X) (h' : Above K₁ K₂ Y) : Above K₁ K₂ (X ⊓ Y) := fun n => ⟨le_inf (h n).1 (h' n).1, (h n).2.inf_left (h' n).2⟩

structure Half (K K₁ K₂ : ∀ n, (Ω n).Sub Unit) (V : Slabs (∀ n, (Ω n).Sub Unit)) : Prop where
  floor (n) : K n = K₁ n ⊔ K₂ n
  indep (n) : Indep (K₁ n) (K₂ n)
  anti : V.Anti
  all : V.All fun X => ∀ n, Indep (X n) (K₂ n)
  le {i : ℕ} : i < V.n → K₁ ≤ V.zero i ∧ K₁ ≤ V.s (V.w + i * V.δ)

namespace Half
variable (h : Half K K₁ K₂ V) (Λ : Limit 𝒰 K α)
include h

theorem size (n) : exc ⊤ (K n) = latticeCorank (K₁ n) * latticeCorank (K₂ n) := by simp [excess_of_ge₂, h.floor, (h.indep n).rk_sup, latticeCorank]

theorem anti_at (n) : (V.map (· n) (latticeCorank (K₁ n))).Anti := h.anti.map (fun _ _ l => l n) (sub_nonneg.2 (rk_le_one _))

theorem lim_inf (a : Above K₁ K₂ X) (b : Above K₁ K₂ Y) : Λ.lim (X ⊓ Y) = Λ.lim X ⊓ Λ.lim Y := by
  rw [← Λ.lim_inf, ← Λ.lim_sup_floor]; congr 1; funext n
  simpa [h.floor, ← sup_assoc, (a n).1, (b n).1] using inf_sup_pow (a n).2 (b n).2

theorem tendsto_excess₂ (a : Above K₁ K₂ X) (b : Above K₁ K₂ Y) : Tendsto (fun n => exc (X n) (Y n) / latticeCorank (K₁ n)) 𝒰 (𝓝 (exc (Λ.lim X) (Λ.lim Y))) :=
  (Λ.tendsto X Y).congr fun n => by
    rw [← mul_div_mul_right (exc (X n) (Y n)) _ (right_ne_zero_of_mul (h.size n ▸ Λ.pos n).ne'), h.size]; congr 1
    refine .trans ?_ (excess_sup_pow₂ (a n).2 (b n).2)
    have := (b n).1
    simp only [exc, pow_unit, h.floor]; congr 2 <;> order

theorem above_zero (l : i < V.n) : Above K₁ K₂ (V.zero i) := fun n => ⟨(h.le l).1 n, (h.all _).2.2.2 n⟩

theorem induce (l : i < V.n) (o : ∀ n, Indep (Y n) (K₂ n)) :
    Above K₁ K₂ (V.induce i Y) ∧ Λ.lim (V.induce i Y) = (V.map Λ.lim 1).induce i (Λ.lim Y) :=
  have a : Above K₁ K₂ (Y ⊔ V.zero i) := fun n => ⟨le_sup_of_le_right ((h.le l).1 n), (o n).sup_left (h.above_zero l n).2⟩
  have b : Above K₁ K₂ _ := fun n => ⟨(h.le l).2 n, (h.all _).2.2.2 n⟩
  ⟨a.inf b, (h.lim_inf Λ a b).trans (congrArg (· ⊓ _) (Λ.lim_sup ..))⟩

theorem A (l : i < V.n) (t) : Above K₁ K₂ (V.A i t) ∧ Λ.lim (V.A i t) = (V.map Λ.lim 1).A i t := h.induce Λ l (h.all _).2.1
protected theorem X (l : i < V.n) (t) : Above K₁ K₂ (V.X i t) ∧ Λ.lim (V.X i t) = (V.map Λ.lim 1).X i t := h.induce Λ l (h.all _).1
theorem M (l : i < V.n) (t) : Above K₁ K₂ (V.M i t) ∧ Λ.lim (V.M i t) = (V.map Λ.lim 1).M i t := h.induce Λ l (h.all _).2.2.1

theorem tendsto_rank (t a c) : Tendsto (fun n => (V.map (· n) (latticeCorank (K₁ n))).rank t a c) 𝒰 (𝓝 ((V.map Λ.lim 1).rank t a c)) := by
  simp only [Slabs.rank, Slabs.unit_map, ← div_div, Finset.sum_div, div_one]
  refine tendsto_finsetSum _ fun i m => .div_const ?_ _
  have l := Finset.mem_range.1 m
  obtain ⟨a₁, e₁⟩ := h.A Λ l t; obtain ⟨a₂, e₂⟩ := h.X Λ l a; obtain ⟨a₃, e₃⟩ := h.M Λ l c
  rw [← e₁, ← e₂, ← e₃, ← h.lim_inf Λ a₁ a₂, ← h.lim_inf Λ (a₁.inf a₂) a₃]
  exact h.tendsto_excess₂ Λ ((a₁.inf a₂).inf a₃) (h.above_zero l)

omit h in
theorem shorter (p : 0 < δ) : Icc 0 (5 * δ)⁻¹ ⊆ Icc 0 δ⁻¹ := Icc_subset_Icc_right (inv_anti₀ p (by linarith))

theorem near (p : 0 < δ) (N : (V.map Λ.lim 1).Near δ) : ∀ᶠ n in 𝒰, (V.map (· n) (latticeCorank (K₁ n))).Near (5 * δ) := by
  obtain ⟨s, sub, mesh⟩ := exists_mesh (inv_pos.2 p).le p
  have : ∀ᶠ n in 𝒰, ∀ t ∈ s, ∀ a ∈ s, ∀ c ∈ s, |(V.map (· n) (latticeCorank (K₁ n))).rank t a c - max (t - a - c) 0| ≤ 2 * δ := by
    simp only [eventually_all_finset]
    exact fun t i a j c k => ((h.tendsto_rank Λ t a c).sub_const _).abs.eventually_le_const ((N t (sub t i) a (sub a j) c (sub c k)).trans_lt (by linarith))
  filter_upwards [this] with n N t ht a ha c hc
  obtain ⟨t₀, i₀, t₁, i₁, ht⟩ := mesh t (shorter p ht)
  obtain ⟨a₀, j₀, a₁, j₁, ha⟩ := mesh a (shorter p ha)
  obtain ⟨c₀, k₀, c₁, k₁, hc⟩ := mesh c (shorter p hc)
  have := (h.anti_at n).rank ht.1 ha.2.1 hc.2.1; have := (abs_le.1 (N _ i₀ _ j₁ _ k₁)).1
  have := (h.anti_at n).rank ht.2.1 ha.1 hc.1; have := (abs_le.1 (N _ i₁ _ j₀ _ k₀)).2
  have m {u v : ℝ} (l : u ≤ v + 3 * δ) : max u 0 ≤ max v 0 + 3 * δ := by rw [← max_add_add_right]; exact max_le_max l (by positivity)
  change |Slabs.rank _ t a c - _| ≤ _
  exact abs_le.2 ⟨by linarith [@m (t - a - c) (t₀ - a₁ - c₁) (by linarith)], by linarith [@m (t₁ - a₀ - c₀) (t - a - c) (by linarith)]⟩

variable (h' : Half K K₂ K₁ V')

include h' in
theorem tendsto_excess (Y Z : ℕ → ℕ → ∀ n, (Ω n).Sub Unit) :
    Tendsto (fun n => (V.map (· n) (latticeCorank (K₁ n))).excess (V'.map (· n) (latticeCorank (K₂ n))) (Y · · n) (Z · · n)) 𝒰
      (𝓝 ((V.map Λ.lim 1).excess (V'.map Λ.lim 1) (fun i j => Λ.lim (Y i j)) fun i j => Λ.lim (Z i j))) := by
  simp only [Slabs.excess, Slabs.unit_map, one_mul, Finset.sum_div]
  refine tendsto_finsetSum _ fun i m => tendsto_finsetSum _ fun j k => ?_
  have := (Λ.tendsto (Y i j) fun n => Z i j n ⊔ (V.zero i n ⊔ V'.zero j n)).div_const (V.unit * V'.unit)
  rw [Λ.lim_sup, Λ.lim_sup] at this
  refine this.congr fun n => ?_
  rw [h.size, div_div, mul_mul_mul_comm, h.floor,
    sup_eq_left.2 (le_sup_of_le_right (sup_le_sup ((h.le (Finset.mem_range.1 m)).1 n) ((h'.le (Finset.mem_range.1 k)).1 n)))]
  rfl

variable [CompleteSpace α] [∀ n, Complete (Ω n)]

theorem plus_le {y z : ℝ → ∀ n, (Ω n).Sub Unit} {y' z' : ℝ → α} (a : ∀ t, Above K₁ K₂ (y t) ∧ Λ.lim (y t) = y' t)
    (b : ∀ t, Above K₂ K₁ (z t) ∧ Λ.lim (z t) = z' t) (t) : plus y' z' t ≤ Λ.lim fun n => plus (y · n) (z · n) t := Flag.lub_le fun s => by
  rw [← (a _).2, ← (b _).2, ← Λ.lim_inf]
  refine Λ.le (.of_forall fun n => le_trans ?_ (sup_le_sup_right (Flag.le_lub _ s) _))
  exact h.floor n ▸ cross_le ((a s).1 n).1 ((b (t - s)).1 n).1

include h'

theorem graph {G} (p : 0 < δ) (g : (V.map Λ.lim 1).IsGraph (V'.map Λ.lim 1) δ G) :
    ∀ᶠ n in 𝒰, ∃ G, (V.map (· n) (latticeCorank (K₁ n))).IsGraph (V'.map (· n) (latticeCorank (K₂ n))) (5 * δ) G := by
  obtain ⟨s, sub, mesh⟩ := exists_mesh (inv_pos.2 p).le (mul_pos p p)
  choose lift e using Λ.surjective
  let H c i j n := (s.filter (c ≤ ·)).sup (fun c => lift (G c i j)) n ⊔ K n
  have anti n : Antitone (H · · · n) := fun _ _ l i j => sup_le_sup_right (Finset.sup_mono (f := fun c => lift (G c i j))
    (Finset.monotone_filter_right s fun _ _ => l.trans) n) _
  have lim {c} (m : c ∈ s) i j : Λ.lim (H c i j) = G c i j := by
    rw [Λ.lim_sup_floor, Finset.apply_sup_eq_sup_comp Λ.lim Λ.lim_sup Λ.lim_bot]
    exact le_antisymm (Finset.sup_le fun b k => (e _).trans_le (g.1 (Finset.mem_filter.1 k).2 i j))
      (Finset.le_sup_of_le (b := c) (by simpa) (e _).ge)
  have inf {c} (m : c ∈ s) i j X : G c i j ⊓ Λ.lim X ≤ Λ.lim (H c i j ⊓ X) := by
    rw [← lim m, ← Λ.lim_inf]
    refine Λ.le (.of_forall fun n => ?_)
    rw [sup_eq_left.2 le_sup_right, inf_comm, sup_comm, sup_inf_assoc_of_le _ le_sup_right, sup_comm, inf_comm]; rfl
  let E n := (V.map (· n) (latticeCorank (K₁ n))).excess (V'.map (· n) (latticeCorank (K₂ n)))
  have : ∀ᶠ n in 𝒰, ∀ t ∈ s, ∀ c ∈ s, max (t - c) 0 ^ 2 / 2 - 2 * δ ≤ E n (fun i j => H c i j n ⊓ plus (V.A i · n) (V'.A j · n) t) ⊥ ∧
      E n (H c · · n) (fun i j => plus (V.X i · n) (V'.X j · n) t) ≤ max (t - c) 0 ^ 2 / 2 + 2 * δ ∧
      E n (H c · · n) (fun i j => plus (V.M i · n) (V'.M j · n) t) ≤ max (t - c) 0 ^ 2 / 2 + 2 * δ := by
    simp only [eventually_all_finset]
    intro t m c k
    obtain ⟨g₁, g₂, g₃⟩ := g.2 t (sub t m) c (sub c k)
    have a := h.anti.map (f := Λ.lim) (fun _ _ => Λ.mono) zero_le_one
    have a' := h'.anti.map (f := Λ.lim) (fun _ _ => Λ.mono) zero_le_one
    refine ((h.tendsto_excess Λ h' (fun i j n => H c i j n ⊓ plus (V.A i · n) (V'.A j · n) t) ⊥).eventually_const_le ?_).and
      (((h.tendsto_excess Λ h' (H c) fun i j n => plus (V.X i · n) (V'.X j · n) t).eventually_le_const ?_).and
        ((h.tendsto_excess Λ h' (H c) fun i j n => plus (V.M i · n) (V'.M j · n) t).eventually_le_const ?_))
    · exact lt_of_lt_of_le (by linarith) (g₁.trans (a.excess a' fun i l j l' =>
        ⟨(inf_le_inf_left _ (h.plus_le Λ (h.A Λ l) (h'.A Λ l') t)).trans (inf k ..), Λ.lim_bot.le⟩))
    · exact ((a.excess a' fun i l j l' => ⟨(lim k i j).le, h.plus_le Λ (h.X Λ l) (h'.X Λ l') t⟩).trans g₂).trans_lt (by linarith)
    · exact ((a.excess a' fun i l j l' => ⟨(lim k i j).le, h.plus_le Λ (h.M Λ l) (h'.M Λ l') t⟩).trans g₃).trans_lt (by linarith)
  filter_upwards [this] with n N
  refine ⟨_, anti n, fun t ht c hc => ?_⟩
  obtain ⟨t₀, i₀, t₁, i₁, l₀, l₁, _⟩ := mesh t (shorter p ht)
  obtain ⟨c₀, j₀, c₁, j₁, k₀, k₁, _⟩ := mesh c (shorter p hc)
  have sq {u v : ℝ} (l : u ≤ v + 2 * (δ * δ)) (k : u ≤ δ⁻¹) : max u 0 ^ 2 / 2 ≤ max v 0 ^ 2 / 2 + 2 * δ := by
    have l : max u 0 ≤ max v 0 + 2 * (δ * δ) := by rw [← max_add_add_right]; exact max_le_max l (by positivity)
    have k : max u 0 * δ ≤ 1 := by grw [max_le k (inv_pos.2 p).le, inv_mul_cancel₀ p.ne']
    linarith [mul_le_mul_of_nonneg_left l (le_max_right u 0), mul_le_mul_of_nonneg_left k p.le, sq_nonneg (max u 0 - max v 0)]
  have lo := @sq (t - c) (t₀ - c₁) (by linarith) (by linarith [(shorter p ht).2, hc.1])
  have hi := @sq (t₁ - c₀) (t - c) (by linarith) (by linarith [(sub _ i₁).2, (sub _ j₀).1])
  have a := h.anti_at n; have a' := h'.anti_at n
  refine ⟨le_trans (by linarith) ((N _ i₀ _ j₁).1.trans (a.excess a' fun i _ j _ => ?_)),
    ((a.excess a' fun i _ j _ => ?_).trans (N _ i₁ _ j₀).2.1).trans (by linarith),
    ((a.excess a' fun i _ j _ => ?_).trans (N _ i₁ _ j₀).2.2).trans (by linarith)⟩
  exacts [⟨inf_le_inf (anti n k₁ i j) (Slabs.plus_le_of_monotone (a'.A j) l₀), le_rfl⟩,
    ⟨anti n k₀ i j, Slabs.plus_le_of_antitone (a.X i) (a'.X j) ht.1 l₁⟩, ⟨anti n k₀ i j, Slabs.plus_le_of_antitone (a.M i) (a'.M j) ht.1 l₁⟩]

theorem close (p : 0 < δ) (C : (V.map Λ.lim 1).Close (V'.map Λ.lim 1) δ) :
    ∀ᶠ n in 𝒰, (V.map (· n) (latticeCorank (K₁ n))).Close (V'.map (· n) (latticeCorank (K₂ n))) (5 * δ) := by
  obtain ⟨G, g⟩ := C.graph
  filter_upwards [h.near Λ p C.left, h'.near Λ p C.right, h.graph Λ h' p g] with n using .mk

end Half
end GaussianFoundations.Moduli.Germ
