import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.LinearSections
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.Defs

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Lin.Sub Maass Filter Finset

noncomputable section

def Tiny (μ f : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, f n ≤ ε * |μ n|

variable {μ : ℕ → ℝ}

section

variable {f g : ℕ → ℝ}

theorem almost_iff (p : ∀ᶠ n in hyperfilter ℕ, 0 < μ n) : Almost μ (fun n ε => f n ≤ ε) ↔ Tiny μ f :=
  forall₂_congr fun _ _ => eventually_congr (p.mono fun _ p => by rw [abs_of_pos p])

theorem Tiny.zero : Tiny μ fun _ => 0 := fun _ _ => .of_forall fun _ => by positivity

theorem Tiny.mono (h : Tiny μ f) (l : ∀ᶠ n in hyperfilter ℕ, g n ≤ f n) : Tiny μ g := fun ε e => EventuallyLE.trans l (h ε e)

theorem Tiny.of_le (h : Tiny μ f) (l : ∀ n, g n ≤ f n) : Tiny μ g := h.mono (.of_forall l)

theorem Tiny.add (h : Tiny μ f) (k : Tiny μ g) : Tiny μ fun n => f n + g n := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with _ _ _ using by linarith

theorem Tiny.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i, Tiny μ (f i)) : Tiny μ fun n => ∑ i ∈ s, f i n :=
  sum_fn s f ▸ sum_induction _ _ (fun _ _ => .add) .zero fun i _ => h i

end

variable {Ω : Lin} {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {X Z : ℕ → Ω.Sub Unit} {a t : ℕ → Ω.Map Unit Unit}

variable (Ω) in
def UltrafilterGermRing : Type := Germ (hyperfilter ℕ : Filter ℕ) (Ω.Map Unit Unit) deriving Ring

def el : (ℕ → Ω.Map Unit Unit) →+* UltrafilterGermRing Ω := Germ.coeRingHom _

theorem ultraproduct_el_surjective : Function.Surjective (el (Ω := Ω)) := Quotient.mk_surjective

theorem el_eq_el_iff_eventually : el a = el t ↔ ∀ᶠ n in hyperfilter ℕ, a n = t n := Germ.coe_eq

def exactlyInSubgroup (X : ℕ → Ω.Sub Unit) : AddSubgroup (UltrafilterGermRing Ω) := .map el.toAddMonoidHom
  { carrier := {a | ∀ᶠ n in hyperfilter ℕ, ∀ v, a n v ∈ X n}
    zero_mem' := by simp
    add_mem' h k := (h.and k).mono fun _ h v => add_mem (h.1 v) (h.2 v)
    neg_mem' := by simp }

theorem mem_exactlyInSubgroup : el a ∈ exactlyInSubgroup X ↔ ∀ᶠ n in hyperfilter ℕ, ∀ v, a n v ∈ X n :=
  ⟨fun ⟨_, h, e⟩ => ((el_eq_el_iff_eventually.1 e).and h).mono fun _ h => h.1 ▸ h.2, fun h => ⟨a, h, rfl⟩⟩

theorem tops_le_tops_of_le₂ (l : ∀ n, X n ≤ Z n) : exactlyInSubgroup X ≤ exactlyInSubgroup Z := AddSubgroup.map_mono fun _ h => Eventually.mono h fun n h v => l n (h v)

theorem range_le_iff {f : Ω.Map ι κ} {X} : f.range ≤ X ↔ ∀ v, f v ∈ X := by simp [SetLike.le_def]

variable {x : UltrafilterGermRing Ω}

theorem el_mul_mem_tops (l : ∀ᶠ n in hyperfilter ℕ, (t n).image (X n) ≤ Z n) (m : x ∈ exactlyInSubgroup X) : el t * x ∈ exactlyInSubgroup Z := by
  obtain ⟨a, m, rfl⟩ := m
  exact ⟨t * a, (l.and m).mono fun _ h v => h.1 (Lin.Map.mem_image.2 ⟨_, h.2 v, rfl⟩), rfl⟩

theorem el_mul_eq_of_mem_tops (e : ∀ᶠ n in hyperfilter ℕ, ∀ v ∈ X n, a n v = t n v) (m : x ∈ exactlyInSubgroup X) : el a * x = el t * x := by
  obtain ⟨b, m, rfl⟩ := m
  exact (el_eq_el_iff_eventually (a := a * b) (t := t * b)).2 ((e.and m).mono fun _ h => Lin.Map.ext fun v => h.1 _ (h.2 v))

variable [Tensor Ω]

def nearlyInSubgroup (μ : ℕ → ℝ) (Z : ℕ → Ω.Sub Unit) : AddSubgroup (UltrafilterGermRing Ω) := .map el.toAddMonoidHom
  { carrier := {a | Tiny μ fun n => exc (a n).range (Z n)}
    zero_mem' := Tiny.zero.of_le fun _ => (excess_eq_zero₂.2 (by simp [Lin.Map.range])).le
    add_mem' h k := (Tiny.add h k).of_le fun _ => excess_range_add ..
    neg_mem' h := Tiny.of_le h fun _ => excess_mono₃ (range_le_iff.2 fun v => neg_mem (Lin.Map.mem_image.2 ⟨v, mem_top, rfl⟩)) le_rfl }

theorem el_mem_bots_iff_tiny_excess : el a ∈ nearlyInSubgroup μ Z ↔ Tiny μ fun n => exc (a n).range (Z n) :=
  ⟨fun ⟨_, h, e⟩ => Tiny.mono h ((el_eq_el_iff_eventually.1 e).mono fun _ e => by rw [e]), fun h => ⟨a, h, rfl⟩⟩

theorem tops_le_bots_self : exactlyInSubgroup X ≤ nearlyInSubgroup μ X := AddSubgroup.map_mono fun _ h =>
  Tiny.zero.mono (Eventually.mono h fun _ h => (excess_eq_zero₂.2 (range_le_iff.2 h)).le)

theorem bots_le_bots_of_le (l : ∀ n, X n ≤ Z n) : nearlyInSubgroup μ X ≤ nearlyInSubgroup μ Z := AddSubgroup.map_mono fun _ h => Tiny.of_le h fun n => excess_mono₃ le_rfl (l n)

theorem el_mul_mem_bots (l : ∀ᶠ n in hyperfilter ℕ, (t n).image (X n) ≤ Z n) (m : x ∈ nearlyInSubgroup μ X) : el t * x ∈ nearlyInSubgroup μ Z := by
  obtain ⟨a, m, rfl⟩ := m
  exact ⟨t * a, Tiny.mono m (l.mono fun n l => (excess_mono₃ ((a n).image_comp (t n) _).le l).trans (Lin.Map.excess_image_le₄ ..)), rfl⟩

theorem forall_mem_bots_iff_tiny_excess {a : ι → ℕ → Ω.Map Unit Unit} {Z : ℕ → ι → Ω.Sub Unit} :
    (∀ i, el (a i) ∈ nearlyInSubgroup μ (Z · i)) ↔ Tiny μ fun n => exc (Lin.Map.tuple (a · n)).range (.pi (Z n)) := by
  simp only [el_mem_bots_iff_tiny_excess]
  exact ⟨fun h => (Tiny.sum _ h).of_le fun _ => excess_tuple_le_sum .., fun h i => h.of_le fun n => excess_le_excess_tuple (a · n) ..⟩

theorem mem_bots_of_el_mul_mem {Y : ℕ → Ω.Sub Unit} (h : Tiny μ fun n => exc (X n ⊓ (t n).preimage (Y n)) (Z n)) (m : x ∈ exactlyInSubgroup X)
    (b : el t * x ∈ nearlyInSubgroup μ Y) : x ∈ nearlyInSubgroup μ Z := by
  obtain ⟨a, rfl⟩ := ultraproduct_el_surjective x
  rw [← map_mul, el_mem_bots_iff_tiny_excess] at b
  refine el_mem_bots_iff_tiny_excess.2 ((b.add h).mono ((mem_exactlyInSubgroup.1 m).mono fun n m => ?_))
  grw [excess_triangle₄ _ (X n ⊓ (t n).preimage (Y n)), excess_inf_preimage_le _ (range_le_iff.2 m), ← Lin.Map.image_comp]; rfl

attribute [irreducible] exactlyInSubgroup nearlyInSubgroup

variable [Complete Ω] [IsRich Ω]

theorem bots_image_sup_eq : (nearlyInSubgroup μ fun n => (t n).image (X n) ⊔ Z n) = (exactlyInSubgroup X).map (.mulLeft (el t)) ⊔ nearlyInSubgroup μ Z := by
  refine le_antisymm (ultraproduct_el_surjective.forall.2 fun x m => ?_) (sup_le ?_ (bots_le_bots_of_le fun _ => le_sup_right))
  · choose s a b using fun n => exists_section (t n) (X n) (Z n)
    have i : el (s * x) ∈ exactlyInSubgroup X := mem_exactlyInSubgroup.2 (.of_forall fun n v => range_le_iff.1 (a n) (x n v))
    have j : el (1 - t * s) * el x ∈ nearlyInSubgroup μ Z := el_mul_mem_bots (.of_forall fun n => by simpa [Lin.Map.mul_eq_comp] using b n) m
    exact AddSubgroup.mem_sup.2 ⟨_, AddSubgroup.mem_map_of_mem _ i, _, j, by simp [sub_mul, mul_assoc]⟩
  · rintro _ ⟨x, m, rfl⟩
    exact tops_le_bots_self (el_mul_mem_tops (t := t) (.of_forall fun _ => le_sup_left) m)

theorem tiny_iff_le : (Tiny μ fun n => exc (X n) (Z n)) ↔ exactlyInSubgroup X ≤ nearlyInSubgroup μ Z := by
  refine ⟨fun h => ultraproduct_el_surjective.forall.2 fun _ m => el_mem_bots_iff_tiny_excess.2 (h.mono ((mem_exactlyInSubgroup.1 m).mono fun _ m => excess_mono₃ (range_le_iff.2 m) le_rfl)),
    fun l => ?_⟩
  choose a e using fun n => exists_range (X n)
  simpa only [e] using el_mem_bots_iff_tiny_excess.1 (l (mem_exactlyInSubgroup.2 (.of_forall fun n => range_le_iff.1 (e n).le)))

theorem tiny_kernelImageRank {g : ℕ → κ → ι → Ω.Map Unit Unit} {p : ℕ → ι → α → Ω.Map Unit Unit} {Y Z' : ℕ → ι → Ω.Sub Unit}
    {Z : ℕ → κ → Ω.Sub Unit} {Y' : ℕ → α → Ω.Sub Unit} :
    (Tiny μ fun n => kernelImageRank (g n) (p n) (t n) (Y n) (Z n) (Y' n) (Z' n)) ↔
      ∀ x : ι → UltrafilterGermRing Ω, (∀ i, x i ∈ exactlyInSubgroup (Y · i)) → (∀ k, ∑ i, el (g · k i) * x i ∈ nearlyInSubgroup μ (Z · k)) →
        ∃ y : α → UltrafilterGermRing Ω, (∀ a, y a ∈ exactlyInSubgroup (Y' · a)) ∧ ∀ i, el t * x i - ∑ a, el (p · i a) * y a ∈ nearlyInSubgroup μ (Z' · i) := by
  have e₁ (x : ι → ℕ → Ω.Map Unit Unit) (n) : (Lin.Map.tuple fun k => (∑ i, (g · k i) * x i) n) = (Lin.Map.matrix (g n)).comp (.tuple (x · n)) := by
    ext; simp
  have e₂ (x : ι → ℕ → Ω.Map Unit Unit) (y : α → ℕ → Ω.Map Unit Unit) (n) : (Lin.Map.tuple fun i => (t * x i - ∑ a, (p · i a) * y a) n) =
      ((t n).right ι).comp (.tuple (x · n)) - (Lin.Map.matrix (p n)).comp (.tuple (y · n)) := by ext; simp
  simp only [(ultraproduct_el_surjective (Ω := Ω)).comp_left.forall, (ultraproduct_el_surjective (Ω := Ω)).comp_left.exists, Function.comp_apply, ← map_mul, ← map_sum,
    ← map_sub, forall_mem_bots_iff_tiny_excess, mem_exactlyInSubgroup, ← eventually_all, e₁, e₂, kernelImageRank]
  constructor
  · intro h x m b
    choose s i l using fun n => exists_section (.matrix (p n)) (.pi (Y' n)) (.pi (Z' n))
    choose y e using fun n => tuple_surjective ((s n).comp (((t n).right ι).comp (.tuple (x · n))))
    refine ⟨fun a n => y n a, .of_forall fun n a v => ?_, (b.add h).mono (m.mono fun n m => ?_)⟩
    · exact Lin.Sub.mem_pi.1 (show Lin.Map.tuple (y n) v ∈ _ from e n ▸ range_le_iff.1 (i n) _) a
    refine (excess_mono₃ (range_le_iff.2 fun v => ?_) (l n)).trans ((Lin.Map.excess_image_le₄ _ (((t n).right ι).image (Lin.Map.tuple (x · n)).range) _).trans ?_)
    · rw [e n]; simp only [Lin.Map.mem_image]; exact ⟨_, ⟨_, ⟨v, mem_top, rfl⟩, rfl⟩, rfl⟩
    grw [excess_triangle₄ _ (((t n).right ι).image (.pi (Y n) ⊓ (Lin.Map.matrix (g n)).preimage (.pi (Z n)))), Lin.Map.excess_image_le₄,
      excess_inf_preimage_le _ (range_le_iff.2 fun v => Lin.Sub.mem_pi.2 (m · v)), ← Lin.Map.image_comp]
  · intro h
    choose F e using fun n => exists_columns (.pi (Y n) ⊓ (Lin.Map.matrix (g n)).preimage (.pi (Z n)))
    have l (n j) := le_inf_iff.1 (Finset.sup_le_iff.1 (e n).le j (mem_univ j))
    choose x k using fun n j => tuple_surjective (F n j)
    choose y m h using fun j => h (fun i n => x n j i)
      (.of_forall fun n i v => Lin.Sub.mem_pi.1 (show Lin.Map.tuple (x n j) v ∈ _ from k n j ▸ range_le_iff.1 (l n j).1 v) i)
      (Tiny.zero.of_le fun n => (excess_eq_zero₂.2 (by rw [k, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_le_iff.2 (l n j).2)).le)
    refine (Tiny.sum univ h).mono ((eventually_all.2 m).mono fun n m => ?_)
    rw [← e]
    refine (excess_image_sup_le_sum ..).trans (sum_le_sum fun j _ => ?_)
    rw [k, ← Lin.Map.image_comp]
    nth_rw 1 [← sub_add_cancel (Lin.Map.comp _ (F n j)) ((Lin.Map.matrix (p n)).comp (.tuple (y j · n)))]
    refine (excess_range_add ..).trans (add_le_of_le_of_nonpos (excess_mono₃ le_rfl le_sup_right) (excess_eq_zero₂.2 (le_sup_of_le_left ?_)).le)
    exact range_le_iff.2 fun v => Lin.Map.mem_image.2 ⟨Lin.Map.tuple (y j · n) v, Lin.Sub.mem_pi.2 (m j · v), rfl⟩

end

end SteinbergRankThree.Picard.Modules.Flat
