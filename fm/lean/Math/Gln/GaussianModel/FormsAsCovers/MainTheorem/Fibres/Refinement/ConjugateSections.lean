import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ProductAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit Filter TensorProduct FormsAsCovers.Tests.Filtration
open Series (single)

section
variable {B I : Type} [Ring B] {l : Filter I} {θ : I → B} {S T : Set B}

variable (l θ S) in
def settles : AddSubgroup B := .ofSub {x | ∃ y ∈ AddSubgroup.closure S, ∀ᶠ i in l, SemiconjBy (θ i) x y} ⟨0, 0, zero_mem _, by simp⟩
  fun _ ⟨_, m, a⟩ _ ⟨_, n, b⟩ => ⟨_, add_mem m (neg_mem n), (a.and b).mono fun _ k => k.1.add_right k.2.neg_right⟩

theorem commute_closure (h : ∀ x ∈ S, ∀ y ∈ T, Commute x y) {x y} (a : x ∈ AddSubgroup.closure S) (b : y ∈ AddSubgroup.closure T) : Commute x y :=
  ((AddSubgroup.closure_le (Subring.centralizer {y}).toAddSubgroup).2 (fun x m _ e => (congrArg (Commute · x) e).mpr
    ((AddSubgroup.closure_le (Subring.centralizer S).toAddSubgroup).2 (fun y n x m => h x m y n) b x m).symm) a y rfl).symm

theorem nonempty_moves {G : Type} [AddCommGroup G] [DecidableEq G] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] (l : Bool → Filter I) [∀ b, (l b).NeBot] (θ : I → Bˣ)
    (mem : ∀ i, (θ i).1 ∈ 𝒜 0 ∧ (θ i)⁻¹.1 ∈ 𝒜 0) (S : Bool → Set B) (h : ∀ b x, x ∈ settles (l b) (θ · |>.1) (S b)) (c : ∀ x ∈ S false, ∀ y ∈ S true, Commute x y) :
    Nonempty (Rate.Moves 𝒜 .univ) := by
  choose f m e using h
  replace e (b x) : ∀ᶠ i in l b, f b x = θ i * x * (θ i)⁻¹.1 := (e b x).mono fun _ k => by simp [k.eq]
  refine ⟨⟨.mk' ⟨⟨f true, by simpa using e true 1⟩, fun x y => ?_⟩ fun x y => ?_, fun {_ x} k => ?_, fun z => ?_, fun {_ x} _ _ => ?_⟩⟩
  · obtain ⟨i, k⟩ := ((e true (x * y)).and ((e true x).and (e true y))).exists; simp [k, mul_assoc]
  · obtain ⟨i, k⟩ := ((e true (x + y)).and ((e true x).and (e true y))).exists; simp [k, mul_add, add_mul]
  · obtain ⟨i, e⟩ := (e true x).exists; change f true x ∈ _; simpa [e] using SetLike.mul_mem_graded (SetLike.mul_mem_graded (mem i).1 k) (mem i).2
  · simpa [Subring.mem_center_iff.1 z.2] using! e true z
  obtain ⟨i, e⟩ := (e false x).exists
  exact ⟨_, (mem i).1, _, (mem i).2, by simp, by simp, fun y => e ▸ commute_closure c (m _ x) (m _ y)⟩

def inner (f : B → B) : Filter Bˣ := .countableGenerate (.range fun s => {θ | SemiconjBy θ.1 s (f s)})

theorem eventually_inner (f : B → B) (s) : ∀ᶠ θ in inner f, SemiconjBy θ.1 s (f s) := CountableGenerateSets.basic ⟨s, rfl⟩

instance (f : B → B) : CountableInterFilter (inner f) := inferInstanceAs (CountableInterFilter (.countableGenerate _))

end

variable {P P' A A' : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] {d d' : ℕ} {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P') d' A'}

variable (F) in
def HasCopies : Prop := ∃ f : Bool → A → A, (∀ s t, Commute (f false s) (f true t)) ∧ ∀ b, ∃ᶠ θ in inner (f b), θ.1 ∈ F.sec 0 ∧ θ⁻¹.1 ∈ F.sec 0

variable [Algebra ℚ A] [Algebra ℚ A']

theorem Product.nonempty_moves (X : Product F F') (Λ : Type) [AddCommGroup Λ] (H) : HasCopies F → HasCopies F' → Nonempty (Rate.Moves ((X.all Λ).deg H) .univ) := by
  rintro ⟨f, c, k⟩ ⟨f', c', k'⟩
  let I := {θ : Aˣ // θ.1 ∈ F.sec 0 ∧ θ⁻¹.1 ∈ F.sec 0} × {θ : A'ˣ // θ.1 ∈ F'.sec 0 ∧ θ⁻¹.1 ∈ F'.sec 0}
  let l (b) : Filter I := (inner (f b)).comap Subtype.val ×ˢ (inner (f' b)).comap Subtype.val
  have : ∀ b, (l b).NeBot := fun b => .prod (comap_neBot_iff_frequently.2 (by simpa using k b)) (comap_neBot_iff_frequently.2 (by simpa using k' b))
  have : ∀ b, CountableInterFilter (l b) := fun _ => countableInterFilter_inf _ _
  have mem {a b} (x : a ∈ F.sec 0) (y : b ∈ F'.sec 0) : (fun _ => single 0 (a ⊗ₜ b)) ∈ (X.all Λ).sec (0 : Deg H) :=
    mem_sec 0 fun _ => single_mem 0 (by simpa [square]) (by simpa [square])
  let T (b) : Set (Terms A A' Λ) := {p | ∃ k s t, single k (f b s ⊗ₜ f' b t) = p}
  have key {b q D ρ} : X.level q D ρ ≤ settles (l b) (fun i => single 0 (i.1.1.1 ⊗ₜ i.2.1.1)) (T b) := level_le fun k _ s _ t _ =>
    ⟨_, AddSubgroup.subset_closure ⟨k, s, t, rfl⟩, (Eventually.prod_mk ((eventually_inner (f b) s).comap _) ((eventually_inner (f' b) t).comap _)).mono
      fun _ e => by simp [SemiconjBy, e.1.eq, e.2.eq]⟩
  refine Finer.nonempty_moves l (fun i => ⟨_, _, (of_mul (mem i.1.2.1 i.2.2.1) (mem i.1.2.2 i.2.2.2) (add_zero _)).symm.trans (.trans (congrArg _ (funext fun _ => ?_)) of_one),
    (of_mul (mem i.1.2.2 i.2.2.2) (mem i.1.2.1 i.2.2.1) (add_zero _)).symm.trans (.trans (congrArg _ (funext fun _ => ?_)) of_one)⟩) (fun _ => ⟨of_mem .., of_mem ..⟩)
    (fun b => {x | ∃ g : Deg H, ∃ s ∈ (X.all Λ).sec g, (∀ q, s q ∈ AddSubgroup.closure (T b)) ∧ (X.all Λ).of g s = x}) (fun b x => ?_) ?_
  iterate 2 simp [← Algebra.TensorProduct.one_def, Series.single_one]
  · induction x using DirectSum.Decomposition.inductionOn ((X.all Λ).deg H) with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | homogeneous x =>
      obtain ⟨s, m, e⟩ := exists_of x.2
      choose t o conj using fun q => key (b := b) ((Eventually.exists m).choose_spec q)
      replace conj := eventually_countable_forall.2 conj
      obtain ⟨i, k⟩ := conj.exists
      have n : t ∈ (X.all Λ).sec _ := Set.mem_of_eq_of_mem (funext fun q => by
        rw [Pi.mul_apply, Pi.mul_apply, (k q).eq, mul_assoc]; simp [← Algebra.TensorProduct.one_def, Series.single_one])
          (sec_congr ((X.all Λ).mul ((X.all Λ).mul (mem i.1.2.1 i.2.2.1) m) (mem i.1.2.2 i.2.2.2)) ((add_zero _).trans (zero_add _)))
      refine ⟨_, AddSubgroup.subset_closure ⟨_, t, n, o, rfl⟩, conj.mono fun i k => e ▸ ?_⟩
      exact (of_mul (mem i.1.2.1 i.2.2.1) m (zero_add _)).symm.trans (.trans (congrArg _ (funext k)) (of_mul n (mem i.1.2.1 i.2.2.1) (add_zero _)))
  rintro _ ⟨_, s, a, x, rfl⟩ _ ⟨_, t, b, y, rfl⟩
  refine of_commute a b (funext fun q => commute_closure ?_ (x q) (y q))
  rintro _ ⟨_, _, _, rfl⟩ _ ⟨_, _, _, rfl⟩
  simp [commute_iff_eq, add_comm, (c _ _).eq, (c' _ _).eq]

end FormsAsCovers.Summit.Fibres.Finer
