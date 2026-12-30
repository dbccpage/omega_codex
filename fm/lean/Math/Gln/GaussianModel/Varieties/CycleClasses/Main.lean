import Gln.GaussianModel.Varieties.CycleClasses.Kunneth
import Gln.GaussianModel.Varieties.CycleClasses.RiemannRoch
import Gln.GaussianModel.Varieties.CycleClasses.ExternalProduct
import Gln.GaussianModel.Varieties.CycleClasses.Reindex

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety

variable {F R α β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [Embedded Y T] {γ : Germs F R}
  {W : Problem S F α} {W' : Problem T F β} {A B : Set Site}

theorem exists_copy_outer (d : Disjoint A B) (a : W.LiesOn A) (b : W'.LiesOn B) : ∃ g, (W.outer W').map (copyAlong g) = W.box W' := by
  classical
  have k {A} {x : F} (h : Lies A x) {f g : Site ↪ Site} (e : ∀ s ∈ A, f s = g s) : copyAlong f x = copyAlong g x := by
    obtain ⟨_, c, l⟩ := exists_lies fun _ : Unit => x
    obtain ⟨p, k⟩ := Site.exists_extend c f.injective.injOn
    exact (copyAlong_eq (l.apply ()) k).trans (copyAlong_eq ((l.apply ()).inter h) fun s m => (k s m.1).trans (e s m.2)).symm
  refine ⟨⟨A.piecewise TestsBoundedBy.even TestsBoundedBy.odd, (Set.injective_piecewise_iff A).2
    ⟨TestsBoundedBy.even.injective.injOn, TestsBoundedBy.odd.injective.injOn, fun _ _ _ _ => Set.disjoint_range_iff.1 disjoint_even_odd _ _⟩⟩, ?_⟩
  simp only [Problem.box, Problem.outer, Problem.map, Set.image_union, Set.image_image2, Set.image2_image_left]
  refine congrArg₂ _ (Set.image2_congr fun c m _ _ => ?_) (Set.image2_congr fun c m _ _ => ?_) <;>
    refine Prod.ext rfl (funext fun p => (apply_ite ..).trans (ite_congr rfl (fun _ => ?_) fun _ => map_zero _))
  exacts [k (a c m _) fun _ => A.piecewise_eq_of_mem _ _, k (b c m _) fun _ h => A.piecewise_eq_of_notMem _ _ (d.notMem_of_mem_right h)]

variable [Fintype α] [Fintype β]

variable (γ S T) in
theorem exists_defect_outer : ∃ n : ℝ, ∀ {α β : Type} [Fintype α] [Fintype β] {W : Problem S F α} {W' : Problem T F β} {A B a₀ b₀}, Disjoint A B → W.LiesOn A → W'.LiesOn B →
    (∀ a ≥ a₀, γ.defect W a = 0) → (∀ b ≥ b₀, γ.defect W' b = 0) → ∀ a, (∀ j, Sum.elim a₀ b₀ j + n ≤ a j) → γ.defect (W.outer W') a = 0 :=
  (γ.exists_defect_box S T).imp fun _ H _ _ _ _ _ _ _ _ _ _ d p q h h' a l => by
    obtain ⟨g, e⟩ := exists_copy_outer d p q
    rw [← defect_along g, e, H h h' a l]

theorem IsCycle.outer (h : γ.IsCycle W) (h' : γ.IsCycle W') (d : Disjoint A B) (a : W.LiesOn A) (b : W'.LiesOn B) : γ.IsCycle (W.outer W') :=
  have ⟨g, e⟩ := exists_copy_outer d a b
  (h.box h').mono fun _ z => by rwa [← defect_along g, e]

variable (X Y) in
theorem IsCycle.cl_outer [IsHard (lin R)] [AlgClosed R] (h : γ.IsCycle W) (h' : γ.IsCycle W') (d : Disjoint A B) (a : W.LiesOn A) (b : W'.LiesOn B) :
    γ.cl (X.prod Y) (W.outer W') = Λ.box (γ.cl X W) (γ.cl Y W') := by
  obtain ⟨g, e⟩ := exists_copy_outer d a b
  rw [← ((h.outer h' d a b).cl_copy _ g).2, e, h.cl_box X Y h']

end GaussianVarieties.Germs
