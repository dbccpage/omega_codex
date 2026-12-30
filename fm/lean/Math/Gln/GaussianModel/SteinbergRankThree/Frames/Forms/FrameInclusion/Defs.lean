import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.ConstantMaps

noncomputable section

namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T T' : Frame Ω G P} {x : P} {β : Profile G} {U : Set G}

variable (T T' x β U) in
def FeedsAt : Prop := ∃ (Q Q' : Ω.Sub Unit) (f : Ω.Map Unit Unit), On T.sitesᶜ Q ∧ On T'.sitesᶜ Q' ∧ 0 < rk Q ∧ T.unit * rk Q = T'.unit * rk Q' ∧
  (∀ (y) (ψ φ : Profile G), (∀ g ∈ U, g • ψ ≤ φ) → f.image (T.K y φ ⊓ Q) ≤ T'.K y ψ ⊓ Q') ∧ T'.space ⊓ Q' ≤ f.image (T.space ⊓ Q) ⊔ T'.K x β

variable (T T') in
def Feeds : Prop := ∃ x, ∀ᶠ β in thin G, ∀ U ∈ 𝓝 (1 : G), T.FeedsAt T' x β U

theorem feedsAt_of_product (d : Disjoint T.sites T'.sites) {f p p' : Ω.Map Unit Unit} {r : ℝ} (pos : 0 < r) (o : On T'.sitesᶜ p.graph)
    (o' : On T.sitesᶜ p'.graph) (e : exc T.space p.ker = T.unit * r) (e' : exc T'.space p'.ker = T'.unit * r) (i₀ : ∀ y, p (p y) = p y)
    (i : ∀ y, p' (p' y) = p' y) (l₀ : p.ker ≤ T.space) (l : p'.ker ≤ T'.space) (kills : T.space ⊓ p'.ker ≤ f.ker)
    (maps : ∀ (y) (ψ φ : Profile G), (∀ g ∈ U, g • ψ ≤ φ) → f.image (T.K y φ ⊓ T'.space) ≤ T.space ⊓ T'.K y ψ)
    (onto : T.space ⊓ T'.space ≤ f.image (T.space ⊓ T'.space) ⊔ (p.ker ⊔ T'.K x β)) : T.FeedsAt T' x β U := by
  have keep {X} (h : On T'.sites X) : X ≤ p.preimage X := Including.le_preimage (On.indep_compl h o).symm
  have keep' : T.space ≤ p'.preimage T.space := Including.le_preimage (On.indep_compl T.on_space o').symm
  have ker (y) : y - p' y ∈ p'.ker := by simp [i]
  have sub : p'.image T'.space ≤ T'.space := Lin.Map.image_le_iff.2 fun y m => by simpa using sub_mem m (l (ker y))
  refine ⟨p'.image T'.space, p.image T.space, p.comp f, (On _).relImage o' (On.compl T'.on_space d),
    (On _).relImage o (On.compl T.on_space d.symm), ?_, ?_, fun y ψ φ h => ?_, ?_⟩
  · rw [p'.rk_image, e']; exact mul_pos T'.unit_pos pos
  · rw [p.rk_image, p'.rk_image, e, e']; ring
  · grw [Lin.Map.image_comp, sub, maps y ψ φ h]
    exact le_inf (Lin.Map.image_le_iff.2 (inf_le_right.trans (keep (T'.on_K ..)))) (p.image_mono inf_le_left)
  have a : f.image (T.space ⊓ T'.space) ≤ f.image (T.space ⊓ p'.image T'.space) := Lin.Map.image_le_iff.2 fun y m => by
    have k := Lin.Map.mem_preimage.1 (keep' m.1)
    have : f y = f (p' y) := by simpa [sub_eq_zero] using kills ⟨sub_mem (H := T.space) m.1 k, ker y⟩
    exact Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, ⟨k, Lin.Map.mem_image.2 ⟨y, m.2, rfl⟩⟩, this.symm⟩)
  have b : T'.space ⊓ p.image T.space ≤ p.image (T.space ⊓ T'.space) := fun _ m => by
    obtain ⟨y, k, rfl⟩ := Lin.Map.mem_image.1 m.2
    exact Lin.Map.mem_image.2 ⟨p y, ⟨show _ ∈ T.space by simpa using sub_mem k (l₀ (show y - p y ∈ _ by simp [i₀])), m.1⟩, i₀ y⟩
  grw [b, onto, a, p.image_sup, p.image_sup, Lin.Map.image_comp, p.gc.l_u_le, bot_sup_eq, Lin.Map.image_le_iff.2 (keep (T'.on_K x β))]

end SteinbergRankThree.Frame
