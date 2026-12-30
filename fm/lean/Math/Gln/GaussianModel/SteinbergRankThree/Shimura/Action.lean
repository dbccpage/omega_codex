import Gln.GaussianModel.SteinbergRankThree.Shimura.Points
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Equiv Filter Topology

variable [Datum] {Z : Flow} {W : Weil Z} {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type*} {ι : Type} [Finite ι]

theorem pairs_induction {P : W.pairs → Prop} (base : ∀ (x : Special) (φ : W.pairs), φ.1.1 ∈ (W.artin x.emb).group → P φ)
    (mul : ∀ φ ψ, P φ → P ψ → P (φ * ψ)) (φ) : P φ := by
  obtain ⟨x⟩ : Nonempty Special := inferInstance
  suffices h : ∀ z ∈ ⨆ x : Special, (W.artin x.emb).group, ∃ ψ : W.pairs, ψ.1.1 = z ∧ P ψ by
    obtain ⟨ψ, e, p⟩ := h φ.1.1 (by rw [iSup_group]; exact exists_pair_iff.1 ⟨_, φ.2⟩)
    simpa using mul _ _ p (base x (ψ⁻¹ * φ) (by simp [e]))
  refine fun z m => Subgroup.iSup_induction _ (C := fun z => ∃ ψ : W.pairs, ψ.1.1 = z ∧ P ψ) m (fun y z m => ?_) ⟨1, rfl, base x 1 (one_mem _)⟩ ?_
  · obtain ⟨h, n⟩ := exists_pair_iff.2 (iSup_group (W := W) ▸ Subgroup.mem_iSup_of_mem y m)
    exact ⟨⟨_, n⟩, rfl, base y _ m⟩
  · rintro _ _ ⟨φ, rfl, p⟩ ⟨ψ, rfl, q⟩; exact ⟨φ * ψ, rfl, mul _ _ p q⟩

structure IsGeneric (l : Filter CMPoint) : Prop where
  smul (g : Gt) : Tendsto (g • ·) l l
  cover : ∀ s ∈ l, ∃ F : Finset Gt, ∀ y : CMPoint, ∃ g ∈ F, g • y ∈ s

theorem IsGeneric.neBot {l : Filter CMPoint} (h : IsGeneric l) : l.NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun s m => let ⟨_, f⟩ := h.cover s m; let ⟨_, _, k⟩ := f (Special.point Classical.ofNonempty); ⟨_, k⟩

theorem IsGeneric.exists_smul {l : Filter CMPoint} (h : IsGeneric l) (c : MulAut Gt) (y y' : CMPoint) {s} (n : s ∈ l) :
    ∃ g : Gt, g • y ∈ s ∧ c g • y' ∈ s := by
  obtain ⟨F, f⟩ := h.cover s n
  obtain ⟨_, k⟩ := h.cover _ (F.eventually_all.2 fun g _ => h.smul (c.symm g) n)
  obtain ⟨u, -, good⟩ := k y
  obtain ⟨g, a, b⟩ := f (c u • y')
  exact ⟨c.symm g * u, by rw [mul_smul]; exact good g a, by simpa [mul_smul]⟩

theorem IsGeneric.exists_moves {l : Filter CMPoint} (h : IsGeneric l) {φ y y'} (m : W.Moves φ y y') {s} (n : s ∈ l) :
    ∃ x ∈ s, ∃ x' ∈ s, W.Moves φ x x' :=
  let ⟨_, a, b⟩ := h.exists_smul (MulAut.conjNormal φ.2⁻¹) y y' n
  ⟨_, a, _, b, m.smul (by simp [mul_assoc])⟩

variable (ρ : PAction W.pairs k) (a : W.pairs → I → I) (B : I → Ω.Sub ι) (val : CMPoint → I → Ω.Sub ι) (l : Filter CMPoint)

structure AreCoordinates : Prop where
  one (i) : a 1 i = i
  mul (φ ψ i) : a (φ * ψ) i = a ψ (a φ i)
  continuous (i) : Continuous fun φ => B (a φ i)
  mem (y i) : k (val y i)
  law {φ : W.pairs} {y y'} : W.Moves φ y y' → ∀ i, ρ φ (val y i) = val y' (a φ i)
  generic : IsGeneric l
  tendsto {n : ℕ} (p : Fin n → Perm Site) (i : Fin n → I) {K} : k K →
    Tendsto (fun y => rk (.pi (fun j => perm (p j) (val y (i j))) ⊓ K)) l (𝓝 (rk (.pi (fun j => perm (p j) (B (i j))) ⊓ K)))

namespace AreCoordinates
variable {ρ a B val l} (h : AreCoordinates ρ a B val l)
include h

theorem rk_le (φ : W.pairs) {n : ℕ} (p : Fin n → Perm Site) (i : Fin n → I) {K} (c : k K) :
    rk (.pi (fun j => perm (p j) (B (a φ (i j)))) ⊓ ρ φ K) ≤ rk (.pi (fun j => perm (p j) (B (i j))) ⊓ K) := by
  induction φ using pairs_induction generalizing i K with
  | mul φ ψ f g => simpa only [h.mul, ρ.mul_apply _ _ c] using (g (fun j => a φ (i j)) (ρ.mem φ c)).trans (f i c)
  | base x φ m =>
    refine le_of_not_gt fun lt => ?_
    obtain ⟨r, lo, hi⟩ := exists_between lt
    obtain ⟨y, ⟨low, -⟩, y', ⟨-, high⟩, moves⟩ := h.generic.exists_moves (exists_moves φ.2 m 1).choose_spec
      (((h.tendsto p i c).eventually_lt_const lo).and ((h.tendsto p (fun j => a φ (i j)) (ρ.mem φ c)).eventually_const_lt hi))
    have mem j : k (perm (p j) (val y (i j))) := k.perm_mem _ (h.mem ..)
    have block := k.pi mem
    rw [← (ρ φ).rk_eq (k.inf block c), (ρ φ).map_inf block c, (ρ φ).map_pi mem] at low
    simp only [h.law moves, (ρ φ).map_perm _ (h.mem ..)] at low
    exact low.asymm high

theorem sameType (φ : W.pairs) : SameType (ρ φ) B fun i => B (a φ i) :=
  .of_pi fun _ p i K c => (h.rk_le φ p i c).antisymm <| by
    simpa only [← h.mul, ← ρ.mul_apply _ _ c, mul_inv_cancel, h.one, ρ.one_apply c] using h.rk_le φ⁻¹ p (fun j => a φ (i j)) (ρ.mem φ c)

theorem exists_action [Complete Ω] : ∃ τ : PAction W.pairs (k.adjoin B),
    (∀ {κ : Type} [Finite κ] (φ) {X : Ω.Sub κ}, k X → τ φ X = ρ φ X) ∧ ∀ φ i, τ φ (B i) = B (a φ i) :=
  ρ.exists_adjoin a (by simp [h.one]) (by simp [h.mul]) h.continuous h.sameType

end AreCoordinates
end SteinbergRankThree.Weil
