import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.ProjectionsAndSigns
import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section
namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass Finset Equiv
open Maass.HardSubspace₂.Permutations (proj el sum_proj_single proj_single_mem proj_apply mem_elements₃)

variable {L : Lin} [Tensor L] {α β : Type*} [Fintype α] [Fintype β] {κ κ' ν ν' μ : Type} [Finite κ] [Finite κ'] [Finite ν] [Finite ν'] [Finite μ]
  (Q : Partition L α) {R : ℕ}

theorem sum_proj_apply (v : L.M) : ∑ a, proj Q {a} v = v := by rw [← Op.sum_apply, sum_proj_single]; rfl

theorem proj_sum (v : α → L.M) (a) : proj Q {a} (∑ b, proj Q {b} (v b)) = proj Q {a} (v a) := by
  classical simp [proj_apply Q (proj_single_mem Q)]

theorem mem_mix_iff {X : α → L.Sub κ} {x} : x ∈ Q.mix X ↔ ∀ a, (fun k => proj Q {a} (x k)) ∈ X a := by
  rw [← Q.sum_mem_mix fun a => mem_pow.2 fun _ => mem_elements₃.1 (proj_single_mem Q)]
  convert Iff.rfl; ext; simp [sum_proj_apply]

theorem rel_mix_pull (σ : α → κ' → κ) (x y) : (Q.mix fun a => relOfMat (.pull (σ a))).Rel x y ↔ (fun k => ∑ a, proj Q {a} (x (σ a k))) = y := by
  simp only [Lin.Sub.Rel, mem_mix_iff]; simp only [mem_iff_rel, rel_relOfMat, Mat.pull_app, Sum.elim_inl, Sum.elim_inr, funext_iff]
  exact ⟨fun h k => by simp [h, sum_proj_apply], fun h a k => by rw [← h, proj_sum]⟩

def mixPull (σ : α → κ' → κ) : L.Map κ κ' := ⟨_, _, rel_mix_pull Q σ⟩

theorem mixPull_apply (σ : α → κ' → κ) (x k) : mixPull Q σ x k = ∑ a, proj Q {a} (x (σ a k)) := rfl

theorem mixPull_mixPull (σ : α → κ' → κ) (τ : α → ν → κ') : (mixPull Q τ).comp (mixPull Q σ) = mixPull Q fun a k => σ a (τ a k) := by
  ext; simp only [Lin.Map.comp_apply, mixPull_apply, proj_sum]

theorem mixPull_const (e : κ' → κ) : mixPull Q (fun _ => e) = .ofMat (.pull e) := by ext; simp [mixPull_apply, sum_proj_apply]

def shuffleExcessLeak (σ : α → κ' → κ) (X : L.Sub Unit) : ℝ := exc ((Q.mix fun a => relOfMat (.pull (σ a))).relImage (X.pow κ)) (X.pow κ')

variable (X : L.Sub Unit)

theorem graph_mixPull (σ : α → κ' → κ) : (mixPull Q σ).graph = Q.mix fun a => relOfMat (.pull (σ a)) :=
  rel_ext fun _ _ => Lin.Map.rel_graph.trans (rel_mix_pull ..).symm

theorem shuffleExcessLeak_eq (σ : α → κ' → κ) : shuffleExcessLeak Q σ X = exc ((mixPull Q σ).image (X.pow κ)) (X.pow κ') := by rw [Lin.Map.image, graph_mixPull, shuffleExcessLeak]

theorem excess_image_mixPull_le_add_leak (σ : α → κ' → κ) (Y) : exc ((mixPull Q σ).image Y) (X.pow κ') ≤ exc Y (X.pow κ) + shuffleExcessLeak Q σ X :=
  (excess_triangle₄ ..).trans (add_le_add (Lin.Map.excess_image_le₄ ..) (shuffleExcessLeak_eq ..).ge)

theorem leak_comp_le_add (σ : α → κ' → κ) (τ : α → ν → κ') : shuffleExcessLeak Q (fun a k => σ a (τ a k)) X ≤ shuffleExcessLeak Q σ X + shuffleExcessLeak Q τ X := by
  rw [shuffleExcessLeak_eq, shuffleExcessLeak_eq, ← mixPull_mixPull, Lin.Map.image_comp]; exact excess_image_mixPull_le_add_leak ..

theorem leak_const_eq_zero (e : κ' → κ) : shuffleExcessLeak Q (fun _ => e) X = 0 := by
  rw [shuffleExcessLeak_eq, mixPull_const, excess_eq_zero₂, Lin.Map.image_ofMat, map_le_iff]; intro x; simp +contextual

theorem shuffleExcessLeak_le (σ : α → κ' → κ) {τ : α → ν' → ν} (e : ν' → μ × κ') (f : μ × κ → ν) (h : ∀ a x, τ a x = f ((e x).1, σ a (e x).2)) :
    shuffleExcessLeak Q τ X ≤ Nat.card μ * shuffleExcessLeak Q σ X := by
  let ρ a (p : μ × κ') := (p.1, σ a p.2)
  have a := leak_comp_le_add Q X (fun _ => f) fun a x => ρ a (e x)
  have b := leak_comp_le_add Q X ρ fun _ => e
  have c : shuffleExcessLeak Q ρ X = Nat.card μ * shuffleExcessLeak Q σ X := by
    have p {κ : Type} [Finite κ] : X.pow (μ × κ) = (X.pow κ).right μ := by ext; simp
    have : mixPull Q ρ = (mixPull Q σ).right μ := by ext; simp [mixPull_apply, ρ]
    have i (Y Z : L.Sub κ') : Y.right μ ⊓ Z.right μ = (Y ⊓ Z).right μ := by ext; simp [forall_and]
    simp only [shuffleExcessLeak_eq, this, p, Lin.Map.image_right, excess_eq_rank_sub_rank_inf₂, i, rk_right, mul_sub]
  rw [leak_const_eq_zero] at a b; rw [funext₂ h]; linarith

theorem shuffleExcessLeak_map (f : α → β) (σ : β → κ' → κ) : shuffleExcessLeak (Q.map f) σ X = shuffleExcessLeak Q (fun a => σ (f a)) X := by
  rw [shuffleExcessLeak, ← Q.mix_comp f fun _ => Class.relOfMat _]; rfl

theorem leak_mix_eq_sum (σ : α → κ' → κ) {P : Partition L β} {X : β → L.Sub Unit} (q : Q.In P.Off) (x : ∀ b, P.Off (X b)) :
    shuffleExcessLeak Q σ (P.mix X) = ∑ b, rk (P b) * shuffleExcessLeak Q σ (X b) := by
  have g : P.Off (Q.mix fun a => relOfMat (.pull (σ a))) := q.mix fun _ => Class.relOfMat _
  unfold shuffleExcessLeak
  rw [← P.excess_mix₂ (fun b => Class.relImage _ g (Class.pow _ (x b))) fun b => Class.pow _ (x b),
    P.mix_relImage (fun _ => g) fun b => Class.pow _ (x b), P.mix_const g, P.mix_pow, P.mix_pow]

variable {I : Type} [Finite I] (π : α → Perm I)

variable (μ) in
abbrev shuffledLeakRankExcess : ℝ := shuffleExcessLeak Q (fun a (c : I → μ) => c ∘ π a) X

theorem mixPull_symm_comp_mixPull : (mixPull Q fun a (c : I → μ) => c ∘ (π a).symm).comp (mixPull Q fun a c => c ∘ π a) = 1 := by
  ext; simp [mixPull_mixPull, mixPull_apply, Function.comp_def, sum_proj_apply]

theorem rk_shuffle (Y) : rk ((mixPull Q fun a (c : I → μ) => c ∘ π a).image Y) = rk Y :=
  Lin.Map.rk_image_eq _ _ (Function.LeftInverse.injective (g := mixPull Q fun a c => c ∘ (π a).symm) (DFunLike.congr_fun (mixPull_symm_comp_mixPull Q π)))

theorem shuffledLeakRankExcess_symm : shuffledLeakRankExcess μ Q X (fun a => (π a).symm) ≤ shuffledLeakRankExcess μ Q X π := by
  have := (mixPull Q fun a (c : I → μ) => c ∘ (π a).symm).excess_image_le₄ (X.pow _) ((mixPull Q fun a (c : I → μ) => c ∘ π a).image (X.pow _))
  rwa [← Lin.Map.image_comp, mixPull_symm_comp_mixPull, Lin.Map.image_one, excess_swap₂ _ (X.pow _), rk_shuffle, add_sub_cancel_right, ← shuffleExcessLeak_eq, ← shuffleExcessLeak_eq] at this

theorem shuffled_eq (Q : Partition L (Perm (Fin R))) : shuffled Q X = 2 * shuffledLeakRankExcess Bool Q X id / 2 ^ R := by
  rw [shuffled, dist_eq_two_mul_excess, shuffle]; nth_rw 2 [← graph_mixPull]; erw [rk_shuffle Q id, add_sub_cancel_right]; rfl

theorem shuffledLeakRankExcess_le {b : ℕ} (card : Nat.card μ = 2 ^ b) : shuffledLeakRankExcess μ Q X π / Nat.card (I → μ) ≤ shuffledLeakRankExcess Bool Q X π / 2 ^ Nat.card I * b := by
  induction b generalizing μ with
  | zero =>
    have := (Nat.card_eq_one_iff_unique.1 card).1
    rw [shuffledLeakRankExcess, Subsingleton.elim (fun a (c : I → μ) => c ∘ π a) fun _ => id, leak_const_eq_zero]; simp
  | succ b ih =>
    obtain ⟨e⟩ : Nonempty (μ ≃ Fin (2 ^ b) × Bool) := Finite.card_eq.1 (by simp [card, pow_succ])
    have A := shuffleExcessLeak_le Q X (fun a (c : I → Bool) => c ∘ π a) (fun c : I → μ => (fun i => (e (c i)).1, fun i => (e (c i)).2))
      (fun p i => e.symm (p.1 i, p.2 i)) fun _ _ => rfl
    have B := shuffleExcessLeak_le Q X (fun a (c : I → Fin (2 ^ b)) => c ∘ π a) (fun c : I → μ => (fun i => (e (c i)).2, fun i => (e (c i)).1))
      (fun p i => e.symm (p.2 i, p.1 i)) fun _ _ => rfl
    have : shuffledLeakRankExcess μ Q X π ≤ _ := le_trans (by simp [shuffledLeakRankExcess, Function.comp_def]) ((leak_comp_le_add ..).trans (add_le_add A B))
    specialize ih (μ := Fin (2 ^ b)) (by simp)
    grw [this, Nat.cast_succ, mul_add, ← ih]
    simp only [Nat.card_fun, card, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin, shuffledLeakRankExcess]; push_cast
    apply le_of_eq; field_simp; ring

end LanglandsGroupTheory.Hard
