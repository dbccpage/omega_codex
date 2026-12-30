import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Vanishing
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Ideals.SchwarzLemma
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.ConditionCount

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Stair Finset SubsystemClass
variable {A : Multi} {n : ℕ} [NeZero n] {α : Type} {u : ℕ → ℕ} {R : ℕ}

namespace Factor₃
variable {K : Fin n → Ground} {O : ∀ j, Origin₃ (K j)} {z : ∀ j, α → Centre (K j) (A.ground j)} {B : Ball} {l : α → ℕ} {C k m q : ℕ}
  {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {M c ε : ℝ} {S : Fin n → Set Site} (Φ : ∀ j, Factor₃ (O j) (z j) B l R u (lam j) M C k m (S j))

variable (d : Pairwise fun i j => Disjoint (S i) (S j)) (small : ∀ j, (O j).Small B) (top : Tendsto u 𝒩 atTop) (e : Fin q → α) (s : Fin q → Finset (Fin n)) (a : Fin q)
  {I : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)} (pos : 0 < l (e a)) (ideal : IsIdeal (A.scaled u n) I)
  (has : Contains u R I (fun j t i => (O j).ham (z j (e a)) (rung B R t) (l (e a) * u i)) (s a))
include d small top pos ideal has

theorem localShare_before : localShare (A.scaled u n) I (fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i)) ≤ 0 := by
  refine (localShare_stair (F := fun j t i => flag (fun j => (Φ j).N i) (fun j => (Φ j).J i) (fun j t => (Φ j).Z (e a) t i) (s a) j t) (D := fun j => (Φ j).A) d
    (fun j t i => On.mono (flag_cases (P := fun X => On _ X) ((Φ j).on_N i) ((Φ j).on_J i) ((Φ j).on_Z _ · i) t) Set.sdiff_subset) (fun j i => ((Φ j).on_source i).2.1)
    ideal has (NS.le_norm _) le_rfl (fun j t => ?_) (fun j m t h => ?_) (fun j m t => ?_)
    ((const_vanishing Φ e s).mono fun _ h => ⟨h, inf_le_right.trans (inf_le (mem_univ a))⟩)).trans_eq (by simp)
  · exact isPart_of_le (rational_before Φ j) ((fine Φ).mono fun i h => flag_cases (P := fun X => (A.S j).V.const X) (h.N j) (h.J j) (h.Z j _) t)
      fun i => flag_cases (P := (· ≤ (Φ j).N i)) le_rfl ((Φ j).J_le i) ((Φ j).Z_le _ · i) t
  · have b := (small j).mono (le_ballAtStep_of_le h)
    exact ⟨isIdeal_hamming b _ top pos, by simpa [flag, m] using localShare_le_of_error₃ b _ top pos ((Φ j).based _ t) ((Φ j).vanishes (e a) t h)⟩
  · simp only [flag, m, ite_false]; rw [limShare_eq (Φ j).null, zero_mul]

theorem localShare_after (div : divisor (A.scaled u n) I ≤ c • NS.H _) (c0 : 0 ≤ c) (lo : 1 / k * c ≤ ε)
    (hi : ∀ j, ∀ t ≤ R, l (e a) * √(1 / k * (O j).weight (rung B R t)) ≤ ε) :
    localShare (A.scaled u n) I (fun i => subsystemClassMk (valueIntersection Φ i ⊓ vanishing Φ e s i) (valueIntersection Φ i ⊓ source Φ i) (jets Φ i)) ≤ ((R + 2) ^ n * (n * ε)) • NS.H _ := by
  have eq (i) (X : Fin n → (Fun A.k).Sub Unit) : valueIntersection Φ i ⊓ univ.inf (fun j => Fun.value A.k j (X j)) = univ.inf fun j => Fun.value A.k j ((Φ j).Q i ⊓ X j) := by
    rw [valueIntersection, ← inf_inf]; simp [Pi.inf_def]
  simp only [source, eq]
  refine localShare_stair (F := fun j t i => (Φ j).Q i ⊓ flag (fun j => (Φ j).N i) (fun j => (Φ j).J i) (fun j t => (Φ j).Z (e a) t i) (s a) j t) (D := fun j => (Φ j).A') d
    (fun j t i => Class.inf _ ((Φ j).on_source i).2.2 (On.mono (flag_cases (P := fun X => On _ X) ((Φ j).on_N i) ((Φ j).on_J i) ((Φ j).on_Z _ · i) t) Set.sdiff_subset))
    (fun j => (Φ j).on_A') ideal has div (le_trans (by positivity) lo) (fun j t => ?_) (fun j m t h => ?_) (fun j m t => ?_)
    ((const_vanishing Φ e s).mono fun i h => ⟨Class.inf _ (const_valueIntersection Φ i) h, (inf_le_inf_left _ (inf_le_right.trans (inf_le (mem_univ a)))).trans_eq ?_⟩)
  · exact isPart_of_le (rational_after Φ j) ((fine Φ).mono fun i h => Class.inf _ ((Φ j).const_Q i) (flag_cases (P := fun X => (A.S j).V.const X) (h.N j) (h.J j) (h.Z j _) t))
      fun i => inf_le_inf_left _ (flag_cases (P := (· ≤ (Φ j).N i)) le_rfl ((Φ j).J_le i) ((Φ j).Z_le _ · i) t)
  · have b := (small j).mono (le_ballAtStep_of_le h)
    simp only [flag, m, ite_true]
    exact ⟨isIdeal_hamming b _ top pos, (localShare_le_of_error₃ b _ top pos ((Φ j).based' _ t) ((Φ j).vanishes' (e a) t h)).mono (hi j t h)⟩
  · simp only [flag, m, ite_false]
    refine le_trans (mul_le_mul_of_nonneg_right (le_of_tendsto (IsPart.tendsto ?_) (Φ j).null') c0) lo
    exact isPart_of_le (rational_after Φ j) ((Φ j).const_J.mono fun i h => Class.inf _ ((Φ j).const_Q i) h) fun i => inf_le_inf_left _ ((Φ j).J_le i)
  · rw [stair, inf_finsetSup (T := ⋃ j, (Φ j).probe i) (Y := valueIntersection Φ i) (Z := fun t : Fin n → ℕ => univ.inf fun j => flags Φ (e a) (s a) i j (t j))
      (Class.finsetInf _ fun j _ => SitedFieldEmbedding.on _ (On.mono ((Φ j).on_Q i) (Set.subset_iUnion (fun j => (Φ j).probe i) j)))
      fun t => Class.finsetInf _ fun j _ => On.mono (on_flags Φ _ _ i j (t j)) ?_]
    · exact sup_congr rfl fun _ _ => eq ..
    rintro x m ⟨_, ⟨j', rfl⟩, p⟩
    obtain rfl | ne := eq_or_ne j j'
    exacts [m.2 p, Set.disjoint_left.1 (d ne) m.1 ((Φ j').testSites_subset i p)]

end Factor₃
end RankTwoForms.Hybrid
