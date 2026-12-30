import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedRing.Descent
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedRing.Generation

namespace SteinbergRankThree.Picard.Slices
open Finset MvPolynomial

variable {κ ι S S' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing S] [CommRing S']

theorem HasPair.descend {sec : (κ → ℕ) → AddSubgroup S} {sec' : (κ → ℕ) → AddSubgroup S'} [SetLike.GradedMonoid sec] {n : κ → ℕ}
    {x : ∀ j, Fin (n j) → S} {ϖ D η r Z} (h : HasPair sec x ϖ D η r Z) (φ : Onto sec sec') (m : ∀ j c, x j c ∈ sec (Pi.single j 1)) (o : ϖ ∈ sec 0)
    (k : ∀ E : Graded sec D, (∀ z ∈ Z, E.Kills z.1 z.2) → ∀ d, ∀ s ∈ sec d, φ.map d s = 0 → E.Kills d s) :
    HasPair sec' (fun j c => φ.map (Pi.single j 1) (x j c)) (φ.map 0 ϖ) D η r := by
  obtain ⟨E, A, B, l, e, ⟨M, t⟩, z, u, p, a, b, ranks⟩ := h
  obtain ⟨F, f, whole, mono, kills, v, q, size, reg⟩ := φ.exists_descent E (k E z)
  refine ⟨F, f A, f B, mono A B l, fun j => ?_, ⟨M, ?_⟩, by simp, v * u, by positivity, fun j => mul_assoc v u η ▸ reg A (m j) (a j),
    fun j => mul_assoc v u η ▸ reg B (m j) (b j), fun c l => ?_⟩
  · simpa only [whole, mul_zero] using reg E.whole (m j) (e j)
  · rw [← φ.map_pow o, smul_zero]
    exact kills _ _ (by simpa using SetLike.pow_mem_graded M o) t
  · rw [size A c l, size B c l, mul_assoc, ← ranks c l]; unfold Graded.rank; ring

def combinations (x : ι → S) (A : AddSubgroup S) : AddSubgroup S := (AddSubgroup.pi .univ fun _ => A).map (.mk' (x ⬝ᵥ ·) (dotProduct_add x))

theorem mem_combinations {x : ι → S} {A s} : s ∈ combinations x A ↔ ∃ t : ι → S, (∀ c, t c ∈ A) ∧ s = ∑ c, x c * t c := by
  simp [combinations, AddSubgroup.mem_pi, dotProduct, eq_comm]

theorem mul_mem_combinations (x : ι → S) {A t} (m : t ∈ A) (c) : x c * t ∈ combinations x A := by
  classical exact mem_combinations.2 ⟨fun i => if i = c then t else 0, fun i => by by_cases e : i = c <;> simp [e, m], by simp⟩

namespace Nets

variable {N : Nets κ S}

instance (X : N.Cover) : SetLike.GradedMonoid X.sec := { one_mem := X.one_mem, mul_mem := fun _ _ _ _ => X.mul_mem }

omit [Fintype κ] in
theorem Cover.prod_map_pencil (X : N.Cover) {sec : (X.ι → ℕ) → AddSubgroup S'} (φ : Onto X.sec sec) (μ : X.ι × Fin 2 →₀ ℕ) :
    ∏ v, φ.map (Pi.single v.1 1) (X.pencil v.1 v.2) ^ μ v = φ.map (pencilDegree μ) (monomial μ 1) := by
  have m (μ) : monomial μ 1 ∈ X.sec (pencilDegree μ) := X.monomial_mem (a := 0) (by simp) N.one_mem
  induction μ using Finsupp.induction_linear with
  | zero => simpa using φ.map_one.symm
  | add μ ν a b =>
    simp only [Finsupp.add_apply, pow_add, prod_mul_distrib, a, b, ← φ.map_mul (m μ) (m ν), monomial_mul_monomial, mul_one, pencilDegree_add]
  | single v n =>
    rw [Fintype.prod_eq_single v fun u e => by simp [e], Finsupp.single_eq_same, ← φ.map_pow (X.pencil_mem v.1 v.2), pencil, X_pow_eq_monomial,
      pencilDegree_single, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem Cover.exists_pencils (X : N.Cover) : ∃ (S' : Type) (_ : CommRing S') (R : Pencils X.ι S'), Nonempty (N.Hom R X.π) ∧
    ∀ W η r, HasPair X.sec X.pencil (.C N.ϖ) W η r X.equations → HasPair R.sec R.x R.ϖ W η r := by
  obtain ⟨S', _, sec, φ, z⟩ := exists_onto X.sec X.equations
  have o : C N.ϖ ∈ X.sec 0 := X.C_mem (a := 0) N.ϖ_mem
  have solves (k G) : X.Solves k (φ.comap k G) := fun c e q t m => φ.mul_mem_comap (X.w_mem c) m q <| by
    rw [(z _ _ (X.w_mem c)).2 fun _ _ h => h _ ⟨c, rfl⟩, zero_mul]; exact zero_mem _
  let x (i c) := φ.map (Pi.single i 1) (X.pencil i c)
  refine ⟨S', inferInstance, ⟨sec, φ.map_one ▸ φ.mem X.one_mem, fun i j => ?_, φ.map 0 (C N.ϖ), φ.mem o, x, fun i c => φ.mem (X.pencil_mem i c), ?_⟩,
    ⟨fun a s => φ.map (a ∘ X.π) (C s), fun m => φ.mem (X.C_mem m), φ.map_one, fun m n => ?_, fun m n => ?_, rfl, fun j => ⟨X.ρ, fun μ e => ?_⟩⟩,
    fun W η r h => h.descend φ X.pencil_mem o fun E k d s m e => (z d s m).1 e W E k⟩
  · obtain ⟨⟨s, m, rfl⟩, t, n, rfl⟩ := And.intro (φ.mem_iff.1 i) (φ.mem_iff.1 j)
    exact φ.map_mul m n ▸ φ.mem (X.mul_mem m n)
  · filter_upwards [X.sec_le_of_solves] with a h i s n
    obtain ⟨s, m, rfl⟩ := φ.mem_iff.1 n
    obtain ⟨_, u, _, ⟨r, v, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 (h i _
      (solves _ (combinations (x i) (sec a) ⊔ (sec (a + Pi.single i 1)).map (.mulLeft (φ.map 0 (C N.ϖ)))))
      (fun c t m => φ.mul_mem_comap (X.pencil_mem i c) m (add_comm ..) (AddSubgroup.mem_sup_left (mul_mem_combinations (x i) (φ.mem m) c)))
      (fun r m => φ.mul_mem_comap o m (zero_add _) (AddSubgroup.mem_sup_right ⟨_, φ.mem m, rfl⟩)) m).2
    obtain ⟨t, k, rfl⟩ := mem_combinations.1 u
    exact ⟨t, k, r, v, e.symm⟩
  · rw [C_add]; exact φ.map_add (X.C_mem m) (X.C_mem n)
  · rw [C_mul]; exact φ.map_mul (X.C_mem m) (X.C_mem n)
  · rw [← mem_combinations]
    simp only [x, X.prod_map_pencil]
    refine ((solves _ _).reduce (j := j) (m := 0) (μ := μ) (by simp) N.one_mem (fun i q => by simp [e, q]) fun c ν d => ?_).2
    rw [← C_mul_monomial]
    have m : monomial ν 1 ∈ X.sec X.ρ := X.monomial_mem (a := 0) (by simpa [e, add_comm] using d) N.one_mem
    exact φ.mul_mem_comap (X.C_mem (N.x_mem j c)) m (by rw [e, add_comm])
      (mul_mem_combinations (fun c => φ.map (Pi.single j 1 ∘ X.π) (C (N.x j c))) (φ.mem m) c)

end Nets

end SteinbergRankThree.Picard.Slices
