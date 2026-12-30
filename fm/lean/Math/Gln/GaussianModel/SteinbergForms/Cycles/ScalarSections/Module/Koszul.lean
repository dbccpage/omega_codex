import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.CohomologyDimension
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M N I : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N]

theorem cohomologyDim_split {d e p : Endo K M} {A B : ℤ → ComplexSubmodule K M} (a : IsComplex (d + e) A) (b : IsComplex (d + e) B) (pp : ∀ x, p (p x) = p x)
    (pd : ∀ x, p (d x) = d (p x)) (pe : ∀ x, p (e x) = 0) (ep : ∀ x, e (p x) = e x) (pa : ∀ {k x}, x ∈ A k → p x ∈ A k)
    (pb : ∀ {k x}, x ∈ B k → p x ∈ B k) (k) :
    hdim (d + e) A B k ≤ hdim d (fun k => A k ⊓ comap e (B (k + 1))) (fun k => B k ⊔ map e (A (k - 1))) k := by
  let Z := A k ⊓ comap e (B (k + 1)) ⊓ comap d (B (k + 1) ⊔ map e (A (k + 1 - 1)))
  let Y := B k ⊔ map (d + e) (A (k - 1))
  refine (quot_le_add _ Y (Y ⊔ map p Z)).trans (le_trans ((add_comm ..).trans_le (add_le_add ((quot_le inf_le_right le_rfl).trans (quot_map ..).le) ?_))
    (quot_add Z (C := comap p Y) fun f m => ?_).le)
  swap
  · obtain ⟨y, hy, m⟩ := mem_sup_map.1 m
    obtain ⟨x, -, m⟩ := mem_sup_map.1 m
    exact mem_comap.2 (mem_sup_map.2 ⟨p y, pa hy.1, by simpa [pd, pe, ep, sub_sub] using sub_mem (pb m) (by simpa using hy.2 : e y ∈ B k)⟩)
  refine quot_le_of_injective (1 - p) (fun f ⟨m, z⟩ => ⟨⟨⟨sub_mem m (pa m), by simp [ep]⟩, mem_comap.2 (mem_sup_map.2 ⟨-f, by simpa using m, ?_⟩)⟩,
    by simp [pp]⟩) fun f ⟨hf, z⟩ m => ?_
  · convert sub_mem (mem_comap.1 z) (pb z) using 1; simp [pd, pe]; abel
  obtain ⟨y, hy, m⟩ := mem_sup_map.1 m
  obtain ⟨x, hx, m⟩ := mem_sup_map.1 m
  have c : f - p (f - (d + e) x) - (d + e) (p x + (y - p y)) ∈ B k := by convert sub_mem m (pb m) using 1; simp [pd, pe, ep, pp]; abel
  have u : (d + e) (p (f - (d + e) x)) ∈ B (k + 1) := by simpa only [map_sub (d + e), a.sq, sub_zero, sub_sub_cancel] using sub_mem (mem_comap.1 z) (b.mem c)
  have v : d (p (f - (d + e) x)) ∈ B (k + 1) := by simpa [pd, pe, pp] using pb u
  exact mem_sup_map.2 ⟨p (f - (d + e) x), ⟨⟨pa (sub_mem hf (a.pred hx)), (Submodule.add_mem_iff_right _ v).1 u⟩, mem_sup_left v⟩,
    mem_sup_map.2 ⟨_, add_mem (pa hx) (sub_mem hy.1 (pa hy.1)), by rwa [pp]⟩⟩

variable [LinearOrder I] {y : I → Endo K M} {y' : I → Endo K N} {A B C : Finset I → ComplexSubmodule K M} {A' B' : Finset I → ComplexSubmodule K N}

def cubeCohomologyDim (y : I → Endo K M) (A B : Finset I → ComplexSubmodule K M) : ℤ → ℝ≥0∞ := hdim (kosMap y) (fun _ => pi .univ A) fun k => pi {s | #s = k} B

structure IsCube (y : I → Endo K M) (A : Finset I → ComplexSubmodule K M) : Prop where
  comm (i j) : Commute (y i) (y j)
  mem {s i x} : i ∉ s → x ∈ A s → y i x ∈ A (insert i s)

namespace IsCube

variable (a : IsCube y A)
include a

theorem erase {s : Finset I} {i x} (m : i ∈ s) (h : x ∈ A (s.erase i)) : y i x ∈ A s := Finset.insert_erase m ▸ a.mem (by simp) h

theorem top : IsComplex (kosMap y) fun _ => pi .univ A := ⟨kos_kos a.comm, fun m _ _ => kos_mem fun _ k => a.erase k (m _ trivial)⟩

theorem bot : IsComplex (kosMap y) fun k => pi {s | #s = k} A :=
  ⟨kos_kos a.comm, fun m _ e => kos_mem fun _ k => a.erase k (m _ (by have := Finset.card_erase_add_one k; simp only [Set.mem_ofPred_eq] at e ⊢; omega))⟩

theorem inf (b : IsCube y B) : IsCube y (A ⊓ B) := ⟨a.comm, fun n m => ⟨a.mem n m.1, b.mem n m.2⟩⟩

end IsCube

theorem pi_inf {ι : Type} (s : Set ι) (A C : ι → ComplexSubmodule K M) (B) (l : pi s ⊥ ≤ B) : IsIso .id (pi .univ (A ⊓ C)) B (pi .univ A ⊓ pi s C) B := by
  classical
  refine ⟨fun m => ⟨fun i _ => (m i trivial).1, fun i _ => (m i trivial).2⟩, fun _ => .rfl, fun f m => ⟨s.indicator f, fun i _ => ?_, l fun i k => by simp [k]⟩⟩
  rw [Set.indicator]; split; exacts [⟨m.1 i trivial, m.2 i ‹_›⟩, zero_mem _]

theorem cubeCohomDim_inf_eq_koszul (a : IsCube y A) (b : IsCube y B) (c : IsCube y C) (k) :
    cubeCohomologyDim y (A ⊓ C) B k = hdim (kosMap y) ((fun _ => pi .univ A) ⊓ fun k => pi {s | #s = k} C) (fun k => pi {s | #s = k} B) k :=
  cohomologyDim_congr (a.inf c).top b.bot (fun _ => pi_inf _ _ _ _ (pi_mono fun _ _ => bot_le)) (by simp) k

theorem cubeCohomDim_exact_inequalities (a : IsCube y A) (b : IsCube y B) (c : IsCube y C) (l : B ≤ C) (k) : cubeCohomologyDim y A B k ≤ cubeCohomologyDim y A C k + cubeCohomologyDim y (A ⊓ C) B k ∧
    cubeCohomologyDim y (A ⊓ C) B k ≤ cubeCohomologyDim y A B k + cubeCohomologyDim y A C (k - 1) ∧ cubeCohomologyDim y A C k ≤ cubeCohomologyDim y A B k + cubeCohomologyDim y (A ⊓ C) B (k + 1) := by
  have l (k : ℤ) : pi {s | #s = k} B ≤ pi {s | #s = k} C := pi_mono fun _ _ => l _
  simp only [cubeCohomDim_inf_eq_koszul a b c]
  exact ⟨cohomologyDim_middle a.top l k, cohomologyDim_left a.top l k, cohomologyDim_right a.top l k⟩

theorem IsIso.pi {ι : Type} {f} {A B : ι → ComplexSubmodule K M} {A' B' : ι → ComplexSubmodule K N} (h : ∀ i, IsIso (f i : M →ₗ[(Bop K)ᵐᵒᵖ] N) (A i) (B i) (A' i) (B' i)) (s) :
    IsIso (.piMap (φ := fun _ => M) (ψ := fun _ => N) f) (.pi .univ A) (.pi s B) (.pi .univ A') (.pi s B') :=
  ⟨fun m i k => (h i).mem (m i k), fun m => forall₂_congr fun i _ => (h i).mem_iff (m i trivial), fun v m => by
    choose x a b using fun i => (h i).onto _ (m i trivial)
    exact ⟨x, fun i _ => a i, fun i _ => b i⟩⟩

theorem cubeCohomDim_congr (a : IsCube y A) (b : IsCube y' B') {f : Finset I → _} (h : ∀ s, IsIso (f s) (A s) (B s) (A' s) (B' s))
    (e : ∀ s, ∀ i ∉ s, ∀ x ∈ A s, y' i (f s x) - f (insert i s) (y i x) ∈ B' (insert i s)) (k) : cubeCohomologyDim y A B k = cubeCohomologyDim y' A' B' k :=
  cohomologyDim_congr a.top b.bot (fun _ => .pi h _) (fun _ x m s _ => by
    change kos y' (fun s => f s (x s)) s - f s (kos y x s) ∈ B' s
    simp only [kos, map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub]
    exact sum_mem fun i k => zsmul_mem (by simpa only [Finset.insert_erase k] using e (s.erase i) i (by simp) _ (m _ trivial)) _) k

theorem kos_single (i : I) (u : Endo K M) (f s) :
    kos (Pi.single i u) f s = if i ∈ s then (-1 : ℤ) ^ #(s.filter (· < i)) • u (f (s.erase i)) else 0 := by
  rw [kos, ← Finset.sum_ite_eq' s i fun i => (-1 : ℤ) ^ #(s.filter (· < i)) • u (f (s.erase i))]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

@[simp] theorem sign_mem {A : ComplexSubmodule K M} {n : ℕ} {x} : (-1 : ℤ) ^ n • x ∈ A ↔ x ∈ A := by obtain h | h := neg_one_pow_eq_or ℤ n <;> simp [h]

variable (y A B) in
def splitTop (i : I) (s : Finset I) : ComplexSubmodule K M := if i ∈ s then A s else A s ⊓ comap (y i) (B (insert i s))

variable (y A B) in
def splitBot (i : I) (s : Finset I) : ComplexSubmodule K M := if i ∈ s then B s ⊔ map (y i) (A (s.erase i)) else B s

theorem IsCube.split (a : IsCube y A) (b : IsCube y B) (i) : IsCube (update y i 0) (splitTop y A B i) ∧ IsCube (update y i 0) (splitBot y A B i) := by
  have c (j l) : Commute (update y i 0 j) (update y i 0 l) := by simp only [update_apply]; split_ifs <;> simp [a.comm]
  have e (j x) : y i (y j x) = y j (y i x) := LinearMap.congr_fun (a.comm i j) x
  constructor <;> refine ⟨c, fun {s j x} n m => ?_⟩ <;> obtain rfl | ne := eq_or_ne j i <;> try (simp; done)
  all_goals
    simp only [update_of_ne ne, splitTop, splitBot, Finset.mem_insert, ne.symm, false_or] at m ⊢
    split_ifs at m ⊢
  · exact a.mem n m
  · exact ⟨a.mem n m.1, mem_comap.2 (by rw [e, Finset.insert_comm]; exact b.mem (by simp [n, ne]) m.2)⟩
  · obtain ⟨z, p, q⟩ := mem_sup_map.1 m
    exact mem_sup_map.2 ⟨y j z, Finset.erase_insert_of_ne ne ▸ a.mem (by simp [n]) p, by rw [e, ← map_sub]; exact b.mem n q⟩
  · exact b.mem n m

theorem cubeCohomDim_le_split (a : IsCube y A) (b : IsCube y B) (i k) : cubeCohomologyDim y A B k ≤ cubeCohomologyDim (update y i 0) (splitTop y A B i) (splitBot y A B i) k := by
  have e : kosMap y = kosMap (update y i 0) + kosMap (Pi.single i (y i)) := LinearMap.ext fun f => funext fun s => by
    simp only [LinearMap.add_apply, kosMap_apply, Pi.add_apply, kos, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
  let p : Endo K (Finset I → M) := .piMap fun s => if i ∈ s then 0 else .id
  have hp (f) : p f = fun s => if i ∈ s then 0 else f s := by ext s; by_cases h : i ∈ s <;> simp [p, h]
  have mem {t} {A : Finset I → ComplexSubmodule K M} {f} (m : f ∈ pi t A) : p f ∈ pi t A := fun s k => by rw [hp]; dsimp; split; exacts [zero_mem _, m s k]
  have bot (k : ℤ) : pi {s | #s = k} B ⊔ map (kosMap (Pi.single i (y i))) (pi .univ A) = pi {s | #s = k} (splitBot y A B i) := by
    ext f
    simp only [mem_sup_map, mem_pi, Pi.sub_apply, kosMap_apply, kos_single]
    refine ⟨fun ⟨x, m, h⟩ s e => ?_, fun h => ?_⟩
    · have h := h s e
      unfold splitBot; split_ifs at h ⊢
      exacts [mem_sup_map.2 ⟨_, zsmul_mem (m _ trivial) _, by rwa [map_zsmul]⟩, by simpa using h]
    have ex (s : Finset I) : ∃ x ∈ A s, i ∉ s → #(insert i s) = k → f (insert i s) - y i x ∈ B (insert i s) := by
      by_cases c : i ∉ s ∧ #(insert i s) = k
      · have := h _ c.2
        rw [splitBot, ite_eq_left (by simp), Finset.erase_insert c.1, mem_sup_map] at this; grind
      · exact ⟨0, zero_mem _, by tauto⟩
    choose x m z using ex
    refine ⟨fun s => (-1 : ℤ) ^ #((insert i s).filter (· < i)) • x s, fun s _ => zsmul_mem (m s) _, fun s e => ?_⟩
    split <;> rename_i c
    · simpa [Finset.insert_erase c, smul_smul, ← mul_pow, e.out] using z (s.erase i)
    · simpa [splitBot, c] using h s e
  rw [cubeCohomologyDim, e]
  refine (cohomologyDim_split (p := p) (e ▸ a.top) (e ▸ b.bot) (by simp +contextual [hp]) (fun f => funext fun s => ?_)
    (by simp +contextual [hp, kos_single, funext_iff]) (by simp [hp, kos_single, funext_iff]) mem mem k).trans ?_
  · simp only [hp, kosMap_apply, kos]
    split <;> rename_i h
    · exact (Finset.sum_eq_zero fun j _ => by obtain rfl | n := eq_or_ne i j <;> simp [*]).symm
    · simp [h]
  simp only [bot]
  refine ge_of_eq (cohomologyDim_congr (f := .id) (A' := fun k => pi .univ A ⊓ comap (kosMap (Pi.single i (y i))) (pi {s | #s = k + 1} B))
    (a.split b i).1.top (a.split b i).2.bot (fun k => ⟨fun {f} m => ⟨fun s _ => ?_, fun s _ => ?_⟩, fun _ => .rfl,
    fun f m => ⟨fun s => if #s = k then f s else 0, fun s _ => ?_, fun s e => by simp [e.out]⟩⟩) (by simp) k)
  · have := m s trivial; simp only [splitTop] at this; split at this; exacts [this, this.1]
  · by_cases h : i ∈ s
    · have := m (s.erase i) trivial; simp_all [splitTop, kos_single]
    · simp [kos_single, h]
  · dsimp only; split
    swap; exact zero_mem _
    unfold splitTop; split
    exacts [m.1 s trivial, ⟨m.1 s trivial, by simpa [kos_single, *] using m.2 (insert i s)⟩]

variable [Fintype I]

theorem quot_pi_le {ι : Type} (s : Finset ι) (A B : ι → ComplexSubmodule K M) : quot (pi .univ A) (pi s B) ≤ ∑ i ∈ s, quot (A i) (B i) := by
  rw [← Finset.sum_coe_sort, ← quot_pi]
  exact quot_le_of_injective (.funLeft _ _ Subtype.val) (fun _ m _ _ => m _ trivial) fun _ _ m i k => m ⟨i, k⟩ trivial

theorem cubeCohomDim_le_sum_quot (y) (A B : Finset I → ComplexSubmodule K M) (k) : cubeCohomologyDim y A B k ≤ ∑ s with #s = k, quot (A s) (B s) :=
  (quot_mono inf_le_left (le_sup_of_le_left (by simp))).trans (quot_pi_le ..)

end SteinbergForms.Scalar
