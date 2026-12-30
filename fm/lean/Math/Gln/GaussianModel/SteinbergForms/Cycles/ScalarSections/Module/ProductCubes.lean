import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.Koszul

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M N I : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N] [LinearOrder I]
  (ρ : I → ℕ) (x : I → ℕ → Endo K M) (A B : Finset I → ComplexSubmodule K M)

def box (s : Finset I) : Set (I → ℕ) := {a | ∀ i, a i < if i ∈ s then 1 else ρ i}

def arrow (i : I) : Endo K ((I → ℕ) → M) := .pi fun a => ∑ c ∈ .range (ρ i), x i c ∘ₗ .proj (update a i c)

@[simp] theorem arrow_apply (i f a) : arrow ρ x i f a = ∑ c ∈ .range (ρ i), x i c (f (update a i c)) := by simp [arrow]

def multiCubeCohomologyDim : ℤ → ℝ≥0∞ := cubeCohomologyDim (arrow ρ x) (fun s => pi .univ fun _ => A s) fun s => pi (box ρ s) fun _ => B s

structure Stable : Prop where
  comm (i c j d) : i ≠ j → Commute (x i c) (x j d)
  mem {s i v} (c) : i ∉ s → v ∈ A s → x i c v ∈ A (insert i s)

variable {ρ x A B} {C : Finset I → ComplexSubmodule K M} {x' : I → ℕ → Endo K N} {A' B' : Finset I → ComplexSubmodule K N} {f : Finset I → M →ₗ[(Bop K)ᵐᵒᵖ] N}

namespace Stable

variable (a : Stable x A)
include a

theorem top (ρ) : IsCube (arrow ρ x) fun s => pi .univ fun _ => A s := by
  refine ⟨fun i j => ?_, fun n m _ _ => arrow_apply ρ x .. ▸ sum_mem fun c _ => a.mem c n (m _ trivial)⟩
  obtain rfl | n := eq_or_ne i j
  · rfl
  refine LinearMap.ext fun f => funext fun _ => ?_
  simp only [Module.End.mul_apply, arrow_apply, map_sum, update_comm n]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => LinearMap.congr_fun (a.comm _ _ _ _ n) _)

theorem bot (ρ) : IsCube (arrow ρ x) fun s => pi (box ρ s) fun _ => A s :=
  ⟨(a.top ρ).comm, fun n m _ k => arrow_apply ρ x .. ▸ sum_mem fun c l => a.mem c n (m _ fun j => by have := k j; grind)⟩

theorem inf (b : Stable x B) : Stable x (A ⊓ B) := ⟨a.comm, fun c n m => ⟨a.mem c n m.1, b.mem c n m.2⟩⟩

theorem sup (b : Stable x B) : Stable x (A ⊔ B) := ⟨a.comm, fun c n m => by
  obtain ⟨u, p, v, q, rfl⟩ := mem_sup.1 m
  exact map_add (x _ c) .. ▸ add_mem_sup (a.mem c n p) (b.mem c n q)⟩

end Stable

variable (ρ) in
theorem multiCubeCohomologyDim_exact (a : Stable x A) (b : Stable x B) (c : Stable x C) (l : B ≤ C) (k) : multiCubeCohomologyDim ρ x A B k ≤ multiCubeCohomologyDim ρ x A C k + multiCubeCohomologyDim ρ x (A ⊓ C) B k ∧
    multiCubeCohomologyDim ρ x (A ⊓ C) B k ≤ multiCubeCohomologyDim ρ x A B k + multiCubeCohomologyDim ρ x A C (k - 1) ∧ multiCubeCohomologyDim ρ x A C k ≤ multiCubeCohomologyDim ρ x A B k + multiCubeCohomologyDim ρ x (A ⊓ C) B (k + 1) := by
  have e (k) : multiCubeCohomologyDim ρ x (A ⊓ C) B k = _ := cubeCohomDim_congr ((a.inf c).top ρ) (b.bot ρ)
    (fun s => pi_inf (box ρ s) (fun _ => A s) (fun _ => C s) _ (pi_mono fun _ _ => bot_le)) (by simp) k
  simp only [e]
  exact cubeCohomDim_exact_inequalities (a.top ρ) (b.bot ρ) (c.bot ρ) (fun s => pi_mono fun _ _ => l s) k

theorem multiCubeCohomologyDim_congr (a : Stable x A) (b : Stable x' B') (h : ∀ s, IsIso (f s) (A s) (B s) (A' s) (B' s))
    (e : ∀ s c, ∀ i ∉ s, ∀ v ∈ A s, x' i c (f s v) - f (insert i s) (x i c v) ∈ B' (insert i s)) (k) : multiCubeCohomologyDim ρ x A B k = multiCubeCohomologyDim ρ x' A' B' k :=
  cubeCohomDim_congr (a.top ρ) (b.bot ρ) (fun s => .pi (fun _ => h s) _) (fun s i n v m a _ => by
    simpa using sum_mem (t := .range (ρ i)) fun c _ => e s c i n _ (m (update a i c) trivial)) k

theorem IsCube.stable {y : I → Endo K M} (a : IsCube y A) : Stable (fun i _ => y i) A := ⟨fun _ _ _ _ _ => a.comm .., fun _ => a.mem⟩

theorem multiCubeCohomologyDim_one {y : I → Endo K M} (a : IsCube y A) (b : IsCube y B) (k) : cubeCohomologyDim y A B k = multiCubeCohomologyDim 1 (fun i _ => y i) A B k :=
  cubeCohomDim_congr (f := fun _ => .pi fun _ => .id) a (b.stable.bot 1)
    (A' := fun s => pi .univ fun _ => A s) (fun s => ⟨fun m _ _ => m, fun _ => ⟨fun h => h 0 (by simp [box]), fun m _ _ => m⟩, fun f m => ⟨f 0, m _ trivial, fun a k => by
      simp [show a = 0 by simpa [box, funext_iff] using k]⟩⟩) (by simp) k

variable (x A B x' A' B' f) in
structure IsHom : Prop where
  (a : Stable x A) (b : Stable x B) (a' : Stable x' A') (b' : Stable x' B')
  mem {s v} : v ∈ A s → f s v ∈ A' s
  null {s v} : v ∈ A s → v ∈ B s → f s v ∈ B' s
  comm (s c) : ∀ i ∉ s, ∀ v ∈ A s, x' i c (f s v) - f (insert i s) (x i c v) ∈ B' (insert i s)

theorem IsHom.coker (h : IsHom x A B x' A' B' f) : Stable x' fun s => B' s ⊔ map (f s) (A s) := ⟨h.a'.comm, fun c n m => by
  obtain ⟨v, p, q⟩ := mem_sup_map.1 m
  exact mem_sup_map.2 ⟨_, h.a.mem c n p, by simpa using add_mem (h.b'.mem c n q) (h.comm _ c _ n _ p)⟩⟩

variable (ρ) in
theorem IsHom.exact (h : IsHom x A B x' A' B' f) (k) :
    letI Z := multiCubeCohomologyDim ρ x (fun s => A s ⊓ comap (f s) (B' s)) B; letI Q := multiCubeCohomologyDim ρ x' A' fun s => B' s ⊔ map (f s) (A s)
    multiCubeCohomologyDim ρ x A B k ≤ multiCubeCohomologyDim ρ x' A' B' k + Q (k - 1) + Z k ∧ multiCubeCohomologyDim ρ x' A' B' k ≤ Q k + multiCubeCohomologyDim ρ x A B k + Z (k + 1) ∧
      Q k ≤ multiCubeCohomologyDim ρ x' A' B' k + multiCubeCohomologyDim ρ x A B (k + 1) + Z (k + 1 + 1) := by
  have z : Stable x fun s => A s ⊓ comap (f s) (B' s) :=
    ⟨h.a.comm, fun c n m => ⟨h.a.mem c n m.1, (Submodule.sub_mem_iff_right _ (h.b'.mem c n m.2)).1 (h.comm _ c _ n _ m.1)⟩⟩
  have e : A ⊓ (B ⊔ fun s => A s ⊓ comap (f s) (B' s)) = fun s => A s ⊓ comap (f s) (B' s) := funext fun s =>
    (inf_sup_assoc_of_le (B s) inf_le_left).symm.trans (sup_of_le_right fun _ m => ⟨m.1, h.null m.1 m.2⟩)
  have u := multiCubeCohomologyDim_exact ρ h.a h.b (h.b.sup z) le_sup_left
  have v := multiCubeCohomologyDim_exact ρ h.a' h.b' h.coker fun _ => le_sup_left
  have w := multiCubeCohomologyDim_congr (ρ := ρ) (B := B ⊔ fun s => A s ⊓ comap (f s) (B' s)) (A' := A' ⊓ fun s => B' s ⊔ map (f s) (A s)) h.a h.b' (fun s =>
    ⟨fun m => ⟨h.mem m, mem_sup_right (mem_map_of_mem m)⟩, fun m => ⟨fun k => mem_sup_right ⟨m, k⟩, fun k => ((congrFun e s).le ⟨m, k⟩).2⟩,
      fun _ m => mem_sup_map.1 m.2⟩) h.comm
  simp only [e, w] at u
  exact ⟨by grw [(u k).1, (v k).2.1], by grw [(v k).1, (u k).2.2, add_assoc], by grw [(v k).2.2, (u _).2.2, ← add_assoc]⟩

theorem le_arrow {A B : ComplexSubmodule K M} {i} {s : Finset I} (m : i ∈ s) : (pi (box ρ s) fun _ => B ⊔ ⨆ c ∈ Finset.range (ρ i), map (x i c) A) ≤
    (pi (box ρ s) fun _ => B) ⊔ map (arrow ρ x i) (pi .univ fun _ => A) := fun f h => by
  have ex (a) : ∃ u : ℕ → M, (∀ c, u c ∈ A) ∧ (a ∈ box ρ s → f a - ∑ c ∈ .range (ρ i), x i c (u c) ∈ B) := by
    by_cases k : a ∈ box ρ s
    swap; exact ⟨0, by simp [k]⟩
    obtain ⟨b, hb, _, hv, e⟩ := mem_sup.1 (h a k)
    obtain ⟨v, rfl⟩ := (mem_iSup_finset_iff_exists_sum _ _).1 hv
    choose u p q using fun c => (v c).2
    exact ⟨u, p, fun _ => by simpa [← e, q]⟩
  choose u p q using ex
  refine mem_sup_map.2 ⟨fun a => u (update a i 0) (a i), fun _ _ => p .., fun a k => ?_⟩
  simpa [show update a i 0 = a by simpa [m, eq_comm] using k i] using q a k

theorem multiCubeCohomologyDim_pair (a : Stable x A) (b : Stable x B) {i} (two : ρ i = 2) (inj : ∀ s, i ∉ s → ∀ v ∈ A s, x i 0 v ∈ B (insert i s) → v ∈ B s) :
    letI Z s := if i ∈ s then A s else A s ⊓ comap (x i 1) (B (insert i s) ⊔ map (x i 0) (A s))
    letI Y s := if i ∈ s then B s ⊔ map (x i 0) (A (s.erase i)) ⊔ map (x i 1) (A (s.erase i)) else B s
    Stable (update x i 0) Z ∧ Stable (update x i 0) Y ∧ ∀ k, multiCubeCohomologyDim ρ x A B k ≤ multiCubeCohomologyDim (update ρ i 1) (update x i 0) Z Y k := by
  have c (j c l d) (n : j ≠ l) : Commute (update x i 0 j c) (update x i 0 l d) := by simp only [update_apply]; split_ifs <;> simp [a.comm _ _ _ _ n]
  refine ⟨⟨c, fun {s j v} c n m => ?_⟩, (and_iff_left_of_imp fun y k => ?main).2 ⟨c, fun {s j v} c n m => ?_⟩⟩
  case main =>
    classical
    let f (s) : Endo K ((I → ℕ) → M) := .pi fun a => if a ∈ box (update ρ i 1) s then .proj (update a i (if i ∈ s then 0 else 1)) else 0
    have hf {s a} (k : a ∈ box (update ρ i 1) s) (g) : f s g a = g (update a i (if i ∈ s then 0 else 1)) := by simp [f, k]
    have mem {s g} {Z : ComplexSubmodule K M} (h : ∀ a ∈ box (update ρ i 1) s, f s g a ∈ Z) : f s g ∈ pi .univ fun _ => Z := fun a _ => by
      by_cases k : a ∈ box (update ρ i 1) s
      exacts [h a k, by simp [f, k]]
    clear_value f
    refine (cubeCohomDim_le_split (a.top ρ) (b.bot ρ) i k).trans (cubeCohomDim_congr (f := f) ((a.top ρ).split (b.bot ρ) i).1 (y.bot _) (fun s => ?_)
      (fun s j n v _ a k => ?_) k).le
    swap
    · obtain rfl | ne := eq_or_ne j i
      · simp
      rw [Pi.sub_apply, hf k, arrow_apply, Finset.sum_congr rfl fun c l => congrArg _ (hf (fun t => by have := k t; grind) _)]
      simp [ne, ne.symm, update_comm ne]
    have zero {a} (k : a ∈ box (update ρ i 1) s) : update a i 0 = a := update_eq_self_iff.2 (Eq.symm (by simpa using k i))
    unfold splitTop splitBot; dsimp only; split_ifs with m
    · have same : box (update ρ i 1) s = box ρ s := Set.ext fun _ => forall_congr' fun j => by by_cases h : j = i <;> simp [h, m]
      have hf {a} (k : a ∈ box ρ s) (g) : f s g a = g a := by rw [hf (same ▸ k), ite_eq_left m, zero (same ▸ k)]
      rw [same]
      refine ⟨fun h => mem fun a k => hf (same ▸ k) _ ▸ h _ trivial, fun {f} _ => ⟨fun h => le_arrow m fun a k => ?_, fun h a k => ?_⟩,
        fun f h => ⟨f, h, fun a k => by simp [hf k]⟩⟩
      · rw [two, show Finset.range 2 = {0, 1} from rfl, Finset.iSup_insert, Finset.iSup_singleton, ← sup_assoc]; simpa [hf k] using h a k
      · obtain ⟨u, p, q⟩ := mem_sup_map.1 h
        exact mem_sup_map.2 ⟨_, p (update a i 1) trivial, mem_sup_map.2 ⟨_, p (update a i 0) trivial, by
          simpa [hf k, two, Finset.sum_range_succ_comm, sub_sub] using q a k⟩⟩
    have up {a} (k : a ∈ box (update ρ i 1) s) : update a i 1 ∈ box ρ s ∧ a ∈ box ρ (insert i s) := forall_and.1 fun j => by have := k j; grind
    have down {a} (k : a ∈ box ρ s) : update a i 0 ∈ box (update ρ i 1) s := fun j => by have := k j; grind
    have arr (g a) : arrow ρ x i g a = x i 1 (g (update a i 1)) + x i 0 (g (update a i 0)) := by simp [two, Finset.sum_range_succ_comm]
    have hf {a} (k : a ∈ box (update ρ i 1) s) (g) : f s g a = g (update a i 1) := by simp [hf k, m]
    refine ⟨fun {g} h => mem fun a k => hf k g ▸ ⟨h.1 _ trivial, mem_comap.2 (mem_sup_map.2 ⟨_, neg_mem (h.1 (update a i 0) trivial), ?_⟩)⟩,
      fun {g} h => ⟨fun z a k => ?_, fun z a k => hf k g ▸ z _ (up k).1⟩, fun z h => ?_⟩
    · rw [map_neg, sub_neg_eq_add, ← arr]; exact h.2 a (up k).2
    · have z := z _ (down k); have t := h.2 _ (up (down k)).2
      simp only [hf (down k), arr, update_idem, SetLike.mem_coe] at z t
      have t := inj s m _ (h.1 _ trivial) ((Submodule.add_mem_iff_right _ (b.mem 1 m z)).1 t)
      obtain e | e : a i = 0 ∨ a i = 1 := by have := k i; grind
      exacts [by rwa [← e, update_eq_self] at t, by rwa [← e, update_eq_self] at z]
    choose u p q using fun a => mem_sup_map.1 (h a trivial).2
    exact ⟨fun a => if a i = 0 then -u (update a i 0) else z (update a i 0), ⟨fun a _ => by dsimp; split; exacts [neg_mem (p _), (h _ trivial).1],
      fun a _ => by rw [arr]; simpa [sub_eq_add_neg] using q _⟩, fun a k => by simp [hf k, zero k]⟩
  all_goals
    obtain rfl | ne := eq_or_ne j i
    · simp
    have e (c d v) : x i c (x j d v) = x j d (x i c v) := LinearMap.congr_fun (a.comm _ _ _ _ ne.symm) v
    simp only [update_of_ne ne, Finset.mem_insert, ne.symm, false_or] at m ⊢
    split_ifs at m ⊢
  · exact a.mem c n m
  · obtain ⟨u, p, q⟩ := mem_sup_map.1 m.2
    exact ⟨a.mem c n m.1, mem_comap.2 (mem_sup_map.2 ⟨_, a.mem c n p, by rw [e, e, ← map_sub, Finset.insert_comm]; exact b.mem c (by simp [n, ne]) q⟩)⟩
  · simp only [mem_sup_map, Finset.erase_insert_of_ne ne] at m ⊢
    obtain ⟨u, p, w, q, r⟩ := m
    exact ⟨_, a.mem c (by simp [n]) p, _, a.mem c (by simp [n]) q, by rw [e, e, ← map_sub, ← map_sub]; exact b.mem c n r⟩
  · exact b.mem c n m

variable [Fintype I]

theorem quot_box_le (ρ : I → ℕ) (s) (A B : ComplexSubmodule K M) : quot (pi .univ fun _ => A) (pi (box ρ s) fun _ => B) ≤ (∏ i ∈ sᶜ, ρ i : ℕ) * quot A B := by
  convert quot_pi_le (Fintype.piFinset fun i => .range (if i ∈ s then 1 else ρ i)) (fun _ => A) fun _ => B
  · ext; simp [box]
  · simp [Finset.prod_ite, Finset.filter_not, Finset.compl_eq_univ_sdiff]

theorem multiCubeCohomologyDim_le (ρ x) (A B : Finset I → ComplexSubmodule K M) (k) : multiCubeCohomologyDim ρ x A B k ≤ ∑ s with #s = k, (∏ i ∈ sᶜ, ρ i : ℕ) * quot (A s) (B s) :=
  (cubeCohomDim_le_sum_quot ..).trans (Finset.sum_le_sum fun _ _ => quot_box_le ..)

theorem multiCubeCohomologyDim_eq_zero {k : ℤ} (h : ∀ s, #s = k → Almost (A s) (B s)) : multiCubeCohomologyDim ρ x A B k = 0 :=
  bot_unique ((multiCubeCohomologyDim_le ..).trans (Finset.sum_eq_zero fun s m => mul_eq_zero_of_right _ (h s (by simpa using m))).le)

theorem multiCubeCohomologyDim_of_neg {k : ℤ} (h : k < 0) : multiCubeCohomologyDim ρ x A B k = 0 := multiCubeCohomologyDim_eq_zero (by omega)

theorem multiCubeCohomologyDim_le_of_onto (a : Stable x A) (b : Stable x B) (i)
    (h : ∀ s, i ∈ s → Almost (A s) (B s ⊔ ⨆ c ∈ Finset.range (ρ i), map (x i c) (A (s.erase i)))) (k) :
    multiCubeCohomologyDim ρ x A B k ≤ ∑ s with #s = k ∧ i ∉ s, (∏ i ∈ sᶜ, ρ i : ℕ) * quot (A s) (B s) := by
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine (cubeCohomDim_le_split (a.top ρ) (b.bot ρ) i k).trans ((cubeCohomDim_le_sum_quot ..).trans (Finset.sum_le_sum fun s _ => ?_))
  unfold splitTop splitBot; split_ifs with m
  · refine (quot_mono le_rfl (le_arrow m)).trans ((quot_box_le ..).trans_eq (mul_eq_zero_of_right _ (h s m)))
  · exact (quot_mono inf_le_left le_rfl).trans (quot_box_le ..)

variable (ρ) in
theorem IsHom.of_injective (h : IsHom x A B x' A' B' f) (inj : ∀ s, Almost (A s ⊓ comap (f s) (B' s)) (B s)) {C'} (c : Stable x' C')
    (le : ∀ s, B' s ⊔ map (f s) (A s) ≤ C' s) (ge : ∀ s, Almost (A' s ⊓ C' s) (B' s ⊔ map (f s) (A s))) (k) :
    multiCubeCohomologyDim ρ x A B k ≤ multiCubeCohomologyDim ρ x' A' B' k + multiCubeCohomologyDim ρ x' A' C' (k - 1) ∧ multiCubeCohomologyDim ρ x' A' B' k ≤ multiCubeCohomologyDim ρ x' A' C' k + multiCubeCohomologyDim ρ x A B k ∧
      multiCubeCohomologyDim ρ x' A' C' k ≤ multiCubeCohomologyDim ρ x' A' B' k + multiCubeCohomologyDim ρ x A B (k + 1) := by
  have e (k) : multiCubeCohomologyDim ρ x' A' (fun s => B' s ⊔ map (f s) (A s)) k = multiCubeCohomologyDim ρ x' A' C' k := by
    have := multiCubeCohomologyDim_exact ρ h.a' h.coker c le k
    simp only [multiCubeCohomologyDim_eq_zero (A := A' ⊓ C') fun s _ => ge s, add_zero] at this
    exact this.1.antisymm this.2.2
  simpa only [multiCubeCohomologyDim_eq_zero fun s _ => inj s, e, add_zero] using h.exact ρ k

end SteinbergForms.Scalar
