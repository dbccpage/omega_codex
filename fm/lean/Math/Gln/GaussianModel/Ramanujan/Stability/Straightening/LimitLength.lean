import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength

noncomputable section
namespace RamanujanBound.Straightening
open LinearMap Submodule Finset
open scoped ENNReal

theorem le_tsum_of_steps {u c : ℕ → ℝ≥0∞} (z : u 0 = 0) (h : ∀ k, u (k + 1) ≤ u k + c k) (k : ℕ) : u k ≤ ∑' k, c k := by
  refine le_trans ?_ (ENNReal.sum_le_tsum (.range k))
  induction k with
  | zero => exact z.le
  | succ k i => rw [sum_range_succ]; grw [h, i]

variable {R : Type} [Ring R] [BigLength R] {X Y W V : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V]

theorem moduleLength_quotient_le_of_comap_le {A : Submodule R X} {B : Submodule R Y} (g : X →ₗ[R] Y) (h : ∀ x, g x ∈ B → x ∈ A) : moduleLength R (X ⧸ A) ≤ moduleLength R (Y ⧸ B) :=
  (moduleLength_le_of_surjective _ (factor_surjective (p := B.comap g) h)).trans <|
    moduleLength_le_of_injective (mapQ _ B g le_rfl) (ker_eq_bot.1 (by rw [ker_mapQ, mkQ_map_self]))

theorem moduleLength_submodule_le_add {A A' : Submodule R X} {B : Submodule R Y} (g : X →ₗ[R] Y) (h : ∀ x ∈ A, g x ∈ B) (k : ∀ x ∈ A, g x = 0 → x ∈ A') :
    moduleLength R A ≤ moduleLength R A' + moduleLength R B :=
  (moduleLength_eq_ker_add_range (g.restrict h)).trans_le <| add_le_add (moduleLength_le_of_injective (A.subtype.restrict fun x e => k x x.2 congr($(mem_ker.1 e).1))
    fun _ _ e => Subtype.ext (Subtype.ext congr($e.1))) (moduleLength_submodule_le _)

theorem moduleLength_submodule_le_of_injOn {A : Submodule R X} {B : Submodule R Y} (g : X →ₗ[R] Y) (h : ∀ x ∈ A, g x ∈ B) (k : ∀ x ∈ A, g x = 0 → x = 0) :
    moduleLength R A ≤ moduleLength R B := by simpa using moduleLength_submodule_le_add (A' := ⊥) g h k

theorem moduleLength_range_le_comp (f : X →ₗ[R] Y) (g : Y →ₗ[R] W) : moduleLength R g.range ≤ moduleLength R (g ∘ₗ f).range + moduleLength R (Y ⧸ f.range) := by
  grw [← moduleLength_range_le (mapQ f.range (g ∘ₗ f).range g (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩))]
  exact moduleLength_submodule_le_add (mkQ _) (by rintro _ ⟨y, rfl⟩; exact ⟨mkQ _ y, rfl⟩) fun _ _ => (Quotient.mk_eq_zero _).1

theorem moduleLength_coker_comp_le (f : X →ₗ[R] Y) (g : Y →ₗ[R] W) : moduleLength R (W ⧸ (g ∘ₗ f).range) ≤ moduleLength R (W ⧸ g.range) + moduleLength R (Y ⧸ f.range) := by
  refine (moduleLength_le_of_ker_le_range (f := mapQ f.range (g ∘ₗ f).range g (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)) (g := factor (range_comp_le_range f g)) ?_).trans
    (add_comm ..).le
  rintro ⟨w⟩ h
  obtain ⟨y, rfl⟩ : w ∈ g.range := (Quotient.mk_eq_zero _).1 h
  exact ⟨mkQ _ y, rfl⟩

theorem moduleLength_le_of_range_le {N : ℕ → Type} [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)] (g : ∀ k, X →ₗ[R] N k)
    (a : ∀ k x, g (k + 1) x = 0 → g k x = 0) (z : ∀ x, (∀ k, g k x = 0) → x = 0) {c} (h : ∀ k, moduleLength R (g k).range ≤ c) : moduleLength R X ≤ c :=
  (elength_le_iSup_quot (.of R X) (fun k => (g k).ker) (antitone_nat_of_succ_le a) (eq_bot_iff.2 fun x k => z x ((mem_iInf _).1 k))).trans
    (iSup_le fun k => (moduleLength_congr (g k).quotKerEquivRange).trans_le (h k))

variable {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] {c : ℕ → ℝ≥0∞}

def towerMap (f : ∀ k, M (k + 1) →ₗ[R] M k) (n : ℕ) : (∀ k, M k) →ₗ[R] (∀ k, M k) × M n :=
  (LinearMap.pi fun k => proj k - f k ∘ₗ proj (k + 1)).prod (proj n)

theorem towerMap_eq {f : ∀ k, M (k + 1) →ₗ[R] M k} {n x z} : towerMap f n x = z ↔ (∀ k, x k = z.1 k + f k (x (k + 1))) ∧ x n = z.2 := by
  simp [towerMap, Prod.ext_iff, funext_iff, sub_eq_iff_eq_add]

theorem mem_ker_towerMap {f : ∀ k, M (k + 1) →ₗ[R] M k} {n x} : x ∈ (towerMap f n).ker ↔ (∀ k, x k = f k (x (k + 1))) ∧ x n = 0 := by
  simp [towerMap_eq]

theorem ker_towerMap (f : ∀ k, M (k + 1) →ₗ[R] M k) (h : ∀ k, moduleLength R (f k).ker ≤ c k) (n : ℕ) : moduleLength R (towerMap f n).ker ≤ ∑' k, c (n + k) := by
  have e (x : (towerMap f n).ker) := mem_ker_towerMap.1 x.2
  have d (x : (towerMap f n).ker) (k) (z : x.1 (k + 1) = 0) : x.1 k = 0 := by rw [(e x).1, z, map_zero]
  refine moduleLength_le_of_range_le (fun k => proj (n + k) ∘ₗ Submodule.subtype _) (fun k x => d x _) (fun x z => Subtype.ext (funext fun k => ?_))
    (le_tsum_of_steps ?_ fun k => ?_)
  · exact Nat.decreasingInduction (motive := fun k _ => x.1 k = 0) (fun k _ => d x k) (z k) (Nat.le_add_left k n)
  · rw [range_eq_bot.2 (LinearMap.ext fun x => (e x).2)]; simp
  · grw [← h, add_comm (moduleLength ..)]
    exact moduleLength_submodule_le_add (f (n + k)) (by rintro _ ⟨x, rfl⟩; exact ⟨x, (e x).1 _⟩) fun _ _ => id

def down (f : ∀ k, M (k + 1) →ₗ[R] M k) : ∀ k, M k →ₗ[R] M 0
  | 0 => .id
  | k + 1 => down f k ∘ₗ f k

theorem coker_towerMap_zero (f : ∀ k, M (k + 1) →ₗ[R] M k) (h : ∀ k, moduleLength R (M k ⧸ (f k).range) ≤ c k) :
    moduleLength R (_ ⧸ (towerMap f 0).range) ≤ 2 * ∑' k, c k := by
  obtain ⟨s, s₀, s₁⟩ : ∃ s : ℕ → (∀ k, M k) × M 0 →ₗ[R] M 0, (∀ z, s 0 z = z.2) ∧ ∀ k z, s (k + 1) z = s k z - down f k (z.1 k) :=
    ⟨Nat.rec (LinearMap.snd ..) fun k s => s - down f k ∘ₗ proj k ∘ₗ LinearMap.fst .., fun _ => rfl, fun _ _ => rfl⟩
  have l (k) : (towerMap f 0).range ≤ (down f k).range.comap (s k) := by
    rintro z ⟨x, e⟩
    rw [towerMap_eq] at e
    refine ⟨x k, ?_⟩
    induction k with
    | zero => exact e.2.trans (s₀ z).symm
    | succ k i => rw [s₁, ← i, e.1 k]; simp [down]
  let g := LinearMap.pi fun k => mapQ _ _ _ (l k)
  have G (z k) : g (mkQ _ z) k = 0 ↔ ∃ x, down f k x = s k z := Quotient.mk_eq_zero _
  let f' (k) : (down f (k + 1)).ker →ₗ[R] (down f k).ker := (f k).restrict fun _ => id
  let i : (∀ k, (down f k).ker) →ₗ[R] (∀ k, M k) × M 0 := inl .. ∘ₗ piMap fun k => Submodule.subtype _
  rw [two_mul]
  refine (moduleLength_le_of_ker_le_range (f := mapQ _ _ i ?_) (g := g.rangeRestrict) ?_).trans (add_le_add
    ((elength_limOne_le (fun k => .of R (down f k).ker) f').trans (ENNReal.tsum_le_tsum fun k => le_trans ?_ (h k))) ?_)
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun k => (x k).1, Prod.ext rfl (x 0).2⟩
  · rintro ⟨z⟩ e
    choose x e using fun k => (G z k).1 congr($(mem_ker.1 e).1 k)
    refine ⟨mkQ _ fun k => ⟨z.1 k - (x k - f k (x (k + 1))), ?_⟩, Eq.symm ((Submodule.Quotient.eq (towerMap f 0).range).2 ⟨x, towerMap_eq.2 ?_⟩)⟩
    · have : down f k (f k _) = _ := e (k + 1)
      simp [e, this, s₁]
    · simpa [i, down, s₀] using e 0
  · exact moduleLength_quotient_le_of_comap_le (Submodule.subtype _) fun x ⟨y, e⟩ => ⟨⟨y, (congrArg (down f k) e).trans x.2⟩, Subtype.ext e⟩
  refine moduleLength_le_of_range_le (fun k => proj k ∘ₗ Submodule.subtype _) ?_ (fun x z => Subtype.ext (funext z)) fun k => (moduleLength_submodule_le _).trans
    (le_tsum_of_steps (u := fun k => moduleLength R (_ ⧸ (down f k).range)) ?_ (fun k => (moduleLength_coker_comp_le ..).trans (add_le_add le_rfl (h k))) k)
  · rintro k ⟨_, ⟨z⟩, rfl⟩ e
    obtain ⟨x, e⟩ := (G z _).1 e
    exact (G z k).2 ⟨f k x + z.1 k, by rw [map_add, ← eq_sub_iff_add_eq, ← s₁]; exact e⟩
  · have := Submodule.Quotient.subsingleton_iff.2 (show (down f 0).range = ⊤ from range_id)
    exact moduleLength_of_subsingleton

theorem coker_towerMap (f : ∀ k, M (k + 1) →ₗ[R] M k) (h : ∀ k, moduleLength R (M k ⧸ (f k).range) ≤ c k) (n : ℕ) :
    moduleLength R (_ ⧸ (towerMap f n).range) ≤ 2 * ∑' k, c (n + k) := by
  induction n generalizing M c with
  | zero => simpa using coker_towerMap_zero f h
  | succ n i =>
    simp only [Nat.add_right_comm n 1]
    refine le_trans ?_ (i (M := fun k => M (k + 1)) (c := fun k => c (k + 1)) (fun k => f (k + 1)) fun k => h (k + 1))
    refine moduleLength_quotient_le_of_comap_le ((LinearMap.pi fun k => proj (k + 1)).prodMap .id) fun z ⟨x, e⟩ => ?_
    rw [towerMap_eq] at e
    exact ⟨fun | 0 => z.1 0 + f 0 (x 0) | k + 1 => x k, towerMap_eq.2 ⟨fun | 0 => rfl | k + 1 => e.1 k, e.2⟩⟩

theorem moduleLength_le_of_cocone (f : ∀ k, M k →ₗ[R] M (k + 1)) (h : ∀ k, moduleLength R (_ ⧸ (f k).range) ≤ c k) (u : ∀ k, M k →ₗ[R] X)
    (e : ∀ k, u (k + 1) ∘ₗ f k = u k) (s : ⨆ k, (u k).range = ⊤) {n : ℕ} (z : u n = 0) : moduleLength R X ≤ ∑' k, c (n + k) := by
  have m : Monotone fun k => (u k).range := monotone_nat_of_le_succ fun k => e k ▸ range_comp_le_range ..
  rw [← moduleLength_top, ← s, moduleLength_iSup_of_directed m.directed_le]
  refine iSup_le fun k => (moduleLength_mono (m (Nat.le_add_left k n))).trans (le_tsum_of_steps (u := fun k => moduleLength R (u (n + k)).range) ?_ (fun k => ?_) k)
  · show moduleLength R (u n).range = 0
    rw [z, LinearMap.range_zero]; simp
  · grw [← h, ← e (n + k)]; exact moduleLength_range_le_comp ..

theorem moduleLength_le_of_eventually_zero (f : ∀ k, M k →ₗ[R] M (k + 1)) (h : ∀ k, moduleLength R (f k).ker ≤ c k) (p : ∀ k, X →ₗ[R] M k) {n : ℕ}
    (e : ∀ k ≥ n, ∀ x, p (k + 1) x = f k (p k x)) (s : ∀ x, ∃ k, p (n + k) x = 0) (z : ∀ x, p n x = 0 → x = 0) : moduleLength R X ≤ ∑' k, c (n + k) := by
  have e (k) := e (n + k) (Nat.le_add_right ..)
  have m : Monotone fun k => (p (n + k)).ker := monotone_nat_of_le_succ fun k x o => (e k x).trans (by rw [mem_ker.1 o, map_zero])
  have s : ⨆ k, (p (n + k)).ker = ⊤ := eq_top_iff'.2 fun x => mem_iSup_of_mem _ (s x).choose_spec
  rw [← moduleLength_top, ← s, moduleLength_iSup_of_directed m.directed_le]
  refine iSup_le (le_tsum_of_steps ?_ fun k => ?_)
  · rw [show (p (n + 0)).ker = ⊥ from eq_bot_iff.2 z]; simp
  · grw [← h]; exact moduleLength_submodule_le_add (p (n + k)) (fun x o => (e k x).symm.trans o) fun _ _ => id

end RamanujanBound.Straightening
