import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.DivisorPartition

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open Filter Finset
variable {M M' : Weights} {C C' : Coefficients} {δ ε : M.Vert} {a o : M.Λ} {g g₁ g₂ g' g₁' g₂' : M.Vert → M.Λ → ℝ} {θ : ℝ} {v : C.T → ℝ}
  {v' : C'.T → ℝ} (F : Factor M C) {F' : Factor M C'}

def pt (p : C.T × Finset (Fin 3)) : M.Λ := F.base - ∑ i, F.curve p.1 i + 2 • ∑ i ∈ p.2, F.curve p.1 i

def sg (I : Finset (Fin 3)) : ℝ := (-1) ^ (3 - I.card) / 8

def op (v : C.T → ℝ) : Module.End ℝ (M.Λ → ℝ) := ∑ p, (v p.1 * sg p.2) • move (pt F p)

theorem op_apply (v f a) : op F v f a = ∑ p, v p.1 * sg p.2 * f (a + pt F p) := by simp [op]

theorem cone_le : F.cone ≤ M.nef := (M.cone_le F.cone_mem).trans (AddSubmonoid.closure_le.2 fun _ ⟨_, _, _, h⟩ => M.net_nef h)

theorem pt_mem (j : Fin C.m) (p) : pt F p ∈ M.nef := by
  refine cone_le F (add_mem ?_ (nsmul_mem (sum_mem fun i _ => F.curve_mem ..) 2))
  simpa [show Set.Iio (⟨0, j.pos⟩ : Fin C.m) = ∅ by ext; simp [Fin.lt_def]] using F.le_base ⟨0, j.pos⟩ p.1

structure Step (g g' : M.Vert → M.Λ → ℝ) : Prop where
  old : Cocycle g
  new : Cocycle g'
  near : ∀ {θ a δ v}, 0 ≤ θ → Fits a δ → F.Near θ δ v → |g' δ a - op F v (g δ) a| ≤ θ * op F 1 (g δ) a

variable {F}

theorem Cocycle.smul (h : Cocycle g) (c : ℝ) : Cocycle (c • g) :=
  ⟨fun p => Submodule.smul_mem _ c (h.poly p), fun p q => by simp [h.add p q], fun _ _ e => by simp [h.adds e]⟩

theorem Step.unique (h : Step F g g₁) (k : Step F g' g₁') {c : ℝ} (e : ∀ δ ≥ 0, g δ = c • g' δ) (p : 0 ≤ δ) : g₁ δ = c • g₁' δ := by
  refine h.new.ext F F (mild C) (W := fun δ => (c + |c|) • op F 1 (g' δ)) (k.new.smul c) (fun _ _ e => by simp [k.old.adds e]) p fun η p a ε x _ f n _ => ?_
  have := h.near p f n
  simp only [e ε f.nonneg, map_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
  grw [abs_sub_le _ (c * op F (C.coef x) (g' ε) a), this, ← mul_sub, abs_mul, abs_sub_comm, k.near p f n]; linarith

section
variable (f : M'.Map M)

theorem map_apart {δ ε} (h : δ ⊓ ε = 0) : f.ψ δ ⊓ f.ψ ε = 0 := by rw [← f.inf, h, map_zero]

def pull (o : M.Λ) (g : M.Vert → M.Λ → ℝ) (δ : M'.Vert) (a : M'.Λ) : ℝ := g (f.ψ δ) (o + f.φ a)

theorem Cocycle.pull (h : Cocycle g) (o) : Cocycle (pull f o g) where
  poly p := poly_comp (h.poly (f.nonneg p)) f o
  add p q := by ext; simp [Numbers.pull, h.add (f.nonneg p) (f.nonneg q), f.wt, add_assoc]
  adds _ _ e := by ext; simp [Numbers.pull, h.adds (map_apart f e)]

theorem Step.pull (h : Step F g g₁) (m : o ∈ M.nef) {F' : Factor M' C} (bump : ∀ U, MeasurableSet U → F.bump U = f.ψ (F'.bump U))
    (e : ∀ p, pt F p = f.φ (pt F' p)) : Step F' (pull f o g) (pull f o g₁) := by
  refine ⟨h.old.pull f o, h.new.pull f o, fun {θ a δ v} p ⟨k, ε, d, r⟩ ⟨U, j, n, u, c, l, z⟩ => ?_⟩
  have := h.near (a := o + f.φ a) p ⟨add_mem m (f.nef k), _, map_apart f d, by simpa [f.wt, add_assoc] using add_mem m (f.nef r)⟩
    ⟨U, j, n, u, c, by simpa [bump U u] using f.mono l, z⟩
  simpa only [op_apply, Numbers.pull, e, map_add, add_assoc] using this

end

theorem abs_coef_le (C : Coefficients) : ∃ K, ∀ x t, |C.coef x t| ≤ K := by simpa only [abs_of_nonneg (C.nonneg _ _)] using C.bounded

theorem Step.two (h : Step F g g₁) (k : Step F' g₁ g₂) : ∃ W : M.Vert → M.Λ → ℝ, Adds W ∧ ∀ {η a ε v x}, 0 ≤ η → Fits a ε → F.Near η ε v →
    F'.Near η ε (C'.coef x) → |g₂ ε a - op F' (C'.coef x) (op F v (g ε)) a| ≤ η * W ε a := by
  obtain ⟨K, b⟩ := abs_coef_le C'
  refine ⟨fun ε => op F' 1 (g₁ ε) + (∑ p, (K * |sg p.2|) • move (pt F' p)) (op F 1 (g ε)), fun _ _ e => ?_, fun {η a ε v x} p f n n' => ?_⟩
  · simp only [h.old.adds e, h.new.adds e, map_add]; abel
  grw [abs_sub_le _ (op F' (C'.coef x) (g₁ ε) a), k.near p f n']
  simp only [Pi.add_apply, mul_add, add_le_add_iff_left]
  grw [op_apply, op_apply, ← sum_sub_distrib, abs_sum_le_sum_abs, LinearMap.sum_apply, Finset.sum_apply, mul_sum]
  obtain ⟨_, j, _⟩ := n'
  refine sum_le_sum fun q _ => ?_
  grw [← mul_sub, abs_mul, abs_mul, b, h.near p (f.add (pt_mem F' j q)) n]
  · simp [mul_left_comm]
  · exact mul_nonneg ((abs_nonneg _).trans (b x q.1)) (abs_nonneg _)

theorem Step.comm (h : Step F g g₁) (k : Step F' g₁ g₂) (h' : Step F' g g₁') (k' : Step F g₁' g₂') (p : 0 ≤ δ) : g₂ δ = g₂' δ := by
  obtain ⟨W, w, b⟩ := h.two k
  obtain ⟨W', w', b'⟩ := h'.two k'
  refine k.new.ext F F' (mild C) (W := W + W') k'.new (fun _ _ e => by simp only [Pi.add_apply, w e, w' e]; abel) p fun η p a ε x x' f n n' => ?_
  have : Commute (op F' (C'.coef x')) (op F (C.coef x)) :=
    .sum_left _ _ _ fun _ _ => .sum_right _ _ _ fun _ _ => ((move_comm ..).smul_left _).smul_right _
  grw [abs_sub_le _ (op F' (C'.coef x') (op F (C.coef x) (g ε)) a), b p f n n', ← Module.End.mul_apply, this.eq, Module.End.mul_apply, abs_sub_comm,
    b' p f n' n]
  simp [mul_add]

variable {S : Type} [Fintype S] (B : S → M.Vert →+ ℝ) (u : (C.T → ℝ) → (C'.T → ℝ) → S → ℝ) {W : M.Vert → M.Λ → ℝ} (h : Cocycle g) (w : Adds W)
  (b : ∀ {η a ε x x'}, 0 ≤ η → Fits a ε → F.Near η ε (C.coef x) → F'.Near η ε (C'.coef x') →
    |g ε a - ∑ s, u (C.coef x) (C'.coef x') s * B s ε| ≤ η * W ε a)
include h w b

theorem Cocycle.const (p : 0 ≤ δ) (a) : g δ a = g δ 0 := by
  have (o) (m : o ∈ M.nef) : g δ = fun a => g δ (o + a) := by
    refine h.ext F F' (mild C) (W := fun ε => W ε + move o (W ε)) (h.pull (.id M) o) (fun _ _ e => by simp only [w e, map_add]; abel) p
      fun η p a ε x x' f n n' => ?_
    have r := b p f n n'
    have s := b p (f.add m) n n'
    rw [abs_le] at r s
    show |_ - g ε (o + a)| ≤ η * (W ε a + W ε (a + o))
    rw [add_comm o, abs_le]; constructor <;> linarith
  obtain ⟨c, m, n⟩ := M.exists_nef a
  rw [congrFun (this c m) a, congrFun (this _ n) 0, add_zero, add_comm]

theorem Cocycle.number (pos : ∀ δ ≥ 0, ∀ s, 0 ≤ B s δ) {K : ℝ} (l : ∀ x x' v v', (∀ t, |C.coef x t - v t| ≤ θ) → (∀ t, |C'.coef x' t - v' t| ≤ θ) →
      ∀ s, |u (C.coef x) (C'.coef x') s - u v v' s| ≤ K) {ι : Type} [Fintype ι] (x : ι → M.Vert) (v : ι → C.T → ℝ) (v' : ι → C'.T → ℝ)
    (n : ∀ i, 0 ≤ x i ∧ F.Near θ (x i) (v i) ∧ F'.Near θ (x i) (v' i)) (a) :
    |g (∑ i, x i) a - ∑ i, ∑ s, u (v i) (v' i) s * B s (x i)| ≤ K * ∑ s, B s (∑ i, x i) := by
  classical
  have k {δ} := h.const (δ := δ) B u w b
  have one (δ v v') (q : 0 ≤ δ) : F.Near θ δ v → F'.Near θ δ v' → |g δ 0 - ∑ s, u v v' s * B s δ| ≤ K * ∑ s, B s δ := by
    intro ⟨U, j, n, m, c, r, z⟩ ⟨U', j', n', m', c', r', z'⟩
    obtain ⟨a, f⟩ := (large_fits q).exists
    rw [← k q a]
    refine abs_le_of_near F F' (mild C) (D := fun δ => g δ a - ∑ s, u v v' s * B s δ) (A := (K * ∑ s, B s ·)) (W := (W · a)) (fun _ _ e => ?_)
      (by simp [Adds, mul_add, sum_add_distrib]) (fun _ _ e => by simp [w e]) m m' c c' f r r' fun η q ε f y i y' i' n n' => ?_
    · simp only [h.adds e, Pi.add_apply, map_add, mul_add, sum_add_distrib]; ring
    grw [abs_sub_le _ (∑ s, u (C.coef y) (C'.coef y') s * B s ε), b q f n n', add_comm, add_le_add_iff_right, ← sum_sub_distrib, abs_sum_le_sum_abs, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have := pos ε f.nonneg s
    grw [← sub_mul, abs_mul, abs_of_nonneg this, l y y' v v' (z y i) (z' y' i')]
  rw [k (sum_nonneg fun i _ => (n i).1)]
  induction (univ : Finset ι) using Finset.induction with
  | empty => simp [h.adds.zero]
  | insert i s m r =>
    have q : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => (n i).1
    grw [sum_insert m, sum_insert m, h.add (n i).1 q, Pi.add_apply, move_apply, k q, add_sub_add_comm, abs_add_le, r,
      one _ _ _ (n i).1 (n i).2.1 (n i).2.2]
    simp only [map_add, mul_add, sum_add_distrib, le_rfl]

end SteinbergRankThree.Bundles.Curves.Numbers
