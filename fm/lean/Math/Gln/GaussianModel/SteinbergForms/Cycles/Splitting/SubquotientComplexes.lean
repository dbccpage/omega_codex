import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ApproximateDiagramChase

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} {m n I E : Type} [AddCommGroup E] {ε δ : ℝ} {U : Set Site} {P Q : ℕ → Prop}

def Along (d : Mat m n) (R : m → n → Prop) : Prop :=
  ∀ {E : Type} [AddCommGroup E] (H : AddSubgroup E) (v : m → E) y, (∀ x, R x y → v x ∈ H) → d.app v y ∈ H

theorem Along.congr {d : Mat m n} {R} (h : Along d R) {v w : m → E} {y} (e : ∀ x, R x y → v x = w x) : d.app v y = d.app w y := by
  simpa [sub_eq_zero] using h ⊥ (v - w) y (by simpa [sub_eq_zero])

open Classical in
def mask (p : m → Prop) : Mat m m := .of fun v x => if p x then v x else 0

theorem mask_app (p : m → Prop) [DecidablePred p] (v : m → E) (x) : (mask p).app v x = if p x then v x else 0 := by simp [mask]

variable (m) in
structure Cx where
  d : Mat m m
  deg : m → ℕ
  sq {E : Type} [AddCommGroup E] (v : m → E) : d.app (d.app v) = 0
  along : Along d fun x y => deg y = deg x + 1

attribute [simp] Cx.sq

namespace Cx
variable (X : Cx m) (Y : Cx n)

def pr (P : ℕ → Prop) : Mat m m := mask fun x => P (X.deg x)

theorem degreeProjection_app [DecidablePred P] (v : m → E) (x) : (X.pr P).app v x = if P (X.deg x) then v x else 0 := mask_app ..

@[simp] theorem degreeProjection_true (v : m → E) : (X.pr fun _ => True).app v = v := by ext; simp [degreeProjection_app]

theorem degreeProjection_comp (v : m → E) : (X.pr P).app ((X.pr Q).app v) = (X.pr fun k => P k ∧ Q k).app v := by classical ext; simp [degreeProjection_app, ite_and]

@[simp] theorem degreeProjection_idem (v : m → E) : (X.pr P).app ((X.pr P).app v) = (X.pr P).app v := by simp [degreeProjection_comp]

theorem pr_app_d_app (v : m → E) : (X.pr P).app (X.d.app v) = X.d.app ((X.pr fun k => P (k + 1)).app v) := by
  classical
  ext y; rw [degreeProjection_app]
  split_ifs with h
  · exact Along.congr X.along fun x e => by simp [degreeProjection_app, ← e, h]
  · exact (X.along ⊥ _ y fun x e => by simp [degreeProjection_app, ← e, h]).symm

variable [Finite m] [Finite n]

def only (P : ℕ → Prop) : Ω.Sub m := ker (X.pr P - 1)

@[simp] theorem mem_only {v : m → Ω.M} : v ∈ X.only P ↔ (X.pr P).app v = v := by simp [only, sub_eq_zero]

structure IsSub (A : Ω.Sub m) : Prop where
  d {v} : v ∈ A → X.d.app v ∈ A
  pr (P : ℕ → Prop) {v} : v ∈ A → (X.pr P).app v ∈ A

variable {A B C : Ω.Sub m} {A' B' : Ω.Sub n} {X}

theorem IsSub.inf (a : X.IsSub A) (b : X.IsSub B) : X.IsSub (A ⊓ B) := ⟨fun h => ⟨a.d h.1, b.d h.2⟩, fun P _ h => ⟨a.pr P h.1, b.pr P h.2⟩⟩

theorem map_mem_sup {f : (m → Ω.M) →+ n → Ω.M} (a : ∀ {v}, v ∈ A → f v ∈ A') (b : ∀ {v}, v ∈ B → f v ∈ B') {v} (h : v ∈ A ⊔ B) : f v ∈ A' ⊔ B' :=
  have ⟨_, x, _, y, e⟩ := mem_sup.1 h; mem_sup.2 ⟨_, a x, _, b y, by rw [← e, map_add]⟩

theorem IsSub.sup (a : X.IsSub A) (b : X.IsSub B) : X.IsSub (A ⊔ B) := ⟨map_mem_sup a.d b.d, fun P => map_mem_sup (a.pr P) (b.pr P)⟩

theorem isSub_pow (T : Ω.Sub Unit) : X.IsSub (T.pow m) := by
  have (f : Mat m m) {v} (h : v ∈ T.pow m) : f.app v ∈ T.pow m := mem_pow.2 fun i => by simpa [f.app_pi] using f.app_mem (mem_pow.1 h) i
  exact ⟨this _, fun _ => this _⟩

variable (X)

structure IsMap (f : Ω.Map m n) : Prop where
  d (v) : Y.d.app (f v) = f (X.d.app v)
  pr (P v) : (Y.pr P).app (f v) = f ((X.pr P).app v)

variable [Tensor Ω]

def coh (A B : Ω.Sub m) (P : ℕ → Prop := fun _ => True) : ℝ := exc (A ⊓ X.only P ⊓ B.comap X.d) (B ⊔ A.map X.d)

@[simp] theorem coh_nonneg : 0 ≤ X.coh A B P := exc_nonneg ..
theorem coh_le_quotRank : X.coh A B P ≤ exc A B := excess_mono₃ (inf_le_left.trans inf_le_left) le_sup_left

theorem coh_mono (l : ∀ k, P k → Q k) : X.coh A B P ≤ X.coh A B Q := by
  refine excess_mono₃ (inf_le_inf_right _ (inf_le_inf_left _ fun v h => ?_)) le_rfl
  rw [mem_only] at h ⊢
  rw [← h, degreeProjection_comp]; simp only [and_iff_right_of_imp (l _)]

variable [Complete Ω] [IsRich Ω]

theorem nearly_lift {p} (h : Nearly ε p) (A B : Ω.Sub m) (P) : Nearly (X.coh A B P + ε) fun v => v ∈ A → (X.pr P).app v = v → X.d.app v ∈ B →
    ∃ u ∈ A, v - X.d.app u ∈ B ∧ p u :=
  ((nearly_subset_quotRank _ _).and (h.lift (.ofMat X.d) A B)).mono fun v ⟨h, k⟩ a b c => by
    obtain ⟨_, o, e⟩ := mem_sup_iff.1 (h (by simp [a, b, c]))
    obtain ⟨u, l, rfl⟩ := mem_map.1 o
    exact k u l e

theorem nearly_coh (A B : Ω.Sub m) (P) : Nearly (X.coh A B P) fun v => v ∈ A → (X.pr P).app v = v → X.d.app v ∈ B → ∃ u ∈ A, v - X.d.app u ∈ B := by
  simpa using X.nearly_lift (.of_forall (ε := 0) fun _ => trivial) A B P

omit [IsRich Ω] in
theorem coh_le {p} (h : Nearly ε p) (k : ∀ v ∈ A, (X.pr P).app v = v → X.d.app v ∈ B → p v → ∃ u ∈ A, v - X.d.app u ∈ B) : X.coh A B P ≤ ε :=
  h.excess_le_of_nearly fun v l p => have ⟨u, a, b⟩ := k v l.1.1 (X.mem_only.1 l.1.2) l.2 p; mem_sup_iff.2 ⟨_, mem_map.2 ⟨u, a, rfl⟩, b⟩

@[simp] theorem coh_false : X.coh A B (fun _ => False) = 0 :=
  le_antisymm (X.coh_le (.of_forall fun _ => trivial) fun v _ e _ _ => ⟨0, zero_mem _, by simp [show v = 0 by rw [← e]; ext; simp [degreeProjection_app]]⟩) (by simp)

theorem coh_or (a : X.IsSub A) (b : X.IsSub B) {R : ℕ → Prop} (l : ∀ k, R k → P k ∨ Q k) : X.coh A B R ≤ X.coh A B P + X.coh A B Q := by
  classical
  refine X.coh_le (((X.nearly_coh A B P).comp (.ofMat (X.pr P))).and ((X.nearly_coh A B Q).comp (.ofMat (1 - X.pr P)))) fun v h e z ⟨p, q⟩ => ?_
  have k : X.d.app ((X.pr P).app v) ∈ B := by simpa [pr_app_d_app] using b.pr (fun k => P (k - 1)) z
  obtain ⟨u, x, y⟩ := p (a.pr P h) (by simp) k
  obtain ⟨w, s, t⟩ := q (by simpa using sub_mem h (a.pr P h)) (by rw [← e]; ext x; simp [degreeProjection_app]; grind) (by simpa using sub_mem z k)
  exact ⟨u + w, add_mem x s, by convert add_mem y t using 1; simp; abel⟩

theorem coh_le_sum (a : X.IsSub A) (b : X.IsSub B) (s : Finset ℕ) : X.coh A B (· ∈ s) ≤ ∑ k ∈ s, X.coh A B (· = k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih => rw [Finset.sum_cons]; exact (X.coh_or a b (by simp)).trans (add_le_add le_rfl ih)

theorem coh_middle (l : B ≤ C) (k : C ≤ B ⊔ A) (b : X.IsSub B) : X.coh A B P ≤ X.coh A C P + X.coh C B := by
  obtain ⟨s, -, x, -, y⟩ := roomy_top.exists_section (f := .ofMat X.d) (A := A) (B := C) trivial trivial trivial
  refine X.coh_le ((X.nearly_coh A C P).and ((X.nearly_coh C B _).comp (1 - .ofMat X.d * s))) fun v h e z ⟨p, q⟩ => ?_
  obtain ⟨u, c, d⟩ := p h e (l z)
  obtain ⟨w, c, d⟩ := q (y v (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨u, c, rfl⟩, d⟩)) (by simp) (by simpa)
  obtain ⟨t, c, f⟩ := mem_sup_iff.1 (k c)
  exact ⟨s v + t, add_mem (x v) c, by convert add_mem d (b.d f) using 1; simp; abel⟩

theorem coh_quotient (l : B ≤ C) (k : C ≤ B ⊔ A) (a : X.IsSub A) (b : X.IsSub B) (c : X.IsSub C) : X.coh A C P ≤ X.coh C B + X.coh A B P := by
  obtain ⟨s, -, x, -, y⟩ := roomy_top.exists_section (f := .ofMat X.d) (A := A ⊓ C) (B := B) trivial trivial trivial
  refine X.coh_le (((X.nearly_coh C B _).comp (.ofMat X.d)).and ((X.nearly_coh A B P).comp (.ofMat (X.pr P) * (1 - s * .ofMat X.d))))
    fun v h e z ⟨p, q⟩ => ?_
  obtain ⟨u, f, g⟩ := p z (by simp) (by simp)
  obtain ⟨t, i, j⟩ := mem_sup_iff.1 (k f)
  have := y (X.d.app v) (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨t, ⟨i, by simpa using sub_mem f (l j)⟩, rfl⟩, by simpa using add_mem g (b.d j)⟩)
  obtain ⟨w, f, g⟩ := q (a.pr P (sub_mem h (x _).1)) (by simp) (by simpa [pr_app_d_app] using b.pr (fun k => P (k - 1)) this)
  exact ⟨w, f, by convert add_mem (l g) (c.pr P (x (X.d.app v)).2) using 1; simp [e]; abel⟩

theorem coh_kernel {f : Ω.Map m n} (h : X.IsMap Y f) (l : ∀ v ∈ A, f v ∈ A') (k : ∀ v ∈ B, f v ∈ B') (a : X.IsSub A) (a' : Y.IsSub A') (b : Y.IsSub B') :
    X.coh A B P ≤ Y.coh A' B' P + Y.coh A' (B' ⊔ f.image A) (fun k => P (k + 1)) + exc (A ⊓ f.preimage B') B := by
  obtain ⟨s, -, x, -, y⟩ := roomy_top.exists_section (f := .ofMat Y.d) (A := A') (B := B') trivial trivial trivial
  obtain ⟨t, -, z, -, w⟩ := roomy_top.exists_section (f := f.comp (.ofMat X.d)) (A := A) (B := B') trivial trivial trivial
  refine X.coh_le ((((Y.nearly_coh A' B' P).and ((Y.nearly_coh A' (B' ⊔ f.image A) _).comp (.ofMat (Y.pr fun k => P (k + 1)) * s))).comp f).and
    ((nearly_subset_quotRank _ _).comp (1 - .ofMat X.d * t.comp f))) fun v c e d ⟨⟨p, q⟩, r⟩ => ⟨t (f v), z _, r ⟨sub_mem c (a.d (z _)), ?_⟩⟩
  obtain ⟨u, g, i⟩ := p (l v c) (by rw [h.pr, e]) (h.d v ▸ k _ d)
  have j := b.pr P (y (f v) (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨u, g, rfl⟩, i⟩))
  rw [map_sub, h.pr, e, Lin.Map.ofMat_apply, pr_app_d_app] at j
  obtain ⟨u, -, i⟩ := q (a'.pr _ (x _)) (by simp) (mem_sup_iff.2 ⟨f v, Lin.Map.mem_image.2 ⟨v, c, rfl⟩, by simpa using neg_mem j⟩)
  obtain ⟨_, g', i⟩ := mem_sup_iff.1 i
  obtain ⟨o, g, rfl⟩ := Lin.Map.mem_image.1 g'
  simpa using w (f v) (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨o, g, rfl⟩, by simpa [h.d] using add_mem j (b.d i)⟩)

theorem nearly_through {f : Ω.Map m n} (g : Ω.Map n m) (h : X.IsMap Y f) (e : ∀ v, X.d.app (g v) = g (Y.d.app v)) (a : ∀ v ∈ A, f v ∈ A')
    (b : ∀ v ∈ B, f v ∈ B') (a' : ∀ v ∈ A', g v ∈ A) (b' : ∀ v ∈ B', g v ∈ B) (P) :
    Nearly (Y.coh A' B' P) fun v => v ∈ A → (X.pr P).app v = v → X.d.app v ∈ B → g (f v) ∈ B ⊔ A.map X.d :=
  ((Y.nearly_coh A' B' P).comp f).mono fun v p x y z =>
    have ⟨u, l, k⟩ := p (a v x) (by rw [h.pr, y]) (h.d v ▸ b _ z)
    mem_sup_iff.2 ⟨_, mem_map.2 ⟨_, a' u l, rfl⟩, by simpa [e] using b' _ k⟩

end Cx
end SteinbergForms.Cycle.Split
