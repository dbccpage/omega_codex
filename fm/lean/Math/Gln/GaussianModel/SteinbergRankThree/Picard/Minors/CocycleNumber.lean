import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.KernelsCurrents
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Function Finset

variable [Datum] {ι κ κ' κ₁ κ₂ S S' α : Type} {n : ℕ}

namespace Admissible

variable [MulAction (ι → Γ) S] [MulAction (ι → Γ) S'] {F F' : (ι → G) → S → ℝ}

theorem const (c : ℝ) : Admissible fun (_ : ι → G) (_ : S) => c := ⟨by simp, by simp, fun _ => ⟨_, fun _ => le_rfl⟩⟩

theorem add (h : Admissible F) (k : Admissible F') : Admissible fun g s => F g s + F' g s :=
  ⟨by simp [h.smul, k.smul], fun s => (h.2 s).add (k.2 s), fun s =>
    let ⟨_, a⟩ := h.3 s; let ⟨_, b⟩ := k.3 s; ⟨_, fun g => (abs_add_le ..).trans (add_le_add (a g) (b g))⟩⟩

theorem mul (h : Admissible F) (k : Admissible F') : Admissible fun g s => F g s * F' g s :=
  ⟨by simp [h.smul, k.smul], fun s => (h.2 s).mul (k.2 s), fun s =>
    let ⟨_, a⟩ := h.3 s; let ⟨_, b⟩ := k.3 s; ⟨_, fun g => norm_mul_le_of_le (a₁ := F g s) (a g) (b g)⟩⟩

theorem sub (h : Admissible F) (k : Admissible F') : Admissible fun g s => F g s - F' g s := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem sum (t : Finset α) {F : α → (ι → G) → S → ℝ} (h : ∀ a, Admissible (F a)) : Admissible fun g s => ∑ a ∈ t, F a g s := by
  induction t using Finset.cons_induction with
  | empty => exact const 0
  | cons a t _ k => simpa using (h a).add k

theorem prod (t : Finset α) {F : α → (ι → G) → S → ℝ} (h : ∀ a, Admissible (F a)) : Admissible fun g s => ∏ a ∈ t, F a g s := by
  induction t using Finset.cons_induction with
  | empty => exact const 1
  | cons a t _ k => simpa using (h a).mul k

theorem comp (h : Admissible F) (f : S' → S) (e : ∀ (γ : ι → Γ) s, f (γ • s) = γ • f s) : Admissible fun g s => F g (f s) :=
  ⟨by simp [e, h.smul], fun _ => h.2 _, fun _ => h.3 _⟩

end Admissible

def affineOn (p : Pt ι → Prop) : Submodule ℝ (Pt ι → ℝ) where
  carrier := {f | AffineOn p f}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp +contextual [e, f]⟩
  smul_mem' c _ := fun ⟨_, a, e⟩ => ⟨_, Submodule.smul_mem _ c a, by simp +contextual [e]⟩

namespace AffineOn

variable {p q : Pt ι → Prop} {f g : Pt ι → ℝ}

theorem congr (h : AffineOn p f) (e : ∀ x, q x → p x ∧ g x = f x) : AffineOn q g :=
  h.imp fun _ => .imp_right fun h x m => (e x m).2.trans (h x (e x m).1)

theorem mono (h : AffineOn p f) (l : ∀ x, q x → p x) : AffineOn q f := h.congr (by simpa)

theorem add (h : AffineOn p f) (k : AffineOn p g) : AffineOn p fun x => f x + g x := (affineOn p).add_mem h k

theorem sub (h : AffineOn p f) (k : AffineOn p g) : AffineOn p fun x => f x - g x := (affineOn p).sub_mem h k

theorem mul (h : AffineOn p f) (c : ℝ) : AffineOn p fun x => c * f x := (affineOn p).smul_mem c h

theorem sum (t : Finset α) {f : α → Pt ι → ℝ} (h : ∀ a, AffineOn p (f a)) : AffineOn p fun x => ∑ a ∈ t, f a x :=
  sum_fn t f ▸ (affineOn p).sum_mem fun a _ => h a

end AffineOn

theorem Together.mono {v : κ → Corner ι} {x : κ' → Pt ι} {w : κ₁ → Corner ι} {y : κ₂ → Pt ι} (h : Together v x) (a : ∀ j, ∃ k, v k = w j)
    (b : ∀ j, ∃ k, x k = y j) : Together w y := fun i => (h i).mono fun _ =>
  .imp (fun ⟨j, e⟩ => (a j).imp fun _ f => by rwa [f]) fun ⟨j, e⟩ => (b j).imp fun _ f => by rwa [f]

def place (v : Corner ι) (x : κ → Pt ι) (o : Option κ) : Corner ι := o.elim v fun k => lead (x k)

theorem place_update [DecidableEq κ] {o : Option κ} {k} (n : o ≠ some k) (v : Corner ι) (x y) : place v (update x k y) o = place v x o := by
  cases o <;> simp_all [place]

variable [Finite ι] {M : Mesh ι}

theorem Mesh.together {v : κ → Corner ι} {x : κ' → Pt ι} (z) (a : ∀ j, (v j).Sees z) (b : ∀ k, M.hat (x k) z ≠ 0) : Together v x :=
  fun i => (z i).isSimplex.mono (by rintro _ (⟨j, rfl⟩ | ⟨k, n⟩); exacts [(a j i).ne', (M.pos_of_hat (b k) n).ne'])

theorem Mesh.sees_lead {x z} (h : M.hat x z ≠ 0) : (lead x).Sees z := fun i => M.pos_of_hat h (Minors.sees_lead x i).ne'

theorem Mesh.Spans.sees {v} {x : κ → Pt ι} (h : M.Spans v x) : ∃ z, (∀ o, (place v x o).Sees z) ∧ ∀ k, M.hat (x k) z ≠ 0 :=
  h.imp fun _ h => ⟨fun | none => h.1 | some k => M.sees_lead (h.2 k), h.2⟩

theorem Mesh.Spans.together {v} {x : κ → Pt ι} (h : M.Spans v x) (f : κ' → Option κ) : Together (place v x ∘ f) x :=
  let ⟨z, a, b⟩ := h.sees; M.together z (fun _ => a _) b

theorem alternating_of_cocycle {N : (Fin (n + 1) → α) → ℝ} (z : ∀ f, ¬Injective f → N f = 0)
    (c : ∀ f : Fin (n + 2) → α, ∑ j : Fin (n + 2), (-1) ^ j.1 * N (f ∘ j.succAbove) = 0) (σ : Equiv.Perm _) (f) : N (f ∘ σ) = σ.sign • N f := by
  have front (f) (j : Fin (n + 1)) : N f = (-1) ^ j.1 * N (Fin.cons (f j) (f ∘ j.succAbove)) := by
    have := c (Fin.cons (f j) f)
    rw [Fin.sum_univ_succ, Fintype.sum_eq_single j fun k n => ?_] at this
    · simp [pow_succ] at this; exact add_neg_eq_zero.1 this
    obtain ⟨i, e⟩ := Fin.exists_succAbove_eq n.symm
    rw [z _ fun h => Fin.succ_ne_zero i (h (by simp [e])), mul_zero]
  induction (Equiv.Perm.mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top σ) using Submonoid.closure_induction generalizing f with
  | one => simp
  | mul σ τ _ _ a b => rw [Equiv.Perm.coe_mul, ← comp_assoc, b, a, map_mul, mul_comm, mul_smul]
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    have e : Equiv.swap i.castSucc i.succ ∘ i.succ.succAbove = i.castSucc.succAbove := by
      ext k; simp only [comp_apply, Equiv.swap_apply_def, Fin.succAbove]; grind
    rw [front _ i.succ, front f i.castSucc, comp_assoc, e]; simp [pow_succ, Fin.castSucc_lt_succ.ne]

variable [DecidableEq κ]

def alt [Fintype κ] (ω : Cochain ι κ n) : Cochain ι κ n := fun g s => ∑ σ : Equiv.Perm κ, σ.sign * ω g (s.1, s.2 ∘ σ)

theorem IsCochain.perm {ω : Cochain ι κ n} (h : IsCochain ω) (σ : Equiv.Perm κ) : IsCochain fun g (s : _ × _) => ω g (s.1, s.2 ∘ σ) :=
  ⟨h.1.comp _ fun _ _ => rfl, fun g v x k => (h.affine g v (x ∘ σ) (σ.symm k)).congr fun y t => by
    rw [← update_comp_equiv]; exact ⟨t.mono (by simp) (by simp), rfl⟩⟩

theorem IsCochain.alt [Fintype κ] {ω : Cochain ι κ n} (h : IsCochain ω) : IsCochain (alt ω) :=
  ⟨.sum _ fun σ => .mul (.const _) (h.perm σ).1, fun g v x k => .sum _ fun σ => ((h.perm σ).affine g v x k).mul _⟩

theorem alt_perm [Fintype κ] (ω : Cochain ι κ n) (g v x) (σ : Equiv.Perm κ) : alt ω g (v, x ∘ σ) = σ.sign • alt ω g (v, x) := by
  rw [alt, alt, smul_sum]; refine Fintype.sum_equiv (.mulLeft σ) _ _ fun τ => ?_
  obtain e | e := Int.units_eq_one_or σ.sign <;> simp [e, comp_assoc]

def IsCocycle (ω : Cochain ι κ n) : Prop := ∀ g v x, Together v x → delta ω g (v, x) = 0

theorem IsCocycle.alt [Fintype κ] {ω : Cochain ι κ n} (h : IsCocycle ω) : IsCocycle (alt ω) := fun g v x t => by
  simp only [delta, Minors.alt, mul_sum]; rw [sum_comm]; refine sum_eq_zero fun σ _ => ?_
  simp only [mul_left_comm ((-1 : ℝ) ^ _), ← mul_sum]
  exact mul_eq_zero_of_right _ (h g v (x ∘ σ) (t.mono (by simp) (by simp)))

namespace Current

variable (B : Current κ M) {F F' : Kernel ι κ}

theorem congr (h : ∀ g v x, M.Spans v x → F g v x = F' g v x) : B.map F = B.map F' := by
  rw [← sub_eq_zero, ← map_sub]; exact B.null fun g v => Submodule.subset_span (.apart fun x s => sub_eq_zero.2 (h g v x s))

theorem affine (k) (h : ∀ g v x, AffineOn (fun y => M.Spans v (update x k y)) fun y => F g v (update x k y)) : B.map F = 0 :=
  B.null fun g v => Submodule.subset_span (.affine k (h g v))

theorem perm (F : Kernel ι κ) (σ : Equiv.Perm κ) : B.map F = B.map fun g v x => F g v (x ∘ σ) := by
  rw [← sub_eq_zero, ← map_sub]; exact B.null fun g v => Submodule.subset_span (.perm (F g v) σ)

theorem sum (s : Finset α) (c : α → ℝ) (F : α → Kernel ι κ) : B.map (fun g v x => ∑ a ∈ s, c a * F a g v x) = ∑ a ∈ s, c a * B.map (F a) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]; exact B.congr (by simp)

def number (ω : Cochain ι κ n) (f : Fin n → Option κ) : ℝ := B.map fun g v x => ω g (place v x ∘ f, x)

theorem number_eq_zero {ω : Cochain ι κ n} (h : IsCochain ω) {f} (s : ¬Surjective f) : B.number ω f = 0 := by
  simp only [Surjective, not_forall, not_exists] at s
  obtain ⟨_ | k, n⟩ := s
  · choose e he using fun j => Option.ne_none_iff_exists'.1 (n j)
    obtain rfl := funext he
    exact B.vertical (h.1.comp (fun x : κ → Pt ι => (fun j => lead (x (e j)), x)) fun _ _ => by simp [funext_iff])
  · refine B.affine k fun g v x => (h.affine g (place v x ∘ f) x k).congr fun y s => ?_
    rw [show place v x ∘ f = place v (update x k y) ∘ f from funext fun j => (place_update (n j) ..).symm]
    exact ⟨s.together f, rfl⟩

theorem number_delta (ω : Cochain ι κ n) (f) : B.number (delta ω) f = ∑ j : Fin (n + 1), (-1) ^ j.1 * B.number ω (f ∘ j.succAbove) := B.sum ..

variable (e : Fin (n + 1) ≃ Option κ)

theorem number_coboundary {Ξ : Cochain ι κ n} (h : IsCochain Ξ) : B.number (delta Ξ) e = 0 :=
  (B.number_delta ..).trans <| sum_eq_zero fun j _ => mul_eq_zero_of_right _ <| B.number_eq_zero h fun s => by simpa using s (e j)

theorem number_alt [Fintype κ] {ω : Cochain ι κ (n + 1)} (h : IsCochain ω) (c : IsCocycle ω) :
    B.number (alt ω) e = Fintype.card (Equiv.Perm κ) * B.number ω e := by
  have a := alternating_of_cocycle (N := B.number ω) (fun f n => B.number_eq_zero h (mt (Finite.injective_iff_surjective_of_equiv e).2 n))
    fun f => (B.number_delta ..).symm.trans ((B.congr fun g _ _ s => c g _ _ (s.together f)).trans (map_zero _))
  rw [← nsmul_eq_mul]
  refine (B.sum univ _ fun (σ : Equiv.Perm κ) g v x => ω g (place v x ∘ e, x ∘ σ)).trans (sum_eq_card_nsmul fun σ _ => ?_)
  rw [B.perm _ σ⁻¹, (B.congr fun g v x _ => ?_).trans (a (e.symm.permCongr σ⁻¹.optionCongr) e)]
  · obtain e | e := Int.units_eq_one_or σ.sign <;> simp [e]
  · congr 2 <;> ext1 j
    · cases f : e j <;> simp [place, f]
    · simp

end Current

end SteinbergRankThree.Picard.Minors
