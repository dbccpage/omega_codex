import Gln.GaussianModel.RationalPoints.Construction.Transport.QuotientSections
import Gln.GaussianModel.RationalPoints.Construction.Transport.OrbitDirectSums

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter LineBundle Lin.Sub
variable {k : Type} [Field k] [Ground k] {X : Type} [Variety k X] {L : Lin} [Module k L.M] [Linear k L] {ι F G : Type} [Finite ι] [Finite F] [Finite G]

variable (k) in
abbrev Torus : Type := Fin 2 → M k

def along (ω : Torus k) (t : Fin 2 → ℤ) (s : M k) : Torus k := fun j => ω j + t j • s

variable {ω : Torus k} {t : Fin 2 → ℤ} {s u : M k}

@[fun_prop] theorem morphism_along {φ : X → Torus k} {ψ : X → M k} (h : Morphism φ) (h' : Morphism ψ) : Morphism fun p => along (φ p) t (ψ p) :=
  .pi fun j => ((Morphism.apply j).comp h).add (h'.zsmul _)

omit [Ground k] in
@[simp] theorem along_zero : along ω t 0 = ω := by ext; simp [along]

omit [Ground k] in
@[simp] theorem along_along : along (along ω t u) t s = along ω t (s + u) := by ext; simp only [along, smul_add]; abel

def onLine (ω : Torus k) (t : Fin 2 → ℤ) : LineBundle (Torus k) →* LineBundle (M k) := pull fun s => along ω t s

variable (k L ι) in
structure Fibres where
  (lo hi : Torus k → L.Sub ι)
  twist : LineBundle (Torus k)

namespace Fibres
variable (W : Fibres k L ι) {ξ η : LineBundle (M k)}

def Valued (ω : Torus k) (t : Fin 2 → ℤ) (ξ : LineBundle (M k)) (R : F → M k → Prop) (N : L.Sub (F × ι)) : Prop :=
  ∃ Q : Finset (M k), ↑Q ⊆ poles k ∧ ∀ x ∈ N, ∃ v ∈ LiftableQuotientSections (ξ * onLine ω t W.twist) (fun s => W.lo (along ω t s)) (fun s => W.hi (along ω t s)) Q,
    ∀ a s, R a s → (fun i => x (a, i)) - v s ∈ W.lo (along ω t s)

variable {W} {R : F → M k → Prop} {R' : G → M k → Prop} {N N' : L.Sub (F × ι)}

theorem valued_lo {p : F → Torus k} (h : ∀ a s, R a s → p a = along ω t s) : W.Valued ω t ξ R (pi fun a => W.lo (p a)) :=
  ⟨∅, by simp, fun x m => ⟨0, zero_mem _, fun a s r => by simpa only [Pi.zero_apply, sub_zero, h a s r] using mem_pi.1 m a⟩⟩

namespace Valued

protected theorem sup [Uncountable k] (h : W.Valued ω t ξ R N) (h' : W.Valued ω t ξ R N') : W.Valued ω t ξ R (N ⊔ N') := by
  classical
  obtain ⟨Q, p, h⟩ := h
  obtain ⟨Q', p', h'⟩ := h'
  have q : ↑(Q ∪ Q') ⊆ poles k := by simp [p, p']
  refine ⟨_, q, fun _ m => ?_⟩
  obtain ⟨x, a, y, b, rfl⟩ := mem_sup.1 m
  obtain ⟨v, a, e⟩ := h x a
  obtain ⟨w, b, e'⟩ := h' y b
  exact ⟨v + w, add_mem (quotientSections_mono_poles a (by simp) q) (quotientSections_mono_poles b (by simp) q), fun a s r => by
    convert add_mem (e a s r) (e' a s r) using 1; exact add_sub_add_comm (fun i => x (a, i)) (fun i => y (a, i)) ..⟩

omit [Finite F] [Finite G]

theorem transfer {W' : Fibres k L ι} {N' : L.Sub (G × ι)} {g} (h : W.Valued ω t ξ R N)
    (m : g ∈ (η * onLine ω t W'.twist / (ξ * onLine ω t W.twist)).sec) (lo : ∀ s, s ∈ tors k ∨ s ∈ poles k ∨ (∃ b, R' b s) → W.lo (along ω t s) ≤ W'.lo (along ω t s)) (hi : W.hi ≤ W'.hi)
    (e : ∀ y ∈ N', ∃ x ∈ N, ∀ b s, R' b s → ∃ a, R a s ∧ ∀ i, y (b, i) = g s • x (a, i)) : W'.Valued ω t η R' N' := by
  refine h.imp fun Q h => ⟨h.1, fun y n => ?_⟩
  obtain ⟨x, n, e⟩ := e y n
  obtain ⟨v, n, d⟩ := h.2 x n
  refine ⟨_, liftableQuotientSections_mono (mul_div_cancel (ξ * onLine ω t W.twist) _ ▸ smul_mem_liftableQuotientSections n m) (fun s m => lo s (m.imp_right fun m => .inl (h.1 m))) (fun _ _ => hi _), fun b s r => ?_⟩
  obtain ⟨a, r', e⟩ := e b s r
  convert lo s (.inr (.inr ⟨b, r⟩)) ((W.lo _).smul_mem (g s) (d a s r')) using 1
  ext; simp [e, smul_sub]

theorem select {N' : L.Sub (G × ι)} (h : W.Valued ω t ξ R N) (e : ∀ y ∈ N', ∃ x ∈ N, ∀ b s, R' b s → ∃ a, R a s ∧ ∀ i, y (b, i) = x (a, i)) :
    W.Valued ω t ξ R' N' := h.transfer (g := fun _ => 1) (by simpa using const_mem 1) (fun _ _ => le_rfl) le_rfl (by simpa)

protected theorem part [Finite F] [Finite G] (h : W.Valued ω t ξ R N) (e : G → F) (r : ∀ b s, R' b s → R (e b) s) : W.Valued ω t ξ R' (part e N) :=
  h.select fun _ m => by obtain ⟨x, q, rfl⟩ := mem_part.1 m; exact ⟨x, q, fun b s n => ⟨_, r b s n, fun _ => rfl⟩⟩

theorem slide [Uncountable k] (h : W.Valued ω t ξ R N) (m : u ∈ tors k) :
    W.Valued (along ω t u) t (pull (· + u) (by fun_prop) ξ) (fun a s => R a (s + u)) N := by
  obtain ⟨Q, p, h⟩ := h
  refine ⟨_, map_subset_poles p m, fun x n => ?_⟩
  obtain ⟨v, n, e⟩ := h x n
  exact ⟨fun s => v (s + u), by simpa only [map_mul, onLine, pull_pull, along_along] using quotientSections_translate_torsion n p m, fun a s r => by simpa only [along_along] using e a _ r⟩

end Valued
end Fibres

variable (k) in
def offsets (m : ℕ+) : AddSubgroup (Torus k) := .pi .univ fun _ => torsion k m

variable {m n : ℕ+}

theorem mem_offsets : ω ∈ offsets k m ↔ ∀ j, (m : ℕ) • ω j = 0 := by simp only [offsets, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff, mem_torsion]

instance : Finite (offsets k m) :=
  .of_injective (fun ω j => (⟨ω.1 j, ω.2 j trivial⟩ : torsion k m)) fun _ _ h => Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))

theorem offset_mem (ω : offsets k m) (j) : ω.1 j ∈ tors k := torsion_le m (ω.2 j trivial)

def cover (n : ℕ+) : LineBundle (M k) →* LineBundle (M k) := pull fun s => (n : ℕ) • s

@[simp] theorem deg_cover (ξ : LineBundle (M k)) : (cover n ξ).deg = n ^ 2 * ξ.deg := deg_pull_nsmul ..

namespace Fibres
variable (W : Fibres k L ι) {ξ η : LineBundle (M k)} {z : F → tors k}

def Pushed (t : Fin 2 → ℤ) (n : ℕ+) (ξ : LineBundle (M k)) (z : F → tors k) (N : L.Sub ((F × offsets k m) × ι)) : Prop :=
  ∀ ω : offsets k m, W.Valued ω t (cover n ξ) (fun p s => (n : ℕ) • s = z p.1 ∧ p.2.1 = along ω t s) N

variable {W} {N N' : L.Sub ((F × offsets k m) × ι)}

theorem pushed_lo : W.Pushed t n ξ z (pi fun p : F × offsets k m => W.lo p.2) := fun _ => valued_lo fun _ _ h => h.2

namespace Pushed

protected theorem sup [Uncountable k] (h : W.Pushed t n ξ z N) (h' : W.Pushed t n ξ z N') : W.Pushed t n ξ z (N ⊔ N') := fun ω => (h ω).sup (h' ω)

omit [Finite F] [Finite G]

theorem mul {N' : L.Sub ((G × offsets k m) × ι)} {g} (h : W.Pushed t n ξ z N) (s : g ∈ η.sec) (f : G → F)
    (e : ∀ y ∈ N', ∃ x ∈ N, ∀ b ω i, y ((b, ω), i) = g (z (f b)) • x ((f b, ω), i)) : W.Pushed t n (ξ * η) (fun b => z (f b)) N' := fun ω =>
  (h ω).transfer (g := fun s => g ((n : ℕ) • s)) (by simpa [cover] using comp_mem s fun s : M k => (n : ℕ) • s) (fun _ _ => le_rfl) le_rfl fun y m =>
    (e y m).imp fun _ q => ⟨q.1, fun b _ r => ⟨(f b.1, b.2), r, fun i => r.1 ▸ q.2 b.1 b.2 i⟩⟩

protected theorem mono (h : W.Pushed t n ξ z N) (l : N' ≤ N) : W.Pushed t n ξ z N' := fun ω => (h ω).imp fun _ h => ⟨h.1, fun x m => h.2 x (l m)⟩

theorem lift {q : ℕ+} (h : W.Pushed t (n * q) ξ (fun a => (q : ℕ) • z a) N) : W.Pushed t n (cover q ξ) z N := fun ω => by
  rw [show cover n (cover q ξ) = cover (n * q) ξ by simp [cover, smul_smul, mul_comm]]
  exact (h ω).select fun x m => ⟨x, m, fun a s r => ⟨a, ⟨by simp [← r.1, smul_smul, mul_comm], r.2⟩, fun _ => rfl⟩⟩

end Pushed
end Fibres
end GaussianFoundations.Points.Construction.Transport
