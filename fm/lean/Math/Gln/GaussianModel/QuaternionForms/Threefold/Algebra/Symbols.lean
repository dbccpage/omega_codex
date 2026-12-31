import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Products
import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.TraceAlgebra

noncomputable section
namespace QuaternionForms.Walls.Circles
open Set Function Filter Topology MeasureTheory

variable {B B' : Type} [NRing B] [NRing B'] {y : Pt B} {y' : Pt B'} {β : B →ᵣ B'}

structure Symbol (y : Pt B) : Type 1 where
  V : Var y
  c : Multiset (Form V.X)
  (φ f g : V.X → ℝ)
  testsSymbol : Tests V.H φ c
  left : SmoothOn V.H f (tsupport φ)
  right : SmoothOn V.H g (tsupport φ)

namespace Symbol

instance : Star (Symbol y) := ⟨fun a => ⟨a.V, a.c, a.φ, a.g, a.f, a.testsSymbol, a.right, a.left⟩⟩

def join (a b : Symbol y) {P} {p : Map a.V P} {q : Map b.V P} (h : IsPair p q) : Symbol y :=
  ⟨P, _, _, _, _, tmul (p.left a.right) (q.right b.left) (h.tests_mul_comp a.testsSymbol b.testsSymbol), p.left a.left, q.right b.right⟩

instance instMul : Mul (Symbol y) := ⟨fun a b => a.join b (isPair _ _)⟩

def pull (a : Symbol y) {P : Var y'} (p : MapOver β a.V P) (d : P.dim = a.V.dim) : Symbol y' :=
  ⟨P, _, _, a.f ∘ p, a.g ∘ p, p.tests_comp_of_dim_eq d a.testsSymbol, fun _ m => p.pulls.smoothAt (a.left _ (p.mem m)), fun _ m => p.pulls.smoothAt (a.right _ (p.mem m))⟩

def Γ (a : Symbol y) : ℝ := a.V.I a.φ (.mul a.f a.g ::ₘ a.c)

variable (β) in
def SymbolExtends (a : Symbol y) (b : Symbol y') : Prop := ∃ (P : Var y') (p : MapOver β a.V P) (d : _), b = a.pull p d

variable {a b : Symbol y} {a' b' : Symbol y'}

theorem le_of (p : MapOver β a.V a'.V) (d : a'.V.dim = a.V.dim) (c : a'.c = a.c.map (.comap p)) (φ : a'.φ = a.φ ∘ p) (f : a'.f = a.f ∘ p)
    (g : a'.g = a.g ∘ p) : SymbolExtends β a a' := ⟨_, p, d, by cases a'; dsimp only at p d c φ f g; subst c φ f g; rfl⟩

theorem mul_le (p : MapOver β a.V a'.V) (q : MapOver β b.V a'.V) (i : p.hom.Indep q.hom) (d : a'.V.dim = a.V.dim + b.V.dim)
    (c : a'.c = .mul (a.g ∘ p) (b.f ∘ q) ::ₘ (a.c.map (.comap p) + b.c.map (.comap q))) (φ : a'.φ = a.φ ∘ p * b.φ ∘ q) (f : a'.f = a.f ∘ p)
    (g : a'.g = b.g ∘ q) : SymbolExtends β (a * b) a' := by
  obtain ⟨τ, e, k⟩ := lift p q i
  simp only [e, k, ← map_comap] at c φ f g
  exact le_of (a := a * b) τ (d.trans dim_prod.symm) (c.trans (by rw [← Multiset.map_add]; exact (Multiset.map_cons (Form.comap τ) (.mul (a.g ∘ fst _ _) (b.f ∘ snd _ _)) _).symm)) φ f g

theorem le_join {P} {p : Map a.V P} {q : Map b.V P} (h : IsPair p q) : SymbolExtends (.id B) (a * b) (a.join b h) := mul_le (a' := a.join b h) p q h.1 h.2 rfl rfl rfl rfl

theorem SymbolExtends.mul (h : SymbolExtends β a a') (k : SymbolExtends β b b') : SymbolExtends β (a * b) (a' * b') := by
  obtain ⟨P, p, d, rfl⟩ := h
  obtain ⟨Q, q, e, rfl⟩ := k
  have c {V : Var y} {P Q : Var y'} (p : MapOver β V P) (q : Map P Q) : (q.hom.comp p.hom).base = β := by rw [Variety.Hom.comp_base, p.base, q.base]; rfl
  have z := p.base ▸ p.point
  exact mul_le (a' := a.pull p d * b.pull q e) ⟨_, c p (fst P Q), by rwa [c]⟩ ⟨_, c q (snd P Q), by rwa [c]⟩
    (((isPair P Q).indep.restrict p.hom).symm.restrict q.hom).symm (dim_prod.trans (congrArg₂ _ d e))
    (congrArg₂ (fun c d => _ ::ₘ (c + d)) (map_comap _ _ _) (map_comap _ _ _)) rfl rfl rfl

theorem le_refl (a : Symbol y) : SymbolExtends (.id B) a a :=
  le_of ⟨.id _, rfl, Variety.Hom.comap_eq rfl y⟩ rfl ((Multiset.map_id' _).symm.trans <| Multiset.map_congr rfl (by rintro (_ | _) _ <;> rfl)) rfl rfl rfl

variable [y.IsAnchored] [y'.IsAnchored]

theorem SymbolExtends.Γ_eq (h : SymbolExtends β a a') : a'.Γ = a.Γ := by
  obtain ⟨P, p, d, rfl⟩ := h
  simpa [Γ, pull] using p.inter d (tmul a.left a.right a.testsSymbol)

theorem assoc (a b c : Symbol y) : ∃ s : Symbol y, SymbolExtends (.id B) s (a * b * c) ∧ SymbolExtends (.id B) s (a * (b * c)) := by
  obtain ⟨Q, p, q, r, σ, τ, d, t, ⟨e₁, e₂, e₃⟩, k₁, k₂, k₃⟩ := exists_triple a.V b.V c.V
  let Φ := a.φ ∘ p * (b.φ ∘ q * c.φ ∘ r)
  have mq {x} (m : x ∈ tsupport Φ) := q.mem_left (tsupport_mul_subset_right m)
  have mr {x} (m : x ∈ tsupport Φ) := r.mem_right (tsupport_mul_subset_right m)
  have u (a : Symbol y) (p : Map a.V Q) (s : ∀ {x}, x ∈ tsupport Φ → p x ∈ tsupport a.φ) (t : IsTest Φ) :
      Tests Q.H Φ (a.c.map (.comap p)) ∧ SmoothOn Q.H (a.f ∘ p) (tsupport Φ) ∧ SmoothOn Q.H (a.g ∘ p) (tsupport Φ) :=
    ⟨⟨t, Multiset.forall_mem_map_iff.2 fun k n _ m => (a.testsSymbol.smooth k n _ (s m)).comap p.pulls⟩,
      fun _ m => p.pulls.smoothAt (a.left _ (s m)), fun _ m => p.pulls.smoothAt (a.right _ (s m))⟩
  replace t := t _ _ _ a.testsSymbol.1 b.testsSymbol.1 c.testsSymbol.1
  have ua := u a p p.mem_left t
  have ub := u b q mq t
  have uc := u c r mr t
  refine ⟨⟨Q, _, Φ, _, _, tmul ua.2.2 ub.2.1 (tmul ub.2.2 uc.2.1 (tests_add_iff.2 ⟨ua.1, tests_add_iff.2 ⟨ub.1, uc.1⟩⟩)), ua.2.1, uc.2.2⟩,
    ⟨_, σ, by simp [d], ?_⟩, _, τ, by simp [d, add_assoc], ?_⟩
  · show (a.join b (isPair _ _)).join c (isPair (a.V.prod b.V) _) = _
    simp only [join, pull, mk.injEq, heq_eq_eq, Φ, Multiset.map_cons, Multiset.map_add, map_comap, Form.comap, Pi.mul_comp, comp_assoc, e₁, e₂, e₃,
      mul_assoc, Multiset.cons_add, add_assoc, and_true, true_and]
    exact Multiset.cons_swap _ _ _
  · show a.join (b.join c (isPair _ _)) (isPair _ (b.V.prod c.V)) = _
    simp only [join, pull, Φ, Multiset.map_cons, Multiset.map_add, map_comap, Form.comap, Pi.mul_comp, comp_assoc, k₁, k₂, k₃, Multiset.add_cons]

theorem Γ_mul (a b : Symbol y) {P} {p : Map a.V P} {q : Map b.V P} (h : IsPair p q) : (a * b).Γ =
    P.I (a.φ ∘ p * b.φ ∘ q) (.mul (a.g ∘ p) (b.f ∘ q) ::ₘ .mul (a.f ∘ p) (b.g ∘ q) ::ₘ (a.c.map (.comap p) + b.c.map (.comap q))) := by
  rw [Multiset.cons_swap]
  exact (le_join h).Γ_eq.symm

theorem Γ_star (a : Symbol y) : (star a).Γ = a.Γ := a.V.rules.mul_comm (tmul a.right a.left a.testsSymbol)

theorem Γ_comm (a b : Symbol y) : (a * b).Γ = (b * a).Γ := by
  obtain ⟨P, p, q, h, -⟩ := exists_pair a.V b.V
  have t := h.tests_mul_comp a.testsSymbol b.testsSymbol
  rw [Γ_mul a b h, Γ_mul b a h.symm, P.rules.mul_comm (tmul (p.left a.right) (q.right b.left) (tmul (p.left a.left) (q.right b.right) t)),
    Multiset.cons_swap, P.rules.mul_comm (tmul (p.left a.left) (q.right b.right) (tmul (q.right b.left) (p.left a.right) t)), mul_comm, add_comm]

theorem binor_identity (a b : Symbol y) : a.Γ * b.Γ + (a * b).Γ + (a * star b).Γ = 0 := by
  obtain ⟨P, p, q, h, -⟩ := exists_pair a.V b.V
  have t := h.tests_mul_comp a.testsSymbol b.testsSymbol
  have i := h.inter (tmul a.left a.right a.testsSymbol) (tmul b.left b.right b.testsSymbol)
  have := P.rules.binor_identity (tmul (p.left a.left) (p.left a.right) (tmul (q.right b.left) (q.right b.right) t))
  simp only [Multiset.map_cons, Multiset.add_cons, Multiset.cons_add, Form.comap] at i
  rw [Γ_mul a b h, Γ_mul a (star b) h, P.rules.mul_comm (tmul (p.left a.right) (q.right b.left) (tmul (p.left a.left) (q.right b.right) t)), Γ, Γ, ← i,
    ← this]
  exact congrArg₂ _ (congrArg₂ _ (congrArg _ (Multiset.cons_swap _ _ _)) (congrArg _ (Multiset.cons_swap _ _ _))) (congrArg _ (Multiset.cons_swap _ _ _))

end Symbol

variable {V : Var y} {c : Multiset (Form V.X)} {φ f g : V.X → ℝ}

variable (V c φ f g) in
def circ (u : Symbol y) : ℝ := (V.prod u.V).I (φ ∘ fst V u.V * u.φ ∘ snd V u.V)
  (.mul (f ∘ fst V u.V) (u.g ∘ snd V u.V) ::ₘ .mul (g ∘ fst V u.V) (u.f ∘ snd V u.V) ::ₘ (c.map (.comap (fst V u.V)) + u.c.map (.comap (snd V u.V))))

def Symbol.circ (a : Symbol y) : Symbol y → ℝ := Circles.circ a.V a.c a.φ a.f a.g

theorem Symbol.circ_apply (a u : Symbol y) : a.circ u = (a * u).Γ := rfl

variable [y.IsAnchored]

theorem Symbol.SymbolExtends.circ_eq {a b : Symbol y} (h : SymbolExtends (.id B) a b) : b.circ = a.circ := funext fun u => (h.mul u.le_refl).Γ_eq

theorem isCurrent_circ (t : IsTest φ) (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn V.H g (tsupport φ)) (u : Symbol y) :
    IsCurrent V.H fun ψ c => circ V c (φ * ψ) f g u := by
  convert (V.prod u.V).rules.toIsCurrent.map (fst V u.V).pulls (tmul ((fst _ _).left a) ((snd _ _).right u.right)
    (tmul ((fst _ _).left b) ((snd _ _).right u.left) ((isPair V u.V).tests_mul_comp (tests_zero_iff_isTest.2 t) u.testsSymbol))) using 3
  simp only [circ, Multiset.map_zero, zero_add, Multiset.add_cons, Pi.mul_comp, mul_right_comm _ (u.φ ∘ _)]

theorem exists_current (t : IsTest φ) (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn V.H g (tsupport φ)) : ∃ χ, χ * φ = φ ∧ IsTest χ ∧ 0 ≤ χ ∧
    tsupport χ ⊆ tsupport φ ∧ ∀ u, IsCurrent V.H fun ψ c => circ V c (χ * ψ) f g u := by
  have i := isTest_indicator (isClosed_tsupport φ).measurableSet subset_rfl t.compact
  have s : tsupport ((tsupport φ).indicator (1 : V.X → ℝ)) ⊆ tsupport φ := closure_minimal support_indicator_subset (isClosed_tsupport φ)
  refine ⟨_, funext fun x => ?_, i, indicator_nonneg (by simp), s, isCurrent_circ i (fun x m => a x (s m)) fun x m => b x (s m)⟩
  by_cases m : x ∈ tsupport φ <;> simp [m, image_eq_zero_of_notMem_tsupport]

theorem Symbol.circ_star (a b : Symbol y) : (star (a * b)).circ = (star b * star a).circ := by
  have h := isPair a.V b.V
  rw [← (le_join (a := star b) (b := star a) h.symm).circ_eq]
  obtain ⟨χ, e, -, -, -, C⟩ := exists_current (a * b).testsSymbol.1 (a * b).right (a * b).left
  ext u
  have := (C u).mul_comm (a * b).testsSymbol
  rw [e] at this
  exact this.trans (congrArg₂ (fun c φ => Circles.circ (a.V.prod b.V) (_ ::ₘ c) φ _ _ u) (add_comm _ _) (mul_comm _ _))

theorem isCircles (n : ∃ a : Symbol y, a.Γ ≠ 0) : IsCircles fun a : Symbol y => -a.Γ / 2 where
  comm a b := by rw [a.Γ_comm]
  three a b c := by obtain ⟨s, h, k⟩ := a.assoc b c; rw [h.Γ_eq, k.Γ_eq]
  four a b c d := by obtain ⟨s, h, k⟩ := a.assoc b c; rw [← Symbol.circ_apply, ← Symbol.circ_apply, h.circ_eq, k.circ_eq]
  star_one a := by rw [a.Γ_star]
  star_three a b c := by rw [← Symbol.circ_apply, ← Symbol.circ_apply, a.circ_star]
  binor_identity a b := by linarith [a.binor_identity b]
  nonzero := by simpa using n

end QuaternionForms.Walls.Circles
