import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Gates

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Galois Equiv Finsupp Lin.Sub

variable {R : Type} [Field R] {γ δ : Aut R} {S T : Set Site} {p q r : Pt} {π : Perm Pt} {x : Pt →₀ R}

theorem gate_apply_of_ne (h : p ≠ q) : gate p q x r = x r + if r = q then x p else 0 := by simp [gate, h, LinearMap.transvection.apply, single_apply, eq_comm]

theorem gate_symm_apply (h : p ≠ q) : (gate p q).symm x r = x r - if r = q then x p else 0 := by
  obtain ⟨x, rfl⟩ := (gate p q).surjective x; simp [gate_apply_of_ne h, h]

@[simp] theorem permute_apply : permute π x p = x (π.symm p) := rfl
@[simp] theorem permute_symm_apply : (permute π).symm x p = x (π p) := rfl

variable (R) in
def permuteHom : Perm Pt →* Aut R := .mk' permute fun _ _ => by ext; rfl

@[simp] theorem permute_one : permute 1 = (1 : Aut R) := (permuteHom R).map_one
theorem permute_mul (π π') : (permute (π * π') : Aut R) = permute π * permute π' := (permuteHom R).map_mul ..
theorem permute_inv (π) : (permute π⁻¹ : Aut R) = (permute π)⁻¹ := (permuteHom R).map_inv _

def along : Perm Site →* Perm Pt := .mk' (·.prodCongr (.refl _)) fun _ _ => rfl

@[simp] theorem along_apply (g) : along g p = (g p.1, p.2) := rfl
@[simp] theorem along_symm_apply (g) : (along g).symm p = (g.symm p.1, p.2) := rfl

namespace Within

theorem mono (h : Within S γ) (l : S ⊆ T) : Within T γ := ⟨fun x p n => h.1 x p (mt (@l _) n), fun x z => h.2 x fun p m => z p (l m)⟩

@[simp] theorem one : Within S (1 : Aut R) := by simp [Within]

theorem mul (h : Within S γ) (k : Within S δ) : Within S (γ * δ) := ⟨fun x p n => (h.1 _ p n).trans (k.1 x p n), fun x z => by simp [h.2 x z, k.2 x z]⟩

theorem inv (h : Within S γ) : Within S γ⁻¹ := ⟨fun x p n => by simpa using (h.1 (γ.symm x) p n).symm, fun x z => γ.symm_apply_eq.2 (h.2 x z).symm⟩

theorem conj (h : Within S γ) (g : Perm Site) : Within (g '' S) (permute (along g) * γ * (permute (along g))⁻¹) :=
  ⟨fun x p n => (h.1 _ _ (by simpa using n)).trans (by simp), fun x z => (congrArg (permute (along g)) (h.2 ((permute (along g)).symm x) fun p m => z (along g p) ⟨_, m, rfl⟩)).trans (by simp)⟩

theorem mul_apply (h : Within S γ) (k : Within Sᶜ δ) (x) : γ (δ x) = γ x + (δ x - x) := by
  rw [← h.2 (δ x - x) fun p m => by simp [k.1 x p (not_not.2 m)]]; simp

theorem commute (h : Within S γ) (k : Within Sᶜ δ) : Commute γ δ := LinearEquiv.ext fun x => by
  simp only [LinearEquiv.mul_apply, h.mul_apply k, k.mul_apply (δ := γ) (by simpa)]; abel

theorem apply_left (h : Within S γ) (k : Within Sᶜ δ) (m : p.1 ∈ S) : (γ * δ) x p = γ x p := by rw [h.commute k]; exact k.1 _ _ (not_not.2 m)

theorem mul_eq_one (h : Within S γ) (k : Within Sᶜ δ) : γ * δ = 1 ↔ γ = 1 ∧ δ = 1 := by
  refine ⟨fun e => ?_, by simp +contextual⟩
  obtain rfl : γ = 1 := LinearEquiv.ext fun x => Finsupp.ext fun p => (em _).elim (fun m => by rw [← h.apply_left k m, e]) (h.1 x p)
  simpa using e

end Within

theorem within_gate_of_mem (a : p.1 ∈ S) (b : q.1 ∈ S) : Within S (gate p q : Aut R) := by
  obtain rfl | h := eq_or_ne p q
  · simp [gate]
  exact ⟨fun x r n => by rw [gate_apply_of_ne h]; grind, fun x z => by ext; simp [gate_apply_of_ne h, z p a]⟩

theorem within_permute (h : ∀ p, p.1 ∉ S → π p = p) : Within S (permute π : Aut R) :=
  ⟨fun x p n => congrArg x (π.symm_apply_eq.2 (h p n).symm), fun x z => Finsupp.ext <| π.surjective.forall.2 fun p => by
    rw [permute_apply, symm_apply_apply]
    by_cases e : π p = p
    exacts [by rw [e], by rw [z p (not_imp_comm.1 (h p) e), z _ (not_imp_comm.1 (h _) (π.injective.ne e))]]⟩

theorem within_swap (a : p.1 ∈ S) (b : q.1 ∈ S) : Within S (permute (swap p q) : Aut R) := within_permute (by grind)

def negate (p : Pt) : Aut R := Module.reflection (x := single p 1) (f := 2 • lapply p) (by simp)

theorem negate_apply : negate p x q = if q = p then -x q else x q := by simp [negate, Module.reflection_apply, single_apply]; grind

@[simp] theorem negate_mul_self : (negate p * negate p : Aut R) = 1 := by ext; simp [negate_apply]; grind

theorem within_negate (a : p.1 ∈ S) : Within S (negate p : Aut R) :=
  ⟨fun x r n => by rw [negate_apply]; grind, fun x z => by ext; have := z p a; rw [negate_apply]; grind⟩

theorem gate_eq_commutator (a : p ≠ q) (b : q ≠ r) (c : p ≠ r) : (gate p r : Aut R) = gate q r * gate p q * (gate q r)⁻¹ * (gate p q)⁻¹ := by
  ext x s; simp [gate_apply_of_ne, gate_symm_apply, a, b, c]; grind

theorem swap_eq_gates (a : p ≠ q) : (permute (swap p q) : Aut R) = gate p q * (gate q p)⁻¹ * gate p q * negate q := by
  ext x s; simp [gate_apply_of_ne, gate_symm_apply, negate_apply, a, a.symm]; grind

theorem swap_mem {H : Subgroup (Aut R)} {v w : Site} (n : v ≠ w) (off : ∀ γ, Within {w} γ → γ ∈ H) (a : gate (w, 0) (v, 1) ∈ H)
    (b : gate (v, 1) (w, 2) ∈ H) : permute (swap (v, 1) (w, 1)) ∈ H := by
  have c {p q r} (a : gate p q ∈ H) (b : gate q r ∈ H) (h : p ≠ q ∧ q ≠ r ∧ p ≠ r) : gate p r ∈ H :=
    gate_eq_commutator (R := R) h.1 h.2.1 h.2.2 ▸ mul_mem (mul_mem (mul_mem b a) (inv_mem b)) (inv_mem a)
  have x := c (r := (w, 1)) b (off _ (within_gate_of_mem rfl rfl)) (by simp [n])
  have y := c (p := (w, 1)) (q := (w, 0)) (off _ (within_gate_of_mem rfl rfl)) a (by simp [n.symm])
  rw [swap_eq_gates (by simpa)]; exact mul_mem (mul_mem (mul_mem x (inv_mem y)) x) (off _ (within_negate rfl))

theorem gate_mem_upward (l : p.2 < q.2) : gate p q ∈ upward R := Subgroup.subset_closure ⟨p, q, .inr ⟨l, rfl⟩⟩

theorem swap_upward (l : p.2 = q.2) : permute (swap p q) ∈ upward R := Subgroup.subset_closure ⟨p, q, .inl ⟨l, rfl⟩⟩

theorem upward_le : upward R ≤ general R := Subgroup.closure_mono fun γ ⟨p, q, h⟩ => ⟨{p.1, q.1}, by simp, by
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := h; exacts [within_swap (by simp) (by simp), within_gate_of_mem (by simp) (by simp)]⟩

variable {K L : Lin} {Θ : L.Sub (Unit ⊕ Unit)} {X : L.Sub Unit}

theorem turn_eq_pack : turn Θ X = pack Θ X := by ext; simp [mem_turn, mem_pack, Unique.forall_iff]

theorem turn_of_indep [Tensor L] (h : IsPacking Θ) (i : Indep Θ X) : turn Θ X = X := by simpa [turn_eq_pack] using h.packs.pack_pow i

theorem comp_iff {A B C : L.Sub (Unit ⊕ Unit)} : (∀ x y z, Sum.elim x y ∈ A → Sum.elim y z ∈ B → Sum.elim x z ∈ C) ↔
    A.comap (.pull (Sum.elim 0 1)) ⊓ B.comap (.pull (Sum.elim 1 2)) ≤ (C.comap (.pull (Sum.elim 0 2)) : L.Sub (Fin 3)) := by
  have e (v : Fin 3 → L.M) (a b : Unit → Fin 3) : (Mat.pull (Sum.elim a b)).app v = Sum.elim (v ∘ a) (v ∘ b) := by ext (_ | _) <;> simp
  simp only [SetLike.le_def, mem_inf, mem_comap, e]
  exact ⟨fun h v m => h _ _ _ m.1 m.2, fun h x y z a b => @h ![x (), y (), z ()] ⟨a, b⟩⟩

theorem turn_comp [Ranked L] {A B C : L.Sub (Unit ⊕ Unit)} (a : IsPacking A) (b : IsPacking B) (c : IsPacking C)
    (h : ∀ x y z, Sum.elim x y ∈ A → Sum.elim y z ∈ B → Sum.elim x z ∈ C) (X : L.Sub Unit) : turn C X = turn B (turn A X) := by
  simp only [turn_eq_pack]
  refine c.auto.pack_eq fun x z m => ?_
  obtain ⟨y, p⟩ := b.auto.target z; obtain ⟨x', q⟩ := a.auto.target y
  rw [b.auto.mem_pack_iff p, a.auto.mem_pack_iff q, (c.auto.eq_iff m (h _ _ _ q p)).2 rfl]

namespace Represents
variable [Sited K] {Γ Γ' : Subgroup (Aut R)} {Θ : Aut R → K.Sub (Unit ⊕ Unit)} (h : Represents Γ Θ)
include h

theorem mono (l : Γ' ≤ Γ) : Represents Γ' Θ := ⟨fun a => h.iso (l a), fun a b => h.mul (l a) (l b), fun a => h.on (l a)⟩

theorem image [Sited L] (j : SitedFieldEmbedding K L) : Represents Γ fun γ => j (Θ γ) :=
  ⟨fun a => (h.iso a).hom _, fun a b => comp_iff.2 (by simpa using j.le_iff.2 (comp_iff.1 (h.mul a b))), fun a w => j.on (h.on a w)⟩

theorem turn_mul (a : γ ∈ Γ) (b : δ ∈ Γ) (X : K.Sub Unit) : turn (Θ (γ * δ)) X = turn (Θ γ) (turn (Θ δ) X) :=
  turn_comp (h.iso b) (h.iso a) (h.iso (mul_mem a b)) (h.mul a b) X

def stabiliser (X : K.Sub Unit) (one : turn (Θ 1) X = X) : Subgroup (Aut R) where
  carrier := {γ | γ ∈ Γ ∧ turn (Θ γ) X = X}
  one_mem' := ⟨one_mem _, one⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [h.turn_mul a.1 b.1, b.2, a.2]⟩
  inv_mem' a := ⟨inv_mem a.1, by simpa [one, a.2] using (h.turn_mul (inv_mem a.1) a.1 X).symm⟩

end Represents

theorem Represents.turn_swap [Tensor L] {Θ : Aut R → L.Sub (Unit ⊕ Unit)} (h : Represents (general R) Θ) {v w : Site} (n : v ≠ w) (o : On {w}ᶜ X)
    (g : ∀ p q : Pt, Within {v, w} (gate p q : Aut R) → p.2 < q.2 → turn (Θ (gate p q)) X = X) : turn (Θ (permute (swap (v, 1) (w, 1)))) X = X := by
  have off (γ) (k : Within {w} γ) : γ ∈ general R ∧ turn (Θ γ) X = X :=
    have m : γ ∈ general R := Subgroup.subset_closure ⟨_, Set.finite_singleton w, k⟩
    ⟨m, turn_of_indep (h.iso m) ⟨_, h.on m k, o⟩⟩
  exact (swap_mem (H := h.stabiliser X (off 1 .one).2) n off ⟨upward_le (gate_mem_upward (by simp)), g _ _ (within_gate_of_mem (by simp) (by simp)) (by simp)⟩
    ⟨upward_le (gate_mem_upward (by simp)), g _ _ (within_gate_of_mem (by simp) (by simp)) (by simp)⟩).2

variable [Sited K] {Θ : Aut R → K.Sub (Unit ⊕ Unit)} {X : Site → L.Sub Unit}

theorem Preserved.on [Sited L] {j : SitedFieldEmbedding K L} (h : Preserved Θ j X) (v) : On {v} (X v) := (on_iff (by simp)).2 fun g f => by rw [h.copy, f v rfl]

theorem Preserved.image [Sited L] {Ω : Lin} [Sited Ω] {j : SitedFieldEmbedding K L} (h : Preserved Θ j X) (σ : SitedFieldEmbedding L Ω) : Preserved Θ (σ.comp j) fun v => σ (X v) :=
  ⟨fun g v => by rw [← σ.map_perm, h.copy], fun v e => by simpa using congrArg (σ ·) (h.exchange v e), by simpa using h.rk_eq,
    fun v e => by simpa using congrArg (σ ·) (h.gate v e)⟩

theorem Represents.not_preserved [Tensor L] (h : Represents (general R) Θ) (j : SitedFieldEmbedding K L) : ¬Preserved Θ j X := fun x => by
  obtain ⟨v, w, n⟩ := exists_pair_ne Site
  have e := (h.image j).turn_swap n (On.mono (x.on v) (by simpa using n.symm)) fun _ _ _ => x.gate v
  rw [x.exchange v (by rfl), swap_apply_left] at e
  have := (On.indep (x.on v) (x.on w) (by simpa)).rk_inf
  rw [e, inf_idem, x.rk_eq] at this; norm_num at this

end GaussianFoundations.Nullstellensatz.Gates
