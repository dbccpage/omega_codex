import Gln.GaussianModel.Varieties.Descent.Limit
import Gln.GaussianModel.Varieties.MarkedSpace.Rational
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology MulOpposite
variable {R N N' J V : Type} [Ring N] [Ring N'] [OpField R]

structure Flat (J N : Type) where
  {ι κ : Type}
  [fι : Fintype ι] [fκ : Fintype κ]
  mark : ι → Option J
  coef : Option κ → ι → N

theorem along_solve [RegularRing N] {ι κ : Type} [Fintype ι] [Fintype κ] (φ : N →+* N') (out : ι → N) (eqs : κ → ι → N) (Y : ι → Submodule N N) [∀ a, Module.Finite N (Y a)] :
    Module.Finite N (solve out eqs Y) ∧ along φ (solve out eqs Y) = solve (φ <| out ·) (φ <| eqs · ·) (along φ <| Y ·) := by
  choose p e using fun a => exists_projects (Y a)
  obtain rfl := funext fun a => (e a).span
  let t : System N := ⟨fun a => p a * out a, .of fun a k => p a * eqs k a⟩
  have f {N' : Type} [Ring N'] (φ : N →+* N') : solve (φ <| out ·) (φ <| eqs · ·) (fun a => N' ∙ φ (p a)) = t.space φ := by
    ext; simp only [t, mem_solve, System.mem_mk, Ideal.mem_span_singleton', Classical.skolem, ← funext_iff (f := fun a => _ * φ (p a))]; simp [mul_assoc]
  simp only [along_span, f]
  rw [show solve out eqs (N ∙ p ·) = t.space (.id N) from f (.id N)]
  exact ⟨inferInstance, along_space ..⟩

namespace Flat
attribute [instance] fι fκ
variable (t : Flat J N) {m m' : Option J → Submodule N N} {f : N}

abbrev map {N N' : Type} (t : Flat J N) (φ : N → N') : Flat J N' := ⟨t.mark, (φ <| t.coef · ·)⟩

def eval (m : Option J → Submodule N N) := solve (t.coef none) (t.coef <| some ·) (m <| t.mark ·)

instance [RegularRing N] [∀ j, Module.Finite N (m j)] : Module.Finite N (t.eval m) := (along_solve (.id N) ..).1

theorem along_eval [RegularRing N] [∀ j, Module.Finite N (m j)] (φ : N →+* N') : along φ (t.eval m) = (t.map φ).eval (along φ <| m ·) := (along_solve ..).2

theorem img_le (c : ∀ k a, Commute (t.coef k a) f) (l : ∀ j, img (m j) f ≤ m' j) : img (t.eval m) f ≤ t.eval m' := Formula.img_le.2 <| by
  rintro _ ⟨v, p, q, rfl⟩
  exact mem_solve.2 ⟨(v · * f), fun i => l _ (mul_mem_img (p i)), fun k => by simpa [dotProduct, Finset.sum_mul, (c _ _).right_comm] using congr($(q k) * f),
    by simp [dotProduct, Finset.sum_mul, (c _ _).right_comm]⟩

theorem img_eq (c : ∀ k a, Commute (t.coef k a) f) (l : ∀ j, img (m j) f ≤ m' j) {g} (c' : ∀ k a, Commute (t.coef k a) g) (l' : ∀ j, img (m' j) g ≤ m j)
    (e : ∀ j, ∀ v ∈ m' j, v * g * f = v) : img (t.eval m) f = t.eval m' := (t.img_le c l).antisymm fun x k => mem_img.2 ⟨_, t.img_le c' l' (mul_mem_img k), by
  obtain ⟨v, p, -, rfl⟩ := k
  simp [dotProduct, Finset.sum_mul, (c _ _).right_comm, (c' _ _).right_comm, e _ _ (p _)]⟩

theorem eval_le {X} (l : ∀ j, m j ≤ X) (k : ∀ a, t.coef none a ∈ keeping X) : t.eval m ≤ X := fun _ ⟨_, p, _, e⟩ => e ▸ sum_mem fun a _ => k a _ (l _ (p a))

theorem lim_eval (t : Flat J (ℕ → R)) (𝒰) (m : Option J → ℕ → Submodule R R) [∀ j i, Module.Finite R (m j i)] :
    lim 𝒰 (fun i => (t.map (· i)).eval (m · i)) = (t.map (UltraPower.mk 𝒰)).eval (lim 𝒰 <| m ·) := by
  simp only [lim, ← along_eval]
  refine congrArg _ (Submodule.ext fun x => ⟨fun h => ?_, fun ⟨v, a, b, c⟩ i => mem_solve.2 ⟨(v · i), (a · i), fun k => by simpa [dotProduct] using congrFun (b k) i, by simp [← c, dotProduct]⟩⟩)
  choose v a b c using fun i => mem_solve.1 (h i)
  exact mem_solve.2 ⟨fun k i => v i k, fun k i => a i k, fun k => funext (by simpa using (b · k)), funext (by simpa)⟩

open Classical in
abbrev formula : Marked.Formula J N Unit where
  conds := .range (Sum.elim (fun k => (none, t.coef (some k))) fun a => (t.mark a, Pi.single a (if t.mark a = none then 0 else 1)))
  finite := Set.finite_range _
  out := .of fun a _ => t.coef none a

theorem mem_sol [AddCommGroup V] [Module N' V] (x : Marked N' N J V) {v} :
    v ∈ x.sol t.formula.conds ↔ (∀ a, v a ∈ x.part (t.mark a)) ∧ ∀ k, x.form (t.coef (some k)) v = 0 := by
  rw [Marked.mem_sol, Set.forall_mem_range, Sum.forall, and_left_comm, and_comm, ← forall_and]
  refine and_congr (forall_congr' fun a => ?_) .rfl
  rw [Marked.form_apply, Fintype.sum_eq_single a (by simp +contextual)]
  cases h : t.mark a <;> simp [h]

theorem exists_uses : ∃ s b, ∀ {N' : Type} [Ring N'] (c : Option t.κ → t.ι → N'),
    (formula ⟨t.mark, c⟩).conds.Uses s ∧ Fintype.card t.ι ≤ b ∧ (formula ⟨t.mark, c⟩).conds.ncard ≤ b := by
  classical
  refine ⟨(Finset.univ.image t.mark).eraseNone, Nat.card (t.κ ⊕ t.ι), fun φ => ⟨⟨Set.finite_range _, by simp; grind⟩, by simp, Finite.card_range_le _⟩⟩
end Flat

variable [AddCommGroup V] [Module R V] {e : R} {N : ℕ}

structure Shows (ρ : R → R) (h : Unfolds V e N) (x : Marked R R J V) (m : Option J → Submodule R R) : Prop where
  le (j) : m j ≤ R ∙ e
  push (j) : h.push (m j) = x.part j
  keeps (c) : ρ c ∈ keeping (R ∙ e)
  act (c v) : x.act (op c) (h.Θ v) = h.Θ (v · * ρ c)

namespace Shows
variable {ρ : R → R} {h : Unfolds V e N} {x : Marked R R J V} {m : Option J → Submodule R R} (s : Shows ρ h x m)
include s

theorem eval_le (t : Flat J R) : (t.map ρ).eval m ≤ R ∙ e := Flat.eval_le _ s.le fun _ => s.keeps _

theorem form {ι : Type} [Fintype ι] (c : ι → R) (v : ι → h.ν → R) : x.form c (h.Θ <| v ·) = h.Θ fun k => ∑ a, v a k * ρ (c a) := by
  simp only [Marked.form_apply, s.act, ← map_sum, Finset.sum_fn]

theorem val (t : Flat J R) : x.val t.formula = (h.trans (LinearEquiv.funUnique Unit R V).symm).push ((t.map ρ).eval m) := by
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨v, k, rfl⟩
  · obtain ⟨a, b⟩ := (t.mem_sol x).1 k
    choose w mem eq using fun i => h.mem_push.1 ((s.push _).ge (a i))
    obtain rfl := funext eq
    exact ⟨_, fun k _ => ⟨(w · k), (mem · k), fun r => congrFun (h.eq_zero (fun k => sum_mem fun a _ => s.keeps _ _ (s.le _ (mem a k))) ((s.form ..).symm.trans (b r))) k, rfl⟩,
      funext fun _ => (s.form ..).symm⟩
  choose w mem z eq using fun i => mem_solve.1 (k i trivial)
  exact ⟨fun a => h.Θ (w · a), (t.mem_sol x).2 ⟨fun a => (s.push _).le ⟨_, fun k _ => mem k a, rfl⟩, fun r => (s.form ..).trans ((congrArg _ (funext (z · r))).trans (map_zero _))⟩,
    funext fun _ => (s.form ..).trans (congrArg h.Θ (funext eq))⟩

protected theorem exc (A B : Flat J R) : Marked.exc (x.val A.formula) (x.val B.formula) = N * exc ((A.map ρ).eval m) ((B.map ρ).eval m) := by
  rw [s.val, s.val, Unfolds.excess_push₂ _ (s.eval_le A) (s.eval_le B)]
end Shows
end GaussianVarieties.Descent
