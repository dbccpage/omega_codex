import Gln.GaussianModel.Varieties.Contraction.Kernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function TensorProduct Local Local.Value
open Jets (rlen)

attribute [local irreducible] Value.eval Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} {z : G.O}

theorem Local.Value.Hom.inf_ker {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
    [∀ i, IsScalarTower A (T i) (P i)] {𝔣 : G.Frame} [G.Has 𝔣] {𝒯 : Bounds A T} {Q Q' : G.Value Λ} {f} (h : Q.Hom Q' f) (N E) :
    Q.sub P 𝔣 𝒯 N ⊓ E ⊓ (Q.map _ _ _ Q' f).ker = Q.sub P 𝔣 𝒯 (N ⊓ f.ker) ⊓ E := by
  ext; simp [mem_sub, Tens.ext_iff, h.eval, forall_and, and_right_comm]

theorem Based.dfc_sub_inf_part_le {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
    [∀ i, IsScalarTower A (T i) (P i)] {𝔣 : G.Frame} [G.Has 𝔣] {𝒯 : Bounds A T} {E : ∀ i, Set (P i)} {β} (b : Based 𝔣 𝒯 E β) {C : ℝ} (p : ∀ i, 0 < Fintype.card (𝔣.w i))
    (l : ∀ i, Fintype.card (β i) ≤ C * Fintype.card (𝔣.w i)) {Q : G.Value Λ} {N : ℤ → Submodule Λ Q} (fine : ∀ g, Q.Fine z (N g)) {n} {x : Fin n → End Λ Q} {y : _ → End Λ _}
    (ax : Axes N x fun _ => 1) (lin : ∀ j, Q.Linear Q (x j)) (xy : ∀ j l s, Q.eval l (y j s) = x j (Q.eval l s)) (g) :
    koszulHomologyLength₄ (fun g => Q.sub P 𝔣 𝒯 (N g) ⊓ Q.part 𝔣 𝒯 E) y (fun _ => 1) g ≤ C * koszulHomologyLength₄ N x (fun _ => 1) g := by
  obtain ⟨r, m, -, k⟩ := b.exists_ratio p l
  have := fun g => (fine g).fin
  refine (defect_le_of_near (r := r) (fun Q N => Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) (fun Q => Q.eval) (fun _ _ => Tens.ext) (fun _ _ m => mem_sub.1 m.1)
    (fun Q Q' f _ _ h s m n => ⟨_, ⟨mem_sub.2 fun l => h.hom.eval l s ▸ n l, mem_part.2 fun l z => by rw [h.hom.eval, mem_part.1 m.2 l z, map_zero]⟩, (h.hom.eval · s)⟩)
    le_rfl (fun _ _ f => ⟨(k f).1, by simp [(k f).2]⟩) fine lin xy _ g).trans ?_
  simpa using mul_le_mul_of_nonneg_right m.2 ax.nonneg

namespace Layout.Kernel
variable {L : Layout S G} {X : Variety A} [e : Embedded X S] {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} (K : L.Kernel X tw c C) (M : G.Mod Λ (L.integral X))

def value : G.Value Λ := (K.half M).toValue

def part (N : Submodule Λ M) (p : ℕ) : Submodule Λ (K.value M) := K.piece M N p

def axis (j : Fin (S.width + 1)) : End Λ (K.value M) := (K.half M).smul fun i => (e.axes (L.u i)).val j ⊗ₜ 1

abbrev free := K.full M (fun _ => X.A) L.frame

def δ (p : ℕ) : End Λ (L.sec X (K.value M)) := (K.free M).smul (K.diff p)

omit [BigLength Λ] in
theorem linear_δ (p) : (L.sec X (K.value M)).Linear _ (K.δ M p) := (K.has_diff p).linear (K.free M)
theorem linear_axis (j) : (K.value M).Linear _ (K.axis M j) := ((L.has_axis X j).tmul Bounds.has_one).linear (K.half M)

variable {M} {N : ℤ → Submodule Λ M}

theorem fine_part [Central z] {N} (h : M.Fine z N) (p) : (K.value M).Fine z (K.part M N p) := K.fine_piece h p

theorem exists_ratio (p) : ∃ r ∈ Set.Icc 0 (C p), ∀ {M : G.Mod Λ _} {N}, M.Fine z N → rlen Λ (K.part M N p) = r * rlen Λ N :=
  have ⟨r, m, _, q⟩ := (K.based p).exists_ratio K.pos (K.card_le p)
  ⟨r, m, fun f => (q f).2⟩

theorem dfc_part_le_degreeDefect (h : L.Sheaf X z M N) (p a) : koszulHomologyLength₄ (fun a => K.part M (N a) p) (K.axis M) (fun _ => 1) a ≤ C p * L.degreeDefect X M N a :=
  (K.based p).dfc_sub_inf_part_le K.pos (K.card_le p) h.fine h.axes (fun j => (L.has_axis X j).linear M)
    (fun j l s => (M.eval_smul (L.has_axis X j) Bounds.has_one l s).trans (by simp; rfl)) a

variable (M) in
def ops : Subring (End Λ (K.free M)) := .closure ((K.free M).smul '' {b | K.Whole b})

theorem local_of_mem {u} (h : u ∈ K.ops M) : (K.free M).Linear _ u ∧ ∀ m, ∀ s ∈ L.mark X (K.half M).toValue ⊥ m, u s ∈ L.mark X (K.half M).toValue ⊥ m := by
  induction h using Subring.closure_induction with
  | mem _ h =>
    obtain ⟨b, h, rfl⟩ := h
    replace h := Whole.has h
    have ⟨_, ⟨H, H', a, a', l⟩, k⟩ := h
    refine ⟨h.linear _, fun m s => (Mod.Maps.mark (M := K.half M) a a' (by simp +contextual [Mod.Maps]) fun i t _ x n => ?_).smul fun i => l i (k i)⟩
    rw [show LinearMap.lTensor Qbar _ x = 1 ⊗ₜ t * x by clear n; induction x <;> simp [mul_add, *]]
    exact Ideal.mul_mem_left _ _ n
  | zero => exact ⟨fun _ _ => (map_zero _).symm, fun _ _ _ => zero_mem _⟩
  | one => exact ⟨fun _ _ => rfl, fun _ _ => id⟩
  | add _ _ _ _ a b => exact ⟨fun x q => (congrArg₂ _ (a.1 x q) (b.1 x q)).trans (map_add ..).symm, fun m s n => add_mem (a.2 m s n) (b.2 m s n)⟩
  | neg _ _ a => exact ⟨fun x q => (congrArg Neg.neg (a.1 x q)).trans (map_neg ..).symm, fun m s n => neg_mem (a.2 m s n)⟩
  | mul u _ _ _ a b => exact ⟨fun x q => (congrArg u (b.1 x q)).trans (a.1 ..), fun m s n => a.2 m _ (b.2 m s n)⟩

variable (M) in
def IsOp (u : End Λ (L.sec X (K.value M))) : Prop := (K.ops M).carrier u

theorem IsOp.local {K : L.Kernel X tw c C} {u} : K.IsOp M u → (L.sec X (K.value M)).Linear _ u ∧ ∀ m, ∀ s ∈ L.mark X (K.value M) ⊥ m, u s ∈ L.mark X (K.value M) ⊥ m := K.local_of_mem

omit [BigLength Λ] in
variable (M) in
theorem axes_eq : L.axes X (L.sec X (K.value M)) = K.right M (fun _ => X.A) L.frame := funext fun i => LinearMap.ext fun s => Tens.ext fun l =>
  (Value.eval_smul _ (L.has_axis' X i) l s).trans (((K.half M).eval_smul Bounds.has_one (L.has_axis' X i) l s).trans (by rw [Mod.smul_one]; rfl)).symm

theorem exists_split (h : L.Sheaf X z M N) (p) : ∃ R x, Split R (fun q g => L.top X (K.value M) (K.part M (N (g.1 + tw (p + q))) (p + q)) (g.2.1 + tw (p + q) : ℤ))
    x (L.axes X (L.sec X (K.value M))) c (K.δ M (p + 1)) (K.δ M p) ∧ (∀ j l s, (K.value M).eval l (x j s) = K.axis M j ((K.value M).eval l s)) ∧
    (∀ u ∈ R, (L.sec X (K.value M)).Linear _ u ∧ ∀ m, ∀ s ∈ L.mark X (K.value M) ⊥ m, u s ∈ L.mark X (K.value M) ⊥ m) ∧ ∀ {u}, u ∈ R → K.IsOp M u := by
  rw [axes_eq]
  exact ⟨K.ops M, K.left M _ L.frame, K.split (E := fun _ => X.A) (D := fun a i => X.deg (e.degree fun k => ⌈(a * L.u i k : ℚ)⌉)) L.frame h.maps
    (fun a n i f m g k => X.mul_mem m k (by rw [degree_int, degree_int]; module)) p,
    fun j l s => ((K.half M).eval_smul ((L.has_axis X j).tmul Bounds.has_one) Bounds.has_one l s).trans (by simp; rfl), fun _ => K.local_of_mem, id⟩

theorem δ_mem (h : L.Sheaf X z M N) {p a b s} (m : s ∈ L.top X (K.value M) (K.part M (N (a + tw (p + 1))) (p + 1)) (b + tw (p + 1) : ℤ)) :
    K.δ M p s ∈ L.top X (K.value M) (K.part M (N (a + tw p)) p) (b + tw p : ℤ) := by
  obtain ⟨_, _, k, _⟩ := K.exists_split h p
  exact k.right.zero (a, b, 0) m

theorem exists_map {M' : G.Mod Λ _} {f} (h : M.Hom M' f) (l : M.Linear M'.toValue f) : ∃ u, (K.value M).Linear (K.value M') u ∧
    (∀ N p, K.part M N p ⊓ u.ker = K.part M (N ⊓ f.ker) p ∧ ∀ s ∈ K.part M N p, u s ∈ K.part M' (N.map f) p) ∧
    ∀ p s, (K.value M).map _ _ _ _ u (K.δ M p s) = K.δ M' p ((K.value M).map _ _ _ _ u s) :=
  ⟨M.map K.P K.frame K.bounds _ f, l.tens, fun N _ => ⟨h.op.inf_ker N _, fun s m => ⟨mem_sub.2 fun l => ⟨_, mem_sub.1 m.1 l, (h.op.eval l s).symm⟩,
    mem_part.2 fun l z => (h.op.eval l s).trans (by rw [mem_part.1 m.2 l z, map_zero])⟩⟩,
    fun p => ((h.tens (P := K.P) (𝔣 := K.frame) (𝒯 := K.bounds)).tens (P := fun _ => X.A) (𝔣 := L.frame)).smul (K.has_diff p)⟩

variable (M N) in
abbrev smooth (a b : ℤ) := L.top X (K.value M) (K.part M (N (a + tw 1)) 1) (b + tw 1 : ℤ) ⊓ (K.δ M 0).ker

theorem fine_smooth [Central z] [Jets.Base X] (h : L.Sheaf X z M N) (a b) : (L.sec X (K.value M)).Fine z (K.smooth M N a b) :=
  have f := fine_top (L := L) (X := X) (K.fine_part (h.fine (a + tw 1)) 1) (b + tw 1 : ℤ)
  ⟨f.whole.inf fun o q (m : _ = _) => (K.linear_δ M 0 o q).trans (by rw [m, map_zero]), fun q m => f.kill q m.1, have := f.fin; inferInstance⟩

end Layout.Kernel
end GaussianVarieties.Contract
