import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FlandersKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PencilExactness

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W}
  {g e : Point} {I J : W.Part} {N A : W.Sub}

structure Agree (g : Point) (I J : W.Part) : Prop where
  le : Sits g I J
  ge : Sits g J I

namespace Agree

variable {I' J' : W.Part}

theorem of_gap (h : gap g I J = 0) : Agree g I J := ⟨(gap_eq_zero.1 h).1, (gap_eq_zero.1 h).2⟩

theorem gap (h : Agree g I J) : gap g I J = 0 := gap_eq_zero.2 ⟨h.1, h.2⟩

theorem of_eq (h : I = J) : Agree g I J := ⟨.of_le h.le, .of_le h.ge⟩

theorem refl (I : W.Part) : Agree g I I := of_eq rfl

theorem symm (h : Agree g I J) : Agree g J I := ⟨h.2, h.1⟩

theorem trans (h : Agree g I J) (k : Agree g J J') : Agree g I J' := ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem sup (h : Agree g I J) (k : Agree g I' J') : Agree g (I ⊔ I') (J ⊔ J') := ⟨h.1.sup k.1, h.2.sup k.2⟩

theorem inf (h : Agree g I J) (k : Agree g I' J') : Agree g (I ⊓ I') (J ⊓ J') := ⟨h.1.inf k.1, h.2.inf k.2⟩

theorem span (h : Agree g I J) (e) : Agree (g + e) (span e I) (span e J) := ⟨h.1.span e, h.2.span e⟩

theorem exc (h : Agree g I J) (k : Agree g I' J') : exc g I I' = exc g J J' := excess_congr_of_gap_eq_zero h.gap k.gap

theorem size (h : Agree g I J) : I.size g = J.size g := le_antisymm h.1.size_le h.2.size_le

theorem of_sup (h : Sits g J I) : Agree g I (I ⊔ J) := ⟨.of_le le_sup_left, .sup_le (.of_le le_rfl) h⟩

end Agree

theorem span_sup_bot (e) (I : W.Part) : 𝒟.span e (I ⊔ 𝒟.bot) = 𝒟.span e I := by rw [𝒟.span_sup, 𝒟.span_bot]; exact sup_right_idem ..

variable (fine : 𝒟.IsFine)

include fine in
theorem agree_span (h : 𝒟.Def g I) (e e') : Agree (g + e + e') (span (e + e') I) (span e' (span e I)) :=
  add_assoc g e e' ▸ ⟨(fine.plain h).sits_span_span e e', .of_le (span_span ..)⟩

include fine in
theorem sits_bot (h : 𝒟.Def g I) (e) : Sits (g + e) 𝒟.bot (span e I) := Sits.mono (fine.gen e h.has).le le_rfl (span_mono e (h.bot_le fine))

variable (𝒟) in
structure IsModule (g : Point) (I : W.Part) : Prop where
  isDef : ∃ J, 𝒟.Def g J ∧ Agree g I J
  gen (e : Point) : Sits (g + e) I (span e I)

theorem IsModule.of_spans (h : 𝒟.Def g J) (s : N.Spans g J) : IsModule 𝒟 g (principal N) :=
  have a : Agree g (principal N) J := by simpa only [add_zero, span_zero] using Agree.of_gap (s 0)
  ⟨⟨J, h, a⟩, fun e => (Agree.of_gap (s e)).1.trans (a.2.span e)⟩

theorem IsModule.sup (h : IsModule 𝒟 g I) (k : IsModule 𝒟 g J) : IsModule 𝒟 g (I ⊔ J) :=
  let ⟨_, i, a⟩ := h.1; let ⟨_, j, b⟩ := k.1
  ⟨⟨_, i.sup j, a.sup b⟩, fun e => (span_sup e I J).symm ▸ (h.2 e).sup (k.2 e)⟩

inductive Early (g : Point) : W.Sub → Prop
  | gen {g₀ δ : Point} {t : ℝ} {N : W.Sub} : g₀ + δ = g → g₀.Pos → δ.Pos → t ∈ Set.Ioo 0 1 → (∀ n, GradedSubmodules.gen ((N n).1 (t • F.deg g₀ n)) = N n) → Early g N
  | sup {N A : W.Sub} : Early g N → Early g A → Early g (N ⊔ A)

variable (𝒟) in
def IsTrue (g : Point) (N : W.Sub) : Prop := IsModule 𝒟 g (principal N) ∧ ∀ t, N.IsTame (g + t)

theorem IsTrue.sup (h : IsTrue 𝒟 g N) (k : IsTrue 𝒟 g A) : IsTrue 𝒟 g (N ⊔ A) :=
  ⟨(principal_sup N A).symm ▸ h.1.sup k.1, fun t => let ⟨_, i, _⟩ := h.1.1; (h.2 t).sup (k.2 t) (i.has.add t).pos⟩

theorem def_lower {t} (h : 𝒟.Def (g + Dir.slow.by t) I) (plain : 𝒟.Atom = ⊥) (l : 𝒟.low .slow < g .slow) : 𝒟.Def g I := by
  have big {A} (m : A ∈ I) : ∃ N : {N // N ∈ I ∧ 𝒟.Formula g N}, A ≤ N.1 :=
    let ⟨N, f, a, b⟩ := ((h.frequently plain).and_eventually ((Union.eventually_mem I).and (Union.eventually_ge m))).exists
    ⟨⟨N, a, f.move (fun i n => by simp [n]) l⟩, b⟩
  have := (big I.bot_mem).nonempty
  refine (congrArg _ ?_).mp (Family.Def.iSup fun N : {N // N ∈ I ∧ 𝒟.Formula g N} => N.2.2.isDef)
  exact le_antisymm (iSup_le fun N => Order.Ideal.principal_le_iff.2 N.2.1) fun A m =>
    (big m).elim fun N l => le_iSup (fun N : {N // N ∈ I ∧ 𝒟.Formula g N} => (principal N.1 : W.Part)) N (Order.Ideal.mem_principal.2 l)

variable (𝒟) in
structure IsInner (g : Point) (I : W.Part) (N : W.Sub) : Prop where
  isModule : IsModule 𝒟 g (principal N)
  early : Early g N
  tame (t : Point) : N.IsTame (g + t)
  sits (t : Point) : Sits (g + t) (principal N) (span t I)
  lower ⦃g' : Point⦄ : g' + Dir.slow.by 2⁻¹ = g → IsTrue 𝒟 g' N

theorem IsInner.sup (h : IsInner 𝒟 g I N) (k : IsInner 𝒟 g J A) (l : I ≤ J) : IsInner 𝒟 g J (N ⊔ A) :=
  have both := IsTrue.sup ⟨h.1, h.3⟩ ⟨k.1, k.3⟩
  ⟨both.1, h.2.sup k.2, both.2,
    fun t => (principal_sup N A).symm ▸ ((h.4 t).mono le_rfl (span_mono t l)).sup_le (k.4 t), fun _ e => (h.5 e).sup (k.5 e)⟩

namespace IsModule

variable (h : IsModule 𝒟 g I)
include fine h

theorem add (e) : IsModule 𝒟 (g + e) I := by
  obtain ⟨J, j, a⟩ := h.isDef
  have b e : Agree (g + e) I (span e J) := .trans ⟨h.gen e, .of_le (span_le ..)⟩ (a.span e)
  have c e e' : Agree (g + e + e') I (span e' (span e J)) := (add_assoc g e e' ▸ b _).trans (agree_span fine j ..)
  refine ⟨?_, fun e' => (c e e').1.trans ((b e).2.span e')⟩
  obtain ⟨e, t, z, rfl⟩ : ∃ (e' : Point) (t : ℚ≥0), e' .slow = 0 ∧ e' + Dir.slow.by t = e :=
    ⟨Function.update e .slow 0, e .slow, by simp, funext fun i => by cases i <;> simp⟩
  have k := j.span fine z
  rw [← add_assoc]
  exact ⟨_, fine.slow t k, ((c ..).trans ((Agree.of_sup (sits_bot fine j e)).span _)).trans ⟨.of_le (span_le ..), (fine.plain k).sits_slow t⟩⟩

theorem bot : Sits g 𝒟.bot I := let ⟨_, j, a⟩ := h.isDef; a.2.mono (j.bot_le fine) le_rfl

theorem span (e) : Agree (g + e) I (𝒟.span e I) := ⟨(h.gen e).mono le_rfl le_sup_left, .sup_le (.of_le (span_le ..)) ((h.add fine e).bot fine)⟩

theorem excess_add_eq_mul_of_isModule (k : IsModule 𝒟 g J) (t) : exc (g + Dir.slow.by t) I J = (1 + t / g .slow) * exc g I J := by
  have up {I I'} (h : IsModule 𝒟 g I) (i : 𝒟.Def g I') (a : Agree g I I') : Agree (g + Dir.slow.by t) I I' :=
    (Agree.trans ⟨h.gen _, .of_le (span_le ..)⟩ (a.span _)).trans ⟨.of_le (span_le ..), (fine.plain i).sits_slow t⟩
  obtain ⟨I', i, a⟩ := h.isDef
  obtain ⟨J', j, b⟩ := k.isDef
  rw [(up h i a).exc (up k j b), a.exc b, (fine.plain i).excess_add_slow_of_definable (fine.plain j)]

end IsModule

end FormsAsCovers.Summit.Products.First
