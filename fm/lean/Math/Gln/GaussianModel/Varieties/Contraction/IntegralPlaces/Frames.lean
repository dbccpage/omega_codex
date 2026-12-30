import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.RankBounds
import Gln.GaussianModel.Varieties.Contraction.LocalOperators
import Gln.GaussianModel.RankTwo.Planes.Matrices.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Laurent Filter Setting Ground Matrix Set
open Maass (Chart)
open Maass.Adic (Admissible)
open RankTwoForms.Planes (Width Adm Entries)
open scoped Kronecker
variable [Ground]

abbrev Slot := Width τ × ℕ

open Cardinal in
@[irreducible] def sites : Slot × Site ⊕ Site ≃ Site := Nonempty.some <| Cardinal.eq.1 <| by
  have : #(Width τ) ≤ 𝔠 := (mk_le_of_injective (f := Width.val) (by rintro ⟨⟩ ⟨⟩ rfl; rfl)).trans
    (by simpa using power_le_power_left aleph0_ne_zero (mk_le_aleph0 (α := τ)))
  simpa [show #Site = 𝔠 from mk_real] using add_eq_right aleph0_le_continuum (by grw [this]; simp)

def onSites (f : Slot ↪ Slot) (g : Site ↪ Site) : Site ↪ Site := sites.symm.toEmbedding.trans (((f.prodMap (.refl _)).sumMap g).trans sites.toEmbedding)
@[simp] theorem onSites_inl (f g s t) : onSites f g (sites (.inl (s, t))) = sites (.inl (f s, t)) := by simp [onSites]
@[simp] theorem onSites_inr (f g t) : onSites f g (sites (.inr t)) = sites (.inr (g t)) := by simp [onSites]

abbrev skip (n : Width τ → ℕ) : Slot ↪ Slot := ⟨fun s => (s.1, s.2 + n s.1), by grind [Function.Injective]⟩

@[irreducible] def baseFrame (Q : Width τ) : RankTwoForms.Planes.Frame matrices Q := (RankTwoForms.Planes.Frame.exists_fresh (W := matrices) Q countable_empty).choose

abbrev Config (i : τ) := ∀ s : Slot, Fin (s.1 i)

def Meets {w : τ → Type} (R : Chart w) {i} (p q : w i) (x y : τ.BasisConfiguration i) : Prop := ∃ c, EqOn x (R.emb i p c) R.sites ∧ EqOn y (R.emb i q c) R.sites

theorem meets_move {w : τ → Type} (R : Chart w) {g : Equiv.Perm Site} {e : Site → Site} (h : ∀ s ∈ (R.sites : Set Site), g s = e s) {i} (p q : w i) (x y) :
    Meets (R.move g) p q x y ↔ Meets R p q (x <| e ·) (y <| e ·) := exists_congr fun _ => by 
  simp only [Chart.move, EqOn, Finset.coe_image, forall_mem_image]; simp +contextual only [g.symm_apply_apply, ← h]

structure Word where
  n : Width τ → ℕ
  w : τ → Type
  [fintype (i) : Fintype (w i)]
  [dec (i) : DecidableEq (w i)]
  head {i} : Config i → w i
  head_eq {i} {x y : Config i} : head x = head y ↔ ∀ Q, ∀ j < n Q, x (Q, j) = y (Q, j)
  onto {i} (p : w i) (y : Config i) : ∃ x, head x = p ∧ ∀ s, x (skip n s) = y s
  chart : Chart w
  mem {s} : s ∈ chart.sites ↔ ∃ Q, ∃ j < n Q, ∃ t ∈ (baseFrame Q).chart.sites, sites (.inl ((Q, j), t)) = s
  meets {i} {p q : Config i} {x y} : Meets chart (head p) (head q) x y ↔
    ∀ Q, ∀ j < n Q, Meets (baseFrame Q).chart (p (Q, j)) (q (Q, j)) (fun t => x (sites (.inl ((Q, j), t)))) fun t => y (sites (.inl ((Q, j), t)))
  poly : τ.Poly fun i => Fintype.card (w i)
  full : matrices.rat.act (chart.kernel fun _ => 1) = 1
attribute [instance] Word.fintype Word.dec

theorem exists_copy_chart {w : τ → Type} [∀ i, DecidableEq (w i)] (R : Chart w) (full : matrices.rat.act (R.kernel fun _ => 1) = 1) (e : Site ↪ Site) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ (R.sites : Set Site), g s = e s) ∧ matrices.rat.act ((R.move g).kernel fun _ => 1) = 1 :=
  (Site.exists_extend R.sites.countable_toSet e.injective.injOn).imp fun g h => ⟨h, Lin.Map.graph_injective (by rw [← matrices.rat.perm_act _ _ .one, full, Hom.map_graph, Hom.onMap_one])⟩

namespace Word
variable (W V : Word)

abbrev one : Word := ⟨0, fun _ => Unit, fun _ => (), by simp, fun _ y => ⟨y, rfl, fun _ => rfl⟩, .unit τ, by simp, by simp [Meets, Chart.unit], .const 1, matrices.rat.act_unit⟩

open Classical in
abbrev letter (Q : Width τ) : Word :=
  have h := exists_copy_chart (baseFrame Q).chart (by simpa [RankTwoForms.Planes.Acts.act_one] using ((baseFrame Q).act_eq (Rat.castHom _) .one).symm)
    ⟨fun t => sites (.inl ((Q, 0), t)), by simp [Function.Injective]⟩
  have lt (R j) : j < (Pi.single Q 1 : _ → ℕ) R ↔ R = Q ∧ j = 0 := by grind
  { n := Pi.single Q 1, w i := Fin (Q i), head x := x (Q, 0), chart := (baseFrame Q).chart.move h.choose, poly := by simpa using Q.poly, full := h.choose_spec.2
    head_eq := by simp [lt]
    onto {i} p y := ⟨fun s => if h : s.1 = Q then s.2.casesOn (h ▸ p) (y ⟨s.1, ·⟩) else y s, by simp, fun ⟨R, j⟩ => by
      change (dite ..) = _; obtain rfl | e := eq_or_ne R Q <;> simp [*]; rw [Pi.single_eq_of_ne e]; rfl⟩
    mem {s} := by rw [Chart.move_sites, Finset.image_congr h.choose_spec.1]; simp [lt, and_assoc]
    meets {_ _ _ _ _} := (meets_move _ h.choose_spec.1 ..).trans (by simp [lt]) }

def far : Equiv.Perm Site := (exists_copy_chart _ V.full (onSites (skip W.n) (.refl _))).choose
theorem far_eq : ∀ s ∈ (V.chart.sites : Set Site), W.far V s = onSites (skip W.n) (.refl _) s := (exists_copy_chart _ V.full _).choose_spec.1

theorem mem_far {s} : s ∈ (V.chart.move (W.far V)).sites ↔ ∃ Q, ∃ j < V.n Q, ∃ t ∈ (baseFrame Q).chart.sites, sites (.inl ((Q, j + W.n Q), t)) = s := by
  rw [Chart.move_sites, Finset.image_congr (W.far_eq V)]; simp only [Finset.mem_image, V.mem]; aesop

theorem disjoint : Disjoint W.chart.sites (V.chart.move (W.far V)).sites := Finset.disjoint_left.2 fun s a b => by
  obtain ⟨_, _, _, _, _, rfl⟩ := W.mem.1 a; obtain ⟨_, _, _, _, _, e⟩ := (W.mem_far V).1 b
  simp at e; grind

omit [Ground] in
theorem forall_lt_add {P : ℕ → Prop} {a b} : (∀ j < a + b, P j) ↔ (∀ j < a, P j) ∧ ∀ j < b, P (j + a) :=
  ⟨by grind, fun h j l => if k : j < a then h.1 j k else by simpa [not_lt.1 k] using h.2 (j - a) (by omega)⟩

abbrev mul : Word where
  n Q := W.n Q + V.n Q
  w i := W.w i × V.w i
  head x := (W.head x, V.head fun s => x (skip W.n s))
  head_eq := by simp only [Prod.mk.injEq, W.head_eq, V.head_eq, forall_lt_add, forall_and]; intros; rfl
  onto p y := by
    obtain ⟨z, a, b⟩ := V.onto p.2 y; obtain ⟨x, c, d⟩ := W.onto p.1 z
    refine ⟨x, Prod.ext c ((congrArg _ (funext d)).trans a), fun ⟨Q, j⟩ => ?_⟩
    exact ((congrArg (β := Fin (Q _)) (fun j => x (Q, j)) (show j + (W.n Q + V.n Q) = j + V.n Q + W.n Q by omega)).trans ((d (Q, j + V.n Q)).trans (b (Q, j))) :)
  chart := .tens _ _ (W.disjoint V)
  mem {s} := by rw [Chart.tens_sites, Finset.mem_union, W.mem, mem_far, ← not_iff_not]; simp only [not_or, not_exists, not_and, forall_lt_add, forall_and]
  meets {i p q x y} := by
    have e {p q} : Meets (.tens _ _ (W.disjoint V)) p q x y ↔ Meets W.chart p.1 q.1 x y ∧ Meets (V.chart.move (W.far V)) p.2 q.2 x y := by
      have d := @Finset.disjoint_right.1 (W.disjoint V)
      simp +contextual only [Meets, Chart.tens, Finset.coe_union, eqOn_union]
      simp +contextual only [EqOn, Finset.mem_coe, Finset.piecewise, d, ↓reduceIte, Prod.exists]
      exact ⟨fun ⟨a, b, h, k⟩ => ⟨⟨a, h.1, k.1⟩, b, h.2, k.2⟩, fun ⟨⟨a, h⟩, b, k⟩ => ⟨a, b, ⟨h.1, k.1⟩, h.2, k.2⟩⟩
    rw [e, W.meets, meets_move _ (W.far_eq V)]; simp only [V.meets, forall_lt_add, forall_and, onSites_inl]; rfl
  poly := by simpa using W.poly.mul V.poly
  full := by simpa [W.full, far, (exists_copy_chart _ V.full _).choose_spec.2] using matrices.rat.act_tens _ _ (W.disjoint V) .one .one

abbrev frame {O : Type} [Ring O] [Algebra Qbar O] (shift : O →ₐ[Qbar] O) : Contract.Frame Config O where
  w := W.w
  head := W.head
  tail x s := x (skip W.n s)
  ext a b := funext fun ⟨Q, j⟩ => (forall_lt_add (b := j + 1)).2 ⟨W.head_eq.1 a Q, fun j _ => congrFun b (Q, j)⟩ j (by omega)
  shift := shift

variable {W V}

theorem kernel_eq (e : W.n = V.n) {a : ∀ i, Matrix _ _ ℚ} {b} (h : (W.frame (.id _ Qbar)).ker a = (V.frame (.id _ Qbar)).ker b) : W.chart.kernel a = V.chart.kernel b := by
  ext i x y
  have l {p q : Config i} : W.chart.Links (W.head p) (W.head q) x y ↔ V.chart.Links (V.head p) (V.head q) x y :=
    and_congr (by rw [show W.chart.sites = V.chart.sites by ext; rw [W.mem, V.mem, e]]) (W.meets.trans (e ▸ V.meets.symm))
  have key {p q : Config i} (t : ∀ s, p (skip W.n s) = q (skip W.n s)) (k : W.chart.Links (W.head p) (W.head q) x y) : W.chart.kernel a i x y = V.chart.kernel b i x y := by
    rw [k.kernel, (l.1 k).kernel]
    exact (ite_eq_left (funext t)).symm.trans ((congrFun₃ h i p q).trans (ite_eq_left (funext (by rw [e] at t; exact t))))
  have ex (W : Word) (u v : W.w i) : ∃ p q, W.head p = u ∧ W.head q = v ∧ ∀ s, p (skip W.n s) = q (skip W.n s) := by
    choose f a b using fun u => W.onto (i := i) u fun s => ⟨0, s.1.pos i⟩
    exact ⟨_, _, a u, a v, fun s => (b ..).trans (b ..).symm⟩
  by_contra n
  refine n ((Chart.kernel_eq_zero fun u v k => ?_).trans (Chart.kernel_eq_zero fun u v k => ?_).symm)
  · obtain ⟨p, q, rfl, rfl, t⟩ := ex W u v; exact (n (key t k)).elim
  · obtain ⟨p, q, rfl, rfl, t⟩ := ex V u v; exact (n (key (e ▸ t) (l.2 k))).elim

end Word
end GaussianVarieties.Integral
