import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Compare (hit table Mimics IsGuided)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Summit.Model.Over (mem_step)

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub} {a : Deg H} {η : ℝ}
  {S : F.Term p R f Θ W} (O : CellChoice f c) {b u : Deg H}

theorem exists_matrix {K V : Type} [Ring K] {n n' k : ℕ} {q : K → Prop} {M : Matrix (Fin n) (Fin k) K} {x : V → Fin n' → K} {y : V → Fin n → K} {z : V → Fin k → K} (eq : n' = n) (all : ∀ i j, q (M i j))
    (same : ∀ v, HEq (x v) (y v)) (val : ∀ v, y v = M *ᵥ z v) : ∃ M : Matrix _ _ K, (∀ i j, q (M i j)) ∧ ∀ v, x v = M *ᵥ z v := by
  subst eq; exact ⟨M, all, fun v => (eq_of_heq (same v)).trans (val v)⟩

theorem _root_.FormsAsCovers.Summit.Prime.Pairs.Shift.inverts {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ y} {T T' : Leaf H 𝕋 χ} {𝒯 : Set (Deg H)} (e : Shift T T' u) (late : ∀ t ∈ 𝒯, Weak.ample H (t - u))
    (k : IsInverted b (T.Y.mod (T.torsion 𝒯)) y) : IsInverted b (T'.Y.mod (T'.torsion ((· + u) ⁻¹' 𝒯))) y := (e.clean late).inverted k

set_option maxHeartbeats 600000 in
theorem exists_matrix_lift_nearlyRegularRemainder {cv : Cvx u} {le : X ≤ Y} (e : Shift (S.leaf m O le) ((S.beyond cv).leaf m O le) u) (q : Cvx a) (same : ∀ v, HEq ((S.beyond cv).val' m O a (e.map q v)) (S.val' m O (a + u) v))
    (y : Subring.center 𝕐.Ring) (mem : y.1 ∈ 𝕐.all.sec ↑(a + u - 0)) : ∃ M : Matrix _ _ _, (∀ i j, Robustness.Along.IsWellBehaved (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) (M i j)) ∧
      ∀ v, ((S.beyond cv).stem m O le).app a (e.lift a y v).1 = M *ᵥ (S.stem m O le).app 0 v.1 := by
  obtain ⟨M, quiet, val⟩ := exists_matrix_app_eq_mulVec (S := S) m O le (a := 0) Cvx.zero (q.add cv) y mem
  have app {W} (S : F.Term p R f Θ W) a v : (S.stem m O le).app a v = S.val' m O a v := Matrix.one_mulVec _
  obtain ⟨M, quiet, new⟩ := exists_matrix (congrArg R.n (add_assoc a u S.o).symm) quiet (fun v => same (hit (S.leaf m O le).V 0 (a + u) y v)) fun v => (app S _ _).symm.trans (val v)
  refine ⟨M, quiet, fun v => ?_⟩
  rw [e.val_lift q, app]; exact new v.1

end FormsAsCovers.Summit.Prime.Inner.Folding.Term

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)

variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

namespace Summands

variable {J : Type} (s : Summands N W H A h f κ c) {u : κ ⊕ κ → Deg H} (cv : ∀ l, Cvx (u l))

def HaveFacts (w : Wish 𝕏 H J) (Q : Inner 𝕏.self H A) (m : ℕ) (Good : (κ ⊕ κ → Set (Deg H)) → Prop) (μ δ : ℝ) : Prop := ∃ 𝒯 U, Good 𝒯 ∧ s.Inverts m 𝒯 ∧
  Facts w (toHalf (s.pure m 𝒯) Sum.isLeft) U ((d + 1) * μ + δ) ((2 * (d + 3) ^ 4 : ℕ) * δ) ∧ ∀ ⦃𝓑 Z⦄, (∀ l, (s.term l).IsAlong 𝓑 Z) → ∀ a ∈ w.all, Weak.ample H a ∧ s.IsStableUnderFixedScalars m Q (U a) ∧
    ((toHalf (s.pure m 𝒯) Sum.isLeft true).app a).hom.ker ⊓ ((toHalf (s.pure m 𝒯) Sum.isLeft false).app a).hom.ker ≤ U a

def Purges (m n : ℕ) (δ : ℝ) (𝒮 : κ ⊕ κ → Set (Deg H)) : Prop := ∃ (𝒯 : κ ⊕ κ → _) (ε : κ ⊕ κ → ENNReal), ∑ l, ε l ≤ .ofReal δ ∧ ∀ l,
  (s.leaf m l).IsTorsionReduced (𝒯 l) (s.term l).p.degrees (s.term l).Θ.𝔹.h (n + 1) (ε l) ∧ Nonempty (Shift (s.pure m 𝒯 l) ((s.beyond cv).pure m 𝒮 l) (u l))

set_option maxHeartbeats 600000 in
theorem isScalar_moved {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {χ} {T T' : κ ⊕ κ → Leaf H 𝕋 χ} {n n' : κ ⊕ κ → _} {R : ∀ l, Weak.Rows 𝕋.base.C (Weak.ample H) (n l) 𝕏.self.all.sec}
    {R' : ∀ l, Weak.Rows 𝕋.base.C (Weak.ample H) (n' l) 𝕏.self.all.sec} (i : ∀ l, Robustness.Along.Stem (T l) (R l)) (j : ∀ l, Robustness.Along.Stem (T' l) (R' l)) {Z S V} {x y : κ ⊕ κ → 𝕋.base.C}
    {𝒯 : κ ⊕ κ → Set (Deg H)} {r : ∀ l, (T l).Row (x l) (y l) 0} {b : Deg H} (e : ∀ l, Shift (T l) (T' l) (u l)) (p : Cvx b) (q : Cvx (a - b))
    (quiet : ∀ l (y : Subring.center 𝕏.self.Ring), y.1 ∈ 𝕏.self.all.sec ↑(a + u l - 0) → ∃ M : Matrix _ _ _, (∀ i j, Robustness.Along.IsWellBehaved Z (M i j)) ∧
      ∀ v, (j l).app a ((e l).lift a y v).1 = M *ᵥ (i l).app 0 v.1) (k : Robustness.Along.IsScalar Z S ((relation r V).map ((Robustness.Along.down i).app 0)))
    (last : Robustness.Along.IsScalar Z S (Robustness.Along.slice (fun l => (j l).clean ((· + u l) ⁻¹' 𝒯 l)) .univ a)) :
    Robustness.Along.IsScalar Z S ((moved 𝒯 Sum.isLeft V r e a (words 𝕏.self b (a - b))).map ((Robustness.Along.down j).app a)) := by
  rw [Pairs.moved, Submodule.map_sup, Submodule.map_iSup, ← Finset.sup_univ_eq_iSup]
  refine .sup (Finset.sup_induction .bot (fun _ x _ => x.sup) fun m _ => ?_) ?_
  · choose M quiet eq using fun l => quiet l (axesAt _ (a - b) m.1.1 * axesAt _ b m.1.2 * axesAt 𝕏.self (u l) m.2)
      (𝕏.self.sec_le (le_of_eq (by push_cast; abel)) (𝕏.self.all.mul (words_mem p q m.1) ((divides_at (e l).cv).1 m.2)))
    convert k.map (diagOf_entry (x := M) _ ⟨.of_fixed smul_zero, fun _ _ => .zero_right _⟩ quiet) using 1
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · (relation r V)) (LinearMap.ext fun v => .trans (congrArg flatten (funext fun l => eq l (v l))) (mul_flatten ..).symm)
  rwa [← Robustness.Along.map_down (A := dead T' (fun l => (· + u l) ⁻¹' 𝒯 l) Sum.isLeft true a ⊓ dead T' (fun l => (· + u l) ⁻¹' 𝒯 l) Sum.isLeft false a) (fun l => (j l).clean ((· + u l) ⁻¹' 𝒯 l)) fun v =>
    ((Robustness.Along.mem_side (T := fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) Sum.isLeft).and (Robustness.Along.mem_side (T := fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) Sum.isLeft)).trans
      ⟨fun h l _ => by cases l; exacts [h.1 _ (by simp), h.2 _ (by simp)], fun h => by constructor <;> exact fun l _ => h l (by simp)⟩] at last

set_option maxHeartbeats 800000 in
theorem eventually_facts [Countable I] {w : Wish 𝕏 H J} [Finite w.Letter] {S T R n} (k : w.IsSupportedOnSites S) {a : κ ⊕ κ → w.Letter → Op A.L} {η δ μ : ℝ} {ε : κ ⊕ κ → ENNReal} (Q : Inner 𝕏.self H A)
    (site : ∀ l, (s.term l).Q.site = Q.site) (sub : T.Countable ∧ c.IsSub T R) (range : ∀ l, (s.term l).S.HasRow (n + 1) ∧ Cvx (n • (s.term l).Θ.𝔹.h - u l)) (poles : ∀ l, w.poles ⊆ (s.term l).p.degrees)
    (below : ∀ a, a ∈ w.rows ∨ a ∈ w.steps → ∀ l, Cvx (n • (s.term l).Θ.𝔹.h - (a + u l)) ∧ Weak.ample H (u l - d • a)) (letters : ∀ l, (s.term l).S.AreLetters w n (u l) (a l))
    (size : ∑ l, exc (limit (s.Y l)) (limit (s.X l)) < μ) (pure : ∀ l, ∀ᶠ m in hyperfilter ℕ, ∃ 𝒯 : Set (Deg H), (∀ b ∈ 𝒯, Cvx (b - (n + 1) • (s.term l).Θ.𝔹.h)) ∧
      (s.leaf m l).IsTorsionReduced 𝒯 (s.term l).p.degrees (s.term l).Θ.𝔹.h (n + 1) (ε l)) (sum : ∑ l, ε l ≤ .ofReal δ)
    (rel : Matches (fun i l => (s.cell l).lim A (a l i)) η (limit <| s.X ·) (limit <| s.Y ·) (limit R)) (lt : η < δ) (pos : 0 ≤ δ ∧ 0 ≤ μ) :
    ∀ᶠ m in hyperfilter ℕ, (s.beyond cv).HaveFacts w Q m (s.Purges cv m n δ) μ δ := by
  filter_upwards [eventually_relates (c := s.cell s.first) (a := fun i l m => (s.cell l).loc m (A.ι (a l i))) rel s.le lt, eventually_all.2 pure,
    (tendsto_finsetSum univ fun l _ => tendsto_exc_ultralimit (hyperfilter ℕ) (s.Y l) (s.X l)).eventually_le_const size] with m old pure light
  obtain ⟨_, new, -, rfl⟩ := exists_relates Q s.O old (fun i l => Summit.Prime.Lift.lies_loc (c := s.cell l) ((s.term l).S.tuple.isLocal ((letters l).1 i).1) ((letters l).1 i).2 m) fun l =>
    List.forall_mem_cons.2 ⟨(s.low l).imp fun _ k => ⟨k.2.1, k.2.2.1.1 m⟩, List.forall_mem_singleton.2 ((s.high l).imp fun _ k => ⟨k.2.1, k.2.2.1.1 m⟩)⟩
  choose 𝒯 late pure using pure
  replace late l b i : Weak.ample H (b - u l) := add_sub_cancel (s.term l).Θ.𝔹.h (b - u l) ▸
    (Weak.ample H).add (s.term l).Θ.ample.1 (show Cvx (b - u l - (s.term l).Θ.𝔹.h) from ((late l b i).add (range l).2).congr)
  have shifts l : ∃ e : Shift (s.leaf m l) ((s.beyond cv).leaf m l) (u l), ∀ a (q : Cvx a) v,
      HEq (((s.term l).S.beyond (cv l)).val' m (s.outlet l) a (e.map q v)) ((s.term l).S.val' m (s.outlet l) (a + u l) v) := (s.term l).S.exists_shift m (s.outlet l) (cv l) (s.le l)
  choose shift same using shifts
  choose r eq one r' two spells using fun l => (letters l).2 (s.outlet l) m (s.low l) (s.high l) (s.le l)
  have main := @Robustness.Compare.facts_of_spread P (κ ⊕ κ) J w.Letter _ d n 𝕏 H (s.O.𝕋 m) (s.O.χ m) δ μ w _ _ (s.leaf m) ((s.beyond cv).leaf m) 𝒯 (⨅ l, (s.term l).p.degrees) (s.term · |>.Θ.𝔹.h) u ε Sum.isLeft
    (fun l => s.O.φ m (od (proj (c := s.cell l) (s.X l) m))) (fun l => s.O.φ m (od (proj (c := s.cell l) (s.Y l) m))) (s.values Q R m)
    (fun i l => s.O.φ m ((s.term l).Q.hide ((s.cell l).loc m (A.ι (a l i))))) r shift late (by simp only [hide, site]; exact new)
    (fun l => ⟨(pure l).calm, (pure l).fill, fun u i => (pure l).poles u (AddSubmonoid.mem_iInf.1 i l), fun u i => (pure l).few u (AddSubmonoid.mem_iInf.1 i l)⟩) sum pos
    (s.term · |>.Θ.ample.1) (fun o i => ⟨AddSubmonoid.mem_iInf.2 (poles · i), k.nef o i⟩) fun b i => ⟨k.ample b i, below b i⟩
  replace main := main ⟨.inl false, one⟩
  replace main := main fun b i => ⟨(r' · b i), ⟨.inl true, (two · b i)⟩, fun j u k => ⟨.inr ((.inl ⟨b, i⟩, u), j, k), (spells · b i (.inl ⟨b, i⟩, u) (j, k) rfl)⟩⟩
  replace main := main (fun i => ?letters) (fun i => (k.sound i).imp_right And.left) ?size
  refine ⟨fun l => (· + u l) ⁻¹' 𝒯 l, fun b => moved (T' := (s.beyond cv).leaf m) 𝒯 Sum.isLeft (s.values Q R m) r shift b (w.words b), ?good, ?inverts, ?facts, fun 𝓑 Z along b i => ?fair⟩
  case good => exact ⟨𝒯, ε, sum, fun l => ⟨pure l, ⟨(shift l).clean (late l)⟩⟩⟩
  case inverts =>
    intro l o i
    obtain ⟨y, k⟩ := (pure l).poles o i
    have := Shift.inverts (𝕋 := (s.beyond cv).O.𝕋 m) (χ := (s.beyond cv).O.χ m) (T := s.leaf m l) (T' := (s.beyond cv).leaf m l) (shift l) (late l) k
    exact ⟨y, this⟩
  case facts => exact main
  case fair =>
    obtain ⟨p, q⟩ := (Wish.base_mem i).imp (k.ample _ <| .inl ·) (k.nef _)
    have am : Weak.ample H b := add_sub_cancel (w.base b) b ▸ (Weak.ample H).add p q
    have first := isFair_relation (s := s) (𝓑 := 𝓑) (Z := Z) site (isScalar_values sub.1 sub.2) eq (fun l => { along l with }) new.2.2
    have last := isScalar_slice (s := s.beyond cv) (m := m) (𝒯 := fun l => (· + u l) ⁻¹' 𝒯 l) site along am .univ (Q.site ⁻¹' B.sites)
    have all := isScalar_moved (𝕋 := s.O.𝕋 m) (χ := s.O.χ m) (𝒯 := 𝒯) (r := r) (V := s.values Q R m) (S := Q.site ⁻¹' B.sites) (Z := Robustness.Along.scalars m c ((s.O.φ m).comp Q.hide))
      (s.stem (𝓑 := 𝓑) (Z := Z) m fun l => { along l with }) ((s.beyond cv).stem m along) shift (Weak.isConvex_of_ample p) q
    replace all := all fun l => by rw [← hide_eq site l]; exact Term.exists_matrix_lift_nearlyRegularRemainder (s.outlet l) (shift l) (Weak.isConvex_of_ample am) (same l b _)
    replace all := all first last
    refine ⟨am, ?_, ?_⟩
    · exact all
    exact le_sup_right
  · have e := (k.sound i).1.2
    exact ⟨(r' · _ e), ⟨.inl true, (two · _ e)⟩, fun j => Sum.rec (fun u k => ⟨.inr ((.inl ⟨_, e⟩, u), j, k), (spells · _ e (.inl ⟨_, e⟩, u) (j, k) rfl)⟩)
      fun u k => ⟨.inr ((.inr i, u), j, k), (spells · _ e (.inr i, u) (j, k) rfl)⟩⟩
  refine (sum_le_sum fun l _ => (range l).1.elim fun i e => Term.length_le (m := m) (s.outlet l) (s.low l) (s.high l)
    (Term.nef _ _) (i := (∅, i)) (by simpa using e.symm)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => exc_nonneg ..]; exact ENNReal.ofReal_le_ofReal light

end Summands

end FormsAsCovers.Summit.Prime.Inner.Folding
