import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.TupleGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.FractionPole

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term
section

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Ground.Cell (limit)
open Robustness.Compare (hit kos_add coef_mem differential_eq)
open Robustness.Link (kos differential)
open Pairs

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub} {a : Deg H} {η : ℝ}
  {S : F.Term p R f Θ W} (O : CellChoice f c) (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y)

local notation "𝐝" i:max => g (Prod.snd i) + #(Prod.fst i) • Window.h (𝔸 (Prod.snd i))

theorem exists_lying_fraction {u : Deg H} {y y' : Subring.center 𝕐.Ring} {i j : Finset (Fin (d + 1)) × ν} {b v : Deg H} {s} (q : Cvx a.1) (r : Cvx b.1) (k : p.Mem u y) (n : p.Mem v y') (e : a + S.o = 𝐝 i + u) (e' : b + S.o = 𝐝 j + v)
    (mem : s ∈ 𝕐.all.deg H (b - a)) {T} (on : Lies T (𝕐.all.value s)) {𝓞} (pole : v ∈ 𝓞) (up : Cvx (𝐝 j - 𝐝 i).1) :
    ∃ M : Matrix Unit Unit (Op A.L), Lies (B.rows ∪ Q.site '' T) (M () ()) ∧ F.IsFraction p 𝓞 (M () ()) ∧
      ∀ {c} (O : CellChoice f c) m w t, S.down m O q w = look m Q O (Q.act (𝐝 i) (a + S.o) (fun _ => y) * F.col i) *ᵥ t →
      S.down m O r ((((S.weak O).V m).act a b s).hom w) = look m Q O (Q.act (𝐝 j) (b + S.o) (fun _ => y') * F.col j) *ᵥ look m Q O M *ᵥ t := by
  have x : Joins (𝐝 i) (a + S.o) (fun _ => y.1) := e ▸ Poles.joins k (F.isConvex i); have x' : Joins (𝐝 j) (b + S.o) (fun _ => y'.1) := e' ▸ Poles.joins n (F.isConvex j)
  have o := Joins.twist (s := fun _ => 𝕐.all.value s) ⟨q, r, fun _ => Tests.Filtration.value_mem mem⟩ S.cv
  obtain ⟨M, f, eq⟩ : ∃ M, p.Fraction (𝐝 i) (𝐝 j) M ∧ Q.act (𝐝 j) (b + S.o) (fun _ => y') * M = Q.act _ _ ((fun _ => 𝕐.all.value s) * fun _ => y.1) := by
    have := o.mul x; rw [e'] at this ⊢; exact Poles.exists_fraction n (F.isConvex j) this
  have lies : Lies (B.rows ∪ Q.site '' T) M := by
    have whole := lies_mul (lies_pi.2 fun i => lies_pi.2 (Summit.Prime.Lift.lies_act (R := Q) o (lies_pi.2 fun _ => on) i)) ((lies_scalar y x).mono Set.subset_union_left)
    rw [Q.mul x o] at whole
    obtain ⟨U, sub, count, fix⟩ := lies_prod.2
      ⟨whole, (lies_prod.2 ⟨lies_scalar (Q := Q) y' x', lies_scalar (Q := Q) 1 (.one (F.isConvex j))⟩).mono Set.subset_union_left⟩
    obtain ⟨V, -, inv, -⟩ := e'.symm ▸ p.inv n (F.isConvex j)
    have unique {M : Matrix (Fin (Q.n (𝐝 j))) (Fin (Q.n (𝐝 i))) (Op A.L)} (k : Q.act (𝐝 j) (𝐝 j) 1 * M = M) : V * (Q.act (𝐝 j) (b + S.o) (fun _ => y') * M) = M := by rw [← Matrix.mul_assoc, inv, k]
    refine ⟨U, sub, count, fun γ k => ?_⟩
    obtain ⟨f₁, f₂, f₃⟩ := (Prod.ext_iff.1 (fix γ k)).imp_right Prod.ext_iff.1
    exact (unique ((congrArg (· * γ • M) f₃).symm.trans ((copy_mul ..).symm.trans (congrArg _ f.one)))).symm.trans
      ((congrArg (V * ·) ((congrArg (· * γ • M) f₂).symm.trans ((copy_mul ..).symm.trans ((congrArg _ eq).trans (f₁.trans eq.symm))))).trans (unique f.one))
  refine ⟨F.row j * M * F.col i, ((lies_mul (lies_mul ((F.lies_row j).mono Set.subset_union_left) lies) ((F.lies_col i).mono Set.subset_union_left)).apply ()).apply (),
    ⟨j, i, M, f, up, rfl, v, pole, y', by have := o.mul x; rw [e'] at this eq; exact ⟨_, n, this, eq⟩⟩,
    fun O m w t val => ((S.onto O m).val_act q r mem w).trans ((congrArg (look m Q O (Q.act _ _ _) *ᵥ ·) val).trans ?_)⟩
  rw [mulVec_mulVec, mulVec_mulVec, ← look_mul (act_mem (h := h) o) (mul_mem (act_mem x) (F.col_mem i)), ← look_mul (mul_mem (act_mem x') (F.col_mem j)) (mul_mem (mul_mem (F.row_mem j) f.1) (F.col_mem i)),
    ← Matrix.mul_assoc, Q.mul x o, ← eq]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (F.col j), F.col_row, ← Matrix.mul_assoc (Q.act (𝐝 j) (𝐝 j) 1), f.one]
end


open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Robustness.Compare (Wish)

variable {B : Ground} {P ν J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕏.self H d} {R Q : Inner 𝕏.self H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕏.self.C →ₒ B.E} {Θ : Ray 𝕏.self H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : F.Term p R f Θ W) {w : Wish 𝕏 H J}

set_option maxHeartbeats 800000 in
theorem exists_fractions {n : ℕ} {u : Deg H} (cu : Robustness.Covers.Cvx u) (k : w.IsSupportedOnSites (Q.site ⁻¹' B.sites)) (range : S.HasRow 0 ∧ S.HasRow (n + 1)) (poles : w.poles ⊆ p.degrees)
    (below : ∀ a ∈ w.rows, Robustness.Covers.Cvx (n • Θ.𝔹.h - (a + u))) : ∃ a, (∀ i, F.IsFraction p (insert 0 w.poles) (a i)) ∧ S.AreLetters w n u a := by
  obtain ⟨⟨i₀, e₀⟩, i₁, e₁⟩ := range
  choose! z pole using fun b (m : b ∈ w.all) => poles (Wish.base_mem m).2
  have zero : Limit.IsConvex (0 : Deg H).1 := Robustness.Covers.Cvx.zero
  have first : 0 + S.o = g i₀ + #(∅ : Finset (Fin (d + 1))) • (𝔸 i₀).h + 0 := by simp [e₀]
  have last o : (n + 1) • Θ.𝔹.h + o + S.o = g i₁ + #(∅ : Finset (Fin (d + 1))) • (𝔸 i₁).h + o := by rw [e₁, card_empty]; module
  have cv b m : Limit.IsConvex ((n + 1) • Θ.𝔹.h + (b - w.base b)).1 := Limit.Divisors.add_mem (nef Θ _) (p.isConvex (pole b m))
  have each (i : w.Word) (j : Fin (d + 1) × Fin (d + 1)) :=
    exists_lying_fraction (𝓞 := insert 0 w.poles) (S := S) (a := 0) (b := (n + 1) • Θ.𝔹.h + (w.goal i - w.base (w.goal i))) (i := (∅, i₀)) (j := (∅, i₁)) zero (cv _ (k.word i).1) p.one (pole _ (k.word i).1) first (last _)
      (Tests.Filtration.of_mem _ (w.spelt ((n + 1) • Θ.𝔹.h) u i j))
      (k.lies i j ((below _ (Wish.base_mem (k.word i).1).1).add (nef Θ 1)).congr cu (a := (n + 1) • Θ.𝔹.h)) (.inr (Wish.base_mem (k.word i).1).2)
      ((congrArg Robustness.Covers.Cvx (by simp [e₀, e₁])).mp (nef Θ (n + 1)))
  choose M lies mem val using each
  refine ⟨Sum.elim (fun b => (F.row (∅, cond b i₁ i₀) * F.col (∅, cond b i₁ i₀)) () ()) fun i => M i.1 i.2 () (),
    Sum.forall.2 ⟨fun _ => .one (Set.mem_insert ..) _, fun _ => mem ..⟩, Sum.forall.2 ⟨fun a => ⟨one_mem _,
    (((lies_mul (F.lies_row _) (F.lies_col _)).apply ()).apply ()).mono Set.subset_union_left⟩, fun i =>
      ⟨(mem ..).mem, (lies ..).mono (Set.union_subset Set.subset_union_left (Set.image_preimage_subset ..))⟩⟩,
    fun {c} O m X Y x y le => ⟨_, ⟨(∅, i₀), zero, first, rfl⟩, rfl, fun b l => ⟨Term.row (S := S) (i := (∅, i₁)) m O x y le (cv b l) (pole b l) (last _), rfl, ?_⟩⟩⟩
  rintro i j rfl v τ e
  change _ *ᵥ S.val' m O _ _ = _ at e ⊢
  rw [S.val'_eq m O zero] at e; rw [S.val'_eq m O (cv _ l)]
  exact (val i j O m v _ e).trans (congrArg _ (funext fun _ => Fintype.sum_unique fun u : Unit => look m Q O (M i j) () u * τ))

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
