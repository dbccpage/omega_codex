import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.TorsionFreeConsequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.EventualTorsion

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Robustness.Compare.Wish

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms

variable {P J : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (w : Wish X H J)

structure IsSupportedOnSites (T : Set Site) : Prop where
  ample (a : Deg H) : a ∈ w.rows ∨ a ∈ w.steps → Weak.ample H a
  nef : ∀ o ∈ w.poles, Covers.Cvx o
  sound (i : J) : letI s := w.letter i; (s.1 ∈ w.all ∧ s.2.1 ∈ w.all) ∧ s.2.2 ∈ X.self.all.sec ↑(s.2.1 - s.1) ∧ Lies T s.2.2

abbrev Word := (w.all ⊕ J) × Fin (d + 1) × Fin (d + 1)

def goal (i : w.Word) : Deg H := i.1.elim (↑) (w.letter · |>.2.1)

noncomputable def word (i : w.Word) : X.self.Ring := i.1.elim (fun a => w.words a.1 i.2) fun j => (w.letter j).2.2 * w.words (w.letter j).1 i.2

abbrev Letter := Bool ⊕ w.Word × Fin (d + 1) × Fin (d + 1)

variable {w}

theorem lies_scalar (z : Subring.center X.self.Ring) (T) : Lies T z.1 := ⟨∅, Set.empty_subset _, Set.countable_empty, fun g _ => FormsAsCovers.Summit.Prime.Inner.central_fixed g z⟩

theorem lies_product {T} {s t : X.self.Ring} (p : Lies T s) (q : Lies T t) : Lies T (s * t) :=
  (lies_prod.2 ⟨p, q⟩).imp fun _ => .imp_right <| .imp_right fun k g e => (smul_mul' ..).trans (congrArg (fun x : X.self.Ring × X.self.Ring => x.1 * x.2) (k g e))

theorem IsSupportedOnSites.word {T} (k : w.IsSupportedOnSites T) : ∀ i : w.Word, w.goal i ∈ w.all ∧ w.word i ∈ X.self.all.sec ↑(w.goal i - 0) ∧ Lies T (w.word i) := by
  have key {a : Deg H} (m : a ∈ w.all) (i : Fin (d + 1) × Fin (d + 1)) : w.words a i ∈ X.self.all.sec ↑(a - 0) ∧ Lies T (w.words a i) :=
    ⟨by simpa only [add_sub_cancel] using Summit.Prime.Pairs.words_mem (𝕐 := X.self) (Weak.isConvex_of_ample (k.ample _ (.inl (base_mem m).1))) (k.nef _ (base_mem m).2) i, 
      lies_product (lies_scalar (Summit.Prime.Pairs.axesAt X.self (a - w.base a) i.1) T) (lies_scalar (Summit.Prime.Pairs.axesAt X.self (w.base a) i.2) T)⟩
  rintro ⟨a | j, i⟩; exacts [⟨a.2, key a.2 i⟩, ⟨(k.sound j).1.2, X.self.all.mul_mem_sub (key (k.sound j).1.1 i).1 (k.sound j).2.1, lies_product (k.sound j).2.2 (key (k.sound j).1.1 i).2⟩]

variable (w) in
noncomputable abbrev spelt (a u : Deg H) (i : w.Word) (j : Fin (d + 1) × Fin (d + 1)) : X.self.Ring :=
  (Summit.Prime.Pairs.axesAt X.self (a - (w.base (w.goal i) + u)) j.1).1 * (w.word i * (Summit.Prime.Pairs.axesAt X.self u j.2).1)

theorem IsSupportedOnSites.lies {T} {a u : Deg H} (k : w.IsSupportedOnSites T) (i : w.Word) (j) (cv : Covers.Cvx (a - (w.base (w.goal i) + u))) (cu : Covers.Cvx u) :
    Lies T (X.self.all.value (X.self.all.of (a + (w.goal i - w.base (w.goal i)) - 0) (w.spelt a u i j))) := by
  have mem : w.spelt a u i j ∈ X.self.all.sec ↑(a + (w.goal i - w.base (w.goal i)) - 0) := X.self.sec_le (le_of_eq (by push_cast; abel))
    (X.self.all.mul ((Summit.Prime.Pairs.divides_at cv).1 j.1) (X.self.all.mul (k.word i).2.1 ((Summit.Prime.Pairs.divides_at cu).1 j.2)))
  rw [Tests.Filtration.value_of mem]; exact lies_product (lies_scalar ..) (lies_product (k.word i).2.2 (lies_scalar ..))

end FormsAsCovers.Summit.Robustness.Compare.Wish

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Robustness.Compare (Wish)

variable {B : Ground} {P ν J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕏.self H d} {R Q : Inner 𝕏.self H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕏.self.C →ₒ B.E} {Θ : Ray 𝕏.self H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : F.Term p R f Θ W) {w : Wish 𝕏 H J}

def HasRow (n : ℕ) : Prop := ∃ k, g k = n • Θ.𝔹.h + S.o

theorem hasRow_of_add_le {t n : ℕ} (k : 1 ≤ t ∧ n + t ≤ W) : (S.termFromRow t).HasRow n :=
  (S.rows (n + t) (mem_Icc.2 (by omega))).imp fun _ e => e.1.trans (by rw [add_smul, add_assoc])

variable (w) in
def AreLetters (n : ℕ) (u : Deg H) (a : w.Letter → Op A.L) : Prop := (∀ i, a i ∈ S.tuple.ops ∧ Lies B.sites (a i)) ∧
  ∀ {c} (O : CellChoice f c) m {X Y} (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (le : X ≤ Y), letI v i := O.φ m (Q.hide (c.loc m (A.ι (a i))))
    ∃ r, (∃ n q e, r = Term.row (S := S) (a := 0) (i := n) m O x y le q p.one e) ∧ v (.inl false) = r.p ∧ ∀ b ∈ w.all,
      ∃ r' : (S.leaf m O le).Row _ _ ((n + 1) • Θ.𝔹.h + (b - w.base b)), v (.inl true) = r'.p ∧
        ∀ i k, w.goal i = b → r.Spells r' (w.spelt ((n + 1) • Θ.𝔹.h) u i k) (v (.inr (i, k)))

set_option maxHeartbeats 1000000 in
theorem exists_letters {n : ℕ} {u : Deg H} (cu : Robustness.Covers.Cvx u) (k : w.IsSupportedOnSites (Q.site ⁻¹' B.sites)) (range : S.HasRow 0 ∧ S.HasRow (n + 1)) (poles : w.poles ⊆ p.degrees)
    (below : ∀ a ∈ w.rows, Robustness.Covers.Cvx (n • Θ.𝔹.h - (a + u))) : ∃ a, S.AreLetters w n u a := by
  obtain ⟨⟨i₀, e₀⟩, i₁, e₁⟩ := range
  choose! z pole using fun b (m : b ∈ w.all) => poles (Wish.base_mem m).2
  have zero : Limit.IsConvex (0 : Deg H).1 := Robustness.Covers.Cvx.zero
  have first : 0 + S.o = g i₀ + #(∅ : Finset (Fin (d + 1))) • (𝔸 i₀).h + 0 := by simp [e₀]
  have last o : (n + 1) • Θ.𝔹.h + o + S.o = g i₁ + #(∅ : Finset (Fin (d + 1))) • (𝔸 i₁).h + o := by rw [e₁, card_empty]; module
  have cv b m : Limit.IsConvex ((n + 1) • Θ.𝔹.h + (b - w.base b)).1 := Limit.Divisors.add_mem (nef Θ _) (p.isConvex (pole b m))
  have each (i : w.Word) (j : Fin (d + 1) × Fin (d + 1)) :=
    exists_lying (S := S) (a := 0) (b := (n + 1) • Θ.𝔹.h + (w.goal i - w.base (w.goal i))) (i := (∅, i₀)) (j := (∅, i₁)) zero (cv _ (k.word i).1) p.one (pole _ (k.word i).1) first (last _)
      (Tests.Filtration.of_mem _ (w.spelt ((n + 1) • Θ.𝔹.h) u i j))
      (k.lies i j ((below _ (Wish.base_mem (k.word i).1).1).add (nef Θ 1)).congr cu (a := (n + 1) • Θ.𝔹.h))
  choose M lies mem val using each
  refine ⟨Sum.elim (fun b => (F.row (∅, cond b i₁ i₀) * F.col (∅, cond b i₁ i₀)) () ()) fun i => M i.1 i.2 () (), Sum.forall.2 ⟨fun a => ⟨one_mem _,
    (((lies_mul (F.lies_row _) (F.lies_col _)).apply ()).apply ()).mono Set.subset_union_left⟩, fun i =>
      ⟨mem .., (lies ..).mono (Set.union_subset Set.subset_union_left (Set.image_preimage_subset ..))⟩⟩,
    fun {c} O m X Y x y le => ⟨_, ⟨(∅, i₀), zero, first, rfl⟩, rfl, fun b l => ⟨Term.row (S := S) (i := (∅, i₁)) m O x y le (cv b l) (pole b l) (last _), rfl, ?_⟩⟩⟩
  rintro i j rfl v τ e
  change _ *ᵥ S.val' m O _ _ = _ at e ⊢
  rw [S.val'_eq m O zero] at e; rw [S.val'_eq m O (cv _ l)]
  exact (val i j O m v _ e).trans (congrArg _ (funext fun _ => Fintype.sum_unique fun u : Unit => look m Q O (M i j) () u * τ))

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
