import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.WordsInProjections

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Filter Topology Finset
open scoped Kronecker
open Fintype (card)

variable {τ : Scale} {J : Type} {Q : J → Width τ} {p : ℕ} [Above p] {α β γ δ : τ → Type}

variable (p) in
structure Const (A : ∀ i, Matrix (α i) (β i) Fld) : Prop where
  admissible : Adic.Admissible A
  integral (i) : Integral p (A i)

theorem Const.of_zero_one {A : ∀ i, Matrix (α i) (β i) Fld} (h : ∀ i u v, A i u v = 0 ∨ A i u v = 1) : Const p A :=
  ⟨.of_zero_one h, fun i u v => by obtain h | h := h i u v <;> simp [h]⟩

variable (Q) in
structure Level where
  q : J → ℕ
  M : Width τ
  short : Short M
  eq (j) : ∀ᶠ i in τ.𝒰, Q j i = q j * M i

theorem Level.ratio (Λ : Level Q) {v x} (h : Λ.M.Ratio v x) (j) : (Q j).Ratio (fun i => Λ.q j * v i) x := h.congr' <| (Λ.eq j).mono fun i e => by
  have : Λ.q j ≠ 0 := left_ne_zero_of_mul (e ▸ ((Q j).pos i).ne')
  simp [e, mul_div_mul_left, this]

theorem Level.scaled (Λ : Level Q) {v : τ → ℕ} (l : ∀ᶠ i in τ.𝒰, v i ≤ Λ.M i) : Scaled Q fun j i => Λ.q j * v i :=
  (Λ.M.exists_ratio (C := 1) (by simpa using l)).imp fun _ => Λ.ratio

theorem Level.le (Λ : Level Q) {v : τ → ℕ} (l : ∀ᶠ i in τ.𝒰, v i ≤ Λ.M i) (j) : ∀ᶠ i in τ.𝒰, Λ.q j * v i ≤ Q j i :=
  (l.and (Λ.eq j)).mono fun _ h => h.2 ▸ Nat.mul_le_mul_left _ h.1

theorem rank_one_kronecker {d} (a : Matrix (Fin d) (Fin d) Fld) : ((1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ a).rank ≤ a.rank * d := by
  convert rank_diagonal_le fun _ : Fin d => a
  · ext u v; by_cases u.1 = v.1 <;> simp [Matrix.one_apply, *]
  · simp [mul_comm]

theorem rank_kronecker_one {d} (a : Matrix (Fin d) (Fin d) Fld) : (a ⊗ₖ (1 : Matrix (Fin d) (Fin d) Fld)).rank ≤ a.rank * d := by
  rw [← Matrix.rank_submatrix _ (.prodComm ..) (.prodComm ..)]
  convert rank_one_kronecker a using 2; ext; simp [Matrix.one_apply]

namespace Words
variable (𝓦 : Words Q p) (sz : τ → ℕ)

inductive Exact : (∀ j i, Matrix (α i × Two (Q j i)) (β i × Two (Q j i)) Fld) → Prop
  | base {A : ∀ i, Matrix (α i) (β i) Fld} {ω} : Const p A → ω ∈ 𝓦.ring → Exact fun j i => A i ⊗ₖ ω j i
  | add {S T} : Exact S → Exact T → Exact fun j i => S j i + T j i

variable [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

structure Formula (T : ∀ j i, Matrix (α i × Two (Q j i)) (β i × Two (Q j i)) Fld) : Prop where
  admissible (j) : Adic.Admissible (T j)
  near {ε : ℝ} : 0 < ε → ∃ S, 𝓦.Exact S ∧ ∀ j, ∀ᶠ i in τ.𝒰, (T j i - S j i).rank ≤ ε * (sz i * Q j i ^ 2)

variable {𝓦 sz} {S T : ∀ j i, Matrix (α i × Two (Q j i)) (β i × Two (Q j i)) Fld} {U : ∀ j i, Matrix (β i × Two (Q j i)) (γ i × Two (Q j i)) Fld}

namespace Exact

theorem mul [Small β] (h : 𝓦.Exact T) (k : 𝓦.Exact U) : 𝓦.Exact fun j i => T j i * U j i := by
  induction h with
  | add _ _ a b => simpa only [Matrix.add_mul] using a.add b
  | base a b => induction k with
    | add _ _ a b => simpa only [Matrix.mul_add] using a.add b
    | base c d => simpa only [Pi.mul_apply, Matrix.mul_kronecker_mul] using base ⟨a.1.mul c.1 Small.poly, fun i => (a.2 i).mul (c.2 i)⟩ (mul_mem b d)

omit [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

theorem admissible (h : 𝓦.Exact T) (j) : Adic.Admissible (T j) := h.rec (fun a b => a.1.kronecker (𝓦.admissible b j)) fun _ _ a b => a.add b

theorem zero : 𝓦.Exact (α := α) (β := β) fun _ _ => 0 := by simpa using base (α := α) (β := β) ⟨.zero, fun _ => .zero⟩ (one_mem 𝓦.ring)

theorem submatrix (h : 𝓦.Exact T) (e : ∀ i, δ i → α i) (f : ∀ i, γ i → β i) : 𝓦.Exact fun j i => (T j i).submatrix (.map (e i) id) (.map (f i) id) :=
  h.rec (fun a b => base ⟨a.1.submatrix e f, fun i _ _ => a.2 i _ _⟩ b) fun _ _ a b => a.add b

end Exact

theorem Exact.formula (h : 𝓦.Exact T) : 𝓦.Formula sz T := ⟨h.admissible, fun _ => ⟨T, h, fun _ => .of_forall fun _ => by simp; positivity⟩⟩

namespace Formula

theorem congr (h : 𝓦.Formula sz S) (e : ∀ j, ∀ᶠ i in τ.𝒰, S j i = T j i) : 𝓦.Formula sz T :=
  ⟨fun j => (h.1 j).congr (e j), fun p => (h.2 p).imp fun _ h => ⟨h.1, fun j => ((h.2 j).and (e j)).mono fun _ h => h.2 ▸ h.1⟩⟩

theorem of_rank_le {α' β' : τ → Type} [∀ i, Fintype (β' i)] {U : ∀ j i, Matrix (δ i × Two (Q j i)) (γ i × Two (Q j i)) Fld}
    {V : ∀ j i, Matrix (α' i × Two (Q j i)) (β' i × Two (Q j i)) Fld} (h : 𝓦.Formula sz T) (k : 𝓦.Formula sz U) (a : ∀ j, Adic.Admissible (V j))
    (l : ∀ T' U', 𝓦.Exact T' → 𝓦.Exact U' → ∃ V', 𝓦.Exact V' ∧ ∀ j i, (V j i - V' j i).rank ≤ (T j i - T' j i).rank + (U j i - U' j i).rank) :
    𝓦.Formula sz V := ⟨a, fun p => by
  obtain ⟨⟨T', a, b⟩, U', c, d⟩ := And.intro (h.2 (half_pos p)) (k.2 (half_pos p))
  exact (l _ _ a c).imp fun _ h => ⟨h.1, fun j => ((b j).and (d j)).mono fun i _ => by have := h.2 j i; rify at this; linarith⟩⟩

theorem add (h : 𝓦.Formula sz S) (k : 𝓦.Formula sz T) : 𝓦.Formula sz fun j i => S j i + T j i :=
  h.of_rank_le k (fun j => (h.1 j).add (k.1 j)) fun _ _ a b => ⟨_, a.add b, fun _ _ => by rw [add_sub_add_comm]; exact rank_add_le ..⟩

theorem mul [Small β] (h : 𝓦.Formula sz T) (k : 𝓦.Formula sz U) : 𝓦.Formula sz fun j i => T j i * U j i :=
  h.of_rank_le k (fun j => (h.1 j).mul (k.1 j) Small.poly) fun T' _ a b => ⟨_, a.mul b, fun j i => (rank_triangle _ (T' j i * U j i) _).trans <| by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]; exact add_le_add (Matrix.rank_mul_le_left ..) (Matrix.rank_mul_le_right ..)⟩

theorem sum {k} {T : ℕ → ∀ j i, Matrix (α i × Two (Q j i)) (β i × Two (Q j i)) Fld} (h : ∀ w < k, 𝓦.Formula sz (T w)) :
    𝓦.Formula sz fun j i => ∑ w ∈ range k, T w j i := by
  simpa only [sum_fn] using sum_induction (s := range k) T (𝓦.Formula sz) (fun _ _ => add) Exact.zero.formula (by simpa)

theorem word [∀ i, DecidableEq (β i)] {ω} (h : ω ∈ 𝓦.ring) : 𝓦.Formula sz fun j i => (1 : Matrix (β i) (β i) Fld) ⊗ₖ ω j i :=
  (Exact.base ⟨.one, fun _ => .one⟩ h).formula

theorem sub [Small β] (h : 𝓦.Formula sz S) (k : 𝓦.Formula sz T) : 𝓦.Formula sz fun j i => S j i - T j i := by
  classical
  refine (h.add (k.mul (word (neg_mem (one_mem _))))).congr fun _ => .of_forall fun _ => ?_
  rw [Pi.neg_apply, Pi.neg_apply, ← neg_one_smul Fld, Matrix.kronecker_smul]; simp [sub_eq_add_neg]

theorem pow [Small β] [∀ i, DecidableEq (β i)] {T} (h : 𝓦.Formula (α := β) (β := β) sz T) : ∀ n : ℕ, 𝓦.Formula sz fun j i => T j i ^ n
  | 0 => by simpa using word (β := β) (one_mem 𝓦.ring)
  | n + 1 => (h.pow n).mul h

theorem submatrix (h : 𝓦.Formula sz T) (e : ∀ i, δ i → α i) (f : ∀ i, γ i → β i) :
    𝓦.Formula sz fun j i => (T j i).submatrix (.map (e i) id) (.map (f i) id) := ⟨fun j => (h.1 j).submatrix .., fun p =>
  let ⟨S, a, b⟩ := h.2 p
  ⟨_, a.submatrix e f, fun j => (b j).mono fun i => le_trans (Nat.cast_le.2 ((T j i - S j i).rank_submatrix_le ..))⟩⟩

theorem diagonal [∀ i, DecidableEq (β i)] (Λ : Level Q) (T : ∀ j i, ℕ → Matrix (Two (Q j i)) (Two (Q j i)) Fld) {pos : ∀ i, β i → ℕ} {c : τ → ℕ}
    (size : ∃ C : ℕ, ∀ᶠ i in τ.𝒰, card (β i) ≤ C * sz i) (le : ∀ᶠ i in τ.𝒰, c i ≤ Λ.M i ∧ ∀ u, pos i u + c i ≤ Λ.M i)
    (lip : ∀ j i u v, v ≤ u → (T j i u - T j i v).rank ≤ (u - v) * Q j i)
    (mem : ∀ v : τ → ℕ, (∀ᶠ i in τ.𝒰, v i + c i ≤ Λ.M i) → (fun j i => T j i (Λ.q j * v i)) ∈ 𝓦.ring)
    (adm : ∀ j, Digits fun i (u v : β i × Two (Q j i)) => T j i (Λ.q j * pos i u.1) u.2 v.2) :
    𝓦.Formula sz fun j i => Matrix.comp _ _ _ _ Fld (.diagonal fun u => T j i (Λ.q j * pos i u)) := by
  refine ⟨fun j => (adm j).of_entries (.of_forall fun i u v => (em (u.1 = v.1)).symm.imp (by simp +contextual) fun h => ⟨u, v, by simp [h]⟩), fun {ε} p => ?_⟩
  obtain ⟨C, size⟩ := size
  obtain ⟨K, big⟩ := exists_nat_gt (C / ε)
  have z : 0 < K := mod_cast (by positivity : 0 ≤ C / ε).trans_lt big
  let w (i) := Λ.M i / K + 1
  refine ⟨∑ k ∈ range K, fun j i => Matrix.diagonal (fun u => if pos i u / w i = k then 1 else 0) ⊗ₖ T j i (Λ.q j * min (k * w i) (Λ.M i - c i)),
    sum_induction _ _ (fun _ _ => Exact.add) .zero fun k _ => .base (.of_zero_one fun _ _ _ => by rw [Matrix.diagonal_apply]; grind) (mem _ (le.mono (by omega))), fun j => ?_⟩
  filter_upwards [size, le, Λ.eq j] with i size le e
  have a (u) : pos i u / w i < K := Nat.div_lt_of_lt_mul (by have := le.2 u; have := Nat.lt_mul_div_succ (Λ.M i) z; unfold w; linarith [(c i).zero_le])
  have b (u) : pos i u / w i * w i ≤ Λ.M i - c i := (Nat.div_mul_le_self ..).trans (Nat.le_sub_of_add_le (le.2 u))
  refine (Nat.cast_le.2 (le_trans (le_of_eq (congrArg _ ?_)) ((rank_diagonal_le fun u => T j i (Λ.q j * pos i u) - T j i (Λ.q j * (pos i u / w i * w i))).trans
    (sum_le_card_nsmul _ _ (Λ.q j * (Λ.M i / K) * Q j i) fun u _ => (lip _ _ _ _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))).trans ?_)))).trans ?_
  · ext u v; by_cases h : u.1 = v.1 <;> simp [Matrix.sum_apply, h, a, b]
  · rw [← Nat.mul_sub]; gcongr; have := Nat.lt_div_mul_add (a := pos i u) (b := w i) (Nat.succ_pos _); exact Nat.le_of_lt_succ (Nat.sub_lt_left_of_lt_add (Nat.div_mul_le_self ..) this)
  · grw [card_univ, smul_eq_mul, size]; push_cast
    grw [Nat.cast_div_le, ← (div_lt_comm₀ p (mod_cast z)).1 big, e]; push_cast; exact le_of_eq (by ring)

section
variable [∀ i, DecidableEq (β i)] (Λ : Level Q) {pos : ∀ i, β i → ℕ} {c : τ → ℕ}
  (size : ∃ C : ℕ, ∀ᶠ i in τ.𝒰, card (β i) ≤ C * sz i) (le : ∀ᶠ i in τ.𝒰, c i ≤ Λ.M i ∧ ∀ u, pos i u + c i ≤ Λ.M i)
include size le

theorem diagonal_proj :
    (𝓦.Formula sz fun j i => Matrix.comp _ _ _ _ Fld (.diagonal fun u => Frobenius.proj _ _ (Λ.q j * pos i u) (Λ.q j * c i) ⊗ₖ 1)) ∧
      𝓦.Formula sz fun j i => Matrix.comp _ _ _ _ Fld (.diagonal fun u => 1 ⊗ₖ Frobenius.proj _ _ (Λ.q j * pos i u) (Λ.q j * c i)) := by
  have line (v : τ → ℕ) (l : ∀ᶠ i in τ.𝒰, v i + c i ≤ Λ.M i) := 𝓦.line_proj (zero_mem _) (Λ.scaled (v := v) (l.mono (by omega)))
    (Λ.scaled (v := c) (l.mono (by omega))) (by simpa only [mul_add] using Λ.le l)
  have adm (j) (f : ∀ i, Two (Q j i) → Fin (Q j i)) : Digits fun i (u v : β i × Two (Q j i)) => shiftedLagrangePoly (Λ.q j * pos i u.1) (Λ.q j * c i) (f i u.2) (f i v.2) :=
    .shiftedLagrangePoly ((𝓦.short j).mul 4) <| (le.and (Λ.eq j)).mono fun i h u v => by have := Nat.mul_le_mul_left (Λ.q j) (h.1.2 u.1); rw [mul_add] at this; omega
  constructor
  · refine diagonal Λ (fun j i v => Frobenius.proj _ _ v (Λ.q j * c i) ⊗ₖ 1) size le (fun j i u v l => ?_) (fun v l => by simpa using (line v l).1)
      fun j => (adm j fun _ => Prod.fst).mul Digits.one.ite
    convert (rank_kronecker_one _).trans (Nat.mul_le_mul_right _ (rank_proj_sub (c := Λ.q j * c i) l)); ext; simp [sub_mul]
  · refine diagonal Λ (fun j i v => 1 ⊗ₖ Frobenius.proj _ _ v (Λ.q j * c i)) size le (fun j i u v l => ?_) (fun v l => by simpa using (line v l).2)
      fun j => Digits.one.ite.mul (adm j fun _ => Prod.snd)
    convert (rank_one_kronecker _).trans (Nat.mul_le_mul_right _ (rank_proj_sub (c := Λ.q j * c i) l)); ext; simp [mul_sub]

theorem diagonal_cut : 𝓦.Formula sz fun j i => Matrix.comp _ _ _ _ Fld (.diagonal fun u => 1 ⊗ₖ cut _ (Λ.q j * pos i u)) := by
  refine diagonal Λ (fun j i v => 1 ⊗ₖ cut _ v) size le (fun j i u v l => ?_) (fun v l => ?_) fun j => Digits.one.ite.mul Digits.one.ite.ite
  · convert (rank_one_kronecker _).trans (Nat.mul_le_mul_right _ (rank_cut_sub l)); ext; simp [mul_sub]
  · replace l : ∀ᶠ i in τ.𝒰, v i ≤ Λ.M i := l.mono (by omega)
    simpa using (𝓦.line_cut (zero_mem _) (Λ.scaled l) (Λ.le l)).2

end
end Formula
end Words
end RankTwoForms.Integers.Frobenius
