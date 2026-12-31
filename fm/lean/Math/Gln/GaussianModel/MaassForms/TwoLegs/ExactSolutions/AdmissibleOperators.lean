import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.AdmissiblePolynomials
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

noncomputable section
namespace Maass.Legs.Exact
open GaussianFoundations Polynomial Finset Filter Topology
open Blocks (size size_eq)
open Blocks.Jet (Short Tame TamePoly)
variable {τ : Scale} {F : Type} [Field F] {σ : Type}

theorem div_mod_pow (p : F[X]) (a : F) (k : ℕ) : p /ₘ (X - C a) ^ k = ∑ j ∈ range (p.natDegree + 1), C ((taylor a p).coeff (k + j)) * (X - C a) ^ j ∧
    p %ₘ (X - C a) ^ k = ∑ j ∈ range k, C ((taylor a p).coeff j) * (X - C a) ^ j := by
  refine div_modByMonic_unique _ _ ((monic_X_sub_C a).pow k) ⟨?_, ?_⟩
  · conv_rhs => rw [← sum_taylor_eq p a, sum_over_range' _ (by simp) (k + (p.natDegree + 1)) (by simp; omega), sum_range_add]
    rw [mul_sum]; congr! 2; ring
  · rw [degree_pow, degree_X_sub_C, nsmul_one, ← mem_degreeLT]
    exact sum_mem fun j m => by rw [C_mul']; exact Submodule.smul_mem _ _ (by simpa [mem_degreeLT] using m)

theorem mod_mod_of_le {P Q : F[X]} (h : P.Monic) (h' : Q.Monic) (l : Q.natDegree ≤ P.natDegree) (p) : p %ₘ Q %ₘ P = p %ₘ Q :=
  (modByMonic_eq_self_iff h).2 ((degree_modByMonic_lt p h').trans_le (by rw [degree_eq_natDegree h.ne_zero]; exact degree_le_of_natDegree_le l))

theorem mod_mod_of_dvd {P Q : F[X]} (h : P.Monic) (l : P ∣ Q) (p) : p %ₘ Q %ₘ P = p %ₘ P := modByMonic_eq_of_dvd_sub h (l.trans (dvd_modByMonic_sub ..))

variable [NumberField F]

theorem tame_div {n k : σ → ℕ} {p : σ → F[X]} (h : TamePoly n p) (a : F) : TamePoly n fun s => p s /ₘ (X - C a) ^ k s := by
  simp only [div_mod_pow]
  exact .sum h.1.succ fun e _ s => (TamePoly.C ((h.comp e).subst _).coeff).mul (.pow _ s)

theorem tame_sub {n : σ → ℕ} {p q : σ → F[X]} (h : TamePoly n p) (h' : TamePoly n q) : TamePoly n fun s => p s - q s :=
  (h.add h'.neg).congr fun _ => sub_eq_add_neg ..

theorem tame_level {n k : σ → ℕ} {p : σ → F[X]} (h : TamePoly k p) (l : Short n k) : TamePoly n p := by
  obtain ⟨⟨c, l⟩, ⟨d, h⟩, D, h'⟩ := And.intro l.succ h
  simp only [← size_eq] at l
  refine ⟨⟨d * c, fun s => by grw [h, l, mul_assoc]⟩, (c : ℝ) • (D ⊔ 0), fun v s => (h' v s).trans (Real.exp_le_exp.2 ?_)⟩
  calc _ ≤ max (D v) 0 * (c * size (n s.1)) := by gcongr; exacts [le_max_left .., mod_cast l _]
    _ = _ := by simp; ring

theorem admissible_of_tame {ι κ : τ → Type} {a : ∀ i, Matrix (ι i) (κ i) F} {S : τ → Prop} (m : ∀ᶠ i in τ.𝒰, S i)
    (h : ∀ ⦃σ : Type⦄ (e : σ → τ), (∀ s, S (e s)) → ∀ (u : ∀ s, ι (e s)) (v : ∀ s, κ (e s)), Tame (fun s => τ.N (e s)) fun s => a (e s) (u s) (v s)) :
    Adic.Admissible a :=
  (h (fun s : Σ i : Subtype S, ι i × κ i => s.1) (·.1.2) (·.2.1) (·.2.2)).elim fun D h => ⟨(2 : ℝ) • (D ⊔ 0), m.mono fun i m v u u' =>
    (h v ⟨⟨i, m⟩, u, u'⟩).trans <| Real.exp_le_exp.2 <| calc
      _ ≤ max (D v) 0 * (2 * τ.N i) := by gcongr; exacts [le_max_left .., mod_cast (by simpa [size_eq, two_mul] using! τ.N_pos i : size (τ.N i) ≤ 2 * τ.N i)]
      _ = _ := by simp; ring⟩

theorem tame_of_admissible {ι κ : τ → Type} {a : ∀ i, Matrix (ι i) (κ i) F} : Adic.Admissible a → ∃ S : τ → Prop, (∀ᶠ i in τ.𝒰, S i) ∧
    ∀ ⦃σ : Type⦄ (e : σ → τ), (∀ s, S (e s)) → ∀ (u : ∀ s, ι (e s)) (v : ∀ s, κ (e s)), Tame (fun s => τ.N (e s)) fun s => a (e s) (u s) (v s)
  | ⟨D, h⟩ => ⟨_, h, fun _ _ h _ _ => ⟨D ⊔ 0, fun v s => (h s v _ _).trans (by gcongr <;> simp [size_eq])⟩⟩

structure IsLen (k : τ → ℕ) (t : ℝ) : Prop where
  short : Short τ.N k
  tendsto : Tendsto (fun i => (k i / τ.N i : ℝ)) τ.𝒰 (𝓝 t)

variable {k l : τ → ℕ} {s t : ℝ}

theorem eventually_lt (h : Tendsto (fun i => (k i / τ.N i : ℝ)) τ.𝒰 (𝓝 s)) (h' : Tendsto (fun i => (l i / τ.N i : ℝ)) τ.𝒰 (𝓝 t)) (lt : s < t) :
    ∀ᶠ i in τ.𝒰, k i < l i := (h.eventually_lt h' lt).mono fun i h => by simpa [div_lt_div_iff_of_pos_right, τ.N_pos i] using h

theorem exists_le_mul (h : Tendsto (fun i => (k i / τ.N i : ℝ)) τ.𝒰 (𝓝 s)) : ∃ c : ℕ, ∀ᶠ i in τ.𝒰, k i ≤ c * τ.N i :=
  (exists_nat_gt s).imp fun _ l => (h.eventually_le_const l).mono fun i h => mod_cast (div_le_iff₀ (Nat.cast_pos.2 (τ.N_pos i))).1 h

theorem poly_of_tendsto (h : Tendsto (fun i => (k i / τ.N i : ℝ)) τ.𝒰 (𝓝 s)) : τ.Poly k :=
  (exists_le_mul h).elim fun c => ((Scale.Poly.const c).mul .N).mono

namespace IsLen

theorem const (c : ℕ) : IsLen (fun _ : τ => c) 0 := ⟨.const c, τ.tendsto_cast.const_div_atTop _⟩

theorem floor (p : 0 ≤ t) : IsLen (fun i : τ => ⌊t * τ.N i⌋₊) t :=
  ⟨⟨⌈t⌉₊, fun i => Nat.floor_le_of_le (by push_cast; gcongr; exacts [Nat.le_ceil t, by simp [size_eq]])⟩, (tendsto_nat_floor_mul_div_atTop p).comp τ.tendsto_cast⟩

theorem floor' (t : ℝ) : IsLen (fun i : τ => ⌊t * τ.N i⌋₊) (max t 0) := by
  obtain h | h := le_total t 0
  exacts [by simpa [h, Nat.floor_of_nonpos, mul_nonpos_iff] using const 0, by simpa [h] using floor h]

theorem add (h : IsLen k s) (h' : IsLen l t) : IsLen (fun i => k i + l i) (s + t) := ⟨h.1.add h'.1, by simpa [add_div] using h.2.add h'.2⟩

theorem mul (h : IsLen k s) : ∀ m : ℕ, IsLen (fun i => m * k i) (m * s)
  | 0 => by simpa using const 0
  | m + 1 => by simpa [add_mul] using (h.mul m).add h

theorem nonneg (h : IsLen k s) : 0 ≤ s := ge_of_tendsto' h.2 fun _ => by positivity

end IsLen

structure IsOp (A : τ → F[X] → F[X]) : Prop where
  linear (i) : IsLinearMap F (A i)
  tame {σ : Type} (e : σ → τ) {p} : TamePoly (fun s => τ.N (e s)) p → TamePoly (fun s => τ.N (e s)) fun s => A (e s) (p s)

namespace IsOp
variable {A B : τ → F[X] → F[X]} {Q : τ → F[X]}

protected theorem id : IsOp fun (_ : τ) (p : F[X]) => p := ⟨fun _ => LinearMap.id.isLinear, fun _ _ h => h⟩

theorem comp (h : IsOp A) (h' : IsOp B) : IsOp fun i p => A i (B i p) :=
  ⟨fun i => ((h.1 i).mk' ∘ₗ (h'.1 i).mk').isLinear, fun e _ t => h.2 e (h'.2 e t)⟩

theorem sub (h : IsOp A) (h' : IsOp B) : IsOp fun i p => A i p - B i p :=
  ⟨fun i => ((h.1 i).mk' - (h'.1 i).mk').isLinear, fun e _ t => tame_sub (h.2 e t) (h'.2 e t)⟩

theorem mul (h : TamePoly τ.N Q) : IsOp fun i p => Q i * p := ⟨fun i => (LinearMap.mulLeft F (Q i)).isLinear, fun e _ => (h.comp e).mul⟩

end IsOp

structure IsModulus (Q : τ → F[X]) (t : ℝ) : Prop where
  monic (i) : (Q i).Monic
  tame : TamePoly τ.N Q
  len : IsLen (fun i => (Q i).natDegree) t
  div {σ : Type} (e : σ → τ) {p} : TamePoly (fun s => τ.N (e s)) p → TamePoly (fun s => τ.N (e s)) fun s => p s /ₘ Q (e s)

namespace IsModulus
variable {P Q : τ → F[X]}

theorem pow (a : F) (h : IsLen k t) : IsModulus (fun i => (X - C a) ^ k i) t :=
  ⟨fun _ => (monic_X_sub_C a).pow _, .pow _ h.1, by simpa, fun _ _ h => tame_div h a⟩

theorem mul (h : IsModulus P s) (h' : IsModulus Q t) : IsModulus (fun i => P i * Q i) (s + t) := by
  have e i (p : F[X]) : p /ₘ (P i * Q i) = p /ₘ P i /ₘ Q i := by
    refine (div_modByMonic_unique _ (p %ₘ P i + P i * (p /ₘ P i %ₘ Q i)) ((h.1 i).mul (h'.1 i)) ⟨?_, ?_⟩).1
    · simp only [modByMonic_eq_sub_mul_div]; ring
    refine (degree_add_le ..).trans_lt (max_lt ((degree_modByMonic_lt _ (h.1 i)).trans_le (degree_le_mul_left _ (h'.1 i).ne_zero)) ?_)
    rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (degree_ne_bot.2 (h.1 i).ne_zero) (degree_modByMonic_lt _ (h'.1 i))
  exact ⟨fun i => (h.1 i).mul (h'.1 i), h.2.mul h'.2, by simpa only [(h.1 _).natDegree_mul (h'.1 _)] using h.len.add h'.len,
    fun f _ t => (h'.div f (h.div f t)).congr fun _ => e ..⟩

theorem prod {α : Type*} {S : Finset α} {Q : α → τ → F[X]} {t : α → ℝ} (h : ∀ a, IsModulus (Q a) (t a)) : IsModulus (fun i => ∏ a ∈ S, Q a i) (∑ a ∈ S, t a) := by
  induction S using Finset.cons_induction with
  | empty => simpa using pow (0 : F) (.const (τ := τ) 0)
  | cons a S _ k => simpa only [prod_cons, sum_cons] using (h a).mul k

theorem op (h : IsModulus Q t) : IsOp fun i p => p %ₘ Q i :=
  ⟨fun i => (modByMonicHom (Q i)).isLinear, fun e _ t => (tame_sub t ((h.tame.comp e).mul (h.div e t))).congr fun _ => modByMonic_eq_sub_mul_div ..⟩

end IsModulus

def Coprime (P Q : τ → F[X]) : Prop := ∃ U V, TamePoly τ.N U ∧ TamePoly τ.N V ∧ ∀ i, U i * P i + V i * Q i = 1

theorem Coprime.of_dvd {P Q R : τ → F[X]} (h : Coprime (fun i => R i * P i) Q) (t : TamePoly τ.N R) : Coprime P Q :=
  let ⟨_, _, u, v, e⟩ := h; ⟨_, _, u.mul t, v, by simpa only [mul_assoc]⟩

theorem Coprime.symm {P Q : τ → F[X]} : Coprime P Q → Coprime Q P | ⟨_, _, u, v, e⟩ => ⟨_, _, v, u, fun i => (add_comm ..).trans (e i)⟩

theorem coprime_pow {G H : F[X]} (c : IsCoprime G H) (h : Short τ.N k) (h' : Short τ.N l) : Coprime (fun i => G ^ k i) fun i => H ^ l i := by
  obtain ⟨U, V, e⟩ := Blocks.Jet.isCoprime_factorialPower₂ c
  have t (U : Blocks.Jet.Polys F) : TamePoly τ.N fun i => U.val (k i + l i) := tame_level (TamePoly.comp U.2 _) (h.add h')
  refine ⟨_, _, (t U).mul (.pow G h'.succ), (t V).mul (.pow H h.succ), fun i => ?_⟩
  have : U.val _ * G ^ size _ + V.val _ * H ^ size _ = 1 := congrArg (Blocks.Jet.Polys.val · (k i + l i)) e
  rw [size_eq] at this; linear_combination this

theorem coprime_prod {α : Type*} {S : Finset α} {P : τ → F[X]} {Q : α → τ → F[X]} (t : ∀ a, TamePoly τ.N (Q a)) (h : ∀ a ∈ S, Coprime P (Q a)) :
    Coprime P fun i => ∏ a ∈ S, Q a i := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨_, _, .const 0, .const 1, by simp⟩
  | cons a S _ k =>
    obtain ⟨⟨U, V, u, v, e⟩, U', V', u', v', e'⟩ := ((forall_mem_cons ..).1 h).imp_right k
    exact ⟨_, _, u.add ((v.mul (t a)).mul u'), v.mul v', fun i => by simp only [prod_cons]; linear_combination e i + V i * Q a i * e' i⟩

theorem isCoprime_of_ne {a b : F} (h : a ≠ b) : IsCoprime (X - C a) (X - C b) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit

end Maass.Legs.Exact
