import Gln.GaussianModel.TensorProducts.Polarisation.FormulaErrors

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit MaxClosedConvexSet

variable {P : Type} [Divisors P] {G S : Set P} {L Ω ψ u B K : P → ℝ} {Λ Q s : ℝ} {𝒦 𝓛 : MaxClosedConvexSet P}

theorem abs_mix_le {a b c d t : ℝ} (x : |a - c| ≤ d) (y : |b - c| ≤ d) (z : 0 ≤ t) (o : t ≤ 1) : |t * a + (1 - t) * b - c| ≤ d := by
  rw [abs_le] at *; constructor <;> nlinarith [x.1, x.2, y.1, y.2]

theorem abs_max_le {a b c d : ℝ} (x : |a - c| ≤ d) (y : |b - c| ≤ d) : |max a b - c| ≤ d := by rcases max_choice a b with e | e <;> rwa [e]

variable (G L Ω ψ) in
def Around (H : P → ℝ) : Prop := IsConvex H ∧ (∀ p, |H p - (L p + Ω p)| ≤ ψ p) ∧ ∃ K, IsConvex K ∧ (∀ p, |K p - L p| ≤ ψ p) ∧ ∀ p ∉ G, H p = K p

variable (G L Ω ψ) in
structure IsCentre : Prop where
  convex : IsConvex L
  fibre : IsConvex Ω
  nonneg (p) : 0 ≤ Ω p
  zero : ∀ p ∉ G, Ω p = 0
  room (p) : 0 ≤ ψ p

namespace IsCentre
variable (h : IsCentre G L Ω ψ)

include h in
theorem around (c : IsConvex K) (l : ∀ p, |K p - L p| ≤ ψ p) : Around G L Ω ψ fun p => K p + Ω p := ⟨c.add h.2, by simpa, K, c, l, by simpa using h.zero⟩

def twoGraphConvexSet : MaxClosedConvexSet P where
  Mem := Around G L Ω ψ
  centre p := L p + Ω p
  mem := h.around h.1 (by simpa using h.room)
  mix := fun ⟨a, b, _, c, d, e⟩ ⟨a', b', _, c', d', e'⟩ z o => ⟨(a.const_mul z).add (a'.const_mul (sub_nonneg.2 o)), fun p => abs_mix_le (b p) (b' p) z o, _,
    (c.const_mul z).add (c'.const_mul (sub_nonneg.2 o)), fun p => abs_mix_le (d p) (d' p) z o, fun p m => by simp only [e p m, e' p m]⟩
  sup := fun ⟨a, b, _, c, d, e⟩ ⟨a', b', _, c', d', e'⟩ => ⟨a.max a', fun p => abs_max_le (b p) (b' p), _, c.max c', fun p => abs_max_le (d p) (d' p),
    fun p m => by simp only [e p m, e' p m]⟩

instance : h.twoGraphConvexSet.Convex := ⟨And.left⟩

theorem diff (pos : 0 < Λ) (c : IsConvex fun p => Λ * L p + u p) (l : ∀ p, |u p| ≤ Λ * ψ p) : h.twoGraphConvexSet.Diff .univ Λ u :=
  .of_mem (h.around (K := fun p => L p + u p / Λ) ((c.div_const pos.le).congr fun _ => by field_simp) fun p => by simpa [abs_div, abs_of_pos pos, div_le_iff₀' pos] using l p)
    h.twoGraphConvexSet.mem pos.le fun _ _ => by simp only [twoGraphConvexSet]; field_simp; ring

theorem diff_deep (pos : 0 < Λ) (c : IsConvex fun p => Λ * L p + u p) (l : ∀ p, u p ≤ Λ * ψ p) (z : 0 ≤ s) (o : s ≤ Λ) :
    h.twoGraphConvexSet.Diff .univ Λ fun p => max (u p - s * Ω p) 0 := by
  have k := h.1.const_mul pos.le
  have le (p) {v} (b : v ≤ u p) : |max v 0 / Λ| ≤ ψ p := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀' pos]; exact max_le (b.trans (l p)) (mul_nonneg pos.le (h.room p))
  have eq {a b : P → ℝ} (x : IsConvex a) (y : IsConvex fun p => Λ * a p + b p) : IsConvex fun p => a p + max (b p) 0 / Λ :=
    ((y.max (x.const_mul pos.le)).div_const pos.le).congr fun p => by field_simp; grind
  exact .of_mem (𝒦 := h.twoGraphConvexSet) ⟨eq (b := fun p => u p - s * Ω p) (h.1.add h.2) ((c.add (h.2.const_mul (sub_nonneg.2 o))).congr fun _ => by ring),
    fun p => by simpa using le p (sub_le_self _ (mul_nonneg z (h.nonneg p))), _, eq h.1 c, fun p => by simpa using le p le_rfl, fun p m => by simp [h.zero p m]⟩
    h.twoGraphConvexSet.mem pos.le fun _ _ => by simp only [twoGraphConvexSet]; field_simp; ring

end IsCentre

variable (𝒦 𝓛 S) in
def Lifts : Prop := ∃ (ℓ : P → ℝ) (f : P → ℝ → ℝ), IsConvex ℓ ∧
  ∀ L, 𝓛.Mem L → 𝒦.Mem (fun p => f p (L p)) ∧ (∀ p, L p + ℓ p ≤ f p (L p)) ∧ ∀ p ∈ S, L p + ℓ p = f p (L p)

namespace Lifts

theorem diff : Lifts S 𝒦 𝓛 → 𝓛.Diff .univ Q u → 𝒦.Diff S Q u
  | ⟨_, _, _, h⟩, ⟨z, a, b, p, q, e⟩ => let ⟨p, _, f⟩ := h a p; let ⟨q, _, g⟩ := h b q; .of_mem p q z fun x m => by simp [e x, ← f x m, ← g x m]

theorem inside (s : ∀ p ∉ S, u p = 0) : Lifts S 𝒦 𝓛 → 𝓛.Diff .univ Q u → 𝒦.Diff .univ Q u
  | ⟨_, _, _, h⟩, ⟨z, a, b, p, q, e⟩ => let ⟨p, _, f⟩ := h a p; let ⟨q, _, g⟩ := h b q; .of_mem p q z fun x _ => by
    by_cases m : x ∈ S
    · simp [e x, ← f x m, ← g x m]
    obtain k | k := mul_eq_zero.1 ((e x trivial).symm.trans (s x m))
    exacts [by simp [s x m, k], by simp [s x m, sub_eq_zero.1 k]]

theorem dominates (l : Lifts S 𝒦 𝓛) (m : 𝓛.Mem L) (z : 0 ≤ Q) (d : Dominates (fun p => Q * L p) u) : 𝒦.Reach Q fun H _ => Beside H S u :=
  let ⟨_, _, c, h⟩ := l; let ⟨m, le, e⟩ := h L m
  ⟨z, _, mem_const m, fun _ _ _ => Beside.mono ⟨_, d.add_convex (c.const_mul z), fun p => (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left (le p) z),
    fun p m => (mul_add ..).symm.trans (congrArg _ (e p m))⟩⟩

theorem beside [k : 𝓛.Convex] (l : Lifts S 𝒦 𝓛) : 𝓛.Diff .univ Q u → 𝒦.Reach (2 * Q) fun H _ => Beside H S u
  | ⟨z, _, _, a, b, e⟩ => let ⟨_, m, g⟩ := exists_add a b z z
    have two := mul_nonneg zero_le_two z
    l.dominates m two ⟨((k.out a).const_mul two).congr fun p => by linear_combination -e p trivial - g p,
      ((k.out b).const_mul two).congr fun p => by linear_combination e p trivial - g p⟩

variable [𝒦.Convex] {h : IsCentre G L Ω ψ} (l : Lifts S 𝒦 h.twoGraphConvexSet) (pos : 0 < Λ)
include l pos

theorem admitsDominatedInputs_of_isConvex (c : IsConvex fun p => Λ * L p - K p) (b : ∀ p, B p ≤ Λ * ψ p) : AdmitsDominatedInputs 𝒦 S B Λ K :=
  ⟨fun d => (l.dominates h.twoGraphConvexSet.mem pos.le (d.mono ((c.add (h.2.const_mul pos.le)).congr fun _ => by simp only [IsCentre.twoGraphConvexSet]; ring))).le (by linarith),
    fun d u => l.diff (h.diff pos (d.mono c).1 fun p => (u p).trans (b p))⟩

theorem factor (d : Dominates (fun p => Λ * L p) u) (e : Dominates (fun p => Λ * L p) B) (z : ∀ p, 0 ≤ u p) (b : ∀ p, B p ∈ Set.Icc 0 (Λ * ψ p)) :
    IsFactor 𝒦 S B Λ (u ·.1) :=
  ⟨(l.admitsDominatedInputs_of_isConvex pos (by simpa using IsConvex.zero) (b · |>.2)).1 d, _, (l.diff (h.diff (u := fun p => -min (u p) (B p)) pos ((d.2.max e.2).congr fun _ => max_sub_sub_left ..)
    fun p => by rw [abs_neg, abs_of_nonneg (le_min (z p) (b p).1)]; exact min_le_of_right_le (b p).2)).neg.const,
    fun x => by have := (b x.1).1; clear * - this; unfold Grand.Limit.clip; grind⟩

end Lifts

theorem exists_polarisation_two_graphs (𝓛 𝓜 : Bool → MaxClosedConvexSet P) (𝓔 : MaxClosedConvexSet P) [k : ∀ σ, (𝓛 σ).Convex] [k' : 𝓔.Convex] {ℓ ψ : Bool → P → ℝ} {M χ : P → ℝ} {S : Bool → Set P}
    (cℓ : ∀ σ, IsConvex (ℓ σ)) (cM : IsConvex M) (near : ∀ σ L, (𝓛 σ).Mem L → ∀ p, |L p - (𝓛 σ).centre p| ≤ ψ σ p)
    (tiny : ∀ E, 𝓔.Mem E → ∀ p, |E p - 𝓔.centre p| ≤ χ p) (sum : ∀ σ L E, (𝓛 σ).Mem L → 𝓔.Mem E → (𝓜 σ).Mem fun p => L p + E p)
    (gap : ∀ σ, ∀ p ∈ S σ, max (M p) ((𝓛 (!σ)).centre p + ψ (!σ) p + ℓ (!σ) p) ≤ (𝓛 σ).centre p - ψ σ p + ℓ σ p) :
    ∃ 𝒦 : MaxClosedConvexSet P, 𝒦.Convex ∧ (∀ p, 𝒦.centre p = max (M p) (max ((𝓛 true).centre p + ℓ true p) ((𝓛 false).centre p + ℓ false p)) + 𝓔.centre p) ∧
      (∀ σ, ∀ p ∈ S σ, 𝒦.centre p = (𝓛 σ).centre p + 𝓔.centre p + ℓ σ p) ∧ (∀ σ, Lifts (S σ) 𝒦 (𝓛 σ)) ∧ Lifts .univ 𝒦 𝓔 ∧
      ∀ H, 𝒦.Mem H → (∀ p, |H p - 𝒦.centre p| ≤ ψ true p + ψ false p + χ p) ∧ ∀ σ, ∃ L, (𝓜 σ).Mem L ∧ ∀ p ∈ S σ, H p = L p + ℓ σ p := by
  let top (L : Bool → P → ℝ) (p) := max (M p) (max (L true p + ℓ true p) (L false p + ℓ false p))
  let C (σ) := (𝓛 σ).centre
  have mC (σ) : (𝓛 σ).Mem (C σ) := (𝓛 σ).mem
  have cv {L : Bool → P → ℝ} (m : ∀ σ, (𝓛 σ).Mem (L σ)) : IsConvex (top L) := cM.max ((((k _).out (m _)).add (cℓ _)).max (((k _).out (m _)).add (cℓ _)))
  have eq {L : Bool → P → ℝ} (m : ∀ σ, (𝓛 σ).Mem (L σ)) (σ p) (s : p ∈ S σ) : top L p = L σ p + ℓ σ p := by
    have a := gap σ p s; have b := abs_le.1 (near _ _ (m true) p); have c := abs_le.1 (near _ _ (m false) p)
    simp only [top]; clear * - a b c; cases σ <;> grind
  let Mem (H) := IsConvex H ∧ (∀ p, |H p - (top C p + 𝓔.centre p)| ≤ ψ true p + ψ false p + χ p) ∧ ∀ σ, ∃ L, (𝓜 σ).Mem L ∧ ∀ p ∈ S σ, H p = L p + ℓ σ p
  have mem {L : Bool → P → ℝ} {E : P → ℝ} (m : ∀ σ, (𝓛 σ).Mem (L σ)) (e : 𝓔.Mem E) : Mem fun p => top L p + E p := ⟨(cv m).add (k'.out e), fun p => by
    have b := near _ _ (m true) p; have c := near _ _ (m false) p
    grw [add_sub_add_comm, abs_add_le, tiny E e p]
    simp only [top, C]; clear * - b c; grind, fun σ => ⟨_, sum σ _ _ (m σ) e, fun p s => by simp only [eq m σ p s]; ring⟩⟩
  refine ⟨⟨Mem, _, mem mC 𝓔.mem, ?_, ?_⟩, ⟨And.left⟩, fun _ => rfl, fun σ p s => by simp only [eq mC σ p s, C]; ring, 
    fun σ => ⟨_, fun p x => top (Function.update C σ fun _ => x) p + 𝓔.centre p, (cℓ σ).add (k'.out 𝓔.mem), fun L m => ?_⟩,
    ⟨_, fun p x => top C p + x, cv mC, fun E e => ⟨mem mC e, by simp [add_comm]⟩⟩, fun _ => And.right⟩
  · exact fun ⟨a, b, c⟩ ⟨a', b', c'⟩ z o => ⟨(a.const_mul z).add (a'.const_mul (sub_nonneg.2 o)), fun p => abs_mix_le (b p) (b' p) z o, fun σ =>
      let ⟨_, m, e⟩ := c σ; let ⟨_, m', e'⟩ := c' σ; ⟨_, (𝓜 σ).mix m m' z o, fun p s => by simp only [e p s, e' p s]; ring⟩⟩
  · exact fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨a.max a', fun p => abs_max_le (b p) (b' p), fun σ =>
      let ⟨_, m, e⟩ := c σ; let ⟨_, m', e'⟩ := c' σ; ⟨_, (𝓜 σ).sup m m', fun p s => by simp only [e p s, e' p s, max_add_add_right]⟩⟩
  have all : ∀ τ, (𝓛 τ).Mem (Function.update C σ L τ) := (Function.forall_update_iff C fun τ => (𝓛 τ).Mem).2 ⟨m, fun τ _ => mC τ⟩
  simp only [show ∀ p, top (Function.update C σ fun _ => L p) p = top (Function.update C σ L) p by cases σ <;> simp [top]]
  exact ⟨mem all 𝓔.mem, fun p => by cases σ <;> simp [top, ← add_assoc], fun p s => by simp [eq all σ p s, add_assoc]⟩

end GaussianTensorProducts.Polar
