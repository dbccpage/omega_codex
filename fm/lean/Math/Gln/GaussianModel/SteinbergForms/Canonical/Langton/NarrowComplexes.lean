import Gln.GaussianModel.SteinbergForms.Canonical.Langton.EulerPolynomial
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.VandermondeCode

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter Topology
open scoped NNReal

variable {σ I : Type} {l : Filter I} {𝔅 : I → Bundles σ} {K K' : ∀ i, Theory (𝔅 i)} {E : ∀ i, Cx (𝔅 i)} {W : Window σ} {r m w : ℝ} {n b : ℕ} {N : ℝ≥0}
  {S : ∀ i, Sides (𝔅 i) r}

variable (l K W S) in
def Unique : Prop := ∀ δ : ∀ i, Invariant (𝔅 i), (∀ i, Balanced (K i) W (δ i) (S i)) → ∀ E, (∀ i, Positive (E i)) → Regular l K E →
  Tiny l fun i => |δ i (E i)|

theorem Tiny.curry {f : I × ℕ → ℝ} (h : ∀ i, Tiny late fun k => f (i, k)) : Tiny (l.curry late) f := fun ε p =>
  eventually_curry_iff.2 (.of_forall (h · ε p))

theorem tiny_fst {f : I → ℝ} : Tiny (l.curry late) (f ·.1) ↔ Tiny l f := by simp only [Tiny, eventually_curry_iff, eventually_const]

theorem exists_cut (h : ∀ i, HasCuts (K i) m) (l : Filter I) (j T) (E : ∀ p : I × ℕ, Cx (𝔅 p.1)) : ∃ (A : ∀ p : I × ℕ, Cx (𝔅 p.1)) (f : ∀ p, A p ⟶ E p),
    (∀ i, IsCut late (fun _ => K i) m j T fun k => f (i, k)) ∧ IsCut (l.curry late) (K ·.1) m j T f := by
  choose A f c using fun i => h i j T fun k => E (i, k)
  exact ⟨_, fun p => f p.1 p.2, c, fun k t a b => .curry fun i => (c i).1 k t a b, fun k t a b => .curry fun i => (c i).2 k t a b,
    fun k t a b => .curry fun i => (c i).3 k t a b, fun k t a b => .curry fun i => (c i).4 k t a b⟩

theorem unique_of_cuts [Finite σ] (H : Tame K r m) (w : W.Within r) (c : ∀ i, HasCuts (K i) m) : Unique l K W S := fun δ β E pos R => by
  have ⟨z, o, n, d, e⟩ := H
  refine tiny_fst.1 ?_
  have G i : Tame (fun _ : ℕ => K i) r m := ⟨z, o, n, fun _ => d i, e⟩
  replace H : Tame (fun p : I × ℕ => K p.1) r m := ⟨z, o, n, (d ·.1), e⟩
  have low : Low (l.curry late) (K ·.1) (E ·.1) 0 (-24 * m) := fun j _ a _ => tiny_fst.2 (R j a.ne' _)
  have high : High (l.curry late) (K ·.1) (E ·.1) 0 (16 * m) := fun j _ a _ => tiny_fst.2 (R j a.ne _)
  obtain ⟨A, f, x, u⟩ := exists_cut c l 0 (-4 * m) (E ·.1)
  obtain ⟨B, g, y, v⟩ := exists_cut c l (-1) (11 * m) A
  have a : High _ _ A 0 (16 * m) := fun _ _ _ _ => Gone.source f high.gone u.high'.gone
  have b : High _ _ B 0 (16 * m) := fun _ _ _ _ => Gone.source g a.gone v.high'.gone
  have q : Low _ _ _ 0 (-24 * m) := fun _ _ _ _ => Gone.cone f u.low'.gone low.gone
  have h₁ := H.size w (H.bound_extends_of_vanishing (t := -5 * m) q u.high.gone).mono u.high'.mono
  have h₂ := H.size w v.low'.mono (H.earlier (t := 12 * m) b v.low.gone).mono
  have h₃ : Tiny (l.curry late) fun p => |δ p.1 (cone (g p))| := .curry fun i => tiny_narrow (G i) w (c i) (β i) (pos i)
    (Under.quot (G i) w (Under.sub (k := 0) (G i) w ⟨fun _ _ _ => .zero (by simp), fun _ _ => .zero (by simp)⟩ (fun k => f (i, k)) (x i).low.mono (x i).high'.mono) _
      (y i).low'.mono (y i).high.mono)
    (fun _ _ _ _ => Gone.cone _ (y i).low'.gone (x i).low.gone) (y i).high.mono
  have h₄ := H.defect w u.low.mono a.mono
  refine ((((h₄.add (H.defect w low.mono high.mono)).add (H.defect w q.mono u.high'.mono)).add (((H.defect w v.low'.mono b.mono).add h₄).add
    (H.defect w (fun _ _ _ _ => Gone.cone g v.low'.gone u.low.gone) v.high.mono))).add ((h₁.add h₂).add h₃)).mono fun p => ?_
  grw [← (β p.1).cone, ← (β p.1).cone, ← (β p.1).abs_le, ← (β p.1).abs_le, ← abs_add_le, ← abs_add_le, ← abs_add_le, ← abs_add_le]
  apply le_of_eq; congr 1; ring

def Widens {𝔅 : Bundles σ} (w : ℝ) (N : ℝ≥0) (b : ℕ) (K K' : Theory 𝔅) : Prop := ∃ (J : Type) (l : Ultrafilter J) (M : J → ℝ≥0) (s : ∀ j, Sec 𝔅 w (M j)),
  Tendsto M l (𝓝 N) ∧ (∀ᶠ j in l, Onto (s j) K b) ∧ ∀ {F G : Cx 𝔅} (f : F ⟶ G), Tendsto (fun j => ((K.cut (s j)).tw (-1) 0).ρ f) l (𝓝 (K'.ρ f))

theorem Widens.h_le {𝔅 : Bundles σ} {K K' : Theory 𝔅} (h : Widens w N b K K') (j u F) :
    (K'.twist j u).h F ≤ (K.twist (j + -1) (u + fun _ => w)).h F + N * (K.twist j u).h F ∧ (K'.twist j u).h F ≤
      b * ∑ p : Fin b × Fin b, (K.twist (j + -1 + (p.1 + 1)) (u + fun _ => -p.2 * w)).h F + N * (K.twist j u).h F := by
  obtain ⟨J, l, M, s, x, o, t⟩ := h
  have {c} (h : ∀ᶠ i in l, (K.twist (j + -1) u).corank (𝟙 F) (s i) ≤ c) : (K'.twist j u).h F ≤ c + N * (K.twist j u).h F := by
    refine le_of_tendsto_of_tendsto (t _) (((NNReal.tendsto_coe.2 x).mul_const _).const_add c) (h.mono fun i h => ?_)
    change (((K.cut (s i)).twist (-1) 0).twist j u).h F ≤ _
    grw [twist_twist, zero_add, add_comm, twist_cut, h_cut, h, nullity, ← rank_nonneg]; simp [tw, ← Pi.zero_def]
  refine ⟨this (.of_forall fun i => by simpa [corank, tw] using rank_nonneg ..), this (o.mono fun i h => h _ F _ (Finset.sum_nonneg (by simp)) fun a x k y => ?_)⟩
  grw [← Finset.single_le_sum (a := (⟨a, x⟩, ⟨k, y⟩)) (by simp) (by simp), ← twist_twist]; rfl

theorem Unique.widens (U : Unique l K' W S) (h : ∀ i, Widens w N b (K i) (K' i)) (d : ∀ i, (K i).Dim n) (z : 0 < w) (o : N ≠ 1) :
    Unique l K W S := fun δ β E pos R => by
  have (i : I) : ∃ δ', Balanced (K' i) W δ' (S i) ∧ ∀ E, |N * δ i E - δ' E - ((δ i).tensor E).line w| ≤
      defect (K' i) W E + N * defect (K i) W E + 3 * defect ((K i).tw 0 w) W E := by
    obtain ⟨J, l, M, s, x, -, t⟩ := h i
    have x := NNReal.tendsto_coe.2 x
    obtain ⟨δ', a, c⟩ := (β i).exists_limit (K' := K' i) (fun j => (Fintype.card (s j).B.ι)⁻¹) (fun j => fib (s j).x) (w := w) (M := 1 + (N + 1))
      (by rintro j (_ | _) <;> simp [(s j).source.width, (s j).target.width, z.le])
      ((x.eventually_le_const (lt_add_one _)).mono fun j h => by simpa [mul_add, (s j).ratio']) (by simp only [tensor_fib]; exact t)
    exact ⟨δ', a, fun E => le_of_tendsto_of_tendsto' (((x.mul_const _).sub (c E)).sub_const _).abs (((tendsto_size t ..).add (x.mul_const _)).add_const _)
      fun j => (β i).sec (s j) E⟩
  choose δ' a c using this
  refine R.tiny (N := N) (fun i => (β i).1) d z (by simpa) pos fun E pos R => ?_
  have v : Regular l K' E := fun j x u => by
    obtain rfl | _ := eq_or_ne j 1
    · exact (((Tiny.sum fun (k : Fin b × Fin b) _ => R _ (by omega) _).mul b.cast_nonneg).add ((R _ x u).mul N.2)).mono fun i => ((h i).h_le ..).2
    · exact ((R _ (by omega) _).add ((R j x u).mul N.2)).mono fun i => ((h i).h_le ..).1
  exact ((((v.defect W).add ((R.defect W).mul N.coe_nonneg)).add (((R.tw w).defect W).mul zero_le_three)).add (U δ' a E pos v)).mono fun i => by
    grw [← c, ← abs_add_le, sub_right_comm, sub_add_cancel]

end SteinbergForms.Canonical.Langton
