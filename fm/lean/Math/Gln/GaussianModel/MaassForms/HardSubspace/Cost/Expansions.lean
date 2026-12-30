import Gln.GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.LargeNumbers
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.WordFunnels

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost Kronecker Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

section
variable {α β α' β' J R : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype J] [CommRing R] {H c κ d : ℝ} {a : J → Matrix α' β' ℤ}

def mix (a : J → Matrix α' β' ℤ) (f : J → α × β) (T : Matrix α β R) : Matrix α' β' R := .of fun x y => ∑ u, a u x y * T (f u).1 (f u).2

theorem near_mix {F : Finset (Matrix α β ℤ)} {G : Finset (Matrix α' β' ℤ)} {T : Matrix α β R} (h : Near (H * c * (c * c)) F T) (hH : 0 ≤ H)
    (hc : card (α' × β') ≤ c) (hJ : card J ≤ c) (ha : ∀ u, Bdd c (a u)) (f : J → α × β) (hG : ∀ S ∈ F, mix a f S ∈ G) : Near H G (mix a f T) := by
  classical
  intro ℓ hℓ hF
  have : 0 ≤ c := le_trans (by simp) hJ
  let ℓ' : Matrix α β ℤ := fun x y => ∑ w : (α' × β') × J, if f w.2 = (x, y) then ℓ w.1.1 w.1.2 * a w.2 w.1.1 w.1.2 else 0
  have key {R : Type} [CommRing R] (S : Matrix α β R) : pair ℓ' S = pair ℓ (mix a f S) := by
    rw [pair, ← Fintype.sum_prod_type']
    simp only [ℓ', Int.cast_sum, Finset.sum_mul, Prod.mk.eta]
    rw [Finset.sum_comm]
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [pair, mix, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rw [← key]
  refine h ℓ' (fun x y => abs_sum_le_card (fun w => ?_) (by positivity) (by rw [Fintype.card_prod, Nat.cast_mul]; gcongr)) fun S hS => by rw [key, hF _ (hG S hS)]
  split_ifs
  exacts [abs_mul_le (hℓ _ _) (ha _ _ _), by simp; positivity]

theorem ex_mix {𝒩 𝒩'} {T : Matrix α β (Pol K)} (h : HasBoundedExpansion v κ (H + c + (c + c)) d 𝒩 T) (hκ : 0 ≤ κ) (hc : card (α' × β') ≤ exp c) (hJ : card J ≤ exp c)
    (ha : ∀ u, Bdd (exp c) (a u)) (f : J → α × β) (hN : ∀ y S, 𝒩 y S → 𝒩' (y - 2 * (κ * c)) (mix a f S)) : HasBoundedExpansion v κ H d 𝒩' (mix a f T) := by
  classical
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, fun i => mix a f (S i), hI, fun x y => ?_, fun i => ?_⟩
  · simp only [mix, Matrix.of_apply, ← AddMonoidAlgebra.singleAddHom_apply, map_sum]
    rw [Finset.sum_comm]; simp [hT, Finset.mul_sum, AddMonoidAlgebra.intCast_def]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  simp only [Real.exp_add] at h2
  refine ⟨κ * c + r + κ * c, F.image (mix a f), fun _ _ => HasLogSizeLe.sum (fun u _ => (HasLogSizeLe.int hκ (ha _ _ _)).mul (h1 _ _)) hκ hJ,
    near_mix h2 (by positivity) hc hJ ha _ fun _ => Finset.mem_image_of_mem _,
    le_trans (mod_cast Finset.card_image_le) h3, Finset.forall_mem_image.2 fun f hf => ?_⟩
  convert hN _ _ (h4 f hf) using 1; ring
end

variable {ι Ω I : Type} [Fintype ι] [DecidableEq ι] {T : Letters ι} {q : ℝ} {Q : Base} {S : Scale Q Ω} {j : Ω → ℕ} {x y z : Ω → ℝ} {A A' C C' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (C n)] [∀ n, Fintype (C' n)]

scoped instance instModerateForallFinOfLinear (A : Type) [Linear S j] : Moderate S fun ω => Fin (j ω) → A := .pi S j fun _ => A

variable (K ι S j A A') in
abbrev Fam := ∀ ω, Arr (Fin (j ω) → A (S.n ω)) (Fin (j ω) → ι) (Fin (j ω) → A' (S.n ω)) (Fin (j ω) → ι) (Pol K)

variable {M M₁ : Fam K ι S j A A'} {M' : Fam K ι S j C C'}

variable (v T q S j x A A' M) in
def Expands : Prop := ∀ᶠ b in atTop, ∀ H : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F,
  HasBoundedExpansion v (Q.κ (S.n ω)) (H * S.sz ω) (δ * S.k ω) (fun y => Funnel T q (exp (b * S.sz ω)) (x ω + δ * S.k ω + y)) (M ω)

namespace Expands

theorem weaken (h : Expands v T q S j x A A' M) (hx : ∀ᶠ ω in S.F, x ω ≤ y ω ∧ M ω = M₁ ω) : Expands v T q S j y A A' M₁ := by
  filter_upwards [h] with b h H δ hδ
  filter_upwards [h H δ hδ, hx] with ω h ⟨hx, e⟩
  exact e ▸ h.mono le_rfl le_rfl fun _ _ h => h.mono le_rfl (by linarith)

theorem le (h : Expands v T q S j x A A' M) (hx : ∀ ω, x ω ≤ y ω) : Expands v T q S j y A A' M := h.weaken (by simp [hx])

theorem smul (h : Expands v T q S j x A A' M) (a r : Ω → ℝ) (c : Ω → K) (hc : ∀ᶠ ω in S.F, HasLogSizeLe v (Q.κ (S.n ω)) (r ω) (c ω)) :
    Expands v T q S j (fun ω => x ω - a ω + r ω) A A' fun ω => (single (a ω) (c ω) : Pol K) • M ω := by
  filter_upwards [h] with b h H δ hδ
  filter_upwards [h H δ hδ, hc] with ω h hc
  exact h.smul hc (a ω) fun y f hf => hf.mono le_rfl (by linarith)

theorem sum (s : Ω → Finset I) {V} (h : Expands v T q (S.over s) (j ·.1) (x ·.1) A A' V) (hs : IsSubexponential S fun ω => (s ω).card)
    (hT : ∀ ω a b, M ω a b = ∑ u ∈ s ω, V (ω, u) a b) : Expands v T q S j x A A' M := by
  filter_upwards [h] with b h H δ hδ
  filter_upwards [S.ev_over.1 (h H _ (half_pos hδ)), hs _ (half_pos hδ)] with ω h hs
  rw [show M ω = ∑ u ∈ s ω, V (ω, u) from Matrix.ext fun _ _ => (hT ..).trans (Matrix.sum_apply ..).symm]
  refine (HasBoundedExpansion.sum (fun u m => ?_) hs (by positivity)).mono le_rfl (by linarith) fun _ _ h => h
  exact (h u m).mono le_rfl le_rfl fun _ _ h => h.mono le_rfl (add_le_add (add_le_add le_rfl (half_mul_le hδ _)) le_rfl)

variable [hj : Linear S j] [Low Q A]

theorem one [∀ n, DecidableEq (A n)] [∀ n, Nonempty (A n)] : Expands v T q S j (fun ω => log (card (A (S.n ω))) * j ω) A A fun _ => 1 := by
  filter_upwards [(S.poly fun ω => Fin (j ω) → A (S.n ω)).ev] with b h H δ hδ
  filter_upwards [h] with ω h
  rw [← Matrix.map_one (Int.cast : ℤ → Pol K) (by simp) (by simp)]
  refine .of_near (F := {1}) (c := 0) (fun ℓ _ h => h _ (by simp)) (bdd_one (by simp)) (Q.nonneg _) (by positivity) (by simp; positivity) fun f hf => ?_
  exact Finset.mem_singleton.1 hf ▸ Funnel.one.mono h (by simp [mul_comm]; positivity)

variable [Low Q A'] [Low Q C] [Low Q C']

protected theorem wrap (h : Expands v T q S j x A A' M) (B : ℕ) (k : ∀ᶠ ω in S.F, ∃ (J W : Type) (_ : Fintype J) (_ : Nonempty J) (_ : Fintype W)
      (Y : J → _) (α : J → W → _) (X : _) (s : ℕ), card J ≤ B ^ j ω ∧ card W ≤ B ^ j ω ∧ 2 ^ s ≤ B ^ j ω ∧ (∀ w, Bdd (B ^ j ω) (X w)) ∧
      x ω + log (card J) + q * s ≤ y ω ∧ M' ω = wrap Y α X (M ω) ∧ ∀ u w a c, α u w a c → Phrase T s (X w)) : Expands v T q S j y C C' M' := by
  classical
  have pB : Poly S fun ω => B ^ j ω := by simpa using S.poly fun ω => Fin (j ω) → Fin B
  have pA := pB.mul (pB.mul (S.poly fun ω => Fin (j ω) → A (S.n ω)))
  have pι := S.poly fun ω => Fin (j ω) → ι
  have pR := S.poly fun ω => (Fin (j ω) → A' (S.n ω)) × (Fin (j ω) → ι)
  obtain ⟨c, h, c1, c2, c3, c4, c5, c6⟩ := (Eventually.and h <| pB.ev.and <| pA.ev.and <| pι.ev.and <| pR.ev.and <| (pA.mul (pι.mul pR)).ev.and
    (S.poly fun ω => ((Fin (j ω) → C' (S.n ω)) × (Fin (j ω) → ι)) × (Fin (j ω) → C (S.n ω)) × (Fin (j ω) → ι)).ev).exists
  filter_upwards [((Poly.exp (S := S) c).pow 3).ev] with b hb H δ hδ
  have d : 0 < δ / 3 := by positivity
  filter_upwards [h (H + 3 * c) _ d, c1, c2, c3, c4, c5, c6, hb, S.slight c d, k]
  rintro ω h c1 c2 c3 c4 c5 c6 hb sl ⟨J, W, _, _, _, Y, α, X, s, hJ, hW, hs, bX, hx, e, hX⟩
  have key {R : Type} [CommRing R] (Z : Matrix _ _ R) : wrap Y α X Z = mix (J := (J × W × _) × _ × _)
      (fun t => .of fun r c => if α t.1.1 t.1.2.1 t.1.2.2 c.1 then if Y t.1.1 r t.2.2 then X t.1.2.1 t.2.1 c.2 else 0 else 0) (fun t => (t.2.2, t.1.2.2, t.2.1)) Z := by
    ext; simp [wrap, mix, Fintype.sum_prod_type, Finset.mul_sum, mul_comm]
  have d0 : 0 ≤ δ * S.k ω := by positivity
  rify at hJ hW hs
  rw [e, key]
  refine ex_mix (h.mono (by linarith) (by linarith) fun _ _ h => h) (Q.nonneg _) c6 (le_trans ?_ c5) (fun _ _ _ => ?_) _ fun y Z hZ => ?_
  · simp only [Fintype.card_prod, Nat.cast_mul]; gcongr
  · rw [Matrix.of_apply]; split_ifs <;> first | exact (bX _ _ _).trans c1 | simp [Real.exp_nonneg]
  rw [← key]
  exact (hZ.wrap Y α hX (fun w => (bX w).mono c1) (hJ.trans c1) (le_trans (by simp only [Fintype.card_prod, Nat.cast_mul]; gcongr) c2) c4 c3
    (hs.trans c1)).mono hb (by linarith)

theorem sum_pull (h : Expands v T q S j x A A' M) (B : ℕ) (k : ∀ᶠ ω in S.F, ∃ r : ℕ+, r ≤ B ^ j ω ∧ x ω + log (r : ℕ) ≤ y ω ∧
    ∃ (P : Fin r → _) (P' : Fin r → _) (f f' : _), M' ω = ∑ u, pull (P u) (P' u) f id f' id (M ω)) : Expands v T q S j y C C' M' := by
  refine h.wrap (B + 1) (k.mono fun ω ⟨r, hr, hx, P, P', f, f', e⟩ => ?_)
  have : 1 ≤ (B + 1) ^ j ω := Nat.one_le_pow' ..
  refine ⟨Fin r, Unit, inferInstance, inferInstance, inferInstance, fun u a b => b = (f' a.1, a.2) ∧ P' u a.1, fun u _ a c => a = f c ∧ P u c, fun _ => 1, 0,
    by simpa using hr.trans (by gcongr; simp), this, this, fun _ => bdd_one (mod_cast this), by simpa, Matrix.ext fun a b => ?_, fun _ _ _ _ _ => .one⟩
  rw [e, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [pull, Matrix.of_apply, Fintype.sum_unique]
  rw [Fintype.sum_eq_single (f b.1) (by simp +contextual), Fintype.sum_eq_single b.2 (by simp +contextual), Fintype.sum_eq_single (f' a.1, a.2) fun _ h => by simp [h]]
  split_ifs <;> first | rfl | (simp; done) | tauto

protected theorem pull (h : Expands v T q S j x A A' M) (k : ∀ ω, x ω ≤ y ω ∧ ∃ P P' f f', M' ω = pull P P' f id f' id (M ω)) :
    Expands v T q S j y C C' M' :=
  h.sum_pull 1 <| .of_forall fun ω => let ⟨l, P, P', f, f', e⟩ := k ω; ⟨1, by simp, by simpa, fun _ => P, fun _ => P', f, f', e.trans (Fin.sum_univ_one fun _ => _).symm⟩

variable [CharZero K]

theorem shuffle {i i' : Ω → ℕ} [Linear S i] [Linear S i'] {N N'} (h : Expands v T q S i x A A' N) (h' : Expands v T q S i' y A A' N')
    (k : ∀ᶠ ω in S.F, ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (e : J → Fin (i ω) ⊕ Fin (i' ω) ≃ Fin (j ω)), card J ≤ 2 ^ j ω ∧ x ω + y ω + log (card J) ≤ z ω ∧
      ∀ a b, M ω a b = ∑ u, N ω ((deal (e u) a.1).1, (deal (e u) a.2).1) ((deal (e u) b.1).1, (deal (e u) b.2).1) *
        N' ω ((deal (e u) a.1).2, (deal (e u) a.2).2) ((deal (e u) b.1).2, (deal (e u) b.2).2)) : Expands v T q S j z A A' M := by
  obtain ⟨C₀, hC⟩ := HasBoundedExpansion.kronecker
  have pB : Poly S fun ω => 2 ^ j ω := by simpa using S.poly fun ω => Fin (j ω) → Bool
  have pι (j : Ω → ℕ) [Linear S j] := (S.poly fun ω => Fin (j ω) → ι).ev
  have pA (j : Ω → ℕ) [Linear S j] := S.poly fun ω => ((Fin (j ω) → A' (S.n ω)) × (Fin (j ω) → ι)) × (Fin (j ω) → A (S.n ω)) × (Fin (j ω) → ι)
  obtain ⟨c, h, h', c1, c2, c3, c4⟩ := (Eventually.and h <| Eventually.and h' <| pB.ev.and <| (pι i).and <| (pι i').and ((pA j).mul pB).ev).exists
  filter_upwards [((Poly.exp (S := S) c).pow 3).ev] with b hb C₁ δ hδ
  obtain ⟨H, H1, H2, H3, H4, H5, H6⟩ := ((eventually_ge_atTop (C₁ + c)).and <| (eventually_ge_atTop δ).and <| (GaussianFoundations.Cost.Poly.const (S := S) (exp 1)).ev.and <|
    (pA i).ev.and <| (pA i').ev.and ((Poly.exp (S := S) c).pow 4).ev).exists
  have d : 0 < δ / 3 := by positivity
  filter_upwards [h (C₀ * H) _ d, h' (C₀ * H) _ d, c1, c2, c3, c4, H3, H4, H5, H6, hb, S.slight c d, k]
  rintro ω h h' c1 c2 c3 c4 H3 H4 H5 H6 hb sl ⟨J, _, _, e, hJ, hx, hM⟩
  rw [mul_assoc] at h h'
  rify at hJ
  have k0 : 0 ≤ δ * S.k ω := by positivity
  have := hC h h' (Real.exp_le_exp.1 H3) (mul_le_mul (by linarith) (S.le_sz ω) (by simp) (by linarith))
    H4 H5 (fun _ _ h => (h.bdd c2).mono H6) fun _ _ h => (h.bdd c3).mono H6
  let f {A : Type} u (a : (Fin (j ω) → A) × (Fin (j ω) → ι)) := Equiv.prodProdProdComm _ _ _ _ (deal (e u) a.1, deal (e u) a.2)
  rw [show M ω = sel ⊤ (fun u a _ => f u a) (fun u _ a => f u a) (N ω ⊗ₖ N' ω) from Matrix.ext fun _ _ => by simp [hM, sel, f]]
  refine (this.mono (H' := _ + c * S.sz ω) (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right H1 (S.sz_nonneg ω)) (by linarith) fun _ _ h => h).sel (Q.nonneg _)
    (le_trans (by simp only [Fintype.card_prod, Nat.cast_mul, mul_assoc]; gcongr) c4) (hJ.trans c1) _ _ _ ?_
  rintro _ _ ⟨y, y', Z, Z', hZ, hZ', rfl, rfl⟩
  convert (hZ.shuffle hZ' (hJ.trans c1) e f fun u => deal (e u)).mono hb ?_ using 1
  · simp [sel, f]
  · linarith

theorem built [Nonempty ι] (h : Expands v T q S j x A A' M) {Z : ℕ} (hZ : T.mass ≤ Z) (Z0 : 0 < Z) (hq : 0 ≤ q) :
    Built S v 1 q 0 (fun ω => x ω + j ω * (log (card ι) + q * log Z)) M := by
  obtain ⟨c, h, c1, c2⟩ := (Eventually.and h <| (S.poly fun ω => Fin (j ω) → ι).ev.and (S.poly fun ω => Fin (j ω) → Fin Z).ev).exists
  have : Made S v 1 q 0 (fun ω => x ω + j ω * (log (card ι) + q * log Z)) M := ⟨_, (Poly.exp c).pow 6, fun H δ hδ => by
    filter_upwards [h H δ hδ, c1, c2] with ω h c1 c2
    exact h.mono le_rfl le_rfl fun _ _ h => (h.net hZ Z0 hq c1 (by simpa using c2)).mono le_rfl (by linarith)⟩
  exact Made.built (C := fun _ => Unit) (D := fun _ => Unit) (this.pull fun ω => ⟨⊤, ⊤, Prod.fst, Prod.fst, Prod.fst, Prod.fst, by simp [tens, pull]⟩)
    (.of_forall fun _ => ⟨⟨()⟩, ⟨()⟩, by simp⟩)

end Expands
end Maass.HardSubspace₂.MatrixWeightRulesCost
