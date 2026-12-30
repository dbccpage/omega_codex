import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.LatticeLengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Homogeneity.GridVanishing

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric QuaternionForms Submodule Filter Topology
open scoped ENNReal

theorem sum_le_coker {Λ M ι : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [Fintype ι] (G : Gauge Λ) (f ζ : M →ₗ[Λ] M) {A A' C : Submodule Λ M}
    (J J' K : ι → Submodule Λ M) (fin : G A (⨅ i, J i) ≠ ∞) (hζ : A.map ζ ≤ A') (inj : ∀ i, ∀ ξ ∈ A, ζ ξ ∈ J' i → ξ ∈ J i) (hf : ∀ i, ∀ ξ ∈ J i, f ξ ∈ J' i)
    (hC : ∀ i, C ≤ J' i) (hK : ∀ i, ∀ ξ ∈ K i, ξ ∈ A ∧ f ξ ∈ J' i ∧ ∀ j ≠ i, ξ ∈ J j) : ∑ i, G (K i) (J i) ≤ G A' (A.map f ⊔ C) := by
  have one : ∑ i, G (K i) (J i) ≤ G (A ⊓ (⨅ i, J' i).comap f) (⨅ i, J i) :=
    (Homog.sum_le_sup G (fun i j n ξ m => (hK i ξ m).2.2 j n) (iInf_le J) _).trans <| G.mono_left <| Finset.sup_le fun i _ ξ m =>
      ⟨(hK i ξ m).1, (mem_iInf _).2 fun j => (eq_or_ne j i).elim (· ▸ (hK i ξ m).2.1) fun n => hf j ξ ((hK i ξ m).2.2 j n)⟩
  have two := G.map_add_comap f (Y := ⨅ i, J i) (Y' := ⨅ i, J' i) (fun ξ m => (mem_iInf _).2 fun i => hf i ξ ((mem_iInf _).1 m i)) A
  have three : G A (⨅ i, J i) ≤ G A' (A.map f ⊔ C) + G (A.map f) (⨅ i, J' i) := by
    refine le_trans (G.anti_right (Y' := A ⊓ (⨅ i, J' i).comap ζ) fun ξ m => (mem_iInf _).2 fun i => inj i ξ m.1 ((mem_iInf _).1 m.2 i)) ?_
    grw [G.self_inf, ← G.map_left, hζ, G.triangle A' (A.map f ⊔ C) (⨅ i, J' i), G.sup_le_add, G.eq_zero (le_iInf hC), add_zero]
  refine (ENNReal.add_le_add_iff_left fin).1 ((add_le_add three one).trans_eq ?_)
  rw [add_assoc, two, add_comm]

variable {E ι κ 𝔾 : Type} [AddCommGroup E] {S : Set (Val E)} {𝔅 : Point S} [Group 𝔾] [MulAction 𝔾 𝔅.C] {d k N : ℕ} {lam ε : 𝔅.C → ℝ} {μ : ι → 𝔅.C → ℝ}

variable (𝔅 κ d) in
structure Grid (lam ε : 𝔅.C → ℝ) (k N : ℕ) (μ : ι → 𝔅.C → ℝ) (z : E) : Prop where
  inside (i c) : lam c ≤ μ i c ∧ μ i c ≤ lam c + N * 𝔅.e c
  frame : ∃ P, IsFlat d P ∧ lin z ≤ P ∧ ∀ c, |P (𝔅 c) - lam c| ≤ ε c
  frames (i) : ∃ P, IsFlat d P ∧ lin z ≤ P ∧ ∀ c, |P (𝔅 c) - μ i c| ≤ ε c
  peak (i) : ∃ ℓ, ∀ c, 𝔅 c ℓ ≤ k * lam c + ε c ∧ (∀ j ≠ i, 𝔅 c ℓ ≤ k * μ j c + N * 𝔅.B (𝔅 c) + ε c) ∧
    (k * 𝔅 c z ≤ 𝔅 c ℓ + ε c ∨ k * 𝔅 c z ≤ k * μ i c + N * 𝔅.B (𝔅 c) + ε c)
  zoom (i) : ∃ (y : κ → E) (o : κ), y o = z ∧ ∀ c, |hull y (𝔅 c) - lam c| ≤ ε c ∧ ∀ v ≠ o, 𝔅 c (y v) ≤ μ i c + N * 𝔅.B (𝔅 c) + ε c

variable (𝔅 d) in
structure Frame (lam : 𝔅.C → ℝ) (Q δ : ℚ) (u : 𝔅.C → ℝ) where
  υ : E
  eq (c) : 𝔅 c υ = δ * lam c - u c
  P : Val E → ℝ
  flat : IsFlat d P
  near (c) : Q * |P (𝔅 c) - lam c| ≤ u c

theorem scale {Q : ℚ} {x y ε u : ℝ} (h : |x - y| ≤ ε) (l : Q * ε ≤ u) (a : ℚ) (p : 0 ≤ a := by linarith) (q : a ≤ Q := by linarith) :
    a * x ≤ a * y + u ∧ a * y ≤ a * x + u := by
  have p : (0 : ℝ) ≤ a := mod_cast p
  have := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ Q from mod_cast q) ((abs_nonneg _).trans h)
  constructor <;> nlinarith [abs_le.1 h]

variable [Module ℚ E] {Q δ w t b : ℚ} {u : 𝔅.C → ℝ}

namespace Frame
variable (F : Frame 𝔅 d lam Q δ u)

def poly (t j : ℚ) : Val E → ℝ := ((t + j * δ : ℚ) : ℝ) • F.P + lin ((-j) • F.υ)

theorem isFlat (t j : ℚ) (p : 0 ≤ t + j * δ := by linarith) : IsFlat d (F.poly t j) := F.flat.affine p _

theorem bounds (t j : ℚ) (c) (p : 0 ≤ t + j * δ := by linarith) (q : t + j * δ ≤ Q := by linarith) :
    F.poly t j (𝔅 c) ≤ t * lam c + (j + 1) * u c ∧ t * lam c + (j - 1) * u c ≤ F.poly t j (𝔅 c) := by
  have := scale le_rfl (F.near c) _ p q
  simp only [poly, Pi.add_apply, Pi.smul_apply, lin_apply, Val.map_rat, F.eq, smul_eq_mul]
  push_cast at this ⊢; constructor <;> linarith

end Frame

variable {R : Type} [Ring R] [DistribMulAction 𝔾 E] [MulSemiringAction 𝔾 R] {X : Total R S d} {σ : R} {W : Val E → ℝ} {g : ι → 𝔾} {z : E} {r r' η : ℝ}

syntax "facts[" term,+ "]" : term
macro_rules
  | `(facts[$a]) => `($a)
  | `(facts[$a, $l,*]) => `(And.intro $a facts[$l,*])

macro "poles" "[" l:term,+ "]" : tactic => `(tactic| (
  have h := facts[$l,*]
  try simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, lin_apply, smul_eq_mul] at h ⊢
  try push_cast at h ⊢
  linarith only [h]))

open Total

set_option maxHeartbeats 1000000 in
theorem Grid.exists_long [Fintype ι] [Nonempty ι] (h : Grid κ 𝔅 d lam ε k N μ z) (sym : X.Symmetric 𝔾) (fix : 𝔅.Fixed 𝔾) (F : Frame 𝔅 d lam Q δ u)
    {τ : ι → E} (hμ : ∀ i c, μ i c = lam (g i • c) + 𝔅 c (τ i))
    (hσ : X.IsSection σ W) (hW : ∀ c, W (𝔅 c) ≤ w * lam c - u c) (hε : ∀ c, Q * ε c ≤ u c) (hε' : ∀ i c, Q * ε c ≤ u (g i • c)) {ρ K : ℚ} (eρ : ρ = 2 * t + b)
    (eK : K = ρ * k) (pδ : 0 ≤ δ) (pw : 0 ≤ w) (pb : 0 ≤ b) (pt : 3 * δ ≤ t) (big : w + t + K + ρ + 16 * δ ≤ Q) (pη : 0 ≤ η)
    (long : .ofReal ((ρ * N : ℚ) ^ 2 * r) ≤ X.G ((X.V 𝔅 (F.poly (t + K) (-2))).map (X.act σ)) (X.V 𝔅 (F.poly (w + t + K) 2 + ((ρ * N : ℚ) : ℝ) • 𝔅.B)))
    (long' : .ofReal ((b * N : ℚ) ^ 2 * r') ≤ X.G ((X.V 𝔅 (F.poly t (-3))).map (X.act 1)) (X.V 𝔅 (F.poly t 16 + ((b * N : ℚ) : ℝ) • 𝔅.B)))
    (count : ρ ^ 2 * (X.deg 𝔅 (F.poly (w + t + K) 2) - r) ≤ Fintype.card ι * (b ^ 2 * η)) :
    ∃ i, .ofReal ((b * N : ℚ) ^ 2 * (r' - η)) ≤
      X.G ((X.V 𝔅 (F.poly t (-3))).map (X.act (g i • (σ * X.x (-(w • τ i)))))) (X.V 𝔅 (F.poly (w + t) 6 + ((b * N : ℚ) : ℝ) • 𝔅.B)) := by
  have t0 : 0 ≤ t := by linarith
  have pρ : 0 ≤ ρ := by linarith
  have pK : 0 ≤ K := eK ▸ by positivity
  have pM : 0 ≤ b * N := by positivity
  have pM' : 0 ≤ ρ * N := by positivity
  have mul {a : ℚ} (p : 0 ≤ a) {x y : ℝ} (l : x ≤ y) : a * x ≤ a * y := mul_le_mul_of_nonneg_left l (mod_cast p)
  obtain ⟨P₀, flat₀, z₀, near₀⟩ := h.frame
  choose P flat zP near using h.frames
  choose ℓ peak using h.peak
  have ρε (i c) : ρ * ε c ≤ u (g i • c) := (mul_le_mul_of_nonneg_right (by norm_cast; linarith) ((abs_nonneg _).trans (near₀ c))).trans (hε' i c)
  let H (i) : Frame 𝔅 d (μ i) Q δ (u <| g i • ·) := ⟨(g i)⁻¹ • F.υ + δ • τ i, fun c => by rw [map_add, Val.map_rat, fix.val_smul, inv_inv, F.eq, hμ]; ring, P i, flat i,
    fun c => (mul (by linarith) (near i c)).trans (hε' i c)⟩
  have hflat (i) (j a : ℚ) (φ) (p : 0 ≤ t + j * δ + a) : IsFlat d ((H i).poly t j + (a : ℝ) • P i + lin φ) := by
    convert (flat i).affine p ((-j) • (H i).υ + φ) using 1
    simp only [Frame.poly, H, map_add, Rat.cast_add, add_smul]; abel
  have pv (i D c) : push (g i)⁻¹ D (𝔅 c) = D (𝔅 (g i • c)) := by rw [fix.push_val, inv_inv]
  let Ω (i) (t j : ℚ) := push (g i)⁻¹ (F.poly t j) + lin (t • τ i)
  have bΩ (i) (t j : ℚ) (c) (p : 0 ≤ t + j * δ) (q : t + j * δ ≤ Q) :
      Ω i t j (𝔅 c) ≤ t * μ i c + (j + 1) * u (g i • c) ∧ t * μ i c + (j - 1) * u (g i • c) ≤ Ω i t j (𝔅 c) := by
    simp only [Ω, Pi.add_apply, pv, lin_apply, Val.map_rat, hμ]; constructor <;> linarith only [F.bounds t j (g i • c) p q]
  have bsrc (i c) := bΩ i t (-3) c (by linarith) (by linarith)
  have fl (a : ℚ) (p : 0 ≤ a) : IsFlat d ((a : ℝ) • P₀) := by simpa using flat₀.affine p 0
  have WP (c) : W (𝔅 c) ≤ w * P₀ (𝔅 c) := by poles [hW c, scale (near₀ c) (hε c) w]
  have WP' (i c) : W (𝔅 c) ≤ w * P i (𝔅 c) := by poles [hW c, scale (near i c) (hε c) w, mul pw (h.inside i c).1]
  have outer (c) : (((w + t + K : ℚ) : ℝ) • P₀) (𝔅 c) ≤ F.poly (w + t + K) 2 (𝔅 c) := by poles [F.bounds (w + t + K) 2 c, scale (near₀ c) (hε c) (w + t + K)]
  have coker := coker_le (X := X) (𝔅 := 𝔅) (Z := (X.V 𝔅 (((t + K : ℚ) : ℝ) • P₀)).map (X.act σ)) (fl (w + t + K) (by linarith)) pM' (fun _ => le_rfl)
    (X.G.eq_zero (le_sup_of_le_left (hσ.map_le fun c => by poles [WP c]))) <| long.trans <|
      X.G.mono (map_mono (V_le fun c => by poles [F.bounds (t + K) (-2) c, scale (near₀ c) (hε c) (t + K)])) (V_le fun c => add_le_add (outer c) le_rfl)
  have inside (a : ℚ) (p : 0 ≤ a) (q : a ≤ w + K) (i c) : (t + a) * P₀ (𝔅 c) ≤ (H i).poly t 11 (𝔅 c) + a * P i (𝔅 c) := by
    poles [(H i).bounds t 11 c, scale (near₀ c) (hε' i c) (t + a), scale (near i c) (hε' i c) a, mul (add_nonneg t0 p) (h.inside i c).1]
  let Ker (i) := X.V 𝔅 (Ω i t (-3)) ⊓ (X.V 𝔅 (Ω i (w + t) 6 + ((b * N : ℚ) : ℝ) • 𝔅.B)).comap (X.act σ)
  obtain ⟨p, ep⟩ : ∃ p : ι → E, ∀ i (G : Val E), G (p i) = ρ * G (ℓ i) + t * N * (G 𝔅.ϖ + G 𝔅.ϖ') :=
    ⟨fun i => ρ • ℓ i + (t * N) • (𝔅.ϖ + 𝔅.ϖ'), fun i G => by simp only [map_add, Val.map_rat]; push_cast; ring⟩
  have pN : 0 ≤ t * N := by positivity
  have eK' (x : ℝ) : K * x = ρ * k * x := by simp [eK]
  have eρ' (x : ℝ) : ρ * N * x = (2 * t + b) * N * x := by simp [eρ]
  have ee (c) : t * N * 𝔅.e c = -(t * N * (𝔅 c 𝔅.ϖ + 𝔅 c 𝔅.ϖ')) := mul_neg ..
  have src (i c) : Ω i t (-3) (𝔅 c) + 𝔅 c (p i) ≤ ρ * 𝔅 c (ℓ i) + t * lam c - 2 * u (g i • c) := by
    poles [bsrc i c, ep i (𝔅 c), mul t0 (h.inside i c).2, ee c]
  have sum := sum_le_coker X.G (X.act σ) (X.act (X.x (w • z))) (A := X.V 𝔅 (((t + K : ℚ) : ℝ) • P₀)) (A' := X.V 𝔅 (((w + t + K : ℚ) : ℝ) • P₀))
    (C := X.V 𝔅 (((w + t + K : ℚ) : ℝ) • P₀ + ((ρ * N : ℚ) : ℝ) • 𝔅.B))
    (fun i => X.V 𝔅 ((H i).poly t 11 + (K : ℝ) • P i + ((ρ * N : ℚ) : ℝ) • 𝔅.B))
    (fun i => X.V 𝔅 ((H i).poly t 11 + ((w + K : ℚ) : ℝ) • P i + ((ρ * N : ℚ) : ℝ) • 𝔅.B)) (fun i => (Ker i).map (X.act (X.x (p i))))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| le_trans (X.G.anti_right (le_iInf fun i => V_le fun c => by poles [inside K pK (by linarith) i c]))
      (len_le (fl (t + K) (by linarith)) pM' fun _ => le_rfl))
    ((X.isSection_x _).map_le fun c => by poles [Val.map_rat (𝔅 c) w z, mul pw (z₀ (𝔅 c))])
    (fun i ξ m m' => by
      have l (G : Val E) := And.intro (mul pw (zP i G)) (Val.map_rat G (-w) z)
      refine mem_V_of_flat (by simpa using (hflat i 11 K 0 (by linarith)).1) (hflat i 11 (w + K) ((-w) • z) (by linarith)) pM' pM' (fun G => by poles [l G])
        (fun c => by poles [l (𝔅 c)]) (V_le (fun c => by poles [inside K pK (by linarith) i c]) m) (V_le (fun c => ?_) (mem_of_x m'))
      poles [l (𝔅 c), Val.map_rat (𝔅 c) w z])
    (fun i ξ m => hσ.mem_V m fun c => by poles [WP' i c]) (fun i => V_le fun c => by poles [inside (w + K) (by linarith) le_rfl i c]) <| by
      rintro i _ ⟨ξ, ⟨m, m'⟩, rfl⟩
      refine ⟨(X.isSection_x _).mem_V m fun c => ?_, ?_, fun j n => (X.isSection_x _).mem_V m fun c => ?_⟩
      · poles [src i c, mul pρ (peak i c).1, ρε i c, scale (near₀ c) (hε' i c) (t + K), eK' (lam c)]
      · rw [act_apply, act_apply, ← mul_smul, ← (X.commute _ σ).eq, mul_smul]
        refine (X.isSection_x _).mem_V m' fun c => ?_
        poles [bΩ i (w + t) 6 c (by linarith) (by linarith), (H i).bounds t 11 c, ep i (𝔅 c), mul pρ (peak i c).1, ρε i c, eK' (lam c),
          scale (near i c) (hε' i c) (w + K), mul pK (h.inside i c).1, mul pN (𝔅.le_B (𝔅 c)), eρ' (𝔅.B (𝔅 c))]
      · poles [src i c, mul pρ ((peak i c).2.1 j n), ρε i c, scale (near j c) (hε' i c) K, (H j).bounds t 11 c, eK' (μ j c), mul t0 (h.inside j c).1]
  have sum : ∑ i, X.G (Ker i) (X.V 𝔅 (Ω i t 16 + ((b * N : ℚ) : ℝ) • 𝔅.B)) ≤ ∑ _i : ι, ENNReal.ofReal ((b * N : ℚ) ^ 2 * η) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum.trans (coker.trans ?_))
    · rw [X.G.map_left, ← X.G.self_inf _ (Submodule.comap ..)]
      refine X.G.anti_right fun ξ ⟨⟨m, _⟩, m'⟩ => ?_
      obtain ⟨φ, e⟩ : ∃ φ, ∀ G : Val E, G φ = -(K * G z + t * N * (G 𝔅.ϖ + G 𝔅.ϖ')) :=
        ⟨-(K • z + (t * N) • (𝔅.ϖ + 𝔅.ϖ')), fun G => by simp only [map_neg, map_add, Val.map_rat]; push_cast; ring⟩
      have l (G : Val E) := And.intro (mul pK (zP i G)) (And.intro (e G) (mul pN (𝔅.le_B G)))
      refine V_le (fun c => ?_) <| mem_V_of_flat ((H i).isFlat t 14).1 (hflat i 14 K φ (by linarith)) pM pM'
        (fun G => by poles [l G, mul pN (𝔅.B_le_A G), eρ' (𝔅.A G)]) (fun c => by poles [l (𝔅 c), eρ' (𝔅.B (𝔅 c))]) (V_le (fun c => ?_) m) <|
          mem_V_min (mem_of_x m') m fun c => (peak i c).2.2.imp (fun q => ?_) fun q => ?_
      · poles [bΩ i t 16 c (by linarith) (by linarith), (H i).bounds t 14 c]
      · poles [bsrc i c, (H i).bounds t 14 c]
      · poles [(H i).bounds t 11 c, (H i).bounds t 14 c, e (𝔅 c), ep i (𝔅 c), mul pρ q, ρε i c, eK' (𝔅 c z)]
      · poles [bsrc i c, (H i).bounds t 14 c, e (𝔅 c), mul pρ q, ρε i c, eK' (𝔅 c z), eK' (μ i c),
          scale (near i c) (hε' i c) K, mul pN (𝔅.e_nonneg c), ee c]
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      grw [deg_mono (fl (w + t + K) (by linarith)) (F.isFlat (w + t + K) 2) outer]
      poles [mul_le_mul_of_nonneg_left count (sq_nonneg (N : ℝ))]
  obtain ⟨i, -, small⟩ := ENNReal.exists_le_of_sum_le Finset.univ_nonempty sum
  have back (D : Val E → ℝ) : push (g i) (push (g i)⁻¹ D) = D := funext fun G => congrArg D (by ext; simp)
  have one := X.isSection_one.image_smul sym fix (g i) (isPolytope_push (F.isFlat t (-3)).1 (g i)⁻¹) (isPolytope_push (F.isFlat t 16).1 (g i)⁻¹)
    (fun c => by rw [pv, pv]; poles [F.bounds t (-3) (g i • c), F.bounds t 16 (g i • c)]) pM
  have two := ((hσ.mul (X.isSection_x (-(w • τ i)))).smul sym (g i)).image_smul sym fix (g i)⁻¹ (F.isFlat t (-3)).1 (F.isFlat (w + t) 6).1
    ((MulAction.surjective (g i)).forall.2 fun c => by
      rw [fix.push_val, inv_smul_smul]
      poles [F.bounds t (-3) (g i • c), F.bounds (w + t) 6 (g i • c), hW c, F.bounds t 0 c, mul pw ((h.inside i c).1.trans_eq (hμ i c)),
        map_neg (𝔅 c) (w • τ i), Val.map_rat (𝔅 c) w (τ i)]) pM
  have e := image_x (X := X) (𝔅 := 𝔅) (t • τ i) (t • τ i) 1
  have e' := image_x (X := X) (𝔅 := 𝔅) (t • τ i) ((w + t) • τ i) σ
  rw [sub_self, AddChar.map_zero_eq_one, mul_one] at e
  rw [show t • τ i - (w + t) • τ i = -(w • τ i) by module] at e'
  rw [back, back, smul_one, ← e (push _ _)] at one
  rw [inv_smul_smul, ← e', X.G.map_left] at two
  refine ⟨i, ?_⟩
  rw [mul_sub, ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right]
  refine (long'.trans one).trans (le_trans ?_ (add_le_add two small))
  rw [← X.G.self_inf _ (Submodule.comap ..)]
  exact (X.G.mono_left (X.isSection_one.map_le (by simp))).trans (X.G.triangle ..)

theorem Frame.zoom [Fintype κ] (F : Frame 𝔅 d lam Q δ u) (sym : X.Symmetric 𝔾) (fix : 𝔅.Fixed 𝔾) {lam₀ : 𝔅.C → ℝ} {i} {y : κ → E} {o}
    (inside : ∀ c, lam₀ c ≤ lam (g i • c)) (near : ∀ c, |hull y (𝔅 c) - lam₀ c| ≤ ε c ∧ ∀ v ≠ o, 𝔅 c (y v) ≤ lam (g i • c) + N * 𝔅.B (𝔅 c) + ε c)
    (hσ : X.IsSection σ W) (hW : ∀ c, W (𝔅 c) ≤ w * lam₀ c) (hε : ∀ c, Q * ε c ≤ u (g i • c)) {a e : ℚ} (ea : w = a + e) (eb : e = Fintype.card κ * b)
    (pδ : 0 ≤ δ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pt : 3 * δ ≤ t) (big : w + t + 16 * δ ≤ Q)
    (long : .ofReal ((b * N : ℚ) ^ 2 * r) ≤ X.G ((X.V 𝔅 (F.poly t (-3))).map (X.act (g i • σ))) (X.V 𝔅 (F.poly (w + t) 6 + ((b * N : ℚ) : ℝ) • 𝔅.B))) :
    X.G (X.V 𝔅 (F.poly (e + t) 3 + lin (a • g i • y o))) ((X.V 𝔅 (F.poly t (-3))).map (X.act (g i • σ)) ⊔ X.V 𝔅 (F.poly (w + t) 6 + ((b * N : ℚ) : ℝ) • 𝔅.B)) ≤
      .ofReal ((b * N : ℚ) ^ 2 * (X.deg 𝔅 (F.poly (e + t) 3) - r)) := by
  have : Nonempty κ := ⟨o⟩
  classical
  have pe : 0 ≤ e := eb ▸ by positivity
  have be : b ≤ e := eb ▸ le_mul_of_one_le_left pb (mod_cast Fintype.card_pos)
  have pM : 0 ≤ b * N := by positivity
  have mul {a : ℚ} (p : 0 ≤ a) {x y : ℝ} (l : x ≤ y) : a * x ≤ a * y := mul_le_mul_of_nonneg_left l (mod_cast p)
  have all {p : 𝔅.C → Prop} (h : ∀ c, p (g i • c)) := (MulAction.surjective (g i)).forall.2 h
  have ea' (x : ℝ) : w * x = (a + e) * x := by simp [ea]
  have ey (c) : hull (g i • y ·) (𝔅 (g i • c)) = hull y (𝔅 c) := by simp only [hull, fix.val]
  have ez (c) : 𝔅 (g i • c) (a • g i • y o) = a * 𝔅 c (y o) := by rw [Val.map_rat, fix.val]
  have fl := (F.isFlat (e + t) 3).affine zero_le_one (a • g i • y o)
  have dg := X.deg_affine 𝔅 (F.isFlat (e + t) 3).1 1 (a • g i • y o)
  simp only [Rat.cast_one, one_smul, one_pow, one_mul] at fl dg
  rw [← dg]
  refine Total.coker_le fl pM (all fun c => ?_) (le_zero_iff.1 (le_trans (X.G.mono_left ((hσ.smul sym _).map_le (all fun c => ?_)))
    (generate_V (g i • y ·) (a := fun v => if v = o then a else b) (T := w) (F.isFlat t 0).1 (fun v => ite_nonneg pa pb) ?_ pM (all fun c => ?_) fun v => ?_).le)) long
  · poles [ez c, mul pa (le_hull y o (𝔅 c)), mul pa (inside c), scale (near c).1 (hε c) a, F.bounds (e + t) 3 (g i • c), F.bounds (w + t) 6 (g i • c), ea' (lam (g i • c))]
  · simp only [fix.push_val, inv_smul_smul, Pi.add_apply, Pi.smul_apply, ey]
    poles [hW c, scale (near c).1 (hε c) w, F.bounds t (-3) (g i • c), F.bounds t 0 (g i • c)]
  · refine (Finset.sum_le_sum (g := fun v => (if v = o then a else 0) + b) fun v _ => by split <;> simp [pb]).trans (by simp [Finset.sum_add_distrib, ea, eb])
  · rw [ey]; poles [mul (show 0 ≤ w by linarith) (inside c), scale (near c).1 (hε c) w, F.bounds (w + t) 6 (g i • c), F.bounds t 0 (g i • c)]
  obtain rfl | n := eq_or_ne v o
  · refine le_sup_of_le_left (V_le (all fun c => ?_))
    simp only [ite_true, Pi.add_apply, Pi.smul_apply, ey, lin_apply, fix.val]
    poles [ez c, mul pe (inside c), scale (near c).1 (hε c) e, F.bounds (e + t) 3 (g i • c), F.bounds t 0 (g i • c), ea' (hull y (𝔅 c))]
  · refine le_sup_of_le_right (V_le (all fun c => ?_))
    have : b * ε c ≤ u (g i • c) := (mul_le_mul_of_nonneg_right (by norm_cast; linarith) ((abs_nonneg _).trans (near c).1)).trans (hε c)
    simp only [n, ite_false, Pi.add_apply, Pi.smul_apply, ey, lin_apply, fix.val]
    rw [fix.B_smul]
    poles [this, mul (show 0 ≤ w - b by linarith) (inside c), mul pb ((near c).2 v n), scale (near c).1 (hε c) (w - b), F.bounds (w + t) 6 (g i • c), F.bounds t 0 (g i • c)]

end FormsAsCovers.Blur.Periods
