import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AffinoidWeights
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.BoundedSlope

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open Stokes (coords)
open scoped MatrixGroups Pointwise NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G]
  (L : Setting K (m + 1) Γ G) (A : Leaf.Annulus) (V : Finset Rim) {μ η β : ℝ}

theorem cocompact : ∃ D, IsCompact D ∧ ∀ g, ∃ γ ∈ range L.toSL, γ * g ∈ D :=
  (L.cocompact isOpen_univ univ_nonempty).imp fun _ => .imp_right fun h g => let ⟨γ, h⟩ := h 1 g; ⟨_, mem_range_self γ, h.2⟩

def tangents (w : ℝ) (b : Rim →₀ ℝ) : Set (Pt (m + 1) → ℝ) := insert (weight w b) ((fun c z => weight 0 (b.erase c) z - b c * c.depth) '' V)

theorem wall_piece {c F} {z : Pt (m + 1)} (i : z ∈ ((Stokes.gauss m).over c).piece F 0) (k a) : z.wall k (Pi.single a 1) = 1 := by
  have e (a) : z.wall k (Pi.single a 1) = ‖(Stokes.gauss m).form k a z‖₊ := by
    simp [Vertex.nnnorm_form _ i.1, Stokes.gauss, show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) a = Pi.single a 1 from funext fun _ => Matrix.one_eq_pi_single]
  have same (a) : ‖(Stokes.gauss m).form k a z‖₊ = ‖(Stokes.gauss m).form k 0 z‖₊ :=
    a.cases rfl fun a => eq_of_div_eq_one (by simpa [Vertex.coord] using! i.2.1 (some (k, a)))
  simpa only [Vertex.metric, ← Vertex.nnnorm_form _ i.1, e, same, Finset.sup_const Finset.univ_nonempty] using Stokes.metric_gauss i.1 k

theorem exists_generic : ∃ U, Bounded U ∧ (∀ k, Above U (‖(Stokes.gauss m).form k 0 ·‖₊)) ∧ ∃ r > 0, ∀ c ∈ V, ∀ᶠ z in ((Stokes.gauss m).over c).generic,
    z.base ∈ A.set 0 → ∃ γ, L.toSL γ • z ∈ U ∩ A.zone 0 (coords m) r := by
  obtain ⟨⟨U, b, a, co⟩, D, cD, move⟩ := And.intro (Schwarz.exists_cocompact (Stokes.gauss m) A) (cocompact L)
  refine ⟨_, b.compact_smul cD, fun k => (a k).imp fun _ => .imp_right fun h => forall_mem_image2.2 fun _ _ => by simpa using h, 1, one_pos, fun c i => ?_⟩
  filter_upwards [co c, Grids.piece_mem (F := 1) (by simp [Grids.Primitive])] with z h w j
  obtain ⟨g, h⟩ := h j
  obtain ⟨_, ⟨γ, rfl⟩, d⟩ := move g⁻¹
  exact ⟨γ, by simpa [mul_smul] using smul_mem_smul d h, (Grids.zone_steady ..).2 _ z ⟨j, by classical exact Finset.forall_mem_image.2 fun _ _ => (wall_piece w ..).ge⟩⟩

theorem exists_barrier (pμ : 0 < μ) (hη : η ∈ Ioc 0 1) (hβ : β ∈ Ioc 0 1) : ∃ N ≥ 1, N = Real.exp (16 / (β * η)) ∧ ∃ B, Bounded B ∧ ∀ 𝒜 ∈ fine B, ∃ w₀ > 0, ∃ r > 0, ∃ U ⊆ B ∩ A.zone 0 (coords m) r,
    (∀ c ∈ V, ∀ᶠ z in ((Stokes.gauss m).over c).generic, z.base ∈ A.set 0 → ∃ γ, L.toSL γ • z ∈ U) ∧ ∀ Θ : ℝ, ∀ E > 0, ∃ c ∈ Ioc 0 r, ∀ w b, w₀ * E ≤ w →
      Suits A V μ A V b → (∀ c ∈ V, w ≤ b c) → ∀ᶠ X in L.long (Stokes.gauss m) V, ∀ {d : Side → ℝ} {f : ℝ → Pt (m + 1) → ℝ} {θ x₀ M t}, (∀ k, 0 < d k) →
        (∀ k ∈ sides V, (1 + η) * k.elim (fun _ => w) b ≤ d k) → w ≤ x₀ → θ = (N + 1) * x₀ → θ ≤ Θ → (∀ y γ z, f y (L.toSL γ • z) = f y z) →
        (∀ H ∈ tangents V w b, ∀ y ≤ 0, ∀ P ∈ 𝒜, P ⊆ A.zone 0 (coords m) c → (∀ z ∈ P, weight w b z ≤ H z - y) →
          Rough P (fun z => f (weight w b z - (H z - y)) z + t * (H z - y)) E) →
        (∀ x ∈ Icc x₀ θ, ∀ z, f (x - θ) z ≤ M + x ∧ (z ∈ A.zone 0 (coords m) c → z ∈ X.tubes d x ∨ z.base ∉ A.set μ → f (x - θ) z ≤ M)) →
        ∀ z ∈ U, f (x₀ - θ) z ≤ M + β * x₀ := by
  obtain ⟨δ, d0, eδ⟩ : ∃ δ > 0, β * η = 8 * δ := ⟨β * η / 8, div_pos (mul_pos hβ.1 hη.1) (by simp), by ring⟩
  obtain ⟨U, bU, above, r₀, p₀, co⟩ := exists_generic L A V
  obtain ⟨R, near, aff⟩ := around_bounded bU
  obtain ⟨B, sub, bB, max⟩ := maximum A (cocompact L) aff.bounded pμ
  refine ⟨Real.exp (2 / δ), Real.one_le_exp (by positivity), by rw [eδ]; ring_nf, B, bB, fun 𝒜 fine => ?_⟩
  obtain ⟨C, C0, gain⟩ := Schwarz.exists_gain (Stokes.gauss m) bU above (inter_mem (fine_subset near) (fine_mono ((subset_of_around near).trans sub) fine)) A V pμ
  obtain ⟨r, pr, gain⟩ := gain (coords m) r₀ p₀
  obtain ⟨D, D0, max⟩ := max 𝒜 fine
  obtain ⟨κ, k0, eκ⟩ : ∃ κ > 0, δ = (C + 24) * κ := ⟨δ / (C + 24), by positivity, by field_simp⟩
  refine ⟨(14 + 2 * D) / κ, by positivity, _, lt_min p₀ pr, R ∩ _, inter_subset_inter_left _ sub,
    fun c i => (co c i).mono fun z h j => (h j).imp fun _ i => Schwarz.zone_subset (subset_of_around near) inf_le_left i, fun Θ E e => ?_⟩
  obtain ⟨c', hc, max⟩ := max Θ _ (lt_min p₀ pr) (2 * E) (by positivity)
  refine ⟨c', hc, fun w b big S heavy => ?_⟩
  have w0 : 0 < w := big.trans_lt' (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ k0] at big
  choose! F prim gain using gain A V b S
  choose! F' prim' co using fun c i => Schwarz.exists_piece _ (co c i)
  filter_upwards [Setting.eventually_class (p := fun c z => z ∈ ((Stokes.gauss m).over c).piece (F c) 0) fun c i => Grids.piece_mem (prim c i)]
    with X cls d f θ x₀ M t pd thick lw eθ lθ inv rough low z₀ i₀
  have x0 := w0.trans_le lw
  let g (x) := sSup (f (x - θ) '' (R ∩ A.zone 0 (coords m) (min r₀ r))) - M
  have le {x z} (h : x ∈ Icc x₀ θ) (i : z ∈ R ∩ A.zone 0 (coords m) (min r₀ r)) : f (x - θ) z ≤ M + g x :=
    (le_csSup ⟨_, forall_mem_image.2 fun z _ => (low x h z).1⟩ (mem_image_of_mem _ i)).trans (add_sub_cancel ..).ge
  have ge {x a} (h : ∀ z ∈ R ∩ A.zone 0 (coords m) (min r₀ r), f (x - θ) z ≤ M + a) : g x ≤ a :=
    sub_le_iff_le_add'.2 (csSup_le ⟨_, mem_image_of_mem _ i₀⟩ (forall_mem_image.2 h))
  refine (le ⟨le_rfl, by nlinarith [Real.exp_pos (2 / δ)]⟩ i₀).trans (add_le_add le_rfl (le_of_not_ge fun bad => ?_))
  have top (x) (h : x ∈ Icc x₀ θ) := ge fun z _ => (low x h z).1
  obtain ⟨x, τ, lo, hi, hτ, eq, secant⟩ := exists_secant (G := g) x0 d0 e hβ.1.le w0.le lw top (by linarith) bad
  have mem : x ∈ Icc x₀ θ := ⟨lo, by linarith⟩
  have small : 8 * δ ≤ τ := by nlinarith [hη.2, hβ.1]
  have gap : 24 * (κ * w) ≤ δ * x := by grw [← lo, ← lw, eκ]; linarith [mul_nonneg C0 (mul_pos k0 w0).le]
  have slope := mul_le_mul_of_nonneg_right small (x0.le.trans lo); have := mul_pos k0 w0
  refine (ge (x := x) (a := g x + 13 * E - κ * w + D * (2 * E)) fun z i => (max (w := w) (t := t) (L := M + (g x + 13 * E - κ * w)) S
    (fun c i => (prim c i).mul (prim' c i)) (forall_mem_range.2 (inv (x - θ))) (fun P i l => ?_) (fun z => by linarith [(low x mem z).1, mem.2])
    (fun z i => Or.rec (fun n => by linarith [(low x mem z).2 i.2 (.inr n)]) fun ⟨c, j, k⟩ => ?_) z i).trans (by linarith)).not_gt (by linarith)
  · exact ((rough _ (.inl rfl) (x - θ) (by linarith) P i l fun _ _ => by linarith).add (.const (t * (x - θ))) (lt_two_mul_self e)).congr fun _ _ => by
      rw [sub_sub_cancel]; ring
  obtain ⟨γ, u, zone⟩ := co c j (Grids.piece_dvd _ (dvd_mul_left ..) k) i.2.1
  let n : Option (Fin 2) → ℝ := (·.elim (b c) fun _ => w)
  have hn : ∀ k, w ≤ n k := Option.forall.2 ⟨heavy c j, fun _ => le_rfl⟩
  have n0 (k) := w0.trans_le (hn k)
  obtain ⟨P, ⟨(sP : P ⊆ R), iP⟩, -, -, zone, margin, flat, gain⟩ := gain c j X.toGrid (fun z ⟨u, e, i⟩ => e ▸ cls u z i) (w / 3 / n ·) ((τ + 2 * δ) * n ·) d (τ - δ) (by linarith)
    x (by linarith) (κ * w) this.le (fun k => div_pos (by positivity) (n0 k)) pd (fun k => by
      have a : (1 + η) * n k ≤ d (c.side k) := by have := thick _ (c.side_mem j k); cases k <;> exact this
      have := n0 k
      calc _ = (τ + 2 * δ + 24 * κ) * n k + C * κ * w := by field_simp; ring
        _ ≤ (τ + 3 * δ) * n k := by grw [hn k, eκ]; linarith
        _ < (τ - δ) * ((1 + η) * n k) := by rw [← mul_assoc]; gcongr; nlinarith [hη.1, hη.2]
        _ ≤ _ := mul_le_mul_of_nonneg_left a (by linarith)) _ ⟨u, by simpa using Grids.piece_dvd _ (dvd_mul_right ..) k⟩ zone.2
  have log {z} (i : z ∈ P) := aff.bounded.log_ne (sP i)
  have up {z} (i : z ∈ P) : Schwarz.rise (Stokes.gauss m) c n z ∈ Icc 0 w := ⟨Finset.sum_nonneg fun k _ => mul_nonneg (n0 k).le (margin z i k).1,
    (Finset.sum_le_sum fun k _ => (le_div_iff₀' (n0 k)).1 (margin z i k).2).trans (by simp; linarith)⟩
  have har : Harmonic P fun z => weight 0 (b.erase c) z - b c * c.depth := (Schwarz.harmonic_of_logs (flat _ (Stokes.hasPoles (pole_mem (w := w))))).congr fun z i => by
    rw [bound_eq pr (zone i) (log i), log_negPower, weight_eq_rise (log i) c, show Sum.elim (Divisor.deg (pole m w)) b ∘ c.side = n by
      ext (_ | k); exacts [rfl, deg_pole k]]; ring
  have key := gain (fun z => f (x + Schwarz.rise (Stokes.gauss m) c n z - θ) z) _ (M + g x + E) (.of_rough (fun _ =>
    ((rough _ (.inr ⟨c, j, rfl⟩) (x - θ) (by linarith) P iP (fun z i => (Schwarz.zone_subset le_rfl (hc.2.trans inf_le_right) ⟨i, zone i⟩).2)
      fun z i => by linarith [weight_eq_rise (w := w) (b := b) (log i) c, (up i).2]).add ((har.sub (.const (x - θ))).const_mul (-t)) (lt_two_mul_self e)).congr fun z i => by
        rw [neg_mul, add_neg_cancel_right, weight_eq_rise (log i) c]; congr 1; ring) (by positivity)) fun z i =>
    ⟨?_, fun k => ?_⟩
  · rw [Schwarz.rise_eq _ ((Vertex.sl_smul_mem_piece ..).2 k), add_zero, inv] at key; linarith
  · rw [show Schwarz.rise _ c ((τ + 2 * δ) * n ·) z = (τ + 2 * δ) * Schwarz.rise (Stokes.gauss m) c n z by simp only [Schwarz.rise, Finset.mul_sum, mul_assoc]]
    linarith [secant _ (up i), @le (x + Schwarz.rise (Stokes.gauss m) c n z) z ⟨by linarith [(up i).1], by linarith [(up i).2]⟩ (Schwarz.zone_subset sP inf_le_right ⟨i, zone i⟩)]
  · rw [Schwarz.rise_eq _ k.1, add_zero]
    linarith [(low x mem z).2 (Schwarz.zone_subset le_rfl (hc.2.trans inf_le_right) ⟨i, zone i⟩).2 (.inl k.2)]

end SteinbergForms.Filling.Chow
