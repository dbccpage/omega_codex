import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.FinitePointDetermination

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur FormsAsCovers.Hall.Pad MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {K K' F F' ι κ : Type} [OpField F] [OpField F'] {δ ε : ℝ} {f g : ι → F}

def Faint (ε : ℝ) (f : ι → F) : Prop := ∃ y : F, ‖y‖ ≤ ε ∧ ∀ i, y ∣ f i

namespace Faint

theorem mono (l : δ ≤ ε) (e : ∀ i, f i ∣ g i) : Faint δ f → Faint ε g | ⟨y, a, b⟩ => ⟨y, a.trans l, fun i => (b i).trans (e i)⟩

theorem add : Faint δ f → Faint ε g → Faint (δ + ε) fun i => f i + g i
  | ⟨y, a, b⟩, ⟨z, c, d⟩ => (ModuleRanks.Fixed.exists_dvd y z).imp fun _ h => ⟨by linarith [h.2.2], fun i => (h.1.trans (b i)).add (h.2.1.trans (d i))⟩

theorem mul_left (s : F) : Faint δ f → Faint δ (s * f ·) | ⟨y, a, b⟩ => ⟨s * y, (rank_mul_le_right ..).trans a, fun i => mul_dvd_mul_left s (b i)⟩

theorem comb [Fintype ι] (x : κ → ι → F) : Faint δ f → Faint δ fun k => ∑ i, f i * x k i
  | ⟨y, a, b⟩ => ⟨y, a, fun _ => Finset.dvd_sum fun i _ => (b i).mul_right _⟩

theorem norm_le (i) : Faint δ f → ‖f i‖ ≤ δ | ⟨_, a, b⟩ => (b i).elim fun _ e => e ▸ (rank_mul_le_left ..).trans a

theorem map (φ : F →+* F') : Faint δ f → Faint δ (φ <| f ·) | ⟨y, a, b⟩ => ⟨φ y, (norm_hom ..).trans_le a, fun i => map_dvd φ (b i)⟩

theorem of_norm [Fintype ι] (h : ∀ i, ‖f i‖ ≤ δ) : Faint (Fintype.card ι * δ) f :=
  (exists_dvd_all .univ f).imp fun _ k => ⟨k.2.trans (by simpa using Finset.sum_le_sum (s := .univ) fun i _ => h i), fun i => k.1 i (by simp)⟩

end Faint

variable [Fintype ι] [Fintype κ] {s : F} {α β : ι → F}

structure IsKnot [Ring K] (c : K →+* F) (δ : ℝ) (s : F) (α β : ι → F) (E : κ → ι → K) : Prop where
  small : ∃ H : ι → κ → K, Faint δ fun l => s * α l - β l - ∑ i, (s * α i - β i) * c (∑ k, H i k * E k l)
  large : ∃ x : ι → K, (∀ k, ∑ i, E k i * x i = 0) ∧ 1 - δ ≤ ‖∑ i, α i * c (x i)‖

namespace IsKnot

variable [Ring K] [Ring K'] {c : K →+* F} {E : κ → ι → K} (h : IsKnot c δ s α β E)
include h

theorem nonneg : 0 ≤ δ := have ⟨_, y, l, _⟩ := h.small; (norm_nonneg y).trans l

theorem map (φ : F →+* F') (ψ : K →+* K') {c' : K' →+* F'} (e : ∀ a, c' (ψ a) = φ (c a)) : IsKnot c' δ (φ s) (φ <| α ·) (φ <| β ·) fun k i => ψ (E k i) := by
  obtain ⟨⟨H, small⟩, x, zero, large⟩ := h
  rw [← norm_hom φ] at large
  exact ⟨⟨fun i k => ψ (H i k), by simpa [e] using small.map φ⟩, (ψ <| x ·), fun k => by simpa using congrArg ψ (zero k), by simpa [e] using large⟩

theorem near {s' σ τ α' β'} (unit : IsUnit τ) (a : Faint ε fun i => τ * α i - α' i) (b : Faint ε fun i => σ * (s * α i - β i) - (s' * α' i - β' i)) :
    IsKnot c (δ + ε) s' α' β' E := by
  obtain ⟨⟨H, small⟩, x, zero, large⟩ := h
  refine ⟨⟨H, ?_⟩, x, zero, ?_⟩
  · obtain ⟨y, l, d⟩ := b
    refine ((small.mul_left σ).add ⟨y, l, fun l => (Finset.dvd_sum (s := .univ) fun i _ => (d i).mul_right (c (∑ k, H i k * E k l))).sub (d l)⟩).mono le_rfl fun l => dvd_of_eq ?_
    simp only [sub_mul (σ * _), Finset.sum_sub_distrib, mul_assoc σ, ← Finset.mul_sum, mul_sub σ (_ - _)]; abel
  have one := (a.comb fun (_ : Unit) i => c (x i)).norm_le ()
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at one
  linarith [norm_sub_norm_le (τ * ∑ i, α i * c (x i)) (∑ i, α' i * c (x i)), rank_unit_mul unit (∑ i, α i * c (x i))]

theorem ratio {q σ σ₁ σ₂} {A B : ι → F} (ψ : K →+* K) (e : ∀ a, c (ψ a) = ev (c a)) (u₁ : IsUnit σ₁) (u₂ : IsUnit σ₂) (near : ‖ev s * od σ - q‖ ≤ δ)
    (a : Faint δ fun i => ev (α i) * od σ₁ - A i) (b : Faint δ fun i => ev (β i) * od σ₂ - B i) :
    IsKnot c (δ + (δ + δ + δ)) q (A · * od σ₂) (od (σ * σ₁) * B ·) fun k i => ψ (E k i) := by
  have one (x y : F) := (commute_evenEmbedding_oddEmbedding x y).symm.eq
  have two (x y z : F) := (commute_evenEmbedding_oddEmbedding x y).symm.left_comm z
  refine (h.map ev ψ e).near (σ := od (σ * σ₁ * σ₂)) ((u₁.mul u₂).map od) (a.mono (by linarith [h.nonneg]) fun i => ⟨od σ₂, ?_⟩)
    (((Faint.add ⟨_, near, fun i => dvd_mul_right _ (A i * od σ₂)⟩ ((a.mul_left (ev s * od σ)).mono le_rfl fun _ => dvd_mul_right _ (od σ₂))).add
      (b.mul_left (-od (σ * σ₁)))).mono le_rfl fun i => dvd_of_eq ?_)
  · simp only [map_mul, sub_mul, mul_assoc, one, two]
  simp only [map_mul, sub_mul, mul_sub, neg_mul, mul_assoc, one, two]; abel

end IsKnot

variable [OpField K]

theorem isKnot_of {c : K →+* F} {E : κ → ι → K} (small : ∃ y : F, ‖y‖ ≤ δ ∧ ∀ x : ι → K, (∀ k, ∑ i, E k i * x i = 0) → y ∣ ∑ i, (s * α i - β i) * c (x i))
    (large : ∃ x : ι → K, (∀ k, ∑ i, E k i * x i = 0) ∧ 1 - δ ≤ ‖∑ i, α i * c (x i)‖) : IsKnot c δ s α β E := by
  classical
  obtain ⟨y, l, h⟩ := small
  obtain ⟨H, proj⟩ := Letters.exists_projection OpField.regular (Matrix.of E)
  refine ⟨⟨H, y, l, fun l => (h ((1 - H * Matrix.of E : Matrix _ _ K) · l) fun k => congrFun₂ proj k l).trans (dvd_of_eq ?_)⟩, large⟩
  simp [Matrix.mul_apply, Matrix.one_apply, mul_sub, apply_ite c]

theorem exists_knot [Consts K F] [Serves K F] (good : K → Prop) {y : F} {A B : Set F} [Fintype A] [Fintype B] {z c θ : ℝ} {n : ℕ} (z0 : 0 ≤ z) (c0 : 0 ≤ c) (θ0 : 0 ≤ θ)
    (near : Rk (span Kᵐᵒᵖ ((s * ·) '' A)) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal z) (few : Rk (span Kᵐᵒᵖ B) (ideal K y) ≤ .ofReal c) (many : c + z + n * θ < n * ε)
    (rich : ∀ w, Rk (span Kᵐᵒᵖ A) (ideal K w) ≤ .ofReal (z + n * θ) → 1 - δ ≤ ‖w‖) : let a : A ⊕ B → F := Sum.elim (↑) 0; let b : A ⊕ B → F := Sum.elim 0 (↑)
    let V i := s * a i - b i
    (∀ x, δ < ‖comb K V x‖ → ∃ E : _ → K, (∀ i, good (E i)) ∧ ε ≤ ‖comb K E x‖ ∧ Rk ((ideal K y).comap (comb K V)) (comb K E).ker ≤ .ofReal θ) →
    ∃ P : Finset (_ → K), P.card ≤ n ∧ (∀ E ∈ P, ∀ i, good (E i)) ∧ IsKnot (emb K F).toRingHom δ s a b fun k : P => k.1 := by
  classical
  intro a b V point
  have greedy (n : ℕ) : ∃ P : Finset (A ⊕ B → K), P.card ≤ n ∧ (∀ E ∈ P, ∀ i, good (E i)) ∧ letI I := P.inf fun E => (comb K E).ker
      Rk ((ideal K y).comap (comb K V)) I ≤ n * .ofReal θ ∧ ((∀ x ∈ I, ‖comb K V x‖ ≤ δ) ∨ n * .ofReal ε ≤ Rk ⊤ I) := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n h =>
      obtain ⟨P, card, all, l, h⟩ := h
      by_cases done : ∀ x ∈ P.inf fun E => (comb K E).ker, ‖comb K V x‖ ≤ δ
      · exact ⟨P, by omega, all, l.trans (by gcongr; simp), .inl done⟩
      replace h := h.resolve_left done
      push Not at done
      obtain ⟨x, m, big⟩ := done
      obtain ⟨E, fine, lo, hi⟩ := point x big
      refine ⟨insert E P, (P.card_insert_le E).trans (by omega), (P.forall_mem_insert ..).2 ⟨fine, all⟩, ?_, .inr ?_⟩ <;> rw [Finset.inf_insert, inf_comm, Nat.cast_succ, add_one_mul]
      · exact (Rk.inf_le_add ..).trans (add_le_add l hi)
      rw [Rk.inf_right, top_inf_eq, ← Rk.map_bot]
      refine add_le_add h (le_trans ?_ (Rk.mono_left (X := img (comb K E x)) fun z k => ?_))
      · simpa using ENNReal.ofReal_le_ofReal lo
      obtain ⟨c, rfl⟩ := mem_img.1 k
      exact ⟨op c • x, Submodule.smul_mem _ _ m, map_smul ..⟩
  obtain ⟨P, card, all, l, h⟩ := greedy n
  set I := P.inf fun E => (comb K E).ker with hI
  have mem {x} : x ∈ I ↔ ∀ E : P, ∑ i, E.1 i * x i = 0 := by simp only [hI, Submodule.mem_finsetInf, Subtype.forall]; rfl
  have fg : I.FG := saturated_iff_fg.1 (Finset.inf_induction (p := Saturated) Rk.closed_top (fun _ h _ => h.inf) fun _ _ => Gauge.Closed.comap (saturated_iff_fg.2 Submodule.fg_bot) _)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg] at l h
  replace h := h.resolve_right fun h => many.not_ge <| by
    have : Rk ⊤ ((ideal K y).comap (comb K V)) ≤ .ofReal c + .ofReal z := by
      rw [← Rk.range_left, range_comb]
      refine (Rk.mono_left (span_le.2 ?_)).trans ((Rk.sup_left ..).trans_le (add_le_add few near))
      rintro _ ⟨i | i, rfl⟩
      exacts [Submodule.mem_sup_right (subset_span ⟨i, i.2, by simp [V, a, b]⟩), Submodule.mem_sup_left (by simpa [V, a, b] using subset_span i.2)]
    have := h.trans ((Rk.triangle ..).trans (add_le_add this l))
    rwa [← ENNReal.ofReal_add c0 z0, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine ⟨P, card, all, isKnot_of ?_ ?_⟩
  · obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K V))
    exact ⟨_, h x m, fun x e => le ⟨x, mem.2 e, rfl⟩⟩
  obtain ⟨_, ⟨x, m, rfl⟩, le⟩ := exists_sample_of_fg (fg.map (comb K a))
  have : Rk (span Kᵐᵒᵖ A) (((ideal K y).comap (comb K V)).map (comb K a)) ≤ .ofReal z := by
    rw [show (s * ·) = lmul K s from rfl, ← Submodule.map_span, Rk.map_left, ← Rk.self_inf] at near
    refine le_trans (Rk.anti_right ?_) near
    rintro f ⟨m, k⟩
    obtain ⟨f', m', w, hw, e⟩ := Submodule.mem_sup.1 k
    rw [← Subtype.range_coe (s := A), ← range_comb] at m
    rw [← Subtype.range_coe (s := B), ← range_comb] at m'
    obtain ⟨⟨x, rfl⟩, x', rfl⟩ := And.intro m m'
    refine ⟨Sum.elim x x', mem_of_eq_of_mem (s := (ideal K y : Set F)) ?_ hw, by simp [a]⟩
    rw [eq_sub_of_add_eq' e]; simp [V, a, b, mul_assoc, Finset.mul_sum, sub_eq_add_neg]
  exact ⟨x, mem.1 m, rich (comb K a x) ((Rk.triangle ..).trans ((add_le_add this ((Rk.anti_right le).trans ((Rk.map_le ..).trans l))).trans
    (ENNReal.ofReal_add z0 (by positivity)).ge))⟩

end FormsAsCovers.Summit.Robustness.Second.Stencils
