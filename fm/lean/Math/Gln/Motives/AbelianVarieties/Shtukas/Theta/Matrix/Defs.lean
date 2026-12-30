import Gln.Motives.AbelianVarieties.Shtukas.Theta.CountingSections
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology

structure Space where
  ix : ℕ → Type
  [fintype : ∀ D, Fintype (ix D)]
  [decEq : ∀ D, DecidableEq (ix D)]
  fits : ∃ C : ℝ, ∀ D : ℕ, Fintype.card (ix D) ≤ C * (D : ℝ) ^ 2

attribute [instance] Space.fintype Space.decEq

def Space.dim (X : Space) (𝒰 : Ultrafilter ℕ) : ℝ := limUnder 𝒰 fun D : ℕ => Fintype.card (X.ix D) / (D : ℝ) ^ 2

theorem Space.tendsto_dim (X : Space) (𝒰 : Ultrafilter ℕ) :
    Tendsto (fun D : ℕ => Fintype.card (X.ix D) / (D : ℝ) ^ 2) 𝒰 (𝓝 (X.dim 𝒰)) := by
  obtain ⟨C, h⟩ := X.fits
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := |C|)).ultrafilter_le_nhds'
    (𝒰.map fun D : ℕ => Fintype.card (X.ix D) / (D : ℝ) ^ 2) (Ultrafilter.mem_map.2 (univ_mem' fun D =>
      ⟨by positivity, div_le_of_le_mul₀ (by positivity) (abs_nonneg _) ((h D).trans (by gcongr; exact le_abs_self C))⟩))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem Space.dim_nonneg (X : Space) (𝒰 : Ultrafilter ℕ) : 0 ≤ X.dim 𝒰 :=
  ge_of_tendsto' (X.tendsto_dim 𝒰) fun _ => by positivity

def num (x : ℝ) (D : ℕ) : ℕ := ⌊x * (D : ℝ) ^ 2⌋₊

theorem num_le {x : ℝ} (h : 0 ≤ x) (D : ℕ) : num x D ≤ x * (D : ℝ) ^ 2 := Nat.floor_le (by positivity)

theorem num_le_abs (x : ℝ) (D : ℕ) : num x D ≤ |x| * (D : ℝ) ^ 2 :=
  le_trans (by unfold num; gcongr; exact le_abs_self x) (num_le (abs_nonneg x) D)

theorem tendsto_sq : Tendsto (fun D : ℕ => (D : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop

theorem tendsto_num {x : ℝ} (h : 0 ≤ x) : Tendsto (fun D : ℕ => num x D / (D : ℝ) ^ 2) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_sq

abbrev jets (x : ℝ) : Space := ⟨fun D => Fin (num x D), |x|, fun D => by simpa using num_le_abs x D⟩

abbrev polys (n : ℕ) (x : ℝ) : Space := ⟨fun D => Fin n × Fin (num x D), n * |x|, fun D => by
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (num_le_abs x D) n.cast_nonneg⟩

theorem dim_jets {𝒰 : Ultrafilter ℕ} (u : ↑𝒰 ≤ (atTop : Filter ℕ)) {x : ℝ} (h : 0 ≤ x) : (jets x).dim 𝒰 = x :=
  tendsto_nhds_unique (Space.tendsto_dim _ 𝒰) (by simpa using (tendsto_num h).mono_left u)

theorem dim_polys {𝒰 : Ultrafilter ℕ} (u : ↑𝒰 ≤ (atTop : Filter ℕ)) (n : ℕ) {x : ℝ} (h : 0 ≤ x) :
    (polys n x).dim 𝒰 = n * x :=
  tendsto_nhds_unique (Space.tendsto_dim _ 𝒰)
    (by simpa [mul_div_assoc] using ((tendsto_num h).const_mul (n : ℝ)).mono_left u)

abbrev Mat (X Y : Space) := ∀ D, Matrix (Y.ix D) (X.ix D) Qbar

structure Small {X Y : Space} (v : AlgebraicPrime) (c : ℝ) (A : Mat X Y) : Prop where
  field : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ᶠ D in atTop, ∀ i j, A D i j ∈ K
  le : ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ i j, v.abs (A D i j) ≤ Real.exp ((D : ℝ) ^ 2 * (c + ε))

structure Cond (X : Space) where
  Y : Space
  mat : Mat X Y
  fee : ℝ

abbrev Cond.Small {X : Space} (C : Cond X) (v : AlgebraicPrime) : Prop := Mx.Small v C.fee C.mat

abbrev Cond.id (X : Space) : Cond X := ⟨X, fun _ => 1, 0⟩

def tay {A : Type} (G : Germs A) (κ η : ℝ) (a : A) (j : ℕ) : Mat (polys G.D κ) (jets η) := fun D =>
  .of fun r i => (PowerSeries.X ^ (i.2 : ℕ) * G.f i.1 a).coeff (j * num η D + r)

abbrev conds {A : Type} (G : Germs A) (g : Grid) (v : AlgebraicPrime) (c : A × Fin g.m) : Cond (polys G.D g.κ) :=
  ⟨jets g.η, tay G g.κ g.η c.1 c.2, g.m * g.η * G.b v⟩

structure MatrixConditionReduction (L : Type) [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (sh : Formula L → ℝ) (𝒰 : Ultrafilter ℕ) (v : AlgebraicPrime) (Δ : ℝ) where
  sol {X : Space} {κ : Type} [Fintype κ] : (κ → Cond X) → (κ → Formula L) → ℝ
  le_atTop : ↑𝒰 ≤ (atTop : Filter ℕ)
  pos : 0 < Δ
  nonneg {X : Space} {κ : Type} [Fintype κ] (C : κ → Cond X) (P) : 0 ≤ sol C P
  le_dim {X : Space} {κ : Type} [Fintype κ] (C : κ → Cond X) (P) : sol C P ≤ X.dim 𝒰
  top {X : Space} {κ : Type} [Fintype κ] (C : κ → Cond X) : sol C (fun _ => .var ⊤) = X.dim 𝒰
  lip {X : Space} {κ : Type} [Fintype κ] (C : κ → Cond X) (P Q) :
    sol C P ≤ sol C Q + ∑ c, (C c).Y.dim 𝒰 * (sh (P c) - sh ((P c).inf (Q c)))
  add_le {X : Space} {κ : Type} [Fintype κ] (C : κ → Cond X) (P Q) :
    sol C P + sol C Q ≤ sol C (fun c => (P c).inf (Q c)) + sol C fun c => (P c).sup (Q c)
  le_of_id {X : Space} {κ : Type} [Fintype κ] {C : κ → Cond X} (P) {c} : C c = .id X → sol C P ≤ X.dim 𝒰 * sh (P c)
  option {X : Space} {κ : Type} [Fintype κ] (C : Option κ → Cond X) (P) : P none = .var ⊤ →
    sol C P = sol (C ∘ some) (P ∘ some)
  transfer {X X' X₀ : Space} {κ κ' : Type} [Fintype κ] [Fintype κ'] {C : κ → Cond X} {C' : κ' → Cond X'}
      {P : κ → L} {P' : κ' → L} {t : ℝ} (Θ : Mat X' X) (M : ∀ c c', Mat (C' c').Y (C c).Y) (l : Mat X X₀) (r : Mat X₀ X') :
    (∀ c, (C c).Small v) → (∀ c', (C' c').fee = 0 ∧ (C' c').Small v) → Small v 0 Θ →
    (∀ c c', Small v (C c).fee (M c c')) → (∀ c c', P' c' ≤ P c ∨ M c c' = 0) →
    (∀ c, Small v ((C c).fee - Δ) fun D => (C c).mat D * Θ D - ∑ c', M c c' D * (C' c').mat D) →
    0 ≤ t → Small v t l → Small v 0 r → (∀ᶠ D in atTop, l D * Θ D * r D = 1) →
    sol C' (fun c => .var (P' c)) ≤ sol C (fun c => .var (P c)) + X'.dim 𝒰 - (1 - t / Δ) * X₀.dim 𝒰

def MatrixConditionReduction.loc {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {sh : Formula L → ℝ} {𝒰 v Δ} (S : MatrixConditionReduction L sh 𝒰 v Δ) {A : Type} [Fintype A]
    (G : Germs A) (g : Grid) (P : A → ℕ → Formula L) : ℝ := S.sol (conds G g v) fun c => P c.1 c.2

end ShtukaTheory.Theta.Mx
