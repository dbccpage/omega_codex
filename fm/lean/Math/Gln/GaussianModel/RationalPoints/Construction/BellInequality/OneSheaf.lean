import Gln.GaussianModel.RationalPoints.Construction.BellInequality.RegularAutomorphisms
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.NegligiblePieces

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Poincare
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι U : Type} [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin}
  [Ranked K] [Module k K.M] [Linear k K] {δ : ℝ} {N : Submodule ℝ S.N} [IsProbeSpace N]

def FlatSheaf.TestLe (W : FlatSheaf k (U × N) K) (p : U × N) (s b β : ℝ) (X : K.Sub ι) : Prop :=
  ∀ ⦃Y⦄, (∀ φ, W.Fin (p.1, φ) Y) → -W.ht p Y - s * rk Y - b * exc X Y ≤ β

structure FlatSheaf.Optimal (W : FlatSheaf k (U × N) K) (p q : U × N) (s b : ℝ) (X : K.Sub ι) (β r : ℝ) : Prop where
  fin (x) : W.Fin x X
  eq : β = -W.ht p X - s * rk X
  le : W.TestLe p s b β X
  left : W.ht p X ≤ r
  right : W.ht q X ≤ r

namespace FlatSheaf.Untwisted
variable {W : FlatSheaf k U K} {x : U} {A a d d' : ℝ} {G : W.Untwisted x N A}

theorem moves_one : G.Moves (1 : K.Map ι ι) (.refl _) := ⟨fun _ => rfl, (⟨·, le_rfl⟩), (⟨·, le_rfl⟩), by simp, fun _ => rfl⟩

theorem Moves.rk_symm {θ : K.Map ι ι} {σ} (m : G.Moves θ σ) (X) : rk (σ.symm X) = rk X := by rw [← m.rk_eq]; simp

theorem Moves.testLe {θ : K.Map ι ι} {σ p s b X β} (m : G.Moves θ σ) (h : G.sheaf.TestLe p s b β X) : G.sheaf.TestLe p s b β (σ.symm X) := fun Y y => by
  rw [← m.excess_eq_of_moves, σ.apply_symm_apply, ← m.rk_eq]; linarith [(m.fin (p := p) (y p.2)).2, h fun φ => (m.fin (y φ)).1]

theorem Moves.optimal {θ : K.Map ι ι} {σ p q s b X β r} (m : G.Moves θ σ) (h : G.sheaf.Optimal p q s b X β r) : G.sheaf.Optimal p q s b (σ.symm X) β r := by
  have f (p) := m.fin_symm (h.fin p)
  have e (p) : G.sheaf.ht p (σ.symm X) = G.sheaf.ht p X := (f p).2.antisymm (by simpa using (m.fin (f p).1).2)
  exact ⟨fun p => (f p).1, by rw [e, m.rk_symm, h.eq], m.testLe h.le, e p ▸ h.left, e q ▸ h.right⟩

theorem le_test {p} {s b : ℝ} {Y₁ Y₂ : K.Sub ι} {X} (f : G.sheaf.Fin p (G.Φ Y₁ ⊔ G.Φ Y₂ ⊓ (G.T a).pow ι)) (h : G.sheaf.Fin p X) (z : 0 ≤ s) (z' : 0 ≤ b) :
    -G.sheaf.ht p X - s * rk X - b * exc (G.Φ Y₁ ⊔ G.Φ Y₂ ⊓ (G.T a).pow ι) X ≤ G.test p a s b Y₁ Y₂ := by
  refine le_csSup ⟨0, ?_⟩ ⟨_, G.sheaf.bundle_eval_of_fin h, by simp only [PartialRankEmbedding.rk_eq _ h, PartialRankEmbedding.exc_apply_apply _ f h]; rfl⟩
  rintro _ ⟨Y, y, rfl⟩
  linarith [Degrees.ht_nonneg y, mul_nonneg z (rk_nonneg Y), mul_nonneg z' (exc_nonneg (G.sheaf.ev p (G.Φ Y₁ ⊔ G.Φ Y₂ ⊓ (G.T a).pow ι)) Y)]

variable {g : Label K Chern} {C : Cells g.law δ} {T : G.lin.Sub Unit}

theorem near {θ : Chern → K.Map ι ι} {σ : Chern → _} {Y} {X : Chern → K.Sub ι} (m : ∀ r ∈ C.names, G.Moves (θ r) (σ r)) (n : g.In (W.Neutral x))
    (t : G.Uncentred A g a T) (z : 0 ≤ δ) (room : ∀ r ∈ C.names, a + r (0, 0) + δ ≤ A)
    (h : ∑ r ∈ C.names, dist ((θ r).image (C.part g Y r)) (X r) ≤ d) (l : d + Nat.card ι * (2 * δ / A + g.law.real C.rest) ≤ d') :
    C.Near (g.image G.Φ) (G.Φ Y) (fun r => (σ r).symm (G.Φ (X r))) d' ∧
      C.Near (g.image G.Φ) (G.Φ Y ⊓ T.pow ι) (fun r => (σ r).symm (G.Φ (X r) ⊓ (G.T (a + r (0, 0))).pow ι)) d' := by
  have pos := G.pos
  have nn : 0 ≤ Nat.card ι * (2 * δ / A) := by positivity
  have e (r) : C.part (g.image G.Φ) (G.Φ Y) r = G.Φ (C.part g Y r) := by simp [Cells.part]
  simp only [Cells.Near, Label.law_image]; constructor
  · rw [Finset.sum_congr rfl fun r c => by rw [← (m r c).dist_eq, e, (m r c).Φ, OrderIso.apply_symm_apply, G.Φ.dist_eq]]; linarith
  suffices ∀ r ∈ C.names, dist (C.part (g.image G.Φ) (G.Φ Y ⊓ T.pow ι) r) ((σ r).symm (G.Φ (X r) ⊓ (G.T (a + r (0, 0))).pow ι)) ≤
      Nat.card ι * (2 * δ / A) * g.law.real (C.cell r) + dist ((θ r).image (C.part g Y r)) (X r) by
    have s : ∑ r ∈ C.names, g.law.real (C.cell r) ≤ 1 := by simpa using C.sum_le g.law measurable_id
    grw [Finset.sum_le_sum this, Finset.sum_add_distrib, ← Finset.mul_sum, s]; linarith
  intro r c
  have u := room r c
  refine (dist_triangle _ (G.Φ (C.part g Y r) ⊓ (G.T (a + r (0, 0))).pow ι) _).trans (add_le_add ?_ ?_)
  swap
  · rw [← (m r c).dist_eq, OrderIso.apply_symm_apply, OrderIso.map_inf, (m r c).Φ, (m r c).T (by linarith)]
    exact (dist_inf_inf ..).trans (by rw [dist_self, add_zero, G.Φ.dist_eq])
  have b (s) (h : s ∈ C.cell r) := abs_le.1 ((dist_le_pi_dist r s (0, 0)).trans (C.near r c s h))
  have up := t.le (C.measurable r) (C.frontier r c) u fun s h => by linarith [b s h]
  have lo := t.ge (a' := a + r (0, 0) - δ) (C.measurable r) (C.frontier r c) (by linarith) fun s h => by linarith [b s h]
  let F (T : G.lin.Sub Unit) := G.Φ ((g (C.cell r)).pow ι) ⊓ T.pow ι
  have mono {T T'} (h : T ⊓ G.Φ (g (C.cell r)) ≤ T') : F T ≤ F T' := by
    simp only [F, Lax.map_pow]; exact fun _ y => ⟨y.1, mem_pow.2 fun i => h ⟨mem_pow.1 y.2 i, mem_pow.1 y.1 i⟩⟩
  have f (T) : G.Φ (C.part g Y r) ⊓ T.pow ι = G.Φ Y ⊓ F T := by rw [Hom.map_inf, inf_assoc]
  rw [Cells.part, inf_right_comm, ← Cells.part, e, f, f]
  grw [dist_inf_inf, dist_self, zero_add, dist_eq_rk, sup_le (mono up) (mono (inf_le_left.trans (G.T_mono (le_add_of_nonneg_right z)))),
    ← le_inf (mono lo) (mono (inf_le_left.trans (G.T_mono (sub_le_self _ z))))]
  refine le_of_mul_le_mul_left ?_ pos
  rw [mul_sub, G.rk_Φ_inf_T (Class.pow _ (n _)) u, G.rk_Φ_inf_T (Class.pow _ (n _)) (by linarith), ← sub_mul]
  grw [rk_pow, g.rk_eq (C.measurable r), show max (a + r (0, 0) + δ) 0 - max (a + r (0, 0) - δ) 0 ≤ 2 * δ by grind]
  apply le_of_eq; field_simp

variable (G) in
def Cell (E : K.Sub Unit) (Y : _root_.Fin 2 → K.Sub ι) (a d ρ : ℝ) (H : G.lin.Sub ι → Prop) : Prop :=
  ∃ (θ : K.Map ι ι) (σ : _) (X : _root_.Fin 2 → K.Sub ι), G.Moves θ σ ∧ (∀ i, dist (θ.image (Y i ⊓ E.pow ι)) (X i) ≤ d) ∧
    H (σ.symm (G.Φ (X 0) ⊔ G.Φ (X 1) ⊓ (G.T a).pow ι)) ∧ |rk (X 1) - rk (G.Φ (X 1) ⊓ (G.T a).pow ι) - ρ| ≤ d

theorem exists_near {Y : _ → K.Sub ι} {f ρ : Chern → ℝ} {H : Chern → _} (n : g.In (W.Neutral x)) (t : G.Uncentred A g a T) (z : 0 ≤ δ)
    (splits : C.Splits ι (g.image G.Φ)) (room : ∀ r ∈ C.names, 0 ≤ a + r (0, 0) ∧ a + r (0, 0) + δ ≤ A)
    (h : ∀ r ∈ C.names, G.Cell (g (C.cell r)) Y (a + r (0, 0)) (f r) (ρ r) (H r)) (l : ∑ r ∈ C.names, f r + Nat.card ι * (2 * δ / A + g.law.real C.rest) ≤ d) :
    ∃ Q Q', C.Near (g.image G.Φ) (G.Φ (Y 0)) Q d ∧ C.Near (g.image G.Φ) (G.Φ (Y 1) ⊓ T.pow ι) Q' d ∧ (∀ r ∈ C.names, H r (Q r ⊔ Q' r)) ∧
      |rk (G.Φ (Y 1) ⊔ T.pow ι) - ∑ r ∈ C.names, ρ r - Nat.card ι / A * ∑ r ∈ C.names, (a + r (0, 0)) * g.law.real (C.cell r)| ≤ 4 * d := by
  have : Nonempty (G.lin.Sub ι ≃o G.lin.Sub ι) := ⟨.refl _⟩
  choose! θ σ X m close prop rank using h
  have N (i) := near (Y := Y i) (X := (X · i)) m n t z (fun r c => (room r c).2) (Finset.sum_le_sum fun r c => close r c i) l
  have nn (r c) := dist_nonneg.trans (close r c 0)
  have N' := (near (Y := ⊤) (X := fun r => (g (C.cell r)).pow ι) (fun _ _ => moves_one) n t z (fun r c => (room r c).2)
    (Finset.sum_le_sum fun r c => by simpa [Cells.part] using nn r c) l).2
  refine ⟨_, _, (N 0).1, (N 1).2, fun r c => by simpa only [OrderIso.map_sup] using prop r c, ?_⟩
  have h₁ := (N 1).1.abs_le splits
  have h₂ := (N 1).2.abs_le splits
  have h₃ := N'.abs_le splits
  have h₄ := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum rank)
  have pos := G.pos
  simp only [OrderIso.symm_refl, OrderIso.refl_apply] at h₃
  rw [Finset.sum_congr rfl fun r c => (m r c).rk_symm _] at h₁ h₂
  rw [Finset.sum_congr rfl (g := fun r => Nat.card ι / A * ((a + r (0, 0)) * g.law.real (C.cell r))) fun r c => mul_left_cancel₀ pos.ne' <|
    (G.rk_Φ_inf_T (Class.pow _ (n _)) (by linarith [room r c])).trans (by rw [max_eq_left (room r c).1, rk_pow, g.rk_eq (C.measurable r)]; field_simp)] at h₃
  simp only [abs_le, Finset.sum_sub_distrib, ← Finset.mul_sum, G.Φ.rk_eq, Lax.map_top, top_inf_eq] at h₁ h₂ h₃ h₄ ⊢
  have : 0 ≤ Nat.card ι * (2 * δ / A + g.law.real C.rest) := by positivity
  constructor <;> linarith [rk_sup_add_inf (G.Φ (Y 1)) (T.pow ι), G.Φ.rk_eq (Y 1)]

end FlatSheaf.Untwisted

namespace Poincare.Pair
open FlatSheaf.Untwisted
variable [Ground k] {Ω : Type} [MeasurableSpace Ω] {W : FlatSheaf k (Fin 2 → U) K} {e : S.N} (P : Pair W e Ω) {B V O : Set Ω} {g : Ω → Chern}
  {t : Params} {a : Fin 2 → GaussianInt} {c w R : ℝ}

def Attains (B : Set Ω) (t : Params) (a : Fin 2 → GaussianInt) (c κ R : ℝ) : Prop :=
  ∀ (pos : 0 < t.A) (ι : Type) [Finite ι] (P₁ P₂ : (Fin 2 → M k) → Submodule k (ι → k)) (H : ℕ+), ∀ w > 0, Bundles P₁ P₂ t H w c → w * Nat.card ι = t.ℓ ^ 2 →
    let G := P.sections.on t.A pos
    let Y := P.sheaves B H P₁ P₂ a
    let p := (P.axis 1, t.φ • (⟨e, P.mem⟩ : P.N))
    G.sheaf.Optimal p (0, ⟨e, P.mem⟩) t.s t.b (G.Φ (Y 0) ⊔ G.Φ (Y 1) ⊓ (G.T t.a).pow _) (G.test p t.a t.s t.b (Y 0) (Y 1)) (R / w * P.Λ.law.real B) ∧
      G.Ψ t.a (Y 1) = G.Φ (Y 1) ⊓ (G.T t.a).pow _ ∧ rk (Y 1) = Module.finrank k (P₂ 0) * P.Λ.law.real B ∧
      t.A * rk (G.Φ (Y 1) ⊓ (G.T t.a).pow _) = Module.finrank k (P₂ 0) * ∫ ω in B, t.a - κ * P.η 1 ω ∂P.Λ.law

theorem isTotal {ν δ'} (m : Measurable g) (C : Cells ν δ) (l : δ ≤ δ') (cover : ∀ ω ∈ B, g ω ∉ C.rest) {b : Chern → ℝ}
    (h : ∀ r ∈ C.names, P.IsTest (B ∩ g ⁻¹' C.cell r) (t.shift (‖e‖ ^ 2) r) a c (b r) ∧ (B ∩ g ⁻¹' C.cell r = ∅ → b r = 0)) :
    P.IsTotal B g δ' t a c (∑ r ∈ C.names, b r) := by
  classical
  let f (ω) := ∑ r ∈ C.names, (g ⁻¹' C.cell r).indicator (fun _ => r) ω
  have k {r ω} (c : r ∈ C.names) (h : g ω ∈ C.cell r) : f ω = r :=
    (Finset.sum_eq_single_of_mem r c fun s d n => Set.indicator_of_notMem (s := g ⁻¹' _) (Set.disjoint_right.1 (C.disjoint d c n) h) _).trans
      (Set.indicator_of_mem (s := g ⁻¹' _) h _)
  simp only [C.notMem_rest] at cover
  refine ⟨f, {r ∈ C.names | (B ∩ g ⁻¹' C.cell r).Nonempty}, b, Finset.measurable_sum _ fun r _ => measurable_const.indicator (m (C.measurable r)),
    fun ω o => ?_, (Finset.sum_filter_of_ne fun r c n => Set.nonempty_iff_ne_empty.2 (mt (h r c).2 n)).symm, fun r c => ?_⟩
  · obtain ⟨r, c, i⟩ := cover ω o
    exact k c i ▸ ⟨Finset.mem_filter.2 ⟨c, ω, o, i⟩, (C.near r c _ i).trans l⟩
  obtain ⟨c, ω, o, i⟩ := Finset.mem_filter.1 c
  refine ⟨⟨ω, o, k c i⟩, ?_⟩
  rw [show B ∩ f ⁻¹' {r} = B ∩ g ⁻¹' C.cell r from Set.ext fun ω => and_congr_right fun o =>
    ⟨fun e => (cover ω o).elim fun s j => (k j.1 j.2).symm.trans e ▸ j.2, k c⟩]
  exact (h r c).1

theorem dist_pow_le (b : MeasurableSet B) (o : MeasurableSet O) (v : MeasurableSet V) :
    dist ((P.Λ (B ∩ V)).pow ι) ((P.Λ (B ∩ O ∩ V)).pow ι) ≤ Nat.card ι * (P.Λ.law.restrict Oᶜ).real V := by
  have s : B ∩ O ∩ V ⊆ B ∩ V := by grind
  rw [dist_comm, dist_of_le fun _ h => mem_pow.2 fun i => P.Λ.mono (b.inter v) s (mem_pow.1 h i), rk_pow, rk_pow, ← mul_sub, P.Λ.rk_eq (b.inter v),
    P.Λ.rk_eq ((b.inter o).inter v), ← measureReal_sdiff s ((b.inter o).inter v), measureReal_restrict_apply v]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (by grind)) (by simp)

theorem sheaves_good (b : MeasurableSet B) (o : MeasurableSet O) (v : MeasurableSet V) (H) (P₁ P₂ : _ → Submodule k (ι → k)) (a i) :
    P.sheaves (B ∩ O ∩ V) H P₁ P₂ a i ≤ P.sheaves (B ∩ V) H P₁ P₂ a i ∧
      dist (P.sheaves (B ∩ V) H P₁ P₂ a i) (P.sheaves (B ∩ O ∩ V) H P₁ P₂ a i) ≤ Nat.card (ι × Fin 2) * (P.Λ.law.restrict Oᶜ).real V := by
  have s : B ∩ O ∩ V ⊆ B ∩ V := by grind
  fin_cases i <;> exact ⟨inf_le_inf_left _ fun _ h => mem_pow.2 fun i => P.Λ.mono (b.inter v) s (mem_pow.1 h i),
    (dist_inf_inf ..).trans (by rw [dist_self, zero_add]; exact P.dist_pow_le b o v)⟩

def missed (B : Set Ω) (t : Params) (κ : ℝ) : ℝ := t.ℓ * t.q₂ * (t.A * P.Λ.law.real B - ∫ ω in B, t.a - κ * P.η 1 ω ∂P.Λ.law)

def IsTerm (B : Set Ω) (t : Params) (a : Fin 2 → GaussianInt) (c β : ℝ) : Prop := P.IsTest B t a c β ∧ (B = ∅ → β = 0)

variable {P} {κ : ℝ}

theorem Attains.exists_term (h : P.Attains B t a c κ R) (pos : 0 < t.A) {H : ℕ+} {P₁ P₂ : _ → Submodule k (ι → k)} (p : 0 < w) (b : Bundles P₁ P₂ t H w c)
    (card : w * Nat.card ι = t.ℓ ^ 2) (rank : w * Module.finrank k (P₂ 0) = t.ℓ * t.q₂) :
    let G := P.sections.on t.A pos
    let Y := P.sheaves B H P₁ P₂ a
    ∃ β, P.IsTerm B t a c (w * t.A * β) ∧ rk (Y 1) - rk (G.Φ (Y 1) ⊓ (G.T t.a).pow _) = P.missed B t κ / (w * t.A) ∧
      G.sheaf.Optimal (P.axis 1, t.φ • ⟨e, P.mem⟩) (0, ⟨e, P.mem⟩) t.s t.b (G.Φ (Y 0) ⊔ G.Φ (Y 1) ⊓ (G.T t.a).pow _) β (R / w * P.Λ.law.real B) := by
  obtain ⟨o, -, e₁, e₂⟩ := h pos ι _ _ _ w p b card
  refine ⟨_, ⟨⟨ι, ‹_›, _, _, _, w, pos, b, p, rfl⟩, fun h => mul_eq_zero_of_right _ (o.eq.trans ?_)⟩, ?_, o⟩
  · simp [h, sheaves, sheaf, show (⊥ : K.Sub Unit).pow (ι × Fin 2) = ⊥ from rk_eq_zero.1 (by simp [rk_bot]), rk_bot]
  · rw [eq_div_iff (by positivity), missed, ← rank, e₁]; linear_combination -w * e₂

variable (b : MeasurableSet B) (o : MeasurableSet O) (v : MeasurableSet V) (att : P.Attains (B ∩ O ∩ V) t a c κ R) (pos : 0 < t.A) (p : 0 < w)
  (card : w * Nat.card ι = t.ℓ ^ 2)
include b o v att p card

theorem Rounded.cell₀ {E} {Y : _ → K.Sub (ι × Fin 2)} (h : P.Rounded W (Emb.id K).toSpec E B V Y t a w c δ) :
    ∃ β, P.IsTerm (B ∩ O ∩ V) t a c (w * t.A * β) ∧
      (P.sections.on t.A pos).Cell E Y t.a (δ / w * P.Λ.law.real V + Nat.card (ι × Fin 2) * (P.Λ.law.restrict Oᶜ).real V) (P.missed (B ∩ O ∩ V) t κ / (w * t.A))
        ((P.sections.on t.A pos).sheaf.Optimal (P.axis 1, t.φ • ⟨e, P.mem⟩) (0, ⟨e, P.mem⟩) t.s t.b · β (R / w * P.Λ.law.real (B ∩ O ∩ V))) := by
  obtain ⟨P₁, P₂, H, θ, X, bundles, rank, bij, neutral, -, -, x⟩ := h
  obtain ⟨β, term, e, opt⟩ := att.exists_term pos p bundles card (rank 0)
  obtain ⟨σ, m⟩ := (P.sections.on t.A pos).exists_moves bij neutral
  have close (i) : dist (θ.image (Y i ⊓ E.pow _)) (P.sheaves (B ∩ O ∩ V) H P₁ P₂ a i) ≤ δ / w * P.Λ.law.real V + _ :=
    (dist_triangle ..).trans (add_le_add (by
      rw [← (x i).2.1, Emb.toSpec_apply, Emb.id_apply, dist_of_le (x i).1, θ.rk_image_eq _ bij.1, div_mul_eq_mul_div, le_div_iff₀' p]
      exact (x i).2.2) (P.sheaves_good b o v H P₁ P₂ a i).2)
  exact ⟨β, term, θ, σ, _, m, close, m.optimal opt, by rw [e, sub_self, abs_zero]; exact dist_nonneg.trans (close 0)⟩

theorem Rounded.cell {K₁ : Lin} [Ranked K₁] [Module k K₁.M] [Linear k K₁] {W₁ : FlatSheaf k (Fin 2 → U) K₁} {G₁ : W₁.Untwisted (P.axis 0) P.N t.A} {gr gr' E}
    {Y : _ → K₁.Sub (ι × Fin 2)} (h : P.Rounded W₁ gr E B V Y t a w c δ) (r : G₁.Refines (P.sections.on t.A pos).toValues t.A gr gr') (l : t.a ≤ t.A)
    (z : 0 ≤ t.b) : ∃ β, P.IsTerm (B ∩ O ∩ V) t a c (w * t.A * β) ∧
      G₁.Cell E Y t.a (δ / w * P.Λ.law.real V + Nat.card (ι × Fin 2) * (P.Λ.law.restrict Oᶜ).real V) (P.missed (B ∩ O ∩ V) t κ / (w * t.A))
        (G₁.sheaf.TestLe (P.axis 1, t.φ • ⟨e, P.mem⟩) t.s t.b (β + t.b * (Nat.card (ι × Fin 2) * (P.Λ.law.restrict Oᶜ).real V))) := by
  obtain ⟨P₁, P₂, H, θ, X, bundles, rank, bij, neutral, fin, h0, x⟩ := h
  obtain ⟨β, term, e, opt⟩ := att.exists_term pos p bundles card (rank 0)
  obtain ⟨σ, m⟩ := G₁.exists_moves bij neutral
  have sec := (att pos ι _ _ _ w p bundles card).2.1
  have good := P.sheaves_good b o v H P₁ P₂ a
  simp only [← (x _).2.1] at good
  let G := P.sections.on t.A pos
  let X' := P.sheaves (B ∩ O ∩ V) H P₁ P₂ a
  have close (i) : dist (θ.image (Y i ⊓ E.pow _)) (X i) ≤ δ / w * P.Λ.law.real V := by
    rw [dist_of_le (x i).1, θ.rk_image_eq _ bij.1, div_mul_eq_mul_div, le_div_iff₀' p]; exact (x i).2.2
  have f : W.Fin (P.axis 0) (gr (X 1)) := (x 1).2.1 ▸
    Class.inf _ (Class.tens _ (P.z.fin _ _ |>.mem _) (P.z.fin _ _ |>.mem _)) (Class.pow _ (W.fin_of_neutral ((P.invariant _).neutral _)))
  have low : rk (G.Φ (X' 1) ⊓ (G.T t.a).pow _) ≤ rk (G₁.Φ (X 1) ⊓ (G₁.T t.a).pow _) := by
    have := h0 t.a
    rw [← G.rk_Ψ f l, ← G₁.rk_Ψ fin l] at this
    exact sec ▸ (rk_mono (inf_le_inf_right _ (G.Γ.mono (good 1).1))).trans
      ((le_of_mul_le_mul_left this pos).trans (rk_mono (inf_le_inf_right _ (G₁.Γ_le_Φ _))))
  have incl : gr' (G₁.Φ (X 1) ⊓ (G₁.T t.a).pow _) ≤ G.Φ (gr (X 1)) ⊓ (G.T t.a).pow _ := by grw [gr'.inf_le, r.Φ, Lax.map_pow, r.T l]
  have up := excess_inf_right_le (G.Φ (gr (X 1))) (G.Φ (X' 1)) ((G.T t.a).pow _)
  have small := (good 1).2
  rw [G.Φ.excess_hom_eq, excess_of_ge₂ (good 1).1, excess_of_ge₂ (inf_le_inf_right _ (G.Φ.mono (good 1).1))] at up
  rw [dist_comm, dist_of_le (good 1).1] at small
  have ranks := gr'.rk_eq (G₁.Φ (X 1) ⊓ (G₁.T t.a).pow _)
  refine ⟨β, term, θ, σ, X, m, fun i => le_add_of_le_of_nonneg (close i) (by positivity), m.testLe fun Y y => ?_, ?_⟩
  · have e₁ := excess_triangle₄ (G.Φ (X' 0) ⊔ G.Φ (X' 1) ⊓ (G.T t.a).pow _) (gr' (G₁.Φ (X 0) ⊔ G₁.Φ (X 1) ⊓ (G₁.T t.a).pow _)) (gr' Y)
    have e₂ := (excess_mono₃ (sup_le_sup ((G.Φ.mono (good 0).1).trans (r.Φ _).ge) (inf_le_inf_right ((G.T t.a).pow _) (G.Φ.mono (good 1).1)))
      (gr'.sup_le (G₁.Φ (X 0)) (G₁.Φ (X 1) ⊓ (G₁.T t.a).pow _))).trans (excess_sup_sup ..)
    rw [excess_self₃, excess_of_ge₂ incl] at e₂
    have e₃ := opt.le (Y := gr' Y) fun φ => (r.ht y φ).1
    have e₄ := (r.ht (v := P.axis 1) y (t.φ • ⟨_, P.mem⟩)).2
    rw [gr'.rk_eq] at e₃; dsimp only [G, X'] at e₁ e₂ up small low
    linear_combination e₃ + e₄ +
      t.b * (e₁ + e₂ + gr'.excess_spec_le (G₁.Φ (X 0) ⊔ G₁.Φ (X 1) ⊓ (G₁.T t.a).pow _) Y + up + small + low - ranks)
  · rw [← e, abs_le]
    constructor <;> linarith [rk_mono incl, rk_mono (good 1).1, gr.rk_eq (X 1), dist_nonneg.trans (close 0)]

end Poincare.Pair
end GaussianFoundations.Points.Construction
