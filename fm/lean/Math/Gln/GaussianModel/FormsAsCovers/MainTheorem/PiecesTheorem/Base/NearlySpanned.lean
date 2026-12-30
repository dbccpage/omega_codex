import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.PointExtension
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Filter Topology FormsAsCovers.Tuples
open Grand.Volume (Exact)
open scoped Grand.Volume
variable {A Ω : Lin} [Tensor A] [Tensor Ω] {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {δ ε : ℝ} {X N : Ω.Sub ι}

structure Diagonal (tr : Z → SitedFieldEmbedding A A) where
  n : ℕ
  T : Set Site
  K : A.Sub Unit
  countable : T.Countable
  on : On T K
  rank : n * (1 - rk K) = 1
  apart {u v} : Z.pos u + 1 ≤ Z.pos v → tr u K ⊔ tr v K = ⊤
  fills {u : ℕ → Z} : (∀ j, Z.pos (u j) = j + 1) → (Finset.range n).inf (fun j => tr (u j) K) = ⊥

theorem Diagonal.one_le {tr : Z → SitedFieldEmbedding A A} (P : Diagonal tr) : (1 : ℝ) ≤ P.n := mod_cast Nat.pos_of_ne_zero fun e => by simpa [e] using P.rank

structure Diagonal.Pad {tr : Z → SitedFieldEmbedding A A} (P : Diagonal tr) (k : SubField A) (ε : ℝ) where
  U : Set Site
  (V D z q : A.Sub Unit)
  countable : U.Countable
  const : k V ∧ k D ∧ k q
  thick : Thick P.T U (P.n : ℝ)⁻¹ (P.n * rk q) (ε * rk q) V D P.K z
  pos : 0 < rk q
  le : q ≤ V
  on : On (P.T ∪ U) q
  free : rk ((P.K ⊔ z ⊔ D) ⊓ q) ≤ ε * rk q

abbrev Diagonal.Pad.Q {tr : Z → SitedFieldEmbedding A A} {P : Diagonal tr} {k} (p : P.Pad k ε) := P.K ⊔ p.z ⊔ p.D

variable (A Ω Z) in
structure Plane extends Legs A Ω where
  fast : SitedFieldEmbedding A Ω
  tr : Z → SitedFieldEmbedding A A
  fast_mem {ι : Type} [Finite ι] (X : A.Sub ι) : B (fast X)
  const {ι : Type} [Finite ι] {X : A.Sub ι} : k X → fast X = slow X
  tr_const {ι : Type} [Finite ι] (u) {X : A.Sub ι} : k X → tr u X = X
  slide (t : ℝ) : ∃ (u : Z) (τ : Emb Ω Ω), Z.pos u = t ∧ (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, B X → τ X = X) ∧ ∀ Y : A.Sub Unit, τ (slow Y) = slow (tr u Y)
  gen {P : Class Ω} : P.Closed → B.toClass ≤ P → (∀ Y : A.Sub Unit, P (slow Y)) → ∀ ⦃ι : Type⦄ [Finite ι] (X : Ω.Sub ι), P X
  thin : Filter (Diagonal tr)
  [neBot : thin.NeBot]
  off {S : Set Site} : S.Countable → ∀ᶠ P in thin, Disjoint S P.T
  large {δ : ℝ} : 0 < δ → ∀ᶠ P in thin, 1 ≤ P.n * δ
  sections (Y : A.Sub Unit) {δ : ℝ} : 0 < δ → ∀ᶠ P in thin, ∃ N, k N ∧ rk Y ≤ rk N + δ ∧ P.n * exc N (Y ⊔ P.K) ≤ δ ∧ ∀ S : Set Site, S.Countable → ∀ ε > 0,
    ∃ p : P.Pad k ε, Disjoint S p.U ∧ (N ⊔ p.D) ⊓ p.z ≤ N ∧ exc (N ⊓ p.V) (Y ⊔ p.Q) ≤ δ * rk p.q

attribute [instance] Plane.neBot

theorem rk_remainder {Q q V : Ω.Sub ι} (n : N ≤ V) (l : q ≤ V) : exc N Q + rk q - exc V Q ≤ rk ((N ⊔ Q) ⊓ q) := by
  simp only [exc]; linarith [rk_sup_add_inf (N ⊔ Q) q, rk_mono (show N ⊔ Q ⊔ q ≤ V ⊔ Q by order)]

theorem exc_sup_inf_le_add_rk {Q q : Ω.Sub ι} (h : (X ⊔ Q) ⊓ (X ⊔ q) = X ⊔ Q ⊓ q) : exc ((N ⊔ Q) ⊓ q) X ≤ exc N (X ⊔ Q) + rk (Q ⊓ q) := by
  grw [excess_triangle₄ _ ((X ⊔ Q) ⊓ (X ⊔ q)), excess_inf_inf, h, excess_sup_le₂, excess_sup_le₂, excess_le_rk₂ (Q ⊓ q)]; simp [excess_eq_zero₂.2 le_sup_right]

namespace Plane
variable (E : Plane A Ω Z) {P : Diagonal E.tr} (p : P.Pad E.k ε)

@[simps] def res (σ : Z) : E.Place := ⟨(E.fast.comp (E.tr σ)).toEmb, .id Ω, .refl _, by simp, by simpa using (E.fast.comp (E.tr σ)).on ·,
  fun c => by simp [E.tr_const σ c, E.const c]⟩

def IsNear (P : E.Place) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (Y : A.Sub ι) ⦃C θ⦄, E.B C → (∀ σ, θ ≤ exc C (E.fast (E.tr σ Y))) → θ ≤ exc (P.fast C) (P.slow Y)

theorem isNear_res (σ) : E.IsNear (E.res σ) := fun _ _ _ _ _ _ h => h σ

theorem eventually_off (X : Ω.Sub ι) : ∀ᶠ P in E.thin, On P.Tᶜ X := let ⟨_, c, o⟩ := exists_on X; (E.off c).mono fun _ d => On.mono o d.subset_compl_right

theorem exists_slides (n : E.B N) : ∃ u : ℕ → Z, (∀ j, Z.pos (u j) = j) ∧ ∀ j Y, exc N ((E.slow (E.tr (u j) Y)).pow ι) = exc N ((E.slow Y).pow ι) := by
  choose u τ pos fix e using fun j : ℕ => E.slide j
  exact ⟨u, pos, fun j Y => by simpa only [fix j n, Lax.map_pow, e] using (τ j).excess_hom_eq N ((E.slow Y).pow ι)⟩

theorem pow_finsetInf {I : Type} (e : SitedFieldEmbedding A Ω) (s : Finset I) (Y : I → A.Sub Unit) : (e (s.inf Y)).pow ι = s.inf fun i => (e (Y i)).pow ι := by
  induction s using Finset.cons_induction <;> simp [*, pow_inf, -Hom.map_finsetInf]

theorem rk_le_rk_add_mul_excess (n : E.B N) (o : On P.Tᶜ X) : rk N ≤ rk X + P.n * exc N (X ⊔ (E.slow P.K).pow ι) := by
  obtain ⟨u, pos, e⟩ := E.exists_slides n
  have := excess_finsetInf_le_sum (.range P.n) N fun j => (E.slow (E.tr (u (j + 1)) P.K)).pow ι
  rw [← pow_finsetInf, P.fills (by simp [pos])] at this
  have x := exc_sup_pow_of_indep (On.indep_compl (E.slow.on P.on) o).symm (Class.bot (Apart _))
  simp only [e, Lax.map_bot, pow_bot, excess_bot₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul, bot_sup_eq, Emb.rk_eq] at this x
  grw [this, excess_triangle₄ N (X ⊔ (E.slow P.K).pow ι), excess_sup_le₂, excess_self₃, x]
  linear_combination rk X * P.rank

theorem eventually_sections (X : Ω.Sub ι) : ∀ δ > 0, ∀ᶠ P in E.thin, ∃ N, E.B N ∧ rk X ≤ rk N + δ ∧ P.n * exc N (X ⊔ (E.slow P.K).pow ι) ≤ δ := by
  let G (ι : Type) [Finite ι] (X : Ω.Sub ι) : Prop := ∀ δ > (0 : ℝ), ∀ᶠ P in E.thin, ∃ N : Ω.Sub ι, E.B N ∧ rk X ≤ rk N + δ ∧ P.n * exc N (X ⊔ (E.slow P.K).pow ι) ≤ δ
  have const {ι : Type} [Finite ι] {X : Ω.Sub ι} (b : E.B X) : G _ X := fun δ d => .of_forall fun _ => ⟨X, b, by simp [excess_eq_zero₂.2 le_sup_left, d.le]⟩
  have both {ι : Type} [Finite ι] {X Y : Ω.Sub ι} {P : Diagonal E.tr} (x : On P.Tᶜ X) (y : On P.Tᶜ Y) (N M) :
      P.n * exc (N ⊓ M) (X ⊓ Y ⊔ (E.slow P.K).pow ι) ≤ P.n * exc N (X ⊔ (E.slow P.K).pow ι) + P.n * exc M (Y ⊔ (E.slow P.K).pow ι) := by
    grw [← inf_join_pow (On.indep_compl (E.slow.on P.on) x).symm (On.indep_compl (E.slow.on P.on) y).symm, excess_inf_inf, mul_add]
  have inf {ι : Type} [Finite ι] {X Y : Ω.Sub ι} (x : G _ X) (y : G _ Y) : G _ (X ⊓ Y) := fun δ d => by
    filter_upwards [x (δ / 4) (by linarith), y (δ / 4) (by linarith), E.eventually_off X, E.eventually_off Y] with P ⟨N, n, a, b⟩ ⟨M, m, a', b'⟩ x y
    have := E.rk_le_rk_add_mul_excess (E.B.sup n m) (Class.sup _ x y)
    grw [sup_sup_distrib_right X, excess_sup_sup] at this
    exact ⟨_, E.B.inf n m, by linarith [rk_sup_add_inf N M, rk_sup_add_inf X Y], by linarith [both x y N M]⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Ω.Sub ι} (x : G _ X) : G _ (X.map f) := fun δ d => by
    filter_upwards [x _ (half_pos d), E.eventually_off X] with P ⟨N, n, a, b⟩ x
    have k : On P.Tᶜ ((⊥ : Ω.Sub κ).comap f) := Class.comap _ (Class.bot _)
    have := E.rk_le_rk_add_mul_excess (E.B.inf n (E.B.comap (f := f) E.B.bot)) (Class.inf _ x k)
    grw [both x k, excess_eq_zero₂.2 le_sup_left] at this
    exact ⟨N.map f, E.B.map n, by linarith [rk_exact f N, rk_exact f X], by
      grw [← Lin.Sub.map_le_iff.2 (pow_le_comap (E.slow P.K) f), ← Lin.Sub.map_sup, excess_map_le₃]; linarith⟩
  refine E.gen (P := { Mem := G _, top := const E.B.top, inf, map := map _, comap := fun {ι κ} _ _ f X x => ?_ }) (fun ι _ => isClosed_of_closure_subset fun X m δ d => ?_)
    (fun _ _ _ => const) (fun Y δ d => (E.sections Y d).mono fun P ⟨N, n, a, b, _⟩ => ⟨_, E.mem n, by simpa, by rwa [pow_unit, ← Hom.map_sup, Emb.excess_hom_eq]⟩) X
  · intro δ d
    filter_upwards [inf x (const (E.B.map (f := f) E.B.top)) _ (half_pos d), E.eventually_off X, x _ (half_pos d)] with P ⟨N, n, a, b⟩ o ⟨M, m, a', b'⟩
    have k : On P.Tᶜ ((⊤ : Ω.Sub ι).map f) := Class.map _ (Class.top _)
    have rank (Y : Ω.Sub κ) : rk (Y.comap f) = Nat.card ι - rk (Lin.Sub.map f ⊤ ⊔ Y) + rk Y := by have := Reduction.rk_inf_comap f ⊤ Y; simp [exc] at this; linarith
    have := E.rk_le_rk_add_mul_excess (E.B.sup (E.B.map (f := f) E.B.top) m) (Class.sup _ k o)
    grw [sup_assoc, excess_sup_sup, excess_self₃] at this
    refine ⟨M.comap f, E.B.comap m, by linarith [rank X, rank M], le_trans ?_ (b'.trans (by linarith))⟩
    grw [← excess_comap_le₄ f M]
    have i {κ : Type} [Finite κ] {Y : Ω.Sub κ} (y : On P.Tᶜ Y) := rk_sup_pow (On.indep_compl (E.slow.on P.on) y).symm
    rw [eq_of_le_of_rk_le (sup_le (Lin.Sub.comap_mono f le_sup_left) ((pow_le_comap (E.slow P.K) f).trans (Lin.Sub.comap_mono f (le_sup_right (a := X)))))]
    rw [rank, ← sup_assoc, i (Class.sup _ k o), i o, i (Class.comap _ o), rank]; linarith
  · obtain ⟨Y, y, l⟩ := Metric.mem_closure_iff.1 m _ (half_pos d)
    filter_upwards [y _ (half_pos d), E.eventually_off X, E.eventually_off Y] with P ⟨N, n, a, b⟩ x y
    rw [dist_eq_excess_add_excess] at l
    refine ⟨N, n, by linarith [excess_swap₂ X Y, exc_nonneg Y X], ?_⟩
    grw [excess_triangle₄ N (Y ⊔ (E.slow P.K).pow ι), excess_sup_le₂, excess_eq_zero₂.2 le_sup_right,
      exc_sup_pow_of_indep (On.indep_compl (E.slow.on P.on) y).symm (On.indep_compl (E.slow.on P.on) x).symm, Emb.rk_eq]
    linear_combination exc Y X * P.rank + b + l.le + exc_nonneg X Y

theorem thick (e : SitedFieldEmbedding A Ω) (c : ∀ {X : A.Sub Unit}, E.k X → e X = E.slow X) (σ) :
    Thick P.T p.U (P.n : ℝ)⁻¹ (P.n * rk p.q) (ε * rk p.q) (E.slow p.V) (E.slow p.D) (e (E.tr σ P.K)) (e (E.tr σ p.z)) := by
  simpa only [E.tr_const, c, p.const] using (p.thick.map (E.tr σ)).map e

theorem kernel (e : SitedFieldEmbedding A Ω) (c : ∀ {X : A.Sub Unit}, E.k X → e X = E.slow X) (σ) : e (E.tr σ P.K) ⊔ e (E.tr σ p.z) ⊔ E.slow p.D = e (E.tr σ p.Q) := by
  simp only [Hom.map_sup, E.tr_const, c, p.const]

theorem fills (e : SitedFieldEmbedding A Ω) (c : ∀ {X : A.Sub Unit}, E.k X → e X = E.slow X) {u : ℕ → Z} (pos : ∀ j, Z.pos (u j) = j) :
    exc ((E.slow p.V).pow ι ⊓ (Finset.range (P.n + 1)).inf fun j => (e (E.tr (u j) p.Q)).pow ι) ((E.slow p.D).pow ι) ≤ (P.n + 1) * (Nat.card ι * (ε * rk p.q)) := by
  have := (E.thick p e c (u 0)).fills (n := P.n) (fun j => E.thick p e c (u (j + 1))) (fun j => by rw [← Hom.map_sup, P.apart (by simp [pos]), Lax.map_top])
    (by rw [← Hom.map_finsetInf, P.fills (by simp [pos]), Lax.map_bot])
  rw [← pow_finsetInf, ← pow_inf, excess_pow, mul_left_comm, Hom.map_finsetInf]
  simp only [E.kernel p e c] at this
  have le {j} (m : j < P.n + 1) := Finset.inf_le (f := fun j => e (E.tr (u j) p.Q)) (Finset.mem_range.2 m)
  exact mul_le_mul_of_nonneg_left ((excess_mono₃ (le_inf (le_inf (inf_le_right.trans (le P.n.succ_pos)) inf_le_left)
    (Finset.le_inf fun j m => inf_le_right.trans (le (Nat.succ_lt_succ (Finset.mem_range.1 m))))) le_rfl).trans this) (by simp)

theorem excess_pow_le_of_forall (e : SitedFieldEmbedding A Ω) (c : ∀ {X : A.Sub Unit}, E.k X → e X = E.slow X) {u : ℕ → Z} (pos : ∀ j, Z.pos (u j) = j) (l : N ≤ (E.slow p.V).pow ι) {d}
    (h : ∀ j, exc N ((e (E.tr (u j) p.Q)).pow ι) ≤ d) : exc N ((E.slow p.D).pow ι) ≤ (P.n + 1) * (d + Nat.card ι * (ε * rk p.q)) := by
  refine (excess_triangle₄ ..).trans ((add_le_add le_rfl (E.fills p e c pos)).trans ?_)
  grw [excess_inf_le₂, excess_eq_zero₂.2 l, excess_finsetInf_le_sum, Finset.sum_le_card_nsmul _ _ d fun j _ => h j]; simp [mul_add]

theorem le_remainder (R : E.Place) (l : N ≤ (E.slow p.V).pow ι) :
    exc (R.fast N) (R.slow (p.Q.pow ι)) - Nat.card ι * (ε * rk p.q) ≤ rk ((R.fast N ⊔ R.slow (p.Q.pow ι)) ⊓ R.slow (p.q.pow ι)) := by
  have := P.one_le
  grw [← rk_remainder (V := R.slow (p.V.pow ι)) (by simpa [R.const p.const.1] using R.fast.mono l) (R.slow.mono (Lin.Sub.pow_mono p.le)), R.slow.excess_hom_eq, excess_pow, p.thick.le,
    R.slow.rk_eq, rk_pow, inv_mul_cancel_left₀ (by positivity)]
  linarith

end Plane
end FormsAsCovers.Summit.Prime
