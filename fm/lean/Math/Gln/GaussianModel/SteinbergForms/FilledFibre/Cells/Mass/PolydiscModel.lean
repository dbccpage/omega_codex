import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.PowerSeries
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Retraction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.NullstellensatzInverse
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Levels

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (zeta Stage)
open scoped Topology

variable [SteinbergRankThree.Datum] {S α ι : Type} [Fintype ι] {n k : ℕ} {Y : Set S} {u : α → S → Cl} {P : S → Set (Leaf.Pt n)} {Z : ι → S × Leaf.Pt n → Cl} {ε c : ℝ} {y : S}

theorem value_mem {s f} {𝕜 : Coef} (h : f ∈ polysIn u s) (l : s.1 ≤ 𝕜) (m : ∀ a ∈ s.2, u a y ∈ 𝕜) : f y ∈ 𝕜 := by
  induction h using Algebra.adjoin_induction with
  | mem f k => obtain ⟨a, k, rfl⟩ := k; exact m a k
  | algebraMap c => exact l c.2
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

variable (u y) in
theorem eventually_value (s) : ∀ᶠ 𝕜 : Coef in atTop, ∀ f, value u s y f ∈ 𝕜 := by
  filter_upwards [eventually_ge_atTop s.1, s.2.eventually_all.2 fun a _ => Coef.eventually_mem (u a y)] with 𝕜 l m f using value_mem (f := f.1) (y := y) f.2 l m

theorem aeval_mem {R T μ : Type} [CommRing R] [Algebra R Cl] {A : Subalgebra R (T → Cl)} {v : μ → T → Cl} (h : ∀ j, v j ∈ A) (p : MvPolynomial μ R) :
    (fun s => aeval (v · s) p) ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact algebraMap_mem A c
  | add _ _ a b => simp only [map_add]; exact add_mem a b
  | mul_X _ j a => simp only [map_mul, aeval_X]; exact mul_mem a (h j)

structure Model (Y : Set S) (u : α → S → Cl) (P : S → Set (Leaf.Pt n)) (Z : ι → S × Leaf.Pt n → Cl) (k : ℕ) where
  (μ κ : Type)
  [vars : Fintype μ]
  [rels : Fintype κ]
  W : ι → S × (μ → Cl) → Cl
  w : S → κ → (μ → Cl) → Cl
  v : S → μ → Leaf.Pt n → Cl
  ρ : (μ → Cl) → Leaf.Pt n
  ϱ : Cl
  sat : Saturated Y u
  bdd : ∃ R < 1, ∀ y ∈ Y, ∀ z ∈ P y, ‖z.entry‖ ≤ R
  card : Fintype.card μ = Fintype.card (ι ⊕ κ)
  W_mem (i) : W i ∈ ring (amb μ u)
  w_mem (j) : (fun p => w p.1 j p.2) ∈ fam μ Y u
  v_mem (j) : (fun p => v p.1 j p.2) ∈ ring (coords n u k)
  zeta_eq (p) : ∃ j, ∀ y z, 1 + ϱ * v y j z = zeta k p z
  W_eq (i y z) : W i (y, (v y · z)) = Z i (y, z)
  w_eq (y j z) : w y j (v y · z) = 0
  mem_iff : ∀ y ∈ Y, ∀ z, z ∈ P y ↔ (∀ j, ‖v y j z‖ ≤ 1) ∧ ∀ i, ‖Z i (y, z)‖ ≤ 1
  lt : ∀ y ∈ Y, ∀ z ∈ P y, ∀ j, ‖v y j z‖ < 1
  close : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ x ∈ thin (w y) δ, ∀ j, ‖v y j (ρ x) - x j‖ ≤ ε
  ideal : ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ j, (fun x => v y j (ρ x) - x j) ∈ null (thin (w y) δ) (ring fun j x => x j) (w y)

attribute [instance] Model.vars Model.rels

namespace Model
variable (M : Model Y u P Z k)

theorem near {f} (h : f ∈ ring (amb M.μ u)) (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ x ∈ thin (M.w y) δ, ‖f (y, (M.v y · (M.ρ x))) - f (y, x)‖ ≤ ε := by
  obtain ⟨η, k, o⟩ := ((fam_unif M.sat (ring_le_fam M.sat h) p).and eventually_mem_nhdsWithin).exists
  filter_upwards [M.close η o, M.close 1 one_pos] with δ a b y m x t using k y m _ (fun j => le_of_near (b y m x t j) (t.1 j)) x t.1 (a y m x t)

theorem back : ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Y, ∀ x ∈ thin (M.w y) δ, (∀ i, ‖M.W i (y, x)‖ ≤ 1) → M.ρ x ∈ P y := by
  filter_upwards [M.close 1 one_pos, eventually_all.2 fun i => M.near (M.W_mem i) one_pos] with δ a b y m x t l
  exact (M.mem_iff y m _).2 ⟨fun j => le_of_near (a y m x t j) (t.1 j), fun i => M.W_eq .. ▸ le_of_near (b i y m x t) (l i)⟩

def eqs (d : Cl) (y : S) : ι ⊕ M.κ → (M.μ → Cl) → Cl := Sum.elim (fun i x => M.W i (y, x)) fun j x => d⁻¹ * M.w y j x

theorem equations_mem_family (d) : ∀ j, (fun p => M.eqs d p.1 j p.2) ∈ fam M.μ Y u :=
  Sum.rec (fun i => ring_le_fam M.sat (M.W_mem i)) fun j => Subalgebra.smul_mem _ (M.w_mem j) d⁻¹

theorem exists_zone {Q : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, Q δ) : ∃ d : Cl, d ≠ 0 ∧ Q ‖d‖ ∧ ∀ y, zone (M.eqs d y) ⊆ thin (M.w y) ‖d‖ := by
  obtain ⟨δ, p, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨d, o⟩ := NormedField.exists_norm_lt Cl p
  exact ⟨d, norm_pos_iff.1 o.1, h o, fun y x m => ⟨m.1, fun j => (inv_mul_le_one₀ o.1).1 (by simpa [eqs] using m.2 (.inr j))⟩⟩

theorem exists_covers : ∃ d D, Proper Y u (M.eqs d) ∧ ∀ y ∈ Y, Covers (M.eqs d y) (P y) (M.v y) (fun i z => Z i (y, z)) D := by
  obtain ⟨d, z, ⟨a, b, d₁⟩, sub⟩ := M.exists_zone (M.back.and ((M.close _ one_half_pos).and (Ioo_mem_nhdsGT one_pos)))
  have (r : ℝ) (p : 0 < r) := (M.back.and (M.ideal.and ((eventually_all.2 fun i => M.near (M.W_mem i) p).and (Ioc_mem_nhdsGT (lt_min p one_pos))))).exists
  choose! D back nul near D₀ D₁ using this
  simp only [le_min_iff] at D₁
  refine ⟨d, D, ⟨M.sat, M.card, M.equations_mem_family d, fun y m x o j => ?_⟩, fun y m => ⟨fun z o => ((M.mem_iff y m z).1 o).1, fun z o => ((M.mem_iff y m z).1 o).2,
    by simp [shift, eqs, M.W_eq, M.w_eq], fun i => ?_, D₀, fun f r p ζ i B B₀ l => ?_⟩⟩
  · exact (le_of_near' (le_max_of_le_left (b y m x (sub y o) j)) (le_max_right ..)).trans_lt
      (max_lt one_half_lt_one (M.lt y m _ (a y m x (sub y o) fun i => o.2 (.inl i)) j))
  · obtain ⟨F, e⟩ := exists_of_mem_ring (M.W_mem i)
    exact ⟨_, fun x => ((eval_spec y x F).trans (e (y, x))).symm⟩
  obtain ⟨G, g, k⟩ := null.eval (fun j => closed.mono (fam_fibre (M.w_mem j) m) (sep_subset ..)) (x := id) (fun j => closed.mono (coord_mem j) (sep_subset ..))
    (nul r p y m) f B B₀
  choose H g h using fun j => (g j).2 B B₀
  choose F e using fun j => exists_of_mem_ring (g j)
  refine ⟨Sum.elim 0 fun j => -d • F j, fun x o => ?_⟩
  have t : x ∈ thin (M.w y) (D r) := ⟨o.1, fun j => by simpa [shift, eqs, z] using norm_mul_le_of_le d₁.2.le (o.2 (.inr j))⟩
  have := l _ (back r p y m x t fun j => le_of_near ((o.2 (.inl j)).trans (D₁ r p).2) (i j)) fun j =>
    M.W_eq .. ▸ near_trans (near r p j y m x t) ((o.2 (.inl j)).trans (D₁ r p).1)
  convert add_le (sub_le this (k x t)) (sum_le (s := .univ) B₀.le fun j => (norm_mul_le_of_le ((t.2 j).trans (D₁ r p).2) (h j x t)).trans (one_mul B).le) using 2
  simp [shift, eqs, mul_sub, mul_mul_mul_comm d⁻¹, z, ← e]; ring

theorem exists_large {f} (h : f ∈ ring (amb M.μ u)) (p : 0 < c) :
    ∃ d, ∀ y ∈ Y, (∀ z ∈ P y, c ≤ ‖f (y, (M.v y · z))‖) → ∀ x ∈ zone (M.eqs d y), c ≤ ‖f (y, x)‖ := by
  obtain ⟨d, -, ⟨a, b⟩, sub⟩ := M.exists_zone (M.back.and (M.near h (half_pos p)))
  refine ⟨d, fun y m l x o => ?_⟩
  have := l _ (a y m x (sub y o) fun i => o.2 (.inl i))
  exact this.trans (norm_eq_of_near (by rw [norm_sub_rev]; linarith [b y m x (sub y o)])).ge

theorem mem_zone (d) (m : y ∈ Y) {z} (o : z ∈ P y) : (M.v y · z) ∈ zone (M.eqs d y) := by
  simpa [zone, cube, eqs, M.W_eq, M.w_eq] using (M.mem_iff y m z).1 o

theorem pull {f} (h : f ∈ ring (amb M.μ u)) : (fun p => f (p.1, (M.v p.1 · p.2))) ∈ ring (coords n u k) :=
  ring_comp h (Sum.rec M.v_mem fun a => mem_ring (coords n u k) (.inr a))

include M in
theorem exists_inv {f} (h : f ∈ ring (coords n u k)) (p : 0 < c) (l : ∀ p ∈ total Y P, c ≤ ‖f p‖) : ∃ g ∈ ring (coords n u k), ∀ p ∈ total Y P, ‖1 - f p * g p‖ ≤ 1 / 2 := by
  obtain ⟨F, m, e⟩ : ∃ F ∈ ring (amb M.μ u), ∀ y z, F (y, (M.v y · z)) = f (y, z) := by
    obtain ⟨F, e⟩ := exists_of_mem_ring h
    choose j E using M.zeta_eq
    exact ⟨_, eval_mem_alg (v := fun i p => Sum.elim (fun q => 1 + M.ϱ * p.2 (j q)) (u · p.1) i) (Sum.rec
      (fun q => add_mem (one_mem _) (Subalgebra.smul_mem _ (mem_ring (amb M.μ u) (.inl (j q))) M.ϱ)) fun a => mem_ring (amb M.μ u) (.inr a)) F,
      fun y z => by simp only [E]; exact e (y, z)⟩
  obtain ⟨d, b⟩ := M.exists_large m p
  choose E i k using fun j => (regular.closed (M.equations_mem_family d j)).2 1 one_pos
  obtain ⟨g, a, H⟩ := exists_inv_cut (saturated_prod M.sat saturated_polydisc) i m p one_half_pos fun q o t =>
    b _ o.1 (fun z m => e .. ▸ l _ ⟨o.1, m⟩) _ ⟨o.2, fun j => le_of_near' (k j q o) (t j)⟩
  refine ⟨_, M.pull a, fun ⟨y, z⟩ o => ?_⟩
  have t := M.mem_zone d o.1 o.2
  exact e y z ▸ H _ ⟨o.1, t.1⟩ fun j => le_of_near (k j (y, _) ⟨o.1, t.1⟩) (t.2 j)

theorem eventually_closed (m : y ∈ Y) : ∀ᶠ 𝕜 in atTop, ∀ f, Stage.Analytic (𝕜, k) (P y) f → f ∈ closed (P y) (polysIn (M.v y) (𝕜, .univ)) := by
  obtain ⟨s, a, b⟩ := ((eventually_all.2 fun i => fam_over (ring_le_fam M.sat (M.W_mem i))).and (eventually_all.2 fun j => fam_over (M.w_mem j))).exists
  filter_upwards [eventually_value u y s, Coef.eventually_mem M.ϱ] with 𝕜 val rad f h
  have mem (G : MvPolynomial M.μ 𝕜.field) : (fun z => aeval (M.v y · z) G) ∈ closed (P y) (polysIn (M.v y) (𝕜, .univ)) :=
    aeval_mem (fun j => closed.of_mem (Algebra.subset_adjoin (by simp)) fun z o => (M.lt y m z o j).le) G
  have gen (j) : M.v y j ∈ closed (P y) (polysIn (M.v y) (𝕜, .univ)) := by simpa using mem (X j)
  have const (c) (i : c ∈ 𝕜) := algebraMap_mem (closed (P y) (polysIn (M.v y) (𝕜, .univ))) ⟨c, i⟩
  obtain ⟨R, R₁, bdd⟩ := M.bdd
  refine analytic_mem (φ := id) (fun d i l => ?_) (fun _ => polys_mem R₁ (bdd y m) const fun p => (M.zeta_eq p).elim fun j e =>
    closed.congr (add_mem (one_mem _) (mul_mem (const _ rad) (gen j))) fun z _ => e y z) (mapsTo_id _) h
  obtain ⟨D, hd⟩ := exists_of_polysIn i
  obtain ⟨δ, back, near, δ₀⟩ := (M.back.and ((M.near (eval_mem_alg (fun j => mem_ring _ (.inl j)) (map (algebraMap _ Cl) D)) one_half_pos).and eventually_mem_nhdsWithin)).exists
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one δ₀ inv_p_lt
  have ev (F x) : aeval x (map ((value u s y).codRestrict 𝕜.field val) F) = eval (σ := M.μ) x (map (value u s y) F) := by rw [aeval_def, eval₂_map, eval_map]; rfl
  have : ∀ j, ∃ E : MvPolynomial M.μ 𝕜.field, ∀ x ∈ cube M.μ, ‖aeval x E - M.eqs (ℓ ^ N) y j x‖ ≤ 1 := Sum.rec
    (fun i => (a i 1 one_pos).elim fun F k => ⟨_, fun x o => (ev F x).symm ▸ k y m x o⟩) fun j => (b j _ (pow_pos inv_p_pos N)).elim fun F k =>
      ⟨C ((ℓ : 𝕜.field) ^ N)⁻¹ * map ((value u s y).codRestrict 𝕜.field val) F, fun x o => by
        grw [map_mul, ev, aeval_C, map_inv₀, map_pow, map_natCast, eqs, Sum.elim_inr, ← mul_sub, norm_mul, k y m x o]; simp⟩
  choose E k using this
  obtain ⟨H, e⟩ := exists_inv_coef E D fun x o z => by
    rw [zone_congr k] at o
    have t : x ∈ thin (M.w y) δ := ⟨o.1, fun j => by simpa [eqs] using norm_mul_le_of_le (a₁ := (ℓ : Cl) ^ N) (r₁ := δ) (by simpa using small.le) (o.2 (.inr j))⟩
    have := near y m x t
    simp only [eval_map, ← aeval_def, amb, Sum.elim_inl, z, hd, sub_zero] at this
    exact one_half_lt_one.not_ge (le_trans (l _ (back y m x t fun i => o.2 (.inl i))) this)
  exact ⟨_, mem H, fun z o => hd z ▸ e _ (zone_congr k ▸ M.mem_zone _ m o)⟩

end Model
end SteinbergForms.Filling.Cells.Mass
