import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Torsion
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Existence

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {α κ κ' : Type} [Finite κ] [Finite κ']
  {𝒜 : Ordinary Q R K} {x : Row α 𝒜} {a b m m₀ η : ℝ} {D : α →₀ ℝ} [PolyClosed R] [Q.Linear] [Infinite α]

omit [Infinite α] in
theorem dist_relations_le (x : Row α 𝒜) {A B : α → K.Sub Unit} (o : ∀ k, On 𝒜.sitesᶜ (A k)) (o' : ∀ k, On 𝒜.sitesᶜ (B k)) (z : 0 ≤ D) (l : mass D ≤ Nat.card κ)
    (h : ∀ k ∈ D.support, dist (A k) (B k) ≤ η) : dist (x.relations κ A D) (x.relations κ B D) ≤ mass D * η := by
  grw [dist_eq_excess_add_excess, x.excess_relations_le o z o' l, x.excess_relations_le o' z o l, ← sum_add_distrib, mass, sum_mul]
  exact sum_le_sum fun k m => by rw [← mul_add, ← dist_eq_excess_add_excess]; exact mul_le_mul_of_nonneg_left (h k m) (z k)

theorem excess_jets_le₂ {A σ} {Y : K.Res.Sub Unit} (h : x.HasJets A σ) (y : On 𝒜.sitesᶜ Y) (ha : 0 ≤ a) (hm : 0 ≤ m) (l : m ≤ m₀) (fit : m ≤ Nat.card κ)
    (fit' : m₀ ≤ Nat.card κ') : exc (Y.pow κ) (x.jets κ A m) ≤ exc (Y.pow κ') (x.window κ' A D a m) + dist (x.window κ' A D a m₀) (x.jets κ' A m₀) := by
  have i : Y.pow κ ≤ (𝒜.res.oper κ κ' fun _ p => p).preimage (Y.pow κ') := fun _ m => Lin.Map.mem_preimage.2 (𝒜.res.oper_mem .id (𝒜.stable_res y) m)
  grw [← h.preimage_jets hm fit (l.trans fit'), i, Lin.Map.excess_preimage_le₄, excess_triangle₄ _ (x.window κ' A D a m), ← excess_le_dist₂]
  gcongr _ + ?_
  rw [← h.sup_deep (hm.trans l) fit' hm l, Row.window, ← 𝒜.res.window_sup_deep ha hm l fit']
  exact excess_sup_right_le ..

theorem Scaled.eventually_excess_jets_le (t : Scaled x) {β : Type*} {A : β → Adele → α → K.Sub Unit} {σ} (h : x.Circles A σ b) (N : ℕ) (e : 0 < η) :
    ∀ᶠ D in heavy α, ∃ a, (∀ y, ∫ θ in Adele.cell 1, totalRankDeviation (A y θ) D (σ y) + dist (x.window (Fin N) (A y θ) D a N) (x.jets (Fin N) (A y θ) N) ≤ η + η) ∧
      ∀ y θ {γ : Type} [Fintype γ] (Y : γ → K.Mod Unit) (e : γ → ℝ), (∀ j, Y j ≤ ball 0) → (∀ j, Lies 𝒜.sitesᶜ (Y j)) → ∀ m ∈ Set.Icc (0 : ℝ) N,
        (∀ j, e j ≤ m) → ∀ (κ : Type) [Finite κ], m ≤ Nat.card κ → exc ((univ.sup fun j => fib (Y j)).pow κ) (x.jets κ (A y θ) m) ≤ x.torsion (A y θ) D (σ y) +
          (∑ j, (∑ k ∈ D.support, D k * len (Y j) (ball (e j) ⊔ sub (A y θ k)) + (m - e j) * exc ((fib (Y j)).pow _) (x.fibre (A y θ) D))) / mass D +
          η + (totalRankDeviation (A y θ) D (σ y) + dist (x.window (Fin N) (A y θ) D a N) (x.jets (Fin N) (A y θ) N)) := by
  have e' : 0 < η / 4 := by positivity
  obtain ⟨c, two, big⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((tendsto_id.const_div_atTop (N : ℝ)).eventually_le_const e')).exists
  have c0 : 0 < c := by linarith
  have s := tendsto_id.atTop_div_const c0
  refine eventually_fineOrdersLargeMass_iff.2 ?_
  filter_upwards [eventually_gt_atTop 0, s.eventually_ge_atTop N,
    (((s.const_div_atTop (N : ℝ)).mul_const (b + 2)).const_mul 8).eventually_le_const (u := η) (by simpa)] with n n0 l far
  refine eventually_fine.2 ?_
  filter_upwards [h.uniform n, Ioo_mem_nhdsGT e', h.misfit n η e] with ε u p q D d rfl
  have half : mass D / c ≤ mass D / 2 := by gcongr
  simp only [id] at l far big
  refine ⟨mass D - mass D / c, fun y => ?_, fun y θ γ _ Y v i o m hm he κ _ fit => ?_⟩
  · grw [MeasureTheory.integral_add ((h.circle y).continuous_totalRankDeviation d.nonneg).onCell
      (((h.circle y).continuous_window d.nonneg ..).dist ((h.circle y).continuous_jets N.cast_nonneg (by simp))).onCell]
    refine add_le_add (by simpa using q D d le_rfl y 0) (le_trans ?_ far)
    simpa using u D d le_rfl (κ := Fin N) (a := mass D - mass D / c) N.cast_nonneg (by simp) (by positivity) l (by linarith) (by simp) y 0
  have k := h.circle y
  have main := t.mul_excess_window_le (κ' := Fin N) (a := mass D - mass D / c) (k.on θ) o i d k.mem.1 (by linarith) hm.1 he (by linarith [hm.2]) (by simpa using hm.2)
  grw [excess_jets_le₂ (κ' := Fin N) (D := D) (a := mass D - mass D / c) (k.hasJets θ) (Class.finsetSup _ fun j _ => Lies.fib (o j))
    (by linarith) hm.1 hm.2 fit (by simp)]
  have small : exc ((univ.sup fun j => fib (Y j)).pow (Fin N)) (x.window (Fin N) (A y θ) D (mass D - mass D / c) m) / c ≤ N / c := by
    gcongr; exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))
  generalize exc ((univ.sup fun j => fib (Y j)).pow (Fin N)) _ = ℓ, Finset.sum (M := ℝ) (univ : Finset γ) _ = S at *
  have : ℓ - ℓ / c ≤ x.error (A y θ) D (σ y) + σ y * ε / 2 + S / mass D := le_of_mul_le_mul_left (by convert main using 1 <;> field_simp) n0
  rw [Row.error] at this
  nlinarith [k.mem.2, p.1, p.2]

theorem abs_excess_fibre_sub_le {A σ} (h : x.HasJets A σ) (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D) (p : 0 ≤ σ) (Y : K.Res.Sub (Fin ⌈mass D⌉₊)) :
    |exc Y (x.fibre A D) - exc Y (x.jets _ A (mass D))| ≤
      x.error A (D + D + D) σ + 2 * dist (x.window (Fin ⌈mass D⌉₊) A (D + D + D) (mass D) (mass D)) (x.jets _ A (mass D)) := by
  have l : D ≤ D + D + D := le_add_of_nonneg_left (add_nonneg z z)
  have n := mass_nonneg z
  have fit := le_card_ceil (mass D)
  have e : x.window _ A D 0 (mass D) = x.fibre A D := by simpa [Row.window, Acts.window, Acts.raise, Row.fibre] using x.deep_le_red (A := A) z fit
  have a := e ▸ x.window_anti o z l le_rfl n fit
  have b : x.window _ A _ 0 _ ≤ x.window _ A _ _ _ := (x.isIdeal_fibre o (z.trans l)).window_le le_rfl n n fit
  have r : rk (x.window _ A (D + D + D) 0 _) = _ := 𝒜.res.rk_window _ le_rfl n fit
  have r' : rk (x.window _ A D 0 _) = _ := 𝒜.res.rk_window _ le_rfl n fit
  rw [zero_add, Acts.count_zero, ← Row.count] at r r'
  rw [e, x.count_of_mass_le o z le_rfl] at r'
  have f : σ * mass D ≤ ∑ k ∈ D.support, D k * (1 - rk (A k)) + totalRankDeviation A D σ := by
    rw [mass, totalRankDeviation, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by rw [Real.dist_eq]; nlinarith [le_abs_self (rk (A k) - (1 - σ)), show 0 ≤ D k from z k]
  have k {U V : K.Res.Sub (Fin ⌈mass D⌉₊)} (l : U ≤ V) : exc Y V ≤ exc Y U ∧ exc Y U + rk U ≤ exc Y V + rk V := ⟨by gcongr, by simpa [exc] using rk_mono (sup_le_sup_left l Y)⟩
  have := k a; have := k b; have := h.rk_jets n fit; have := x.count_le (A := A) (D := D + D + D) p n
  have := totalRankDeviation_nonneg (A := A) (σ := σ) z
  simp only [Row.error, totalRankDeviation_add]
  generalize x.window (Fin ⌈mass D⌉₊) A (D + D + D) (mass D) (mass D) = U, x.jets (Fin ⌈mass D⌉₊) A (mass D) = V at *
  rw [abs_le]
  constructor <;> linarith [excess_triangle₄ Y U V, excess_triangle₄ Y V U, dist_eq_excess_add_excess U V, exc_nonneg U V, exc_nonneg V U, le_of_abs_le (abs_rk_sub_le U V)]

end RankTwoForms.Integers.Frames
