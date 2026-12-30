import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Independence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Existence
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Torsion
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology MeasureTheory
open ValuedField hiding red
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' α : Type} [Finite κ] [Finite κ'] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {a b c e m σ η : ℝ} [PolyClosed R] [Q.Linear] {Y Y' : K.Res.Sub Unit} {S : Set Site}

theorem Ordinary.ideal_pow (o : On 𝒜.sitesᶜ Y) : 𝒜.res.IsIdeal (Y.pow κ) := fun _ p _ => 𝒜.res.mul_mem p (𝒜.stable_res o)

theorem Ordinary.rk_pow_sup_deep (o : On 𝒜.sitesᶜ Y) (z : 0 ≤ a) (l : a ≤ Nat.card κ) : rk (Y.pow κ ⊔ 𝒜.res.deep κ a) = Nat.card κ - a * (1 - rk Y) := by
  have := rk_sup_add_inf (𝒜.res.deep κ a) (Y.pow κ)
  rw [rk_inf_pow ⟨_, 𝒜.on_deep, o⟩, sup_comm, 𝒜.res.rk_deep z, min_eq_left l, rk_pow] at this; linarith

namespace Row
variable [Infinite α] {x : Row α 𝒜}

namespace HasJets
variable {A B : α → K.Sub Unit} (h : x.HasJets A σ)
include h

theorem mul_excess_jets_le_of_isIdeal {Γ : K.Res.Sub κ} (i : 𝒜.res.IsIdeal Γ) (z : 0 ≤ a) (l : a ≤ b) (fit : b ≤ Nat.card κ) :
    b * exc Γ (x.jets κ A a) ≤ a * exc Γ (x.jets κ A b) := by
  have o := z.trans l
  have e {a} (z : 0 ≤ a) (l : a ≤ b) : 𝒜.res.count (Γ ⊔ x.jets κ A b) a = σ * a - exc Γ (x.jets κ A a) := by
    rw [Acts.count_eq, sup_assoc, h.sup_deep o fit z l, exc, h.rk_jets z (l.trans fit)]; ring
  have := (i.sup (h.isIdeal o fit)).chord le_rfl z l
  rw [e z l, e o le_rfl] at this
  linarith [mul_nonneg (sub_nonneg.2 l) (show 0 ≤ 𝒜.res.count (Γ ⊔ x.jets κ A b) 0 from exc_nonneg ..)]

theorem excess_pow_jets_le_of_le (o : On 𝒜.sitesᶜ Y) (p : 0 < b) (z : 0 ≤ a) (l : a ≤ b) (fit : a ≤ Nat.card κ) (fit' : b ≤ Nat.card κ')
    (k : exc (Y.pow κ') (x.jets κ' A b) ≤ η * b) : exc (Y.pow κ) (x.jets κ A a) ≤ η * a := by
  rw [← h.preimage_jets z fit (l.trans fit')]
  refine (excess_mono₃ (c := (𝒜.res.oper κ κ' fun _ p => p).preimage (Y.pow κ')) (fun _ m => Lin.Map.mem_preimage.2 (𝒜.res.oper_mem .id (𝒜.stable_res o) m)) le_rfl).trans
    ((Lin.Map.excess_preimage_le₄ ..).trans (le_of_mul_le_mul_left ?_ p))
  grw [h.mul_excess_jets_le_of_isIdeal (Ordinary.ideal_pow o) z l fit', k]; linarith

theorem excess_jets_pow_sup_deep_le (o : On 𝒜.sitesᶜ Y) (z : 0 ≤ a) (fit : a ≤ Nat.card κ) :
    exc (x.jets κ A a) (Y.pow κ ⊔ 𝒜.res.deep κ a) ≤ exc (Y.pow κ) (x.jets κ A a) + a * (1 - σ - rk Y) := by
  grw [excess_swap₂, GaussianFoundations.excess_sup_le₂, excess_eq_zero₂.2 (h.deep_le z fit), h.rk_jets z fit, Ordinary.rk_pow_sup_deep o z fit]; linarith

theorem mul_excess_le_excess_pow_add (o : On 𝒜.sitesᶜ Y) (o' : On 𝒜.sitesᶜ Y') (z : 0 ≤ a) (fit : a ≤ Nat.card κ) (J) :
    a * exc Y' Y ≤ exc (Y'.pow κ) J + exc J (x.jets κ A a) + exc (Y.pow κ) (x.jets κ A a) + a * (1 - σ - rk Y) := by
  have : exc (Y'.pow κ) (Y.pow κ ⊔ 𝒜.res.deep κ a) = a * exc Y' Y := by
    rw [exc, ← sup_assoc, ← Lin.Sub.pow_sup, Ordinary.rk_pow_sup_deep o z fit, Ordinary.rk_pow_sup_deep (Class.sup _ o' o) z fit, exc]; ring
  grw [← this, excess_triangle₄ _ J, excess_triangle₄ J (x.jets κ A a) (_ ⊔ _), h.excess_jets_pow_sup_deep_le o z fit]; linarith

theorem mul_le_excess_jets (k : x.HasJets B σ) (d : ∀ᶠ a in 𝓝[>] 0, c * a ≤ exc (x.jets Unit B a) (x.jets Unit A a)) (p : 0 < m) (fit : m ≤ Nat.card κ) :
    c * m ≤ exc (x.jets κ B m) (x.jets κ A m) := by
  obtain ⟨a, d, ⟨z, l⟩, -, u⟩ := (d.and (inter_mem (Ioc_mem_nhdsGT p) (Ioc_mem_nhdsGT one_pos))).exists
  replace u : a ≤ Nat.card Unit := by simpa
  grw [← h.preimage_jets z.le u (l.trans fit), ← k.preimage_jets z.le u (l.trans fit), Lin.Map.excess_preimage_le₄, ← k.sup_deep p.le fit z.le l, GaussianFoundations.excess_sup_le₂,
    excess_eq_zero₂.2 (h.deep_le z.le (l.trans fit)), add_zero] at d
  refine le_of_mul_le_mul_left ?_ z
  grw [← h.mul_excess_jets_le_of_isIdeal (k.isIdeal p.le fit) z.le l fit, ← d]; linarith

theorem exists_thin (t : 𝒜.Twice S) (c : S.Countable) (o : ∀ k, On S (A k)) (e : 0 < η) :
    ∃ Y, On 𝒜.sitesᶜ Y ∧ 1 - σ - rk Y ≤ η ∧ ∀ᶠ a in 𝓝[>] 0, exc Y (x.jets Unit A a) ≤ η * a := by
  have double : Tendsto (fun D => D + D) (heavy α) (heavy α) := fun s m => eventually_fineOrdersLargeMass_iff.2 <|
    ((tendsto_id.atTop_add_atTop tendsto_id).eventually (eventually_fineOrdersLargeMass_iff.1 m)).mono fun M h => eventually_fine.2 <|
      (eventually_thin_add (eventually_fine.1 h)).mono fun _ h D t m => h D D t t (by simp [m])
  obtain ⟨D, ⟨z, p, l⟩, near, err⟩ := ((eventually_le_half_mass α 1).and ((Metric.tendsto_nhds.1 (h.tendsto (κ := Unit) zero_le_one (by simp)) η e).and
    (double.eventually (h.error.eventually_le_const (u := η / 8) (by positivity))))).exists
  obtain ⟨m, q, small, thick⟩ := ((eventually_le_nhds one_half_pos).and (D.support.eventually_all.2 fun k m =>
    eventually_le_nhds (half_pos ((z k).lt_of_ne' (Finsupp.mem_support_iff.1 m))))).exists_gt
  have one : m ≤ 1 := by linarith
  have fit : m ≤ Nat.card Unit := by simpa
  obtain ⟨Z, le, on, big⟩ := x.exists_le_window t o z (a := mass D / 2 - m) (by linarith) q.le (by linarith) fun k m => by linarith [thick k m]
  rw [sub_add_cancel] at le
  let Y := ⨆ Z : {Z // On 𝒜.sitesᶜ Z ∧ Z ≤ x.window Unit A D (mass D / 2) m}, Z.1
  have off : On 𝒜.sitesᶜ Y := on_iSup fun Z => Z.2.1
  have top {Z} (a : On 𝒜.sitesᶜ Z) (b) : Z ≤ Y := le_iSup_of_le ⟨Z, a, b⟩ le_rfl
  have d := t.disjoint; have d' := t.off
  have y : On (𝒜.sites ∪ S) Y := ⟨_, le_rfl, 𝒜.countable.union c, fun g f => eq_of_le_of_rk_le (by
    rw [Emb.map_iSup]
    exact iSup_le fun Z => top (On.mono (On.image Z.2.1 g) (Set.image_subset_iff.2 fun s n m => n (g.injective (f _ (.inl m)) ▸ m)))
      (((perm g).mono Z.2.2).trans_eq ((On.congr (x.on_window o z) (h := 1) f).trans (perm_one _)))) (by simp)⟩
  refine ⟨Y, off, ?_, eventually_of_mem (Ioc_mem_nhdsGT q) fun a l => ?_⟩
  · have i : Indep (t.second.res.polys Unit m) Y := ⟨_, t.second.on_res_polys, On.compl y d.symm⟩
    have r := x.le_rk_window (κ := Unit) (m := m) (σ := σ) (s := mass D / 4) (a := mass D / 2 - m) h.on (add_nonneg z z) h.mem.1 q.le fit (by linarith) (by linarith)
    grw [← x.torsion_le_error (add_nonneg z z), mass_add, div_le_iff₀ (by linarith)] at err
    grw [top (Z := Z) (by sites) le, excess_eq_rank_sub_rank_inf₂, i.rk_inf, t.second.res.rk_polys q.le fit, excess_of_ge₂ le_top, rk_top, ← r, err] at big
    · have : 0 < mass D := by linarith
      field_simp at big; nlinarith
    all_goals first | exact mass_nonneg (add_nonneg z z) | exact div_nonneg q.le (by linarith)
  · have := h.mul_excess_jets_le_of_isIdeal ((x.isIdeal_fibre h.on z).window (κ' := Unit) p.le zero_le_one (by simp)) q.le one (by simp)
    simpa using h.excess_pow_jets_le_of_le (κ := Unit) (κ' := Unit) off q l.1.le l.2 (l.2.trans fit) fit (η := η) <| by
      have w : Y ≤ x.window Unit A D (mass D / 2) m := iSup_le fun Z => Z.2.2
      grw [Lin.Sub.pow_unit, w, window, ← 𝒜.res.window_sup_deep (m := 1) p.le q.le one (by simp), GaussianFoundations.excess_sup_le₂, excess_eq_zero₂.2 (h.deep_le q.le fit)]
      grw [excess_le_dist₂ _ (x.jets Unit A 1), ← window, near] at this; rw [← window]; linarith

theorem exists_value (t : 𝒜.Twice S) (c : S.Countable) (o : ∀ k, On S (A k)) :
    ∃ Y, On 𝒜.sitesᶜ Y ∧ ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (κ : Type) [Finite κ], a ≤ Nat.card κ → dist (Y.pow κ ⊔ 𝒜.res.deep κ a) (x.jets κ A a) ≤ η * a := by
  choose Y off r near using fun n : ℕ => h.exists_thin t c o (η := 1 / 2 ^ n) (by positivity)
  have d (i j) : exc (Y j) (Y i) ≤ 1 / 2 ^ j + 2 * (1 / 2 ^ i) := by
    obtain ⟨a, u, v, p, l⟩ := ((near i).and ((near j).and (Ioc_mem_nhdsGT one_pos))).exists
    refine le_of_mul_le_mul_left ((h.mul_excess_le_excess_pow_add (κ := Unit) (off i) (off j) p.le (by simpa) (x.jets Unit A a)).trans ?_) p
    grw [Lin.Sub.pow_unit, Lin.Sub.pow_unit, u, v, r, excess_self₃]; linarith
  obtain ⟨Z, l⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := Y) (C := 9) fun n => by grw [dist_eq_excess_add_excess, d, d]; apply le_of_eq; ring)
  have z : On 𝒜.sitesᶜ Z := (On.closed _ _).mem_of_tendsto l (.of_forall off)
  refine ⟨Z, z, fun η e => ?_⟩
  obtain ⟨n, u, v⟩ := ((Metric.tendsto_nhds.1 l (η / 4) (by positivity)).and
    (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop 1).eventually_le_const (u := η / 4) (by positivity))).exists
  filter_upwards [near n, Ioc_mem_nhdsGT (one_pos (α := ℝ))] with a k ⟨p, one⟩ κ _ fit
  replace k := h.excess_pow_jets_le_of_le (κ' := Unit) (off n) p p.le le_rfl fit (by simpa) (η := 1 / 2 ^ n) (by rwa [Lin.Sub.pow_unit])
  have e : dist (Z.pow κ ⊔ 𝒜.res.deep κ a) ((Y n).pow κ ⊔ 𝒜.res.deep κ a) = a * dist Z (Y n) := by
    simp only [dist_eq_two_mul_excess, exc, ← sup_sup_distrib_right, ← Lin.Sub.pow_sup, Ordinary.rk_pow_sup_deep _ p.le fit, z, off, Class.sup _ z (off n)]; ring
  grw [dist_triangle _ ((Y n).pow κ ⊔ 𝒜.res.deep κ a), e, dist_comm Z, u, dist_eq_excess_add_excess, h.excess_jets_pow_sup_deep_le (off n) p.le fit, GaussianFoundations.excess_sup_le₂,
    excess_eq_zero₂.2 (h.deep_le p.le fit), k, r, v]
  linarith

end HasJets

theorem Circle.exists_error {A : Adele → α → K.Sub Unit} (h : x.Circle A σ b) (t : Frames.Scaled x) (p : 0 < m) (fit : m ≤ Nat.card κ) (q : 0 < e) (l : b < e) :
    ∃ f : Adele → ℝ, Continuous f ∧ 0 ≤ f ∧ ∫ θ in Adele.cell 1, f θ ≤ 11 * e ∧ ∀ θ X ω, On 𝒜.sitesᶜ X → (∀ k, excMod m X (A θ k) ≤ ω) →
      exc ((ValuedField.red X).pow κ) (x.jets κ (A θ) m) ≤ f θ + 2 * m * ω := by
  obtain ⟨ε, good, o, small⟩ := ((h.bound_error (2 * (m + m)) 0 (sub_pos.2 l)).and (Ioc_mem_nhdsGT q)).exists
  have := fine_neBot (α := α) (add_pos p p).le
  obtain ⟨D : α →₀ ℝ, d, M⟩ := (fine_thin (α := α) (M := m + m) (half_pos o)).exists
  have c := h.continuous_error d.nonneg
  have c' := (h.continuous_window (κ := κ) d.nonneg m m).dist (h.continuous_jets p.le fit)
  refine ⟨fun θ => 2 * x.error (A θ) D σ + dist (x.window κ (A θ) D m m) (x.jets κ (A θ) m) + e, by fun_prop,
    fun θ => by have := x.error_nonneg (A := A θ) d.nonneg h.mem.1; dsimp; positivity, ?_, fun θ X ω off near => ?_⟩
  · have u := good D (d.mono (by linarith)) (by linarith)
    have v := h.integral_dist_le (θ₀ := 0) p.le fit p le_rfl (half_pos o) d le_rfl M.ge (fun D' a b => by simpa using good D' (by simpa using a) (M ▸ b)) l
    rw [div_self p.ne'] at v
    simp only [zero_add] at u v
    rw [integral_add, integral_add]
    · simp [integral_const_mul]; linarith
    all_goals exact Continuous.onCell (by fun_prop)
  · have k := t.mul_excess_window_le (κ' := κ) (Y := fun _ : Unit => lat X) (e := fun _ => m) (h.on θ) (fun _ => by sites) (fun _ => inf_le_right) d h.mem.1 p.le p.le
      (fun _ => le_rfl) M.ge fit
    have s : ∑ k ∈ D.support, D k * len (lat X) (ball m ⊔ sub (A θ k)) ≤ mass D * (ω * m) :=
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sup_comm (sub (A θ k)) _ ▸ (div_le_iff₀ p).1 (near k)) (d k).1).trans (Finset.sum_mul ..).ge
    simp only [Finset.univ_unique, Finset.sup_singleton, Finset.sum_singleton, fib_lat, sub_self, zero_mul] at k
    grw [s, M, mul_le_of_le_one_left (half_pos o).le h.mem.2, small] at k
    grw [excess_triangle₄ _ (x.window κ (A θ) D m m), excess_le_dist₂ (x.window ..)]
    exact le_of_mul_le_mul_left (by linarith [mul_pos p q]) p

end Row
end RankTwoForms.Integers.Orbits
