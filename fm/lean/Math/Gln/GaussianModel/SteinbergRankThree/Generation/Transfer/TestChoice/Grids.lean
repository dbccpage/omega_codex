import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.TestChoice.SparseWeights
import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.Main
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.PairOrbits

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Topology Set
open scoped NNReal MatrixGroups Pointwise

theorem exists_near_of_closure {ι κ α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : α → X} {f' : α → Y} {x V} {s : ι → κ → Y}
    {p : (ι → κ → Y) → Prop} (h : ∀ y, (x, y) ∈ closure (range fun a => (f a, f' a))) (v : V ∈ 𝓝 x) (e : ∀ᶠ s in 𝓝 s, p s) :
    ∃ a : ι → κ → α, (∀ k u, f (a k u) ∈ V) ∧ p fun k u => f' (a k u) := by
  have d : Dense (f' '' (f ⁻¹' V)) := fun y => mem_closure_iff_nhds.2 fun U u => by
    obtain ⟨_, m, a, rfl⟩ := mem_closure_iff_nhds.1 (h y) _ (prod_mem_nhds v u)
    exact ⟨_, m.2, a, m.1, rfl⟩
  obtain ⟨s, m, q⟩ := (dense_pi univ fun (_ : ι) _ => dense_pi univ fun (_ : κ) _ => d).inter_nhds_nonempty e
  choose a b c using fun k u => m k trivial u trivial
  exact ⟨a, b, by simpa only [c] using! q⟩

theorem exists_nhds_mul_conj {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {N} (n : N ∈ 𝓝 1) (h : H) :
    ∃ A ∈ 𝓝 1, ∀ a ∈ A, ∀ b ∈ A, a * h⁻¹ * b⁻¹ * h ∈ N := eventually_prod_self_iff.1 <| by
  rw [← nhds_prod_eq]; exact Continuous.tendsto' (f := fun p : H × H => p.1 * h⁻¹ * p.2⁻¹ * h) (by fun_prop) _ 1 (by simp) n

theorem exists_profile_le {H : HaarGroup} {V : Set H} (o : IsOpen V) (v : 1 ∈ V) : ∃ α : Profile H, 0 < α 1 ∧ ∀ u, α u ≤ V.indicator 1 u := by
  obtain ⟨f, one, zero, k, bd⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) o.isClosed_compl (by simpa)
  exact ⟨.ofFun f (fun u => (bd u).1) f.continuous k, one_pos.trans_eq (one rfl).symm, fun u => le_indicator_apply (fun _ => (bd u).2) fun n => (zero n).le⟩

variable [Datum] {K : ℝ≥0}

theorem scattered_of_sparse {N} (h : Sparse K N) {A} (a b) (l : ∀ s ∈ A, ∃ γ : Γ, a * toGt γ * b ∈ N ∧ Γ.toSL γ = s) : Scattered K A := by
  intro s x t y n z
  obtain ⟨γ, p, rfl⟩ := l s x
  obtain ⟨δ, q, rfl⟩ := l t y
  simpa only [← Γ.smul_Hs, Γ.smul_eq_unitMat] using h a b (x := γ.1) p (y := δ.1) q (fun e => n (congrArg _ (Subtype.ext e))) z

theorem exists_gamma_of_shift {g g' g'' δ} (h : shift g g' δ * (G.toGt g'')⁻¹ ∈ range G.toGt) : ∃ γ : Γ, γ.1 = δ :=
  h.elim fun v e => (exists_gamma (g := g' * v * g'' * g⁻¹) (by simp [e, shift, mul_assoc])).imp fun _ h => h.1

def Trial.Serves (t : Trial) (K : ℝ≥0) (g : G) : Prop :=
  ∀ z g₁ g₂, t.Bounds K z fun u x y => cellGap (point z) (t.cell u) g₁ y.1 ⊔ edgeGap (t.cell u) g g₂ x y.2

theorem Trial.sparse_cell {t : Trial} (h : Sparse K t.V) (u) : Sparse K (t.cell u) := by simpa [cell] using h.translate 1 (G.toGt (t.move u))⁻¹

theorem Trial.serves (t : Trial) (δ δ' : t.U → Γ) (e : ∀ u, t.move u = Γ.toG (δ u) ∧ t.first u = Γ.toSL (δ u) ∧ t.second u = Γ.toSL (δ' u))
    {N V : Set Gt} {h : Gt} {g} (s : Sparse gapSpread t.V) (n : Sparse K N) (r : t.V ⊆ range G.toGt) (l : t.V ⊆ V) (l' : V ⊆ N)
    (d : ∀ a ∈ t.V, ∀ b ∈ t.V, a / b ∈ V) (d' : ∀ a ∈ V, ∀ b ∈ V, a * h⁻¹ * b⁻¹ * h ∈ N)
    (k : ∀ u, h⁻¹ * G.toGt (Γ.toG (δ' u) * g * (Γ.toG (δ u))⁻¹) ∈ t.V) : t.Serves K g := fun z g₁ g₂ => by
  refine ⟨Γ.toSL '' {α | (G.toGt g₁)⁻¹ * toGt α ∈ t.V}, Γ.toSL '' {β | (G.toGt g₂)⁻¹ * toGt β * h ∈ V},
    ⟨scattered_of_sparse n (G.toGt g₁)⁻¹ 1 fun _ ⟨α, a, e⟩ => ⟨α, by simpa using l' (l a), e⟩,
      scattered_of_sparse n _ _ fun _ ⟨β, b, e⟩ => ⟨β, l' b, e⟩, scattered_of_sparse n (G.toGt g₂)⁻¹ (G.toGt g₁ * h) ?_⟩, fun u x y p => ?_⟩
  · rintro _ ⟨_, ⟨β, b, rfl⟩, s, ⟨α, a, e⟩, rfl⟩
    exact ⟨β * α⁻¹, by simpa [mul_assoc] using d' _ b _ (l a), by simp [e]⟩
  obtain ⟨y', ⟨v, a, c⟩, a'⟩ := exists_eq_cellGap (sparse_cell s u) (max_lt_iff.1 p).1.ne
  obtain ⟨α, rfl, rfl⟩ := (smul_place_eq_iff (u := v) (g := 1) (g' := g₁) (z := z) (z' := y')).1 (by simpa [place] using c)
  obtain ⟨β, b, b'⟩ := exists_eq_edgeGap (sparse_cell s u) (max_lt_iff.1 p).2.ne
  obtain ⟨α, rfl⟩ := exists_gamma_of_shift (r a)
  obtain ⟨β, rfl⟩ := exists_gamma_of_shift (r b)
  refine ⟨_, ⟨α * (δ u)⁻¹, by simpa [cell, shift, e, mul_assoc] using a, rfl⟩, _,
    ⟨β * (δ' u)⁻¹, by simpa [shift, e, mul_assoc, div_eq_mul_inv] using d _ b _ (k u), rfl⟩, ?_⟩
  simp only [e, ← Γ.smul_Hs, mul_smul, inv_smul_smul]
  rw [Γ.smul_eq_unitMat, Γ.smul_eq_unitMat, a', b']; simp

theorem exists_trial (K) (h : G) : ∃ α : Profile 𝔾, 0 < α 1 ∧ ∃ Z ∈ 𝓝 h, ∀ (U : Type) [Fintype U] [Inhabited U] (δ δ' : U → Γ) (w),
    graphCostWidth < w → (∀ u, Γ.toG (δ' u) * h * (Γ.toG (δ u))⁻¹ ∈ Z) → ∃ t : Trial,
      t.toPlot = ⟨U, fun u => Γ.toSL (δ u), fun u => Γ.toSL (δ' u), w⟩ ∧ t.profile = α ∧ Sparse gapSpread t.V ∧ ∀ᶠ g in 𝓝 h, t.Serves K g := by
  have := G.isOpenEmbedding_toGt.continuous
  obtain ⟨N, n, s⟩ := (eventually_sparse (K ⊔ gapSpread)).exists_mem_of_smallSets
  obtain ⟨A, a, d'⟩ := exists_nhds_mul_conj n (G.toGt h)
  obtain ⟨B, b, d⟩ := exists_nhds_split_inv (inter_mem a n)
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (1 : Gt)
  obtain ⟨V, l, o, v⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem a n) b)
    (inter_mem m (G.isOpenEmbedding_toGt.isOpen_range.mem_nhds ⟨1, map_one _⟩)))
  obtain ⟨α, pos, le⟩ := exists_profile_le (H := 𝔾) o v
  have O : IsOpen {g | (G.toGt h)⁻¹ * G.toGt g ∈ V} := o.preimage (by fun_prop)
  have s' : Sparse gapSpread V := s.mono le_sup_right fun _ m => (l m).1.1.2
  refine ⟨α, pos, _, O.mem_nhds (by simpa using v), fun U _ _ δ δ' w p q => ?_⟩
  let t : Trial := ⟨⟨U, fun u => Γ.toSL (δ u), fun u => Γ.toSL (δ' u), w⟩, fun u => Γ.toG (δ u), V, o, c.closure_of_subset fun _ m => (l m).2.1,
    s'.mono le_sup_right le_rfl, p, α, le⟩
  refine ⟨t, rfl, rfl, s', ?_⟩
  filter_upwards [eventually_all.2 fun u => (O.preimage (f := fun g => Γ.toG (δ' u) * g * (Γ.toG (δ u))⁻¹) (by fun_prop)).eventually_mem (q u)] with g k
  exact t.serves δ δ' (fun _ => ⟨rfl, rfl, rfl⟩) (V := A ∩ N) s' (s.mono le_sup_left le_rfl) (fun _ m => (l m).2.2) (fun _ m => (l m).1.1)
    inter_subset_right (fun a p b q => d a (l p).1.2 b (l q).1.2) (fun a p b q => d' a p.1 b q.1) k

theorem exists_solves (g : G) : ∃ γ : Γ, ∀ R, ∃ (K : ℝ≥0) (C : ℕ), 0 < C ∧ ∀ j, ∀ Z ∈ 𝓝 (γ • g), ∃ (b : ℕ) (δ δ' : Fin 2 → Grid j → Γ),
    (∀ k u, Γ.toG (δ' k u) * γ • g * (Γ.toG (δ k u))⁻¹ ∈ Z) ∧
      Solves (fun k => ⟨Grid j, fun u => Γ.toSL (δ k u), fun u => Γ.toSL (δ' k u), C * ℓ ^ j⟩) R b K := by
  obtain h | ⟨γ, g, rfl, h⟩ := Γ.far_or_near g
  · refine ⟨1, fun R => (solves_far R).imp fun K => .imp fun C => .imp_right fun k j Z m => ?_⟩
    rw [one_smul] at m ⊢
    obtain ⟨a, k⟩ := exists_near_of_closure (Prod.forall.2 h) m (k j).choose_spec
    exact ⟨0, fun k u => (a k u).1, fun k u => (a k u).2, k⟩
  · refine ⟨γ⁻¹, fun R => (solves_near R).imp fun K => .imp fun C => .imp_right fun k j Z m => ?_⟩
    rw [← Γ.smul_G, inv_smul_smul] at m ⊢
    obtain ⟨b, s, k⟩ := k j
    obtain ⟨a, k⟩ := exists_near_of_closure h m k
    exact ⟨b, a, a, k⟩

structure Trial.Good (t : Trial) (r : ℝ) (W : Profile 𝔾 → ℝ → ℝ) : Prop where
  large : (t.test r).IsLarge (range G.toGt) W
  sparse : Sparse gapSpread t.V
  wide : 7 * nefTwistDegreeCost ≤ t.width

theorem exists_patch {r : ℝ} (p : 0 < r) (W) (g : G) : ∃ γ : Γ, ∀ R, ∃ (t : Fin 2 → Trial) (b : ℕ) (K : ℝ≥0), (∀ k, (t k).Good r W) ∧
    Solves (fun k => (t k).toPlot) R b K ∧ ∀ᶠ g in 𝓝 (γ • g), ∀ k, (t k).Serves K g := by
  refine (exists_solves g).imp fun γ h R => ?_
  obtain ⟨K, C, c, h⟩ := h R
  obtain ⟨α, a, Z, z, k⟩ := exists_trial K (γ • g)
  let d := ((r * (C + 1)) ^ 4)⁻¹
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (graphCostWidth + 7 * nefTwistDegreeCost + ⌈W α d / r⌉₊) (Fact.out : ℓ.Prime).one_lt
  have one : (1 : ℝ) ≤ ℓ ^ j := by norm_cast; omega
  replace l := l.trans_le (Nat.le_mul_of_pos_left _ c)
  obtain ⟨b, δ, δ', m, s⟩ := h j Z z
  choose t e e' sp ev using fun i => k (Grid j) (δ i) (δ' i) (C * ℓ ^ j) (by omega) (m i)
  have w (i) : (t i).width = C * ℓ ^ j := congrArg Plot.width (e i)
  refine ⟨t, b, K, fun i => ⟨⟨fun _ => ⟨_, rfl⟩, by dsimp; positivity, by simpa [e'], d, by positivity, ?_, ?_⟩, sp i, by rw [w]; omega⟩,
    by simpa only [e], eventually_all.2 ev⟩
  · dsimp; rw [e', ← div_le_iff₀' p]; norm_cast; rw [← Nat.ceil_le, w]; omega
  · have n : Fintype.card (t i).U = Fintype.card (Grid j) := congrArg (fun t : Plot => Fintype.card t.U) (e i)
    change _ * (r * _) ^ 4 ≤ (Fintype.card (t i).U : ℝ)
    rw [n, w, show Fintype.card (Grid j) = (ℓ ^ j) ^ 4 by simp, inv_mul_le_iff₀ (by positivity)]
    push_cast; rw [← mul_pow, mul_assoc]; gcongr; linarith

end SteinbergRankThree.CoordinateGeneration
