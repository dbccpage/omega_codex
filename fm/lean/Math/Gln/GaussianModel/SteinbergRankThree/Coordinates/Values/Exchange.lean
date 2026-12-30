import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.DifferentialOperator
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.LevelIndependence

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {m : σ → ℕ} {B w w' : ℝ} {β β₁ β₂ : Addr → ℝ} {M M' : Set (Mark F K)}
open Values Matrix

theorem IsBoundedThickness.degree_pos (h : IsBoundedThickness β) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w) : 0 < w := (mul_pos (jetCostInterpolationConst_pos B) h.pos).trans_le (l 0 h.pos)

namespace Values

variable (z m w β) in
def probeJetMatrix (i : σ) : Matrix (jetsOf (m i) (σ.N i) β) (Idx m w i) F := .of fun p u => jet z p.1 (poly z i (Pi.single u 1))

theorem probeJetMatrix_mulVec (i : σ) (x) : probeJetMatrix z m w β i *ᵥ x = fun p => jet z p.1 (poly z i x) := by
  ext p; simp [probeJetMatrix, mulVec, dotProduct, poly, Fintype.linearCombination_apply, Pi.single_apply, mul_comm]

theorem probeJetMatrix_mul (i : σ) {α : Type} (E : Matrix (Idx m w i) α F) (p a) : (probeJetMatrix z m w β i * E) p a = jet z p.1 (poly z i (E · a)) :=
  congrFun (probeJetMatrix_mulVec i (E · a)) p

theorem bounded_probeJetMatrix (hz : HasBoundedDistortion z B) (hm : IsLevel m) (h : IsThickness β) : Bounded (probeJetMatrix z m w β) := by
  have (i : σ) := (h.finite_jets (m i) (σ.N i)).fintype
  refine bounded_of_forall fun x k => ?_
  simp only [probeJetMatrix_mulVec, jet_apply]
  exact Moderate.comp ((hz.tame_poly hm.poly).2 k) fun i (p : jetsOf (m i) (σ.N i) β) => (⟨_, p.2.1⟩, p.1.2)

theorem kernel_eq_kills (R : Chart (Idx m w)) : kernel 𝒜 z R 0 β = 𝒜.ker R (Kills (probeJetMatrix z m w β)) :=
  𝒜.ker_congr R fun x _ => by simp only [Vanishes, Kills, probeJetMatrix_mulVec, jet_apply, add_zero]

theorem bounded_of_columns {α ι : σ → Type} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, Fintype (ι i)] {E : ∀ i, Matrix (ι i) (α i) F}
    (h : ∀ t : ∀ i, α i, Moderate fun i u => E i u (t i)) : Bounded E :=
  bounded_of_forall fun _ k => moderate_sum_seq fun t => moderate_mul (h t) (k.comp fun i _ => t i)

theorem nonempty_jets (h : IsBoundedThickness β) (i : σ) : Nonempty (jetsOf (m i) (σ.N i) β) := ⟨0, by simp [jetsOf, h.pos, σ.N_pos]⟩

open Classical in
theorem exists_section (h : IsBoundedThickness β) (hz : HasBoundedDistortion z B) (hm : IsLevel m) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w) :
    ∃ E : ∀ i, Matrix (Idx m w i) (jetsOf (m i) (σ.N i) β) F, Bounded E ∧ ∀ᶠ i in σ.𝒰, probeJetMatrix z m w β i * E i = 1 := by
  have (i : σ) := (h.finite_jets (m i) (σ.N i)).fintype
  have := nonempty_jets (m := m) h
  obtain ⟨v, p, top⟩ := h.exists_max
  obtain ⟨e, k⟩ := skolem.1 (exists_dual hz p m)
  refine ⟨fun i => .of fun u t => polyInverse z m w i (e i t) u, bounded_of_columns fun t =>
    hz.moderate_polyInverse hm.poly (f := fun i => e i (t i)) (tame_iff.2 ⟨_, k.mono fun i k => (k _).2.1⟩) w, k.mono fun i k => ?_⟩
  ext q t
  simp only [probeJetMatrix_mul, of_apply]
  rw [hz.poly_polyInverse (below_mono (by grw [l v p]) (k _).1), jet_apply, (k _).2.2 β h top _ q.2]
  simp [one_apply, Subtype.ext_iff]

theorem share_of_section {α ι : σ → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    {J : ∀ i, Matrix (α i) (ι i) F} {E : ∀ i, Matrix (ι i) (α i) F} (b : Bounded E) (e : ∀ᶠ i in σ.𝒰, J i * E i = 1) {c : ℝ}
    (t : Tendsto (fun i => (Fintype.card (α i) / Fintype.card (ι i) : ℝ)) σ.𝒰 (𝓝 c)) : share (Kills J) = 1 - c := by
  have t' : Tendsto (fun i => ((Fintype.card (ι i) - Fintype.card (α i)) / Fintype.card (ι i) : ℝ)) σ.𝒰 (𝓝 (1 - c)) := by
    simpa [sub_div] using t.const_sub 1
  have key (Y) (h : Within Y (Kills J)) : dim Y ≤ 1 - c := by
    have s : Within (fun i => (Y i).comap (E i).mulVecLin) (Kills fun i => J i * E i) := fun x k y => by
      simpa [Kills] using h _ (b.moderate k) y
    refine le_of_tendsto_of_tendsto (tendsto_dim Y) t' ?_
    filter_upwards [within_kills.1 s (-1), e] with i s e
    have : Function.Injective ((Y i).mkQ ∘ₗ (E i).mulVecLin) := (injective_iff_map_eq_zero _).2 fun x k => by
      have l := (pi_norm_le_iff_of_nonneg (by positivity)).2 (s x (by simpa using k))
      have : Real.exp (-1 * σ.N i) < 1 := by simp [σ.N_pos]
      rw [e, one_mulVec] at l; exact norm_le_zero_iff.1 (by nlinarith)
    have l := LinearMap.finrank_le_finrank_of_injective this
    have q := (Y i).finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at l q
    gcongr; rw [le_sub_iff_add_le]; norm_cast; omega
  exact (share_le ((dim_nonneg _).trans (key ⊥ fun x _ k => by simp_all [Kills])) key).antisymm (le_share_of_card J t')

theorem nonempty_idx (p : 0 < w) (i : σ) : Nonempty (Idx m w i) := ⟨fun _ => ⟨0, by simp [p, unitDeg_pos]⟩⟩

end Values

theorem IsBoundedThickness.rk_kernel (h : IsBoundedThickness β) (hz : HasBoundedDistortion z B) (hm : IsLevel m) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w) (R : Chart (Idx m w)) :
    rk (𝒜.top R) - rk (kernel 𝒜 z R 0 β) = rk (𝒜.top R) * mass β / w ^ 3 := by
  classical
  have (i : σ) := (h.finite_jets (m i) (σ.N i)).fintype
  have p := h.degree_pos l
  have := Values.nonempty_idx (m := m) p
  obtain ⟨E, b, e⟩ := Values.exists_section h hz hm l
  rw [kernel_eq_kills, 𝒜.rk_ker R (isCond_kills (bounded_probeJetMatrix hz hm h.1)), share_of_section b e
    (((h.tendsto_ncard_jets hm).div (hasSize_idx hm.poly p.le).tendsto (by positivity)).congr fun i => ?_)]
  · ring
  have := unitDeg_pos m i
  rw [Pi.div_apply, Nat.cast_pow, div_div_div_cancel_right₀ (by positivity), ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem Margin.le (h : Margin B β w M w' M') (v) (p : 0 < β v) : jetCostInterpolationConst B * β v ≤ w := (h.degree v p).1

theorem Margin.pos (h : Margin B β w M w' M') : 0 < w := h.probe.degree_pos h.le

theorem Margin.le' (h : Margin B β w M w' M') (v) (p : 0 < β v) : jetCostInterpolationConst B * β v ≤ w' := by linarith [h.pos, (h.degree v p).2]

theorem Margin.pos' (h : Margin B β w M w' M') : 0 < w' := h.probe.degree_pos h.le'

theorem Margin.mono (h : Margin B β w M w' M') (b : IsBoundedThickness β₁) (l : β₁ ≤ β) : Margin B β₁ w M w' M' := by
  refine ⟨b, h.2, h.3, fun v p => ?_, fun ν n => ?_⟩
  · have := jetCostInterpolationConst_pos B; grw [l v]; exact h.degree v (p.trans_le (l v))
  obtain ⟨μ, a, b, c, d⟩ := h.marks ν n
  exact ⟨μ, a, b, c, fun u v v' p q r => by grw [l v, l v', d u v v' p (q.trans_le (l v)) (r.trans_le (l v'))]⟩

theorem Margin.sol_le (h : Margin B β w M w' M') (hz : HasBoundedDistortion z B) (hm : IsLevel m) (p₁ : IsBoundedThickness β₁) (p₂ : IsBoundedThickness β₂) (l₁ : β₁ ≤ β) (l₂ : β₂ ≤ β)
    (R : Chart (Idx m w)) (R' : Chart (Idx m w')) (d : Disjoint R.sites R'.sites) (o : ∀ μ ∈ M', On (↑R.sites ∪ ↑R'.sites)ᶜ μ.sub) :
    sol 𝒜 z R M ⊓ 𝒜.top R' ≤ sol 𝒜 z R' M' ⊔ (kernel 𝒜 z R 0 β₁ ⊔ kernel 𝒜 z R' 0 β₂) := by
  classical
  have (i : σ) := (p₁.finite_jets (m i) (σ.N i)).fintype
  have (i : σ) := (p₂.finite_jets (m i) (σ.N i)).fintype
  have := nonempty_jets (m := m) p₁
  have := nonempty_jets (m := m) p₂
  have := Values.nonempty_idx (m := m) h.pos'
  have pos {i : σ} {β} (q : jetsOf (m i) (σ.N i) β) : 0 < β (addr q.1.1) := pos_of_mul_pos_left (q.2.2.trans_le' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  obtain ⟨E, bE, hE⟩ := Values.exists_section p₁ hz hm (h.mono p₁ l₁).le
  obtain ⟨v, p, top⟩ := p₂.exists_max
  obtain ⟨e, k⟩ := skolem.1 (exists_dual hz p m)
  have tame (t : σ → Jet) : Tame z m fun i => e i (t i) := tame_iff.2 ⟨_, k.mono fun i k => (k _).2.1⟩
  obtain ⟨s, hs⟩ : ∃ s : σ → D → Finset (Fin 3 →₀ ℕ), ∀ {i a j}, j ∈ s i a ↔ j.degree < β₂ (addr a) * σ.N i :=
    ⟨fun i a => (Finsupp.finite_of_degree_lt ⌈β₂ (addr a) * σ.N i⌉₊).toFinset, by simp [Nat.lt_ceil]⟩
  let τ i := jetsOf (m i) (σ.N i) β₁ × jetsOf (m i) (σ.N i) β₂
  have n (t : ∀ i, τ i) (i) : (s i (t i).2.1.1).Nonempty := ⟨_, hs.2 (t i).2.2.2⟩
  have c (t : ∀ i, τ i) (i) : matL ((t i).1.1.1 - (t i).2.1.1) ∈ matricesWithRowsInSubgroup (m i) := by rw [map_sub]; exact sub_mem (t i).1.2.1 (t i).2.2.1
  obtain ⟨V, hV⟩ : ∃ V : ∀ i, τ i → Matrix (Idx m w' i) (Idx m w i) F,
      ∀ i t x, V i t *ᵥ x = polyInverse z m w' i (mover z (e i) (s i t.2.1.1) t.1 t.2 (poly z i x)) :=
    ⟨fun i t => LinearMap.toMatrix' (polyInverse z m w' i ∘ₗ mover z (e i) (s i t.2.1.1) t.1 t.2 ∘ₗ poly z i), by simp⟩
  have eq : ∀ᶠ i in σ.𝒰, ∀ t x, poly z i (V i t *ᵥ x) = mover z (e i) (s i t.2.1.1) t.1 t.2 (poly z i x) := k.mono fun i k t x => by
    rw [hV, hz.poly_polyInverse (below_mono ?_ (mover_mem_below z (poly_mem_below x) (fun t => (k t).1) ..))]
    grw [← add_mul, ((h.mono p₂ l₂).degree v p).2]
  intro x hx
  obtain ⟨y, t, j, pres⟩ := Values.exists_swap 𝒜 R R' d (V := V) (bounded_probeJetMatrix hz hm p₁.1) (bounded_probeJetMatrix hz hm p₂.1) bE
    (fun t => bounded_of_forall fun x b => by
      simp only [hV]; exact hz.moderate_polyInverse hm.poly (tame_mover (n t) (c t) tame ((hz.tame_poly hm.poly).2 b)) w') hE (by
      filter_upwards [k, eq] with i k eq t q u
      rw [probeJetMatrix_mul, show (V i t · u) = V i t *ᵥ Pi.single u 1 by ext; simp, eq, jet_mover]
      · simp [probeJetMatrix, Subtype.ext_iff]
      · exact fun t j l => (k t).2.2 _ p₂ top (_, j) ⟨q.2.1, q.2.2.trans_le' (Nat.cast_le.2 (Finsupp.degree_mono l))⟩
      · exact fun e j l => hs.2 (e ▸ q.2.2.trans_le' (Nat.cast_le.2 (Finsupp.degree_mono l))))
    x (inf_le_inf_right _ (sol_le_top 𝒜 R) hx)
  rw [← kernel_eq_kills, ← kernel_eq_kills] at j
  refine Lin.Sub.mem_sup.2 ⟨y, Lin.Sub.mem_inf.2 ⟨t, ?_⟩, _, j, by simp⟩
  obtain ⟨S, rfl⟩ := h.problem'.finite.exists_finset_coe
  simp only [Finset.mem_coe, ← Finset.inf_eq_iInf]
  refine Finset.inf_induction (p := (y ∈ ·)) (by simp) (fun _ a _ b => Lin.Sub.mem_inf.2 ⟨a, b⟩) fun ν mem => ?_
  obtain ⟨μ, a, sh, sub, mar⟩ := h.marks ν mem
  refine pres _ _ (hz.isCond_vanishes hm.poly w μ.shift μ.thick) (hz.isCond_vanishes hm.poly ..) (fun t x _ van => ?_) _ (o ν mem)
    ((inf_le_left.trans ((sol_le_mark 𝒜 R a).trans (sup_le_sup_left sub _))) hx)
  refine (vanishes_mover (n t) (c t) (fun t => hz.tame_shifted hm.poly (k.mono fun i k => (k _).1) (tame t) (.of_forall fun _ => le_rfl))
    (sh ▸ van) fun i j js u up => ?_).congr (eq.mono fun i e => (e ..).symm)
  grw [(t i).1.2.2.le, (hs.1 js).le, map_sub, ← mar u _ _ up ((pos _).trans_le (l₁ _)) ((pos _).trans_le (l₂ _)), l₁ _, l₂ _, add_mul, add_mul]

end SteinbergRankThree.Coordinates
