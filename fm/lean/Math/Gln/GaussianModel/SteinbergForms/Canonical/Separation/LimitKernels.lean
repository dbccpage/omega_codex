import Gln.GaussianModel.SteinbergForms.Canonical.Separation.TwinSeparation
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres

noncomputable section
namespace SteinbergForms.Canonical.FunctionFieldWithConstants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {𝓐 : FunctionFieldWithConstants K P} {w : Weight P} [w.IsMean] {A B : P → K.Sub ι} {S U : Set Site} {ρ δ : ℝ}

theorem Mem.sup (a : 𝓐.Mem A) (b : 𝓐.Mem B) : 𝓐.Mem fun y => A y ⊔ B y := by simp only [Lin.Sub.sup_eq_map]; exact 𝓐.map _ (𝓐.inf (𝓐.comap _ a) (𝓐.comap _ b))

theorem Mem.pi {κ : Type} [Finite κ] {A : κ → P → K.Sub ι} (h : ∀ k, 𝓐.Mem (A k)) : 𝓐.Mem fun y => .pi (A · y) := by
  have := Fintype.ofFinite κ
  have (s : Finset κ) : 𝓐.Mem fun y => s.inf fun k => (A k y).comap (.pull (k, ·)) := s.cons_induction (𝓐.const ⊤) fun i _ _ k => by simpa using 𝓐.inf (𝓐.comap _ (h i)) k
  convert this .univ using 2; ext; simp [Function.comp_def]

theorem span_le {s m o} (h : ∀ A ∈ s, 𝓐.Mem A) : (span s m o).Mem A → 𝓐.Mem A := fun ⟨_, _, B, R, e⟩ => e ▸ (Mem.pi fun k => h _ (B k).2).relImage R

theorem mem_closure (s : S.Countable) (o : ∀ y, On S (A y)) (h : ∀ ε > 0, ∃ B, (𝓐.closure w).Mem B ∧ (w fun y => dist (B y) (A y)) ≤ ε) : (𝓐.closure w).Mem A :=
  ⟨⟨S, s, o⟩, fun ε p => by
    obtain ⟨B, b, l⟩ := h _ (half_pos p)
    obtain ⟨C, c, k⟩ := b.2 _ (half_pos p)
    exact ⟨C, c, (w.mono fun y => dist_triangle (C y) (B y) (A y)).trans (by rw [Weight.map_add]; linarith)⟩⟩

theorem exists_far {T} (s : S.Countable) (u : U.Countable) (t : Set.Countable T) (a : Disjoint S U) (b : Disjoint S T) :
    ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ Disjoint (S ∪ T) (g '' U) :=
  (exists_perm_disjoint s u t b.symm).imp fun g h => ⟨h.1, .union_left (by rwa [← Set.EqOn.image_eq_self (s := S) h.1, Set.disjoint_image_iff g.injective]) h.2⟩

theorem exists_copies {N : P → K.Sub Unit} (s : S.Countable) (u : U.Countable) (d : Disjoint S U) (a : ∀ y, On S (A y)) (o : ∀ y, On U (N y)) (r : ∀ y, rk (N y) = ρ) (b : 𝓐.Mem B)
    (h : (w fun y => dist (B y) (A y ⊔ (N y).pow ι)) ≤ δ) (k : ℕ) : ∃ C, 𝓐.Mem C ∧ (w fun y => dist (C y) (A y)) ≤ k * δ + Nat.card ι * ρ ^ k := by
  obtain ⟨C, M, c, -, e, l⟩ : ∃ (C : _) (M : P → K.Sub Unit), 𝓐.Mem C ∧ (∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∀ y, On T (M y)) ∧ (∀ y, rk (M y) = ρ ^ k) ∧
      (w fun y => dist (C y) (A y ⊔ (M y).pow ι)) ≤ k * δ := by
    induction k with
    | zero => exact ⟨_, ⊤, 𝓐.const ⊤, ⟨∅, by simp⟩, by simp⟩
    | succ k i =>
      obtain ⟨C, M, c, ⟨T, t, off, m⟩, e, l⟩ := i
      obtain ⟨g, fix, far⟩ := exists_far s u t d off
      have n (y) := On.image (o y) g
      refine ⟨_, fun y => M y ⊓ GaussianFoundations.perm g (N y), 𝓐.inf c (𝓐.perm g b), ⟨_, t.union (u.image g), by grind, fun y => Class.inf _ (On.inl (m y)) (On.inr (n y))⟩,
        fun y => by simp [(On.indep (m y) (n y) (by grind)).rk_inf, e, r, pow_succ], le_trans ?_ ((add_le_add l h).trans_eq (by push_cast; ring))⟩
      rw [← Weight.map_add]; refine w.mono fun y => ?_
      have := a y; have := m y; have := n y
      rw [← (GaussianFoundations.perm g).dist_eq (B y), Hom.map_sup, On.fixed (a y) fix, SteinbergForms.Jets.sup_pow_inf (by sites) (by sites)]; simpa using dist_inf_inf ..
  exact ⟨C, c, (w.mono (g := fun y => dist (C y) (A y ⊔ (M y).pow ι) + Nat.card ι * ρ ^ k) fun y => (dist_triangle ..).trans (add_le_add_right
    (by simpa [e] using dist_sup_sup (A y) ((M y).pow ι) (A y) ⊥) _)).trans (by simpa)⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {𝓐 : FunctionFieldWithConstants K Y.Pt}

variable (X 𝓐) in
def Standard : Prop := ∀ w : Width, w.Pos → ∀ U : Set Site, U.Countable → ∃ N ∈ X.V.frames, N.width = w ∧ Disjoint U N.sites ∧ ∀ e > 0, ∃ᶠ β in X.G.thin,
  (𝓐.closure Y.gauss.mean).Mem (fun y => N.K (X.pt y) β) ∧ ∀ Γ ≤ N.space, β.area / X.G.vol w * (rk Γ - e) ≤ Y.gauss.mean fun y => exc Γ (N.K (X.pt y) β)

theorem Standard.mem (h : Standard X 𝓐) {R χ} (f : X.V.Fits R χ) : (𝓐.closure Y.gauss.mean).Mem fun y => R.K (X.pt y) χ := mem_closure R.countable (fun _ => R.on_K ..) fun ε p => by
  obtain ⟨C, c, q⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos p)).and (eventually_ge_atTop 0)).exists
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (half_pos p) (3 * (C + 1) + 1)
  obtain ⟨d, pos, near⟩ := (X.near f z).exists_gt
  obtain ⟨t, t₀, wide, vol⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun i => eventually_ge_atTop (X.V.bound * χ.peak i)).and
    ((((by fun_prop : Continuous fun t : ℝ => R.unit * χ.area * X.G.vol (1 + t • (R.width + X.V.bound • χ.peak))).tendsto 0).comp tendsto_inv_atTop_zero).eventually_le_const
      (u := R.unit * χ.area + δ) (by simpa [DimGroup.vol])))).exists
  obtain ⟨N, mem, width, off, h⟩ := h (fun _ => t) (fun _ => t₀) _ R.countable
  have v := X.G.vol_pos N.width_pos; have := N.unit_pos
  obtain ⟨Γ, star, box⟩ := X.pair ⟨mem, f.small, width ▸ wide⟩ f off.symm
  obtain ⟨β, ⟨b, thin⟩, graphs, ne, fit⟩ := ((h (δ * (N.unit * X.G.vol N.width)) (by positivity)).and_eventually ((χ.thin_inGraphs pos).and (Cell.thin_ne_zero.and (X.thin_fits mem)))).exists
  have := Cell.area_pos.2 ne; have := N.on_space; have := R.on_space
  obtain ⟨E, U, u, far, oE, compl⟩ : ∃ (E : _) (U : Set Site), U.Countable ∧ Disjoint R.sites U ∧ On U E ∧ IsCompl N.space E := by
    obtain ⟨E, c⟩ : ∃ E, IsCompl N.space E := by
      obtain ⟨e, i, r, -⟩ := exists_projector N.space
      replace i (x) : e (e x) = e x := congr($i x)
      refine ⟨e.ker, r ▸ ⟨disjoint_iff_inf_le.2 fun x m => ?_, codisjoint_iff_le_sup.2 fun x _ => Lin.Sub.mem_sup.2 ⟨e x, by simp, x - e x, by simp [i], by simp⟩⟩⟩
      obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m.1
      exact i z ▸ Lin.Map.mem_preimage.1 m.2
    obtain ⟨g, e, o⟩ := exists_perm_off R.countable (On.compl N.on_space off) E
    obtain ⟨U, l, u, o⟩ := On.exists_countable o
    exact ⟨_, U, u, by grind, o, by rw [← e]; exact .of_eq (by rw [← Hom.map_inf, c.inf_eq_bot]; simp) (by rw [← Hom.map_sup, c.sup_eq_top]; simp)⟩
  have cut (y) {Γ} (l : Γ ≤ N.space) : exc Γ (N.K (X.pt y) β ⊔ E) = exc Γ (N.K (X.pt y) β) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_of_le_left l, inf_assoc, inf_assoc, inf_comm N.space, sup_inf_assoc_of_le _ (N.K_le ..), compl.symm.inf_eq_bot]; simp
  have rank (y) : rk (N.K (X.pt y) β ⊔ E) = 1 - N.unit * β.area := by rw [← X.exc_K fit (X.pt y), ← cut y le_rfl, exc, sup_left_comm, compl.sup_eq_top]; simp
  have one : N.unit * β.area ≤ 1 := by linarith [rank Y.gauss.mean.nonempty.some ▸ rk_nonneg (N.K _ β ⊔ E)]
  have big : N.unit * X.G.vol N.width * (rk R.space - (R.unit * χ.area + δ)) ≤ rk (R.space ⊓ N.space ⊓ Γ) := by
    have k := star.le
    simp only [Finset.univ_unique, Finset.inf_singleton, Finset.sum_singleton, Finset.prod_singleton, Matrix.cons_val_fin_one] at k
    rw [inf_comm, excess_eq_rank_sub_rank_inf₂, (On.indep R.on_space N.on_space off).rk_inf, N.rk_space, show N.width + (R.width + X.V.bound • χ.peak) = N.width * (1 + t⁻¹ • (R.width + X.V.bound • χ.peak)) by
      ext; simp [width]; field_simp, X.G.vol_mul] at k
    rw [Function.comp] at vol; linear_combination k + N.unit * X.G.vol N.width * vol
  obtain ⟨B, b, l⟩ := exists_copies (w := Y.gauss.mean) (A := fun y => R.K (X.pt y) (χ.lower d)) (δ := 3 * δ * (N.unit * β.area)) R.countable (N.countable.union u) (off.union_right far)
    (fun _ => R.on_K ..) (fun y => Class.sup _ (On.inl (N.on_K ..)) (On.inr oE)) rank (Mem.sup (FunctionFieldWithConstants.const _ (R.space ⊓ N.space ⊓ Γ)) (b.sup (FunctionFieldWithConstants.const _ E))) (by
      replace thin := thin (R.space ⊓ N.space ⊓ Γ) (inf_le_left.trans inf_le_right)
      grw [← width, ← big] at thin
      refine (Y.gauss.mean.mono (g := fun y => N.unit * β.area * (rk R.space - R.unit * χ.area + δ) - exc (R.space ⊓ N.space ⊓ Γ) (N.K (X.pt y) β)) fun y => ?_).trans ?_
      · have e := (On.indep (R.on_K (X.pt y) (χ.lower d)) (Class.sup _ (On.inl (N.on_K (X.pt y) β)) (On.inr oE)) (off.union_right far)).rk_inf
        have k : rk (R.K (X.pt y) (χ.lower d)) ≤ rk R.space - R.unit * χ.area + δ := by
          grw [← X.exc_K f (X.pt y), excess_of_ge₂ (R.K_le ..), sub_sub_cancel, rk_le_rk_add_excess _ (R.K (X.pt y) χ), excess_le_dist₂, near]
        grw [Twigs.pow_unit, dist_of_le (sup_le (inf_le_right.trans ((box y graphs).trans ((sup_comm ..).trans_le (sup_le_sup_left le_sup_left _)))) le_sup_right), ← cut y (inf_le_left.trans inf_le_right), exc, ← k]
        rw [rank] at e; linarith [rk_sup_add_inf (R.K (X.pt y) (χ.lower d)) (N.K (X.pt y) β ⊔ E)]
      grw [Weight.map_sub, PairedFactors.mean_const, ← thin]; field_simp; linarith) ⌈C / (N.unit * β.area)⌉₊
  refine ⟨B, b, (Y.gauss.mean.mono (g := fun y => dist (B y) (R.K (X.pt y) (χ.lower d)) + δ) fun y => (dist_triangle ..).trans (add_le_add_right (near _).le _)).trans ?_⟩
  have pos : 0 < N.unit * β.area := by positivity
  generalize N.unit * β.area = ρ at l one pos
  have x : (1 - ρ) ^ ⌈C / ρ⌉₊ ≤ ε / 2 := (pow_le_pow_left₀ (sub_nonneg.2 one) (Real.one_sub_le_exp_neg _) _).trans <| c.trans' <| by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]; grw [← Nat.le_ceil]; field_simp; rfl
  have y : ⌈C / ρ⌉₊ * ρ ≤ C + 1 := by grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith
  rw [Weight.map_add, PairedFactors.mean_const]; simp only [Nat.card_unique, Nat.cast_one] at l; nlinarith

theorem Standard.le (h : Standard X 𝓐) {A : Y.Pt → K.Sub ι} (a : X.funs.Mem A) : (𝓐.closure Y.gauss.mean).Mem A :=
  have ⟨_, s, o⟩ := a.1; mem_closure s o fun ε p => (a.2 ε p).imp fun _ => .imp_left (span_le (by rintro _ ⟨_, _, f, rfl⟩; exact h.mem f))

end SteinbergForms.Canonical.FunctionFieldWithConstants
