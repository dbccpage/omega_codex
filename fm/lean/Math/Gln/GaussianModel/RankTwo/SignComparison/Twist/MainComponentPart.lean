import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSubspaceLattice
import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.LatticeProductHull
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.LinkedLattices

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Heights Heights.Complete Component ValuedField Filter Topology Finset
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Fintype ι] (𝓢 : Surface K P) {y : Frame K P × Frame K P} {L L' : K.Mod Unit} {M : Samp K P}
  {τ : Kind} {x θ Λ : ℝ}

def genericHull (y : Frame K P × Frame K P) (J : K.Sub Unit) (M : Samp K P) (x Λ : ℝ) : ℝ :=
  (sampledSystem₂ J y.1.kernel * (M * y.2.toSample₂)).hull (𝓢.w + 𝓢.g) (Λ * y.2.κ) / (y.2.κ * (y.1.rank * (x * y.2.rank)))

def Doubles (𝓖 : Filter (Frame K P × Frame K P)) (τ : Kind) (c : ι → ℝ) (M : ι → Samp K P) (x : ι → ℝ) (Λ₀ Λ ε : ℝ) : Prop :=
  (∀ i, 0 < x i ∧ ∀ z, (M i).rank z = x i) ∧ ∀ᶠ θ in 𝓝[>] 0, ∃ η > 0, ∀ᶠ y in 𝓖, ∀ Y ≤ y.1.lat, y.1.defect 𝓢 τ.m τ.k Y ≤ η →
    letI m z := τ.m (𝓢.plane z) + θ
    (1 + ∑ i, c i) * (𝓢.w.lenHull (Λ₀ * y.1.κ) Y (y.1.vanish m) / (y.1.κ * y.1.rank)) ≤ ∑ i, c i * pairHull y Y 𝓢.w m (M i) (x i) Λ + ε * θ

section
variable (a : y.1.Valid) (b : y.2.Valid) (r : 0 < x ∧ ∀ z, M.rank z = x) (l : 0 ≤ Λ)
include a b r l

theorem pairHull_add_le (m : Level) (k : ℝ) (i : L' ≤ L) (j : L ≤ y.1.lat) (p : 0 ≤ θ) :
    pairHull y L 𝓢.g (fun _ => k + θ) M x Λ + pairHull y L' 𝓢.w (fun z => m (𝓢.plane z) + θ) M x Λ ≤
      θ * genericHull 𝓢 y (span L) M x Λ + Λ * (2 * y.1.defect 𝓢 m k L + y.1.share 𝓢.g (fun _ => k + θ) L') := by
  obtain ⟨⟨S, s, o⟩, S', s', o'⟩ := And.intro (exists_lies L) (exists_lies L')
  have := r.1; have := a.rank_pos; have := b.rank_pos; have := b.κ_pos
  obtain ⟨N, n, d, rank, e⟩ := Space.exists_off (X := M * y.2.toSample₂) (r := x * y.2.rank) (by simp [r.2, b.rank_toSample]) (by positivity) (a.countable.union (s.union s'))
  have d₀ := (Set.disjoint_union_left.1 d).1
  have := a.source_on; have := n.source_on; have := a.hasLim; have := n.hasLim
  have h := lenHull_add_le 𝓢.w 𝓢.g (N := y.1.toSpace * N) (L := L * N.lat) (L' := L' * N.lat) (Λ := Λ * y.2.κ) (fun z => m (𝓢.plane z)) (fun _ => k)
    (by gcongr) (by rw [Space.lat_mul a.toValid n d₀]; gcongr) p (by positivity)
  simp only [(a.toValid.mul n d₀).lenShare_eq] at h
  iterate 3 rw [Space.share_mul_right a.toValid n d₀ _ _ (by sites)] at h
  rw [pairHull, pairHull, genericHull, ← e, mulHull_space a.toValid j n d₀, mulHull_space a.toValid (i.trans j) n d₀, ← add_div, Space.toSample₂,
    sampled_mul_of_disjoint d (by sites) (fun z => On.inl (a.kernel_on z)) n.source_on n.kernel_on, Samp.hull_sampled (A := fun z => y.1.kernel z ⊔ N.kernel z)]
  grw [h]
  rw [span_mul, span_lat, Space.mul_rank, rank, Frame.defect, show (y.1.toSpace * N).kernel = fun z => y.1.kernel z ⊔ N.kernel z from rfl]
  exact le_of_eq (by field_simp)

theorem genericHull_sup_le (J R : K.Sub Unit) :
    genericHull 𝓢 y (J ⊔ R) M x Λ ≤ genericHull 𝓢 y J M x Λ + Λ * ((𝓢.w + 𝓢.g).share y.1.kernel R / y.1.rank) := by
  obtain ⟨S, s, o, o'⟩ := Sys.exists_sites J R
  have := r.1; have := a.rank_pos; have := b.rank_pos; have := b.κ_pos
  obtain ⟨N, n, d, rank, e⟩ := Space.exists_off (X := M * y.2.toSample₂) (r := x * y.2.rank) (by simp [r.2, b.rank_toSample]) (by positivity) (a.countable.union s)
  have := n.source_on; have := a.hasLim; have := n.hasLim
  have k (z) : On (y.1.sites ∪ S) _ := On.inl (a.kernel_on z)
  rw [genericHull, genericHull, ← e, Space.toSample₂]
  iterate 2 rw [sampled_mul_of_disjoint d (by sites) k n.source_on n.kernel_on, Samp.hull_sampled (A := fun z => y.1.kernel z ⊔ N.kernel z)]
  generalize 𝓢.w + 𝓢.g = v
  obtain ⟨C, c⟩ : ∃ C, v.IsMinimiser (Λ * y.2.κ) (J ⊓ N.source) (fun z => y.1.kernel z ⊔ N.kernel z) C := ⟨_, Weight.isMinimiser ..⟩
  have t : v.share (fun z => y.1.kernel z ⊔ N.kernel z) (R ⊓ N.source) = v.share y.1.kernel R * (x * y.2.rank) := by
    simp only [Weight.share, excess_inf_sup_of_on_compl₂ (On.inr o') (k _) (On.compl n.source_on d) (On.compl (n.kernel_on _) d), n.rank_eq, rank, v.mul_const]
  have u : exc ((J ⊔ R) ⊓ N.source) (C ⊔ R ⊓ N.source) ≤ exc (J ⊓ N.source) C := by
    rw [(On.indep_compl (On.inr o) (On.compl n.source_on d)).sup_inf (On.indep_compl (On.inr o') (On.compl n.source_on d))]; exact excess_sup_right_le ..
  grw [v.hull_le _ _ _ (C ⊔ R ⊓ N.source), u, v.share_sup_le, t, ← c.eq]
  exact le_of_eq (by field_simp; ring)

end

variable {𝓢} (𝓕 : Frames 𝓢) {𝓖 : Filter (Frame K P × Frame K P)}

def Survives (𝓖 : Filter (Frame K P × Frame K P)) (τ : Kind) (c : ι → ℝ) (M : ι → Samp K P) (x : ι → ℝ) (Λ₀ Λ ε θ : ℝ) : Prop :=
  ∃ η > 0, ∀ᶠ y in 𝓖, ∀ ⦃Y R Γ J⦄, y.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η Y → Lies y.1.sites Y → Relations 𝓢 y.1 (τ.a * τ.b) η R → On y.1.sitesᶜ Γ →
    Γ ⊓ R ≤ J → J ≤ Γ ⊓ y.1.source →
      θ * ((1 + ∑ i, c i) * (exc J R / (y.1.κ * y.1.rank)) - ∑ i, c i * genericHull 𝓢 y J (M i) (x i) Λ - ε) ≤ y.1.hull 𝓢 (τ.k + θ) Λ₀ (sub J ⊓ Y)

theorem Relations.mono {X : Frame K P} {μ η η' R} (r : Relations 𝓢 X μ η R) (x : X.Valid) (l : η ≤ η') : Relations 𝓢 X μ η' R :=
  have := x.rank_pos; have := x.κ_pos
  ⟨r.le, r.on_sites, by grw [r.share, l], by grw [r.excessLe, l], by grw [← r.leExcess, l]⟩

variable [Counted 𝓢] (v : τ.Valid) (le : 𝓖 ≤ 𝓕.pairs τ.a τ.b) (fst : Tendsto Prod.fst 𝓖 (tame 𝓕 τ.a τ.b))
include v le fst

theorem survives_thin : ∃ Λ₀ > 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃c : ι → ℝ⦄ ⦃Λ ε : ℝ⦄, (∀ i, 0 ≤ c i) → 0 < Λ → 0 < ε → ∃ Λ' > 0, ∀ M x,
    Doubles 𝓢 𝓖 τ c M x Λ₀ Λ ε → ∀ᶠ θ in 𝓝[>] 0, Survives 𝓕 𝓖 τ c M x Λ₀ Λ' (3 * ε) θ := by
  obtain ⟨Λ₀, p₀, split⟩ := exists_split 𝓕 v
  refine ⟨Λ₀, p₀, fun ι _ c Λ ε c0 Λ0 e => ?_⟩
  have C0 := sum_nonneg fun i (_ : i ∈ univ) => c0 i
  obtain ⟨s, ⟨s0, hs⟩, -, s1⟩ := ((eventually_small ((∑ i, c i) * (2 * Λ₀)) e).and (eventually_small 1 one_half_pos)).exists
  obtain ⟨Λ', lo, hi⟩ := exists_ge_ge Λ (Λ₀ / s)
  have p' := Λ0.trans_le lo
  refine ⟨Λ', p', fun M x ⟨r, h⟩ => ?_⟩
  filter_upwards [h, Ioc_mem_nhdsGT one_pos] with θ ⟨η₁, p₁, h⟩ m
  have θ0 := m.1
  obtain ⟨δ, ⟨δ0, hδ⟩, -, δ1⟩ := ((eventually_small (2 + (∑ i, c i) * (2 + 4 * Λ')) (mul_pos e θ0)).and (eventually_small 1 θ0)).exists
  obtain ⟨η₂, p₂, split⟩ := split θ m δ δ0
  obtain ⟨η, η0, l⟩ := exists_between (lt_min δ0 (lt_min p₁ p₂))
  simp only [lt_min_iff] at l
  refine ⟨η, η0, ?_⟩
  filter_upwards [h, fst.eventually split, le (𝓕.valid_pairs ..), le (𝓕.keeps_gauss v.a v.b (t := 1 - s) (V := 1) (τ.k + θ) ⟨by linarith, by linarith⟩ δ0 .one
    (by simpa using 𝓕.pad_one))] with y h split ⟨a, b, d⟩ keeps Y R Γ J holds lies rel off i j
  have full : y.1.IsFull Y := ⟨a.toValid, holds.le, holds.within, lies⟩
  have sp : span (sub J ⊓ Y) = J := by simpa [full.span_eq] using j.trans inf_le_right
  obtain ⟨L', sub', small, split⟩ := split Y (holds.mono l.2.2.le) R (rel.mono a l.2.2.le) (sub J ⊓ Y) inf_le_right
  rw [Frame.len, len_saturated full rel.on_sites off i j θ0.le, mul_div_assoc] at split
  have top : sub J ⊓ Y ≤ Y := inf_le_right
  generalize sub J ⊓ Y = L at *
  have := holds.le
  have defect {Z} (z : Z ≤ L) := (a.defect_mono 𝓢 (z.trans top) le_rfl le_rfl).trans holds.defect
  replace h := h L' (by order) ((defect sub').trans l.2.1.le)
  replace keeps : (1 - s) * y.1.hull 𝓢 (τ.k + θ) Λ₀ L ≤ _ := le_pairHull_of_keeps (Λ' := Λ') (one_smul (Space K P) y.1 ▸ keeps (by simp)) a b d (by order)
    (by nlinarith [(div_le_iff₀ s0).1 hi]) (q := by linarith)
  have bound : y.1.hull 𝓢 (τ.k + θ) Λ₀ L ≤ Λ₀ * (2 * θ) := by
    have t := lenShare_le_share 𝓢.g (M := y.1.lat) y.1.kernel (fun _ => τ.k) ((top.trans holds.le).trans inf_le_left) θ0.le
    rw [a.mean_share, a.lenShare_eq, a.lenShare_eq] at t
    grw [a.hull_le_share 𝓢 _ Λ₀ L]; gcongr
    nlinarith [(a.gauss_le 𝓢 τ.m τ.k L).trans (defect le_rfl), a.rank_pos]
  have term (i) : pairHull y L' 𝓢.w (fun z => τ.m (𝓢.plane z) + θ) (M i) (x i) Λ ≤
      θ * genericHull 𝓢 y J (M i) (x i) Λ' + (4 * Λ' * δ + s * (Λ₀ * (2 * θ)) - y.1.hull 𝓢 (τ.k + θ) Λ₀ L) := by
    have := (r i).1
    have t := pairHull_add_le 𝓢 a b (r i) p'.le τ.m τ.k sub' (by order) θ0.le
    grw [sp, small, defect le_rfl, l.1, ← pairHull_one_le a b (by order) (r i).2] at t
    grw [pairHull_mono a b (by order) _ _ lo]
    linarith [mul_le_mul_of_nonneg_left bound s0.le]
  replace term := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (term i) (c0 i)
  simp only [mul_add (c _), sum_add_distrib, mul_left_comm _ θ, ← mul_sum, ← sum_mul] at term
  linarith [mul_le_mul_of_nonneg_left split C0, mul_le_mul_of_nonneg_left hs θ0.le]

theorem survives : ∃ Λ₀ > 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃c : ι → ℝ⦄ ⦃Λ ε : ℝ⦄, (∀ i, 0 ≤ c i) → 0 < Λ → 0 < ε → ∃ Λ' > 0, ∀ M x,
    Doubles 𝓢 𝓖 τ c M x Λ₀ Λ ε → ∀ θ > 0, Survives 𝓕 𝓖 τ c M x Λ₀ Λ' (4 * ε) θ := by
  refine (survives_thin 𝓕 v le fst).imp fun Λ₀ ⟨p₀, h⟩ => ⟨p₀, fun ι _ c Λ ε c0 Λ0 e => (h c0 Λ0 e).imp fun Λ' h => ⟨h.1, fun M x d θ θ0 => ?_⟩⟩
  have t : Tendsto (fun n : ℕ => θ / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat θ, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨n, ⟨η, η0, h⟩, n0⟩ := ((t.eventually (h.2 M x d)).and (eventually_gt_atTop 0)).exists
  obtain ⟨θ, t0, rfl⟩ : ∃ t > 0, n * t = θ := ⟨θ / n, by positivity, by field_simp⟩
  rw [mul_div_cancel_left₀ _ (by positivity)] at h
  obtain ⟨δ, ⟨δ0, hδ⟩, -, l⟩ := ((eventually_small Λ₀ (mul_pos e t0)).and (eventually_small 1 η0)).exists
  rw [one_mul] at l
  refine ⟨δ, δ0, ?_⟩
  filter_upwards [h, le (𝓕.valid_pairs ..)] with y h ⟨a, _⟩ Y R Γ J holds lies rel off i j
  replace h := h (holds.mono l) lies (rel.mono a l) off i j
  have := holds.le; have := a.κ_pos; have := a.rank_pos
  have s := (a.gauss_le 𝓢 τ.m τ.k (sub J ⊓ Y)).trans ((a.defect_mono 𝓢 inf_le_right le_rfl le_rfl).trans holds.defect)
  calc _ ≤ n * (y.1.hull 𝓢 (τ.k + θ) Λ₀ (sub J ⊓ Y) - Λ₀ * δ) := by rw [mul_assoc]; gcongr _ * ?_; linarith
    _ ≤ _ := by
      grw [Frame.hull, Frame.hull, ← mul_lenHull_le 𝓢.g (by within) t0.le (by positivity), a.lenShare_eq, s]
      exact le_of_eq (by field_simp)

end RankTwoForms.Same.Twist
