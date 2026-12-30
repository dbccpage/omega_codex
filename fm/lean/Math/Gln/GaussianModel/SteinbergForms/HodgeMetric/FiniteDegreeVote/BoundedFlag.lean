import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.MajorityLemma
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.TwistedLayers

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P J : Type} [MulAction G P] [Fintype J] [LinearOrder J] {S : Variety Ω G P} {F : S.Ground}
  {W : Frame Ω G P} {X : Setup F} {f : Profile G} {Φ ψ : Cell G} {O : Set G} {σ θ : ℝ} {𝓖 : Filter X.Y}

theorem peak_simplex (p : 0 < σ) (f : Profile G) (i) : (simplex (σ • f)).peak i ≤ σ * f.peak :=
  peak_apply_le (mul_nonneg p.le ((f.nonneg 1).trans (f.le_peak 1))) fun u _ m => ((simplex_le_cube _ m).2 i).le.trans (by simpa [p.le, p] using f.le_peak u)

theorem fits_simplex (m : W ∈ S.frames) (p : 0 < σ) (s : tsupport f ⊆ S.nhd) (w : S.bound * f.peak * σ ≤ W.width.least) : S.Fits W (simplex (σ • f)) :=
  ⟨m, ((supp_simplex _).trans (tsupport_mul_subset_right (f := fun _ => _))).trans s, fun i =>
    (mul_le_mul_of_nonneg_left (peak_simplex p f i) S.bound_pos.le).trans (by linarith [W.width.least_le i])⟩

theorem ne_zero_of_mem {u a} (m : (u, a) ∈ simplex (σ • f)) : f u ≠ 0 := fun e => by simpa [e] using (add_pos (m.1 0) (m.1 1)).trans m.2

theorem eventually_mul_le (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ σ in 𝓝[>] 0, a * σ ≤ b :=
  (((continuous_const_mul a).tendsto' 0 0 (by simp)).eventually_le_const p).filter_mono nhdsWithin_le_nhds

theorem exists_cores (z : 0 < ψ.area) (v : O ∈ 𝓝 1) : ∃ (n : ℕ) (Φ : Fin n → Cell G) (U : Fin n → Set G) (u : Fin n → G),
    ψ.area / 3 ≤ ∑ t, (Φ t).area ∧ Pairwise (fun s t => Disjoint (U s) (U t)) ∧
      ∀ t, 0 < (Φ t).area ∧ Φ t ≤ ψ ∧ IsOpen (U t) ∧ (Φ t).supp ⊆ U t ∧ ∀ x ∈ closure (U t), x * (u t)⁻¹ ∈ O := by
  obtain ⟨n, φ, u, h, d, a, -⟩ := ψ.exists_tiles v (half_pos z)
  have l (t) := area_about (u t) (φ t) ▸ ((φ t).about (u t)).tendsto_area_lower
  obtain ⟨δ, p, a, b⟩ := (((tendsto_finsetSum univ fun t _ => l t).eventually_const_le (u := ψ.area / 3) (by linarith)).and
    (eventually_all.2 fun t => (l t).eventually_const_lt (area_pos.2 (h t).1))).exists_gt
  refine ⟨n, _, fun t => {x | ∃ a, (x, a) ∈ (φ t).about (u t)}, u, a, fun s t n => Set.disjoint_left.2 fun x ⟨a, m⟩ ⟨b, k⟩ => ?_,
    fun t => ⟨b t, (lower_le_self ..).trans (h t).2.2, ?_, fun x m => ?_, fun x m => (h t).2.1 ((supp_about_eq ..).le m)⟩⟩
  · have q : (a ⊓ b).Pos := fun i => lt_min (Cell.pos m i) (Cell.pos k i)
    exact Cell.disjoint_def.1 (d n) _ _ (mem_of_le m q inf_le_left) (mem_of_le k q inf_le_right)
  · simp only [Set.ofPred_exists]; exact isOpen_iUnion fun a => (Cell.isOpen _).preimage (.prodMk_left a)
  · exact ⟨fun _ => δ / 2, mem_of_lt ((supp_subset_iff (isClosed_closure.preimage (.prodMk_left fun _ => δ))).2
      (fun x a (m : _ ∈ ((φ t).about (u t)).lower δ) => subset_closure (mem_of_le m.2 (fun _ => p) fun i => le_add_of_nonneg_of_le (m.1 i).le le_sup_left)) m)
        (fun _ => half_pos p) fun _ => half_lt_self p⟩

theorem Setup.Chow.exists_cut (H : X.Chow θ) (s : tsupport f ⊆ interior S.nhd) (o : IsOpen O) (l : Φ.supp ⊆ O) : ∃ (p h k : Profile G) (b : ℝ),
    p + h = f ∧ Function.support p ⊆ O ∧ tsupport k ⊆ interior S.nhd \ Φ.supp ∧ ∀ W ∈ F.frames, ∀ σ > (0 : ℝ), CanVote W X θ (σ * b) (σ • h) (σ • k) := by
  obtain ⟨χ, a, one⟩ := exists_bump Φ.isCompact_supp o l
  obtain ⟨k, c, b, -, v⟩ := H.exists_majority_profile (h := f - f.peak • χ) (isOpen_interior.sdiff Φ.isCompact_supp.isClosed)
    ((closure_minimal (s := Function.support (f - f.peak • χ : Profile G)) (t := tsupport f \ interior {u | χ u = 1})
      (fun u m => ⟨subset_tsupport f fun e => m (by simpa [e] using (f.peak • χ).nonneg u),
      fun e => m (by simp [show χ u = 1 from interior_subset (s := {u | χ u = 1}) e, f.le_peak u])⟩)
        ((isClosed_tsupport f).sdiff isOpen_interior)).trans (Set.sdiff_subset_sdiff s one)) (Set.sdiff_subset.trans interior_subset)
  exact ⟨f ⊓ f.peak • χ, _, k, b, by ext u; simp; grind, fun u m => a (subset_tsupport χ fun e => m (by simp [e])), c, v⟩

theorem Star.Moves.coprime {s : Star F W} {V V'} (m : s.Moves X f V 0 V') (a : S.Fits W (simplex f)) (b : S.Fits W Φ)
    (d : ∀ u a, (u, a) ∈ simplex f → u ∉ Φ.supp) (y) : W.space ⊓ V y ≤ s.ties ⊔ W.space ⊓ V' y ⊔ W.K (X.pt y) Φ := by
  have e : W.K (X.pt y) (simplex f) ⊔ W.K (X.pt y) Φ = W.space := eq_of_le_of_rk_le (by simp) <| by
    have := rk_sup_add_inf (W.K (X.pt y) (simplex f)) (W.K (X.pt y) Φ)
    rw [← W.K_sup, S.rk_K a, S.rk_K b, S.rk_K (a.sup b), area_sup (Cell.disjoint_def.2 fun u a m k => d u a m (mem_supp k))] at this
    linarith [W.rk_space]
  have i (ψ) := On.indep (W.on_K (X.pt y) ψ) (m.on y) s.apart
  nth_rw 1 [← e, (i _).sup_inf (i _)]
  exact sup_le_sup (by simpa [W.K_zero] using m.le y) inf_le_left

variable (X) in
structure Star.Cuts (s : Star F W) (V : J → X.Y → Ω.Sub Unit) (tile : Finset J) (β Φ : Cell G) : Prop where
  inside (y) : ∀ j ∈ tile, W.K (X.pt y) β ⊓ V j y ≤ below s.ties (W.space ⊓ V · y) j
  outside (y) : ∀ j ∉ tile, W.space ⊓ V j y ≤ below s.ties (W.space ⊓ V · y) j ⊔ W.K (X.pt y) Φ

def tile (N : ℕ) {n} (t : Fin n) : Finset (Fin (N + 1) ×ₗ WithTop (Fin n)) := {j | (ofLex j).1 ≠ 0 ∧ (ofLex j).2 = t}

theorem exists_cuts {N n : ℕ} {b₀ ε : ℝ} {h₀ k₀ : Profile G} {b : Fin n → ℝ} {p h k : Fin n → Profile G} {Φ : Fin n → Cell G} (main : IsWeightedIdealBetween W X 𝓖 ε b₀ h₀ k₀)
    (v : ∀ t, IsWeightedIdealBetween W X 𝓖 ε (b t) (h t) (k t)) (deep : S.Fits W (simplex (N • h₀))) (core : ∀ t, Φ t ≤ simplex (N • h₀)) (l : ∀ t, k₀ ≤ p t + h t)
    (f : ∀ t, S.Fits W (simplex (p t + h t))) (f' : ∀ t, S.Fits W (simplex (k t))) (dk : ∀ t u a, (u, a) ∈ simplex (k t) → u ∉ (Φ t).supp)
    (dp : ∀ s t, s ≠ t → ∀ u a, (u, a) ∈ simplex (p s) → u ∉ (Φ t).supp) (e : 0 ≤ ε) {Z : Set Site} (z : Z.Countable) :
    ∃ (s : Star F W) (V : _), Disjoint Z s.sites ∧ s.size ≤ N * b₀ + ∑ t, b t ∧ (∀ t, s.Cuts X V (tile N t) (simplex (p t)) (Φ t)) ∧
      (∀ j, s.Has X 𝓖 ((N + n : ℕ) * ε) (V j)) ∧ ∃ j, V j = s.top X := by
  obtain ⟨s, V, d, size, has, top, H⟩ := exists_monomials (b := Sum.elim (fun _ : ℕ => b₀) b) (h := Sum.elim (fun _ => h₀) h) (k := Sum.elim (fun _ => k₀) k)
    (Sum.forall.2 ⟨fun _ => main, v⟩) ((range N).disjSum univ) e z
  rw [card_disjSum, card_range, card_fin] at has
  let U (i : ℕ) (o : Finset (Fin n)) := (Ico i N).disjSum o
  replace H (u v f g A B) (a : (range N).disjSum univ ∩ (u \ v) = A) (b : (range N).disjSum univ ∩ (v \ u) = B) := a ▸ b ▸ H u v f g
  have down (i : Fin N) (t) := H (U (i + 1) {t}) (U i ∅) (p t) 0 {.inr t} {.inl i} (by ext (a | a) <;> simp [U]; omega)
    (by ext (a | a) <;> simp [U]; omega) (by simpa using f t) (by simpa using l t)
  have cut (i t) := H (U i ∅) (U i {t}) (k t) 0 ∅ {.inr t} (by ext (a | a) <;> simp +contextual [U]) (by ext (a | a) <;> simp +contextual [U])
    (by simpa using f' t) (by simp)
  have last (o) := H (U 0 o) (U N o) 0 (N • h₀) ((range N).disjSum ∅) ∅ (by ext (a | a) <;> simp [U]) (by ext (a | a) <;> simp [U]) (by simpa) (by simp)
  refine ⟨s, fun j => V (U (ofLex j).1 (Option.toFinset (ofLex j).2)), d, by simpa using size, fun t => ⟨fun y => ?_, fun y => ?_⟩, fun _ => has _,
    toLex (.last N, ⊤), top ▸ congrArg V (show U N ∅ = ∅ by simp [U])⟩ <;>
    simp only [Lex.forall, Prod.forall, tile, mem_filter_univ, ofLex_toLex]
  · rintro i _ ⟨z, rfl⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 z
    refine le_trans ?_ (le_below _ (i := toLex (i.castSucc, ⊤)) (.left _ _ i.castSucc_lt_succ))
    exact ((down i t).le y).trans_eq (by rw [simplex_zero, W.K_zero]; rfl)
  · intro i o z
    cases i using Fin.cases with
    | zero =>
      have := (last (Option.toFinset o)).le y
      rw [simplex_zero, W.K_zero] at this
      exact this.trans (sup_le_sup le_sup_left (inf_le_left.trans (W.K_anti _ (core t))))
    | succ i => cases o with
      | top =>
        refine ((cut _ t).coprime (f' t) (deep.mono (core t)) (dk t) y).trans (sup_le_sup_right ?_ _)
        exact (le_below _ (i := toLex (i.succ, (t : WithTop (Fin n)))) (Prod.Lex.right _ (WithTop.coe_lt_top t))).trans' (by rfl)
      | coe r =>
        refine ((down i r).coprime ((f r).mono (simplex_mono fun u => by simp)) (deep.mono (core t)) (dp r t (by simpa using z)) y).trans (sup_le_sup_right ?_ _)
        exact (le_below _ (i := toLex (i.castSucc, ⊤)) (Prod.Lex.left _ _ i.castSucc_lt_succ)).trans' (by rfl)

theorem Setup.exists_flag (H : ∀ θ > 0, X.Chow θ) (θ₀ : 0 < θ) :
    ∃ C > 1, ∃ c > 0, ∀ w > 0, ∀ W ∈ F.frames, W.width = (fun _ => C * w) → ∀ good : Cell G → Prop,
    (∀ᶠ α in G.thin, good α) → good 0 → ∃ (n : ℕ) (Φ β : Fin n → Cell G) (u : Fin n → G) (J : Type) (_ : Fintype J) (_ : LinearOrder J) (tile : Fin n → Finset J),
      Pairwise (fun s t => Disjoint (tile s) (tile t)) ∧ w ^ (2 * G.m) * c ≤ ∑ t, (Φ t).area ∧
      (∀ t, 0 < (Φ t).area ∧ S.Fits W (Φ t) ∧ S.Fits W (β t) ∧ good ((β t).about (u t)⁻¹)) ∧ ∀ ε > 0, ∃ 𝓖, X.Likely θ 𝓖 ∧
        ∀ Z : Set Site, Z.Countable → ∃ (s : Star F W) (V : _), Disjoint Z s.sites ∧ s.size + w ≤ C * w ∧ (∀ t, s.Cuts X V (tile t) (β t) (Φ t)) ∧
          (∀ j, s.Has X 𝓖 ε (V j)) ∧ ∃ j, V j = s.top X := by
  obtain ⟨g, sg, one⟩ := exists_bump isCompact_singleton isOpen_interior (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 S.nhd_mem))
  replace one : g 1 = 1 := interior_subset (s := {u | g u = 1}) (one rfl)
  have a₀ : 0 < (simplex g).area := area_pos.2 (Cell.ne_zero.2 ⟨1, fun _ => 1 / 3, by norm_num [one]⟩)
  obtain ⟨f, sf, b₀, nonneg, main⟩ := (H _ (half_pos θ₀)).exists_majority_profile isOpen_interior sg interior_subset
  have g₀ := mul_nonneg S.bound_pos.le ((g.nonneg 1).trans (g.le_peak 1))
  refine ⟨b₀ + 2 + S.bound * g.peak, by linarith, (simplex g).area / 3, by positivity, fun w w₀ W m width good thin zero => ?_⟩
  obtain ⟨O, o, δ, d₀, thin⟩ := Cell.eventually_thin.1 thin
  have area : (simplex (w • g)).area = w ^ (2 * G.m) * (simplex g).area := by
    rw [show simplex (w • g) = w • simplex g by ext; simp [w₀, w₀.le, Width.Pos, ← add_div, div_lt_iff₀']]; simp [w₀.le]
  have deep := fits_simplex (F.subset m) w₀ (sg.trans interior_subset) (by rw [width, Width.least_const]; gcongr; linarith)
  obtain ⟨n, Φ, U, u, total, apart, core⟩ := exists_cores (ψ := simplex (w • g)) (by rw [area]; positivity) o
  choose pos le op sub near using core
  obtain ⟨τ, τ₀, rare⟩ := exists_pos_mul_lt (half_pos θ₀) n
  choose p h k b sum sp sk v using fun t => (H τ τ₀).exists_cut sf (op t) (sub t)
  obtain ⟨σ, s₀ : 0 < σ, s₁, s₂, s₃, s₄⟩ := (eventually_mem_nhdsWithin.and <| (eventually_mul_le (∑ t, b t) w₀).and <| (eventually_mul_le f.peak d₀).and <|
    (eventually_mul_le (S.bound * f.peak) W.width_pos.least).and <| eventually_all.2 fun t => eventually_mul_le (S.bound * (k t).peak) W.width_pos.least).exists
  obtain ⟨N, big⟩ := exists_nat_gt (w / σ)
  have N₀ := (div_pos w₀ s₀).trans big
  have e : N • (w / N) • g = w • g := by ext u; simp [w₀.le, (div_pos w₀ N₀).le]; field_simp
  replace sum (t) : σ • p t + σ • h t = σ • f := by ext u; simp [← sum t, mul_add]
  have small (t) : simplex (σ • p t) ≤ simplex (σ • f) := simplex_mono (sum t ▸ fun u => le_add_of_nonneg_right (Divisor.nonneg ..))
  have fits := fits_simplex (F.subset m) s₀ (sf.trans interior_subset) s₃
  refine ⟨n, Φ, fun t => simplex (σ • p t), u, _, inferInstance, inferInstance, tile N, fun s t n => by simp +contextual [tile, disjoint_filter, n],
    by linarith, fun t => ⟨pos t, deep.mono (le t), fits.mono (small t), ?_⟩, fun ε e₁ => ?_⟩
  · obtain z | z := eq_or_ne ((simplex (σ • p t)).about (u t)⁻¹) 0
    · exact z ▸ zero
    refine thin _ z (fun x m => ?_) fun i => by grw [Cell.peak_about, Cell.peak_mono (small t) i, peak_simplex s₀, mul_comm, s₂]
    simpa using near t _ (closure_mono (s := {x | ∃ a, (x, a) ∈ simplex (σ • p t)}) (fun x ⟨a, m⟩ => sp t (ne_zero_of_mem m)) ((supp_about_eq ..).le m))
  obtain ⟨ε, e₀, rfl⟩ : ∃ a > 0, (N + n : ℕ) * a = ε := have p : (0 : ℝ) < (N + n : ℕ) := (by push_cast; positivity); ⟨_, div_pos e₁ p, mul_div_cancel₀ _ p.ne'⟩
  obtain ⟨𝓖, likely, main⟩ := main W m _ (div_pos w₀ N₀) ε e₀
  choose 𝓗 each v using fun t => v t W m σ s₀ ε e₀
  refine ⟨_, X.likely_mono (X.likely_finsetInf likely each univ) (by rw [card_fin]; linarith), fun Z z => ?_⟩
  obtain ⟨s, V, d, size, r⟩ := exists_cuts (N := N) (p := (σ • p ·)) (Φ := Φ) (𝓖 := 𝓖 ⊓ univ.inf 𝓗) (main.mono inf_le_left)
    (fun t => (v t).mono (inf_le_of_right_le (inf_le (mem_univ t)))) (e ▸ deep) (e ▸ le)
    (fun t => sum t ▸ fun u => by simp only [Divisor.smul_apply]; grw [(div_le_comm₀ s₀ N₀).1 big.le]; simp) (fun t => sum t ▸ fits)
    (fun t => fits_simplex (F.subset m) s₀ (fun _ m => interior_subset (sk t m).1) (s₄ t)) (fun t u a m => (sk t (subset_tsupport _ (ne_zero_of_mem m))).2)
    (fun s t n u a m k => Set.disjoint_left.1 (apart n) (sp s (ne_zero_of_mem m)) (sub t k)) e₀.le z
  rw [← mul_assoc, mul_div_cancel₀ _ N₀.ne', ← mul_sum] at size
  exact ⟨s, V, d, by linarith [mul_nonneg g₀ w₀.le], r⟩

end SteinbergForms.HodgeMetricFramesVote
