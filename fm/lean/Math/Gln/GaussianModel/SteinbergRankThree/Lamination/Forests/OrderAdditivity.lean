import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ : Type} {A B C ψ φ χ : Profile 𝔾} {l : List (Set Gt)}

theorem Forest.cost_forest_order_bound_of_cover (F : Forest V) {v x} (e : F.up v = .inr x) (a : ∀ A ∈ l, MeasurableSet A ∧ Sparse graphSpread A)
    (b : ∀ u, C u ≠ 0 → ∃ A ∈ l, u ∈ A) {c : κ → Profile 𝔾} (h : ∀ k, c k = C ∨ c k = 0) : F.EdgeWidthBoundCost v (c ·) (l.length * C.peak) := by
  obtain ⟨f, m, inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Gt
  replace m := (measurable_embeddingReal _).comp m; replace inj := (measurableEmbedding_embeddingReal _).injective.comp inj
  generalize embeddingReal _ ∘ f = f at m inj
  let key u := toLex (C u, f u)
  have mul (δ γ g) : F.addr v δ g * shift x.1 x.1 γ = F.addr v (δ * γ) g := by simp [addr, e, shift, mul_assoc]
  have base (δ) : F.base v δ = fun _ => unitMat δ • x.2 := by unfold base; rw [e]; rfl
  refine ⟨{u | C u ≠ 0 ∧ ∀ γ : Dˣ, unitMat γ • x.2 = x.2 → key (u * shift x.1 x.1 γ) ≤ key u}, _, _, C.peak_nonneg, ⟨Measurable.setOf ?_,
    C.hasCompactSupport.closure_of_subset fun _ h => subset_tsupport _ h.1, ⟨l, rfl, a, fun u h => b u h.1⟩, fun g δ s ε t n => ?_⟩, rfl,
    fun k u => by rcases h k with h | h <;> simp [h, C.le_peak], fun k δ g p => ?_⟩
  · have := C.continuous.measurable; simp only [key, Prod.Lex.toLex_le_toLex]; fun_prop
  · refine ⟨gap (unitMat δ • x.2) (unitMat ε • x.2), pos_iff_ne_zero.2 (mt gap_eq_zero.1 fun h => n ?_), by simp [base]⟩
    obtain ⟨A, o, b⟩ := b _ s.1
    have s := s.2 (δ⁻¹ * ε) (by simp [mul_smul, ← h]); have t := t.2 (ε⁻¹ * δ) (by simp [mul_smul, h])
    rw [mul, mul_inv_cancel_left] at s t
    have : F.addr v ε g ∈ A := inj (congrArg (fun p => (ofLex p).2) (t.antisymm s)) ▸ b
    exact (a A o).2.subsingleton _ _ x.2 (unitMat ε • x.2) ⟨b, by simp [gap_eq_zero.2 h]⟩ ⟨this, by simp [gap_eq_zero.2]⟩
  obtain h := (h k).resolve_right fun h => by simp [h] at p
  simp only [h] at p ⊢
  obtain ⟨R, r⟩ := exists_region x.2
  obtain ⟨γ, ⟨a, b⟩, max⟩ := Set.exists_max_image {γ : Dˣ | unitMat γ • x.2 = x.2 ∧ key (F.addr v δ g) ≤ key (F.addr v (δ * γ) g)} (fun γ => key (F.addr v (δ * γ) g))
    ((finite_units (C.hasCompactSupport.image (f := fun u : Gt => (toGt δ)⁻¹ * G.toGt (g v) * u * (G.toGt x.1)⁻¹) (by fun_prop)) R).subset fun γ ⟨a, b⟩ =>
      ⟨⟨_, subset_tsupport _ (p.trans_le (Prod.Lex.monotone_fst _ _ b)).ne', by simp [addr, e, shift, mul_assoc]⟩, _, r, by rwa [a]⟩) ⟨1, by simp⟩
  have c : C _ ≤ C _ := Prod.Lex.monotone_fst _ _ b
  refine ⟨δ * γ, by simp [base, mul_smul, a], ⟨(p.trans_le c).ne', fun ε k => ?_⟩, c⟩
  rw [mul, mul_assoc]; exact (le_total ..).elim id fun l => max _ ⟨by rw [map_mul, mul_smul, k, a], b.trans l⟩

theorem Forest.cost_forest_order_bound_peak (F : Forest V) (s : Sparse graphSpread (support ψ)) {c : κ → Profile 𝔾} (l : ∀ k, c k ≤ ψ) (v) : F.EdgeWidthBoundCost v (c ·) ψ.peak :=
  F.cost_forest_order_bound_of_sparse ψ.continuous.measurable ψ.hasCompactSupport s ψ.peak_nonneg ψ.le_peak l v

theorem Forest.Fits.le_iSup_edge [Fintype V] [DecidableEq V] [Fintype κ] [Nonempty κ] {F : Forest V} {T : DisjointFramings K V} {e : κ → V} {ψ : κ → Profile 𝔾}
    (h : F.Fits T fun k v => (Pi.single (e k) (ψ k) : V → Profile 𝔾) v) {Y}
    (l : ∀ ε > 0, ∃ N, Y ≤ T.source.sub N ∧ ∀ s ∈ N, F.Locally T.label.toCuts (fun k => Pi.single (e k) ((ψ k).lower ε)) s) :
    Y ≤ ⨆ k, F.edge T (e k) (ψ k) :=
  have := ‹Nonempty κ›.map e
  (h.le_iSup fun ε p => (l ε p).imp fun _ h => ⟨h.1, fun s m => (h.2 s m).mono fun u k => ⟨k, fun v => by by_cases h : v = e k <;> simp [h]⟩⟩).trans
    (iSup_mono fun k => iInf_le_of_le (e k) (by simp))

namespace DisjointFramings

theorem mul_le (T : DisjointFramings K (Fin 2)) (a : ∀ A ∈ l, MeasurableSet A ∧ Sparse graphSpread A) (b : ∀ u, C u ≠ 0 → ∃ A ∈ l, u ∈ A)
    (c : Sparse graphSpread (support ψ)) (v : graphCostWidth * (l.length * C.peak + ψ.peak) < (T 0).w) (w : graphCostWidth * ψ.peak < (T 1).w) (x)
    (h : ∀ u v, A u < C u → 0 < ψ v → C u - A u + ψ v ≤ B (v * u)) :
    (T 0).frame.K x A ⊓ (T 1).frame.K x B ≤ (T 0).frame.D (T 1).frame ψ ⊔ (T 0).frame.K x C ⊓ (T 1).frame.space := by
  obtain ⟨g₀, z₀, rfl⟩ := exists_place x
  let F := Forest.star (0 : Fin 2) (g₀, z₀)
  let E : Forest (Fin 2) := ⟨fun _ => .inr (g₀, z₀), 0, by simp⟩
  refine (Forest.Fits.le_iSup_edge (F := F) (T := T) (e := id) (ψ := ![C, ψ]) ⟨![l.length * C.peak, ψ.peak], Fin.forall_fin_two.2
    ⟨⟨F.cost_forest_order_bound_of_cover rfl a b (by simp), by simpa [Forest.load, F, sum_filter]⟩, F.cost_forest_order_bound_peak c (by simp [Divisor.le_def]) _,
      by simpa [Forest.load, F, sum_filter]⟩⟩ fun ε p => ⟨E.ker _ 0 A ⊓ E.ker _ 1 B, ?_, fun s ⟨sA, sB⟩ => .of_single fun S δ β Z m pos le => ?_⟩).trans
    (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_of_le_right (le_inf inf_le_right (inf_le_of_left_le (T.space_eq.trans_le (iInf_le _ 1)))),
      le_sup_of_le_left inf_le_right⟩))
  · rw [T.source.sub_inf, E.sub_ker_inr T rfl, E.sub_ker_inr T rfl, Forest.edge, Forest.edge, ← inf_inf_distrib_left, T.space_eq]
    exact le_inf (le_iInf (Fin.forall_fin_two.2 ⟨inf_le_of_left_le ((T 0).frame.K_le ..), inf_le_of_right_le ((T 1).frame.K_le ..)⟩)) le_rfl
  simp only [Fin.forall_fin_two, id, Matrix.cons_val, Divisor.lower_apply, max_eq_left p.le, le_max_iff] at pos le
  simp only [pos.1.2.not_ge, pos.2.2.not_ge, or_false] at le
  refine Cuts.only_mem_of_fibres m (fun g => ⌊(A (F.addr 0 (δ 0) g) ⊓ C.peak) / ε⌋₊)
    ((((A.continuous.measurable.comp (F.measurable_addr ..)).min measurable_const).div_const ε).nat_floor)
    ((Set.finite_le_nat ⌊C.peak / ε⌋₊).subset (Set.range_subset_iff.2 fun _ => Nat.floor_mono (by gcongr; simp))) fun Y y m g₁ _ e => ?_
  generalize ⌊(A (F.addr 0 (δ 0) g₁) ⊓ C.peak) / ε⌋₊ = n at e
  simp only [Nat.floor_eq_iff (div_nonneg (le_min (A.nonneg _) C.peak_nonneg) p.le), le_div_iff₀ p, div_lt_iff₀ p, le_min_iff, min_lt_iff] at e
  have van : T.label.Vanishes (fun _ => F.dist 0 (δ 0)) _ _ := E.vanishes_of_mem sA (δ := δ 0) m fun g o => (e g o).1.1
  obtain q | q := le_total (β 0) (n * ε)
  · exact Cuts.Vanishes.mem pos.1.1 (van.anti (fun _ _ => gap_le_one ..) q)
  obtain ⟨τ, a, b⟩ := van
  obtain ⟨τ, a, b⟩ := b.sub_along (v := 1) a ((Cuts.isWeight_gaps ..).power (.expo _)) (fun _ _ _ _ => rfl)
    (E.exists_isGraph 1 (δ 1 * δ 0)).choose_spec.isFn (β 0 + β 1 - n * ε)
  rw [Forest.mem_ker.1 sB _ _ Y m fun g o => ?_, sub_zero] at b
  · refine AddSubmonoid.subset_closure ⟨univ, by simp [subset_iff, pos], univ_nonempty, τ, a, b.mono fun _ => ?_⟩
    filter_upwards [eventually_exponent_eq_add_sub (s := n * ε) (t := β 0 + β 1) (by positivity) (by linarith [pos.2.2])] with i e g _ z _
    rw [Fin.sum_univ_two, e, pow_add, univ_fin2, sup_insert, sup_singleton]
    gcongr _ * (?_ ^ _ * ?_ ^ _); exact le_sup_left
    simpa [Forest.dist, Forest.base, E, F, mul_smul] using gap_triangle (E.base 1 (δ 1 * δ 0) z) (F.base 1 (δ 1) z) (z 1)
  obtain ⟨⟨a, b⟩, -, c⟩ := And.intro (le g (y o)) (e g o)
  have c := c.resolve_right (by linarith [C.le_peak (F.addr 0 (δ 0) g)])
  rw [show E.addr 1 (δ 1 * δ 0) g = F.addr 1 (δ 1) g * F.addr 0 (δ 0) g by simp [Forest.addr, E, F, shift, mul_assoc]]
  exact le_trans (by linarith) (h _ _ (by linarith) (by linarith [pos.2.2]))

theorem triangle (T : DisjointFramings K (Fin 3)) (a : Sparse graphSpread (support ψ)) (b : Sparse graphSpread (support φ))
    (w : ∀ v, graphCostWidth * ![ψ.peak, ψ.peak + φ.peak, φ.peak] v < (T v).w) (h : ∀ u v, 0 < ψ u → 0 < φ v → ψ u + φ v ≤ χ (v * u)) :
    T.source.space ⊓ (T 0).frame.D (T 2).frame χ ≤ T.source.space ⊓ (T 0).frame.D (T 1).frame ψ ⊔ T.source.space ⊓ (T 1).frame.D (T 2).frame φ := by
  obtain ⟨z⟩ := Leaf.nonempty (P := Hs)
  let F : Forest (Fin 3) := ⟨![.inr (1, z), .inl 0, .inl 1], Fin.val, by intro u v; fin_cases v <;> simp <;> grind⟩
  let E := Forest.star (0 : Fin 3) (1, z)
  refine (Forest.Fits.le_iSup_edge (F := F) (T := T) (e := ![1, 2]) (ψ := ![ψ, φ]) ⟨fun v => (![0, ψ, φ] v).peak, fun v =>
    ⟨F.cost_forest_order_bound_peak (by fin_cases v <;> first | assumption | simp [Sparse]) (by fin_cases v <;> simp [Divisor.le_def]) v, (w v).trans_le' (by
      fin_cases v <;> simp [Forest.load, F, sum_filter, Fin.sum_univ_three])⟩⟩ fun ε p => ⟨_, E.edge_le T p 2 χ, fun s k => .of_single fun S δ β Z m pos le => ?_⟩).trans
    (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))
  simp only [Fin.forall_fin_two, Matrix.cons_val, Divisor.lower_apply, max_eq_left p.le, le_max_iff] at pos le
  simp only [pos.1.2.not_ge, pos.2.2.not_ge, or_false] at le
  refine AddSubmonoid.subset_closure ⟨{1, 2}, by grind, by simp, (E.vanishes_of_mem k (δ := δ 2 * δ 1) m fun g o => ?_).mono fun _ z => ?_⟩
  · obtain ⟨a, b⟩ := le g o
    rw [show E.addr 2 (δ 2 * δ 1) g = F.addr 2 (δ 2) g * F.addr 1 (δ 1) g by simp [Forest.addr, E, F, shift, mul_assoc], sum_pair (by decide),
      Divisor.lower_apply, max_eq_left p.le]
    grw [← le_max_left, ← h] <;> linarith [pos.1.2, pos.2.2]
  · simpa [Forest.dist, Forest.base, E, F, mul_smul] using gap_triangle (E.base 2 (δ 2 * δ 1) z) (F.base 2 (δ 2) z) (z 2)

end DisjointFramings

end SteinbergRankThree.Lam
