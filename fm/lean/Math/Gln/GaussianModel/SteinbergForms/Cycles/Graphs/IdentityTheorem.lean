import Gln.GaussianModel.SteinbergForms.Lamination.Forests.DiagonalsAndKernels
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.JetsOnNets

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset

noncomputable section

section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [OpensMeasurableSpace H] {L : Cuts K P H} {s : L.Fun} {t : ℝ} {R : ℕ}

theorem eq_zero_of_taylor (e : L.only .univ s = s) (n : (region P R).Nonempty) (p : 0 < t)
    (h : ∀ z ∈ region P R, L.app (fun i => taylorPoly (expo t i) z) s = 0) : s = 0 := by
  classical
  obtain ⟨b, l⟩ := exists_le e
  refine Jets.eq_zero_of_bdd n.some_mem fun c => ?_
  obtain ⟨B, top⟩ := ((isMetric_stair (σ := σ) (P := P) b).1.eventually_le (R + 1) L.bounded).exists
  obtain ⟨ε, ε₀, small⟩ := exists_pos_pow_exponent_le_size (σ := σ) p (c - B)
  obtain ⟨S, sub, η, η₀, gain⟩ := Diag.exists_gain n one_pos ε₀
  obtain ⟨d, low⟩ := (IsCount.expo (σ := σ) t).size_le_pow η₀
  have := (Models.var (L := L) ()).le (s := fun _ => s) (τ := fun i g z => if z ∈ region P R then size c i else stair b i g z)
    (fun _ => (isMetric_stair b).1) (fun _ => l) <| by
    filter_upwards [S.eventually_all.2 fun z m => ((Models.var (L := L) ()).app (isOper_taylorPoly (.expo t) z)).null (s := fun _ => s) (h z (sub m))
      fun _ => stair b] with 𝕜 k
    filter_upwards [S.eventually_all.2 k, shadow_obeys 𝕜 L (fun _ : Unit => s) fun _ => stair b] with x k ⟨win, _, sec⟩ R' δ δ₀
    filter_upwards [S.eventually_all.2 fun z m => k z m R (B + d), sec () R', sec () (R + 1), top, small, low,
      (tendsto_exponent_atTop p).eventually_gt_atTop 0] with i k a b top small low pos z r
    refine le_mul_of_one_le_of_le (one_le_size.2 δ₀.le) ?_
    split_ifs with m; swap; exact a.2 z r
    grw [gain 𝕜 _ pos (size B i) (size_pos ..) _ ⟨b.1, fun z r => by simpa using (b.2 z r).trans (top _ (subset_closure (win i)) z r)⟩
      (fun x m y r => by grw [k x m y r, size_add, low]) z m, small, ← size_add, add_sub_cancel]
  exact this.bdd (.of_forall (by simp +contextual))

theorem taylor_eq_zero {θ : P → ℝ≥0} {x : P} {C} (o : ∀ z, θ z ≤ 1) (l : ∀ z, θ z ≤ C * ‖coord z - coord x‖₊) (m : s ∈ L.vanishTo θ t) :
    L.app (fun i => taylorPoly (expo t i) x) s = 0 := by
  obtain ⟨τ, w, b⟩ := m
  obtain ⟨R, a⟩ := exists_region x
  obtain ⟨c, k⟩ := (w.eventually_le R L.bounded).exists
  obtain ⟨r, p, d⟩ := exists_radius x
  refine Le.eq_zero (b.app (w.mul (isWeight_of_le_one fun _ z => pow_le_one' (o z) _)) (isOper_taylorPoly (.expo t) x)
    (.of_forall fun 𝕜 _ _ _ => ⟨R, k.mono fun i k g w f s z _ => ?_⟩))
  rw [taylorPoly_eq_zero_of_le (B := size c i * C ^ expo t i) s.1 p fun y q => ?_]; simp
  have y := disc_subset_region a d q
  grw [s.2 _ y]; dsimp only; grw [k g (subset_closure w) _ y, l, mul_pow, mul_assoc]

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type} {e : E → Edge V}

theorem dist_flip (a b : V) (δ) : Edge.dist ⟨.inl b, a⟩ δ⁻¹ = Edge.dist ⟨.inl a, b⟩ δ := funext₂ fun j z => by
  rw [Edge.dist, ← gap_smul (unitMat δ j), gap_comm]; simp [Edge.dist, Edge.base]

theorem exists_changeRoot {a b : E → V} (h : IsForest fun k => ⟨.inl (a k), b k⟩) (v) :
    ∃ e : E → Edge V, IsForest e ∧ ∀ k, (e k).tip ≠ v ∧ (e k = ⟨.inl (a k), b k⟩ ∨ e k = ⟨.inl (b k), a k⟩) := by
  classical
  obtain ⟨d, lt⟩ := h.depth
  induction v using (measure d).wf.induction with | _ v ih
  by_cases! n : ∀ k, b k ≠ v; exact ⟨_, h, fun k => ⟨n k, .inl rfl⟩⟩
  obtain ⟨k, rfl⟩ := n
  obtain ⟨e, ⟨inj, d', lt'⟩, r⟩ := ih (a k) (lt k _ rfl)
  have eq : (e k).tip = b k := by have := r k; grind
  have ne (x) (n : x ≠ k) : (e x).tip ≠ b k := eq ▸ inj.ne n
  refine ⟨update e k ⟨.inl (b k), a k⟩, ⟨fun x y => ?_, update (d' · + 1) (b k) 0, fun x u => ?_⟩, fun x => ?_⟩
  · have := @inj x y; grind
  · have := lt' x u; grind
  · grind

variable [Fintype V] [DecidableEq V] {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s : L.Fun} {R : ℕ} {β : Width}

omit [DecidableEq V] in
theorem mem_jointKer {L : Cuts K (V → Hs₂) (V → LeafGroup)} {e : E → Edge V} {ψ s} : s ∈ jointKer L e ψ ↔ ∀ (δ : E → D'ˣ) (t : E → Width) Z, MeasurableSet Z →
    (∀ g ∈ Z, ∀ k, ((e k).addr (δ k) g, t k) ∈ ψ k) → L.only Z s ∈ ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k) := by
  simp only [jointKer, Submodule.mem_iInf, Submodule.mem_comap]

omit [DecidableEq V] in
theorem ker_le_jointKer {α : E → Cell 𝔾} (k) : (e k).ker L (α k) ≤ jointKer L e (α ·) := fun _ m =>
  mem_jointKer.2 fun _ _ Z z h => Submodule.mem_iSup_of_mem k (Edge.mem_ker.1 m _ _ Z z (h · · k))

theorem isAxes_at (h : IsForest e) (start : ∀ k, ∃ a, (e k).start = .inl a) (δ : E → D'ˣ) (S v) : IsAxes (uncurry fun k => (e k).dist (δ k)) S (· v) := by
  choose a start using start
  have eq (k) : ⟨.inl (a k), (e k).tip⟩ = e k := by rw [← start]
  obtain ⟨f, forest, r⟩ := exists_changeRoot (a := a) (b := fun k => (e k).tip) (by simpa only [eq] using h) v
  have this (k) : ∃ ε, (f k).dist ε = (e k).dist (δ k) := (r k).2.elim (fun r => ⟨δ k, by rw [r, eq]⟩) fun r => ⟨(δ k)⁻¹, by rw [r, dist_flip, eq]⟩
  choose ε same using this
  simpa only [same] using forest.isAxes ε S (f := (· v)) fun k _ _ => update_of_ne (r k).1.symm ..

theorem eq_zero_of_boxes {v g δ} (e : L.only .univ s = s) (n : (region Hs₂ R).Nonempty) (p : β.Pos)
    (h : ∀ y ∈ region Hs₂ R, s ∈ L.boxIdeal (Edge.dist ⟨.inr (g, y), v⟩ δ) β) : s = 0 := by
  have o (γ : LocalGL₂) : IsOper fun (_ : σ) f (z : V → Hs₂) => f (update z v (γ • z v)) := (Diag.isFn_move v γ).isOper
  have := eq_zero_of_taylor (L := L) (s := L.app _ s) (by rw [only_app _ (o (unitMat δ)), e]) ⟨fun _ => n.some, mem_region_pi.2 fun _ => n.some_mem⟩
    (lt_min (p 0) (p 1)) fun z r => (iSup_le fun j s l => taylor_eq_zero (C := height (z v j)) (fun _ => gap_le_one ..) (fun y => ?_)
      (vanishTo_anti (by simp) (by fin_cases j <;> simp) l) : _ ≤ LinearMap.ker (L.app _)) (Diag.move_mem (h (z v) (mem_region_pi.1 r v)))
  · replace := congrArg (L.app fun _ f z => f (update z v ((unitMat δ)⁻¹ • z v))) this
    rw [← Module.End.mul_apply, ← Jets.app_comp (o _) (o _)] at this; simpa using this
  · grw [gap_le_height, ← nnnorm_coord_sub, ← nnnorm_neg, neg_sub]
    exact mul_le_mul_right (pi_nnnorm_le_iff.2 fun k => nnnorm_le_pi_nnnorm (coord y - coord z) ⟨v, j, k⟩) _

theorem full_box {e : Edge V} (h : e.start ≠ .inl e.tip) {δ t} (o : L.only .univ s = s) (m : s ∈ fullHull (L.boxIdeal (e.dist δ) t)) :
    s ∈ L.boxIdeal (e.dist δ) t :=
  ((Diag.isBox h δ).mem_iff o).2 ((Full.ker (L.app _)).mem (Eventually.mono m fun _ m => (Diag.isBox h δ).app_eq_zero m 0))

omit [DecidableEq V] in
theorem iSup_box [Fintype E] (δ : E → D'ˣ) (t : E → Width) :
    ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k) = ⨆ n ∈ univ, L.vanishTo (uncurry (fun k => (e k).dist (δ k)) n) (uncurry t n) := by
  simp [boxIdeal, iSup_prod]

theorem isClosed_boxes [Fintype E] (h : IsForest e) (δ : E → D'ˣ) (t : E → Width) : IsClosed ((⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k) : L.Sub) : Set L.Fun) :=
  iSup_box (L := L) (e := e) δ t ▸ (h.isAxes δ univ (f := fun _ => ()) (by simp)).isClosed _

theorem mem_of_boxes [Fintype E] (h : IsForest e) (start : ∀ k, ∃ a, (e k).start = .inl a) {δ : E → D'ˣ} {t : E → Width} {v g ε}
    (n : (region Hs₂ R).Nonempty) (p : β.Pos) (o : L.only .univ s = s) : letI I := ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)
    (∀ y ∈ region Hs₂ R, s ∈ fullHull (I ⊔ L.boxIdeal (Edge.dist ⟨.inr (g, y), v⟩ ε) β).topologicalClosure) → s ∈ I := by
  classical
  rw [iSup_box]; revert s
  refine (isAxes_at h start δ univ v).induction (p := fun S => ∀ {s}, L.only .univ s = s → (∀ y ∈ region Hs₂ R,
    s ∈ fullHull ((⨆ n ∈ S, L.vanishTo (uncurry (fun k => (e k).dist (δ k)) n) (uncurry t n)) ⊔
      L.boxIdeal (Edge.dist ⟨.inr (g, y), v⟩ ε) β).topologicalClosure) →
      s ∈ ⨆ n ∈ S, L.vanishTo (uncurry (fun k => (e k).dist (δ k)) n) (uncurry t n)) (fun {s} o k => ?_) fun x S Q _ A φ _ ax keep one ind ih s o k => ?_
  · have c (y) := (isClosed_boxes (L := L) (e := fun _ : Unit => ⟨.inr (g, y), v⟩) ⟨fun _ _ _ => rfl, 0, by simp⟩ (fun _ => ε) fun _ => β).submodule_topologicalClosure_eq
    simp only [iSup_const] at c
    rw [eq_zero_of_boxes (v := v) (g := g) (δ := ε) o n p fun y r => full_box (by simp) o (by simpa [c] using k y r)]; exact zero_mem _
  rw [Finset.iSup_insert] at k ⊢
  refine Submodule.mem_sup.2 ⟨_, ax.sub_along_mem o _, _, ih (by rw [ax.only_along, o]) fun y r => Eventually.mono (f := denominators K) (k y r) fun d m => ?_, sub_add_cancel ..⟩
  rw [← map_smul]
  refine map_mem_closure (f := A.along L φ _) (Jets.continuous_app (ax.isOper _)) m fun s m => ?_
  rw [SetLike.mem_coe, Submodule.mem_toAddSubmonoid, ← Submodule.mem_comap]
  refine (sup_le (sup_le (fun s l => ?_) (iSup₂_le fun n m s l => ?_)) (iSup_le fun j s l => ?_) : _ ≤ Submodule.comap _ _) m
  · rw [Submodule.mem_comap, ax.along_eq_zero l le_rfl]; exact zero_mem _
  · exact Submodule.mem_sup_left (mem_biSup n m (ax.along_mem_vanishTo l (one n m) (ind n m) _))
  · exact Submodule.mem_sup_right (vanishTo_le_boxIdeal _ _ j (ax.along_mem_vanishTo l (by simp) (fun z y => by simp [Edge.dist, Edge.base, keep]) _))

end

end SteinbergForms.Lam.Graphs
