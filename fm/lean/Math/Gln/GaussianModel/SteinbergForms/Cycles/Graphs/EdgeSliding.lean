import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.LayerInequalities
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.DistributiveLattice
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.IdentityTheorem

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset

noncomputable section

section

variable {G : DimGroup} {V : Type} (g : V → G) (a b : V) {ψ φ : Cell G}

def back (ψ : Cell G) : Cell G := (g b • ψ).about (g a)⁻¹

@[simp] theorem peak_back : (back g a b ψ).peak = ψ.peak := Move.peak ..

variable {g a b}

theorem mem_back {u t} : (u, t) ∈ back g a b ψ ↔ ((g b)⁻¹ * u * g a, t) ∈ ψ := by simp [back, mul_assoc]

theorem back_mono (l : ψ ≤ φ) : back g a b ψ ≤ back g a b φ := fun _ m => mem_back.2 (l (mem_back.1 m))

theorem back_margin {α c} (h : φ.Margin α ψ) : (back g b c φ).Margin (back g a b α) (back g a c ψ) := fun _ _ _ _ x y =>
  mem_back.2 (by simpa [mul_assoc] using h _ _ _ _ (mem_back.1 x) (mem_back.1 y))

def Surrounds (α β ψ A C : Cell G) : Prop := ∀ u c v a w b, (u, c) ∈ C - A → (v, a) ∈ α → (w, b) ∈ β → (w * u * v⁻¹, c + a + b) ∈ ψ

theorem Surrounds.back {α β A C : Cell G} {c d} (h : Surrounds α β ψ A C) :
    Surrounds (back g a b α) (back g c d β) (back g b d ψ) (back g a c A) (back g a c C) := fun _ _ _ _ _ _ ⟨p, t, q, n, m⟩ x y =>
  mem_back.2 (by simpa [mul_assoc] using h _ _ _ _ _ _ (Cell.mem_sub.2 ⟨p, t, q, mt mem_back.2 n, mem_back.1 m⟩) (mem_back.1 x) (mem_back.1 y))

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type} {α β ψ φ A C : Cell 𝔾}

theorem exists_family {b U} {T : V → Frame K 𝔾 Point} (h : (Frames.mk (frames K) b U).IsFamily T) :
    ∃ (A : DisjointFramings K V) (g : V → 𝔾), (fun v => (A v).frame.translate (g v)) = T := by
  choose A g e using h.mem
  obtain rfl := funext e
  exact ⟨⟨A, h.sites⟩, g, rfl⟩

variable (K) in
theorem eventually_small : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ {c ψ}, (Frames.mk (frames K) c U).Small ψ → ∀ {V : Type} (g : V → 𝔾) a b,
    Sparse graphSpread (back g a b ψ).supp := by
  obtain ⟨N, n, sp⟩ := (eventually_sparse graphSpread).exists_mem_of_smallSets
  filter_upwards [eventually_smallSets_subset.2 (inter_mem n (inv_mem_nhds_one _ n))] with U l c ψ ⟨x, y, h⟩ V g a b
  obtain ⟨x, y, h⟩ : ∃ x y : Gd, ∀ u : Gd, u ∈ ψ.supp → x * u * y ∈ N := h.elim (fun h => ⟨x, y, fun u m => (l (h u m)).1⟩) fun h =>
    ⟨y⁻¹, x⁻¹, fun u m => by convert Set.mem_inv.1 (l (h u m)).2 using 1; group⟩
  exact ((sp.translate x y).translate (g b)⁻¹ (g a)).mono le_rfl fun u m => h _ (Move.supp _ _ m)

variable [Fintype V]

variable [DecidableEq V]

section

variable {L : Cuts K (V → Hs₂) (V → LeafGroup)} {a b c d : V}

omit [DecidableEq V] in
theorem ker_le_path (h : φ.Margin α ψ) {η} (o : 0 < η) : Edge.ker ⟨.inl a, c⟩ L ψ ≤ jointKer L ![⟨.inl a, b⟩, ⟨.inl b, c⟩] (![α.lower η, φ] ·) :=
  fun _ m => mem_jointKer_two fun δ ε t u => (Edge.fine_ker m (ε * δ) (u + fun j => t j + max η 0)).mono fun Z k x y => by
    have := h _ _ _ _ y x.2
    rw [← Edge.addr_mul] at this
    exact Diag.boxIdeal_le_sup (Edge.dist_mul_le _ _ _ δ ε) (Cell.pos this) (fun j => by dsimp; linarith [le_max_left η 0]) (k this)

theorem ker_le_square (f : IsForest ![⟨.inl a, c⟩, ⟨.inl b, d⟩]) (h : Surrounds α β ψ A C) {η} (o : 0 < η) :
    Edge.ker ⟨.inl a, c⟩ L A ⊓ Edge.ker ⟨.inl b, d⟩ L ψ ≤ jointKer L ![⟨.inl a, c⟩, ⟨.inl a, b⟩, ⟨.inl c, d⟩] (![C.lower η, α, β] ·) := by
  refine fun s k => mem_jointKer.2 fun δ t Y y mem => only_mem_of_fine y ?_
  obtain ⟨E, grid⟩ := f.exists_grid L (δ 0) (δ 2 * δ 0 * (δ 1)⁻¹) (half_pos o) (A.peak ⊔ ψ.peak)
  filter_upwards [E.eventually_all.2 fun β _ => (Edge.fine_ker k.1 (δ 0) β.1).and (Edge.fine_ker k.2 (δ 2 * δ 0 * (δ 1)⁻¹) β.2)] with Z k sub
  replace mem := mem _ (sub Z.mem)
  refine grid _ _ (only_univ_cut Z.measurable s) fun γ m x x₀ y y₀ p q near nA nB _ => ?_
  suffices ∃ j, t 0 j ≤ x j ∨ t 0 j + (t 1 j + t 2 j) < x j + y j from this.imp fun j l => by
    obtain ⟨u, lt, l⟩ : ∃ u > t 1 j + t 2 j, t 0 j ≤ x j ∨ t 0 j + u < x j + y j :=
      l.elim (fun l => ⟨_, lt_add_one _, .inl l⟩) fun l => (exists_between (lt_sub_iff_add_lt'.2 l)).imp fun _ h => ⟨h.1, .inr (by linarith)⟩
    have i₁ := Edge.isIdeal (⟨.inl a, b⟩ : Edge V) (δ 1) j
    have i₂ := Edge.isIdeal (⟨.inl c, d⟩ : Edge V) (δ 2) j
    have i : IsIdeal fun z => Edge.dist ⟨.inl a, b⟩ (δ 1) j z ⊔ Edge.dist ⟨.inl c, d⟩ (δ 2) j z := by
      obtain ⟨⟨𝕜, ω, p, n, k⟩, 𝕜', ω', p', n', k'⟩ := And.intro i₁.2 i₂.2
      refine ⟨by simp, 𝕜 ⊔ 𝕜', ω * ω', fun z => mul_pos (p z) (p' z), (n.mono le_sup_left).mul (n'.mono le_sup_right), ?_⟩
      convert ((k.mono (le_sup_left (b := 𝕜'))).mul (n'.mono le_sup_right)).sup ((n.mono le_sup_left).mul (k'.mono le_sup_right)) using 2
      simp only [Pi.mul_apply, Pi.sup_apply, mul_max]; ring_nf
    refine (vanish_mul_le_sup (Edge.isIdeal ⟨.inl a, c⟩ (δ 0) j) i (fun z => ?_) (x₀ j) (y₀ j) l).trans (sup_le (le_iSup_of_le 0 (vanishTo_le_boxIdeal _ _ j))
      ((vanishTo_le_sup i₁ i₂ (fun _ => le_rfl) ((add_pos (Cell.pos (mem 1) j) (Cell.pos (mem 2) j)).trans lt).le lt).trans
        (sup_le (le_iSup_of_le 1 (vanishTo_le_boxIdeal _ _ j)) (le_iSup_of_le 2 (vanishTo_le_boxIdeal _ _ j)))))
    grw [Edge.dist_le_mul (.inl a) b d (δ 1), inv_mul_cancel_right, Edge.dist_mul_le (.inl a) c d]; exact (sup_left_comm ..).le
  by_contra! l
  have := h (Edge.addr ⟨.inl a, c⟩ (δ 0) Z.pt) ((t 0 · + η) - γ.1) _ _ _ _ ⟨fun j => by dsimp; linarith [l j, near j], γ.1, p,
    fun h => nA (le_sup_of_le_left (Cell.le_peak h)) ((k γ m).1 h), by simpa [o.le] using (mem 0).2⟩ (mem 1) (mem 2)
  replace := Cell.mem_of_le this q fun j => by dsimp; linarith [l j, near j]
  replace : (Edge.addr ⟨.inl b, d⟩ (δ 2 * δ 0 * (δ 1)⁻¹) Z.pt, γ.2) ∈ ψ := by convert this using 2; simp [Edge.addr, shift, mul_assoc]
  exact nB (le_sup_of_le_right (Cell.le_peak this)) ((k γ m).2 this)

end

section

variable (T : DisjointFramings K V) (g : V → 𝔾)

theorem joint_eq : (Frame.joint fun v => (T v).frame.translate (g v)) = T.source.space := by rw [T.space_eq, ← inf_univ_eq_iInf]; ext; simp

theorem ofEdge_back {a b} (n : a ≠ b) (ψ) :
    T.ofEdge ⟨.inl a, b⟩ (back g a b ψ) = T.source.space ⊓ ((T a).frame.translate (g a)).D ((T b).frame.translate (g b)) ψ := by
  rw [Frame.D_translate]; exact T.sub_ker_graph n _

variable (F : Forest 𝔾 V E)

abbrev edges (k : E) : Edge V := ⟨.inl (F.src k), F.tip k⟩

omit [Fintype V] [DecidableEq V] in
theorem isForest_edges : IsForest (edges F) := ⟨F.injective, F.depth.imp fun _ h => by simpa⟩

omit [Fintype V] [DecidableEq V] in
theorem src_ne (k) : F.src k ≠ F.tip k := fun e => (isForest_edges F).ne k (congrArg _ e)

end

theorem le_of_lower {T : DisjointFramings K V} {e : E → Edge V} [Fintype E] {α : E → Cell 𝔾} (h : T.Fits e α) {X} {ψ : ℝ → E → Cell 𝔾}
    (eq : ∀ k, (∀ η, ψ η k = (α k).lower η) ∨ ∀ η, ψ η k = α k) (l : ∀ η > 0, X ≤ jointKer T.label.toCuts e (ψ η ·)) :
    T.source.sub X ≤ univ.sup fun k => T.ofEdge (e k) (α k) := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun η => univ.sup fun k => T.ofEdge (e k) (ψ η k)) (.finset_sup_nhds_apply fun k _ => ?_)
    (eventually_nhdsWithin_of_forall fun η o => (T.source.sub_mono (l η o)).trans ((h.sub_jointKer_of_le fun k => ?_).trans (sup_univ_eq_iSup _).ge))
  all_goals obtain e | e := eq k <;> simp only [e]
  exacts [(T.tendsto_sub_ker_lower (h.forest.ne k) _).mono_left nhdsWithin_le_nhds, tendsto_const_nhds, Cell.lower_le_self .., le_rfl]

variable (K) in
theorem eventually_fits : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {F : Forest 𝔾 V E}
    {T : DisjointFramings K V} {g : V → 𝔾}, (F.Wide ⟨frames K, b, U⟩ fun v => (T v).frame.translate (g v)) → T.Fits (edges F) fun k => back g (F.src k) (F.tip k) (F.cell k) := by
  filter_upwards [eventually_small K] with U sp
  filter_upwards [eventually_bound K] with b wide V E _ _ _ F T g h
  refine T.fits_of_sparse (isForest_edges F) (fun k => sp (h.small k) _ _ _) fun v j =>
    (wide _ (le_trans (le_of_eq (congrArg (b * ·) ?_)) (h.wide v j))).trans (half_lt_self ((T v).pos j))
  rw [Forest.load, Finset.sum_apply, sum_filter]; refine sum_congr rfl fun k _ => ?_
  have := src_ne F k; rw [peak_back]; simp only [Edge.deg, Sum.elim_inl]; split_ifs <;> simp_all

set_option maxHeartbeats 500000 in
variable (K) in
theorem eventually_slides : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (frames K) b U).Slides := by
  filter_upwards [eventually_small K, eventually_fits K] with U sp fits
  filter_upwards [eventually_bound K, eventually_ge_atTop 0, fits] with b wide b₀ fits
  replace wide (T : Framing K) {x j} (l : b * x ≤ rate * T.w j) := (wide T l).trans (half_lt_self (T.pos j))
  refine ⟨fun {V E κ κ' _ _ _ _ F T c c'} h l l' => ?_, fun {T α φ ψ} h x y w _ l => ?_, fun {T α β ψ A C} h x y z w _ l => ?_⟩
  · classical
    obtain ⟨T, g, rfl⟩ := exists_family h.1
    have e (c : E → Cell 𝔾) : F.monomial (fun v => (T v).frame.translate (g v)) c = T.source.space ⊓ ⨅ k, T.ofEdge (edges F k) (back g (F.src k) (F.tip k) (c k)) :=
      eq_of_forall_le_iff fun X => by rw [Forest.monomial, joint_eq]; simp +contextual only [ofEdge_back T g (src_ne F _), inf_univ_eq_iInf, le_inf_iff, le_iInf_iff,
        and_congr_right_iff, true_and, implies_true]
    simp only [e, sup_univ_eq_iSup]
    exact (fits h).iSup_inf_iSup_le (fun x k => back_mono (l x k)) fun x k => back_mono (l' x k)
  · obtain ⟨T, g, rfl⟩ := exists_family h
    have f : T.Fits ![⟨.inl 0, 1⟩, ⟨.inl 1, 2⟩] ![back g 0 1 α, back g 1 2 φ] := T.fits_of_sparse
      ⟨by simp [Injective, Fin.forall_fin_two], Fin.val, by simp [Fin.forall_fin_two]⟩ (Fin.forall_fin_two.2 ⟨sp x g 0 1, sp y g 1 2⟩) fun v j =>
        wide _ (le_trans (le_of_eq (congrArg (b * ·) (by fin_cases v <;> simp [Edge.deg, peak_back (G := 𝔾)]))) (w v j))
    refine le_trans (le_trans ?_ (ofEdge_back T g (a := 0) (b := 2) (by decide) ψ).ge) ((le_of_lower f (Fin.forall_fin_two.2 ⟨.inl fun _ => by rfl, .inr fun _ => by rfl⟩)
      fun η o => ker_le_path (back_margin l) o).trans (Finset.sup_le fun k _ => ?_))
    · refine le_inf (T.space_eq ▸ le_iInf fun v => ?_) inf_le_left
      fin_cases v; exacts [inf_le_of_left_le (inf_le_of_left_le inf_le_left), inf_le_right, inf_le_of_left_le (inf_le_of_left_le inf_le_right)]
    · fin_cases k
      exacts [le_sup_of_le_left ((ofEdge_back T g (by decide) α).trans_le inf_le_right), le_sup_of_le_right ((ofEdge_back T g (by decide) φ).trans_le inf_le_right)]
  · obtain ⟨T, g, rfl⟩ := exists_family h
    have f : T.Fits ![⟨.inl 0, 2⟩, ⟨.inl 0, 1⟩, ⟨.inl 2, 3⟩] ![back g 0 2 C, back g 0 1 α, back g 2 3 β] := T.fits_of_sparse
      ⟨by simp [Injective, Fin.forall_fin_succ], Fin.val, by simp [Fin.forall_fin_succ]⟩ (fun k => by fin_cases k; exacts [sp z g 0 2, sp x g 0 1, sp y g 2 3]) fun v j =>
        wide _ (le_trans (le_trans (le_of_eq (congrArg (b * ·) (show _ = ![α.peak + C.peak, α.peak, β.peak + C.peak, β.peak] v j by
          fin_cases v <;> simp [Edge.deg, peak_back (G := 𝔾), Fin.sum_univ_three, add_comm])))
            (mul_le_mul_of_nonneg_left (by fin_cases v <;> simp) b₀)) (w v j))
    refine le_trans ?_ ((le_of_lower f (fun k => by fin_cases k; exacts [.inl fun _ => rfl, .inr fun _ => rfl, .inr fun _ => rfl])
      fun η o => ker_le_square ⟨by simp [Injective, Fin.forall_fin_two], Fin.val, by simp [Fin.forall_fin_two]⟩
        (Surrounds.back (g := g) (a := 0) (b := 1) (c := 2) (d := 3) l) o).trans (Finset.sup_le fun k _ => ?_))
    · rw [T.source.sub_inf]; change _ ≤ T.ofEdge _ _ ⊓ T.ofEdge _ _
      rw [ofEdge_back T g (by decide), ofEdge_back T g (by decide), ← inf_inf_distrib_left]
      refine le_inf (T.space_eq ▸ le_iInf fun v => ?_) le_rfl
      fin_cases v
      exacts [fun _ m => m.1.1.1, fun _ m => m.2.1.1, fun _ m => m.1.1.2, fun _ m => m.2.1.2]
    · fin_cases k
      exacts [le_sup_of_le_right ((ofEdge_back T g (by decide) C).trans_le inf_le_right),
        le_sup_of_le_left (le_sup_of_le_left ((ofEdge_back T g (by decide) α).trans_le inf_le_right)),
        le_sup_of_le_left (le_sup_of_le_right ((ofEdge_back T g (by decide) β).trans_le inf_le_right))]

end

end SteinbergForms.Lam.Graphs
