import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.MonomialIdealKoszul
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.IdentityTheorem
import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootOperators
import Gln.GaussianModel.SteinbergForms.Minors.Nets.CoxRing

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes IsNet Line)
open Minors (spare canonicalPowerProduct₂ PiLine piPolar isMetric_spare)

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E κ : Type} [Fintype V] {w w' : V → Width}

abbrev bundle (w : V → Width) : Cocycle σ (V → Hs₂) (V → Γ) := .pi fun a => canonical (w a)

theorem bundle_add (a : 0 ≤ w) (b : 0 ≤ w') : (bundle (σ := σ) (w + w')).Same (bundle w * bundle w') := fun γ => by
  filter_upwards [eventually_all.2 fun v => canonical_add (σ := σ) (a v) (b v) (γ v)] with i e
  exact funext fun z => (prod_congr rfl fun v _ => congrFun (e v) (z v)).trans prod_mul_distrib

theorem canons_same (n) (u : ℝ) : ((canonicalPowerProduct₂ V n).1.cocycle (σ := σ) u).Same (bundle fun a j => n a j * u) := by
  simpa using Minors.Degrees.same (σ := σ) (canonicalPowerProduct₂ V n) u

theorem bundle_canons (a : 0 ≤ w) (n : V → Fin 2 → ℕ) {u : ℝ} (p : 0 ≤ u) :
    (bundle (σ := σ) (w + fun a j => n a j * u)).Same (bundle w * (canonicalPowerProduct₂ V n).1.cocycle u) :=
  (bundle_add a fun _ _ => mul_nonneg (by simp) p).trans (.mul (fun _ => by simp) (canons_same n u).symm)

theorem keeps_bundle (w : V → Width) : (bundle (σ := σ) w).Keeps (spare w) := .pi fun _ => keeps_metric _

variable [DecidableEq V]

theorem twist_eq {e : Edge V} {a} (h : e.start = .inl a) (p g z) : e.twist p z = (canonicalPowerProduct₂ V fun v j => e.deg v * (graphTwist * p j)).1.ω g z := by
  rw [Minors.canons_ω, Finset.prod_comm]
  refine prod_congr rfl fun j _ => ?_
  simp only [pow_mul _ (e.deg _), prod_pow]; simp only [Edge.deg, pow_add, prod_mul_distrib]; simp [Edge.ends, h]

variable [Fintype E] {e : E → Edge V} {α : E → Cell 𝔾}

variable (e α w) in
structure Roomy : Prop where
  forest : IsForest e
  start (k) : ∃ a, (e k).start = .inl a
  sparse (k) : Sparse graphSpread (α k).supp
  lt (v j) : unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * (α k).peak j < w v j

omit [Fintype V] in
theorem Roomy.pos (h : Roomy w e α) (v) : (w v).Pos := fun j =>
  (mul_nonneg (by simp) (sum_nonneg fun k _ => mul_nonneg (by simp) ((α k).peak_nonneg j))).trans_lt (h.lt v j)

omit [Fintype V] in
theorem Roomy.nonneg (h : Roomy w e α) : 0 ≤ w := (h.pos · |>.le)

theorem Roomy.exists_wide (h : Roomy w e α) : ∃ top > 0, ∃ p : E → Fin 2 → ℕ, (∀ k j, 0 < p k j) ∧ (∀ k j, (α k).peak j ≤ p k j * (top / 2)) ∧
    ∃ Θ, IsWide (piPolar V).ω Θ ∧ ∀ᶠ i : σ in σ.𝒰, ∀ g z, spare w i g z = Θ i g z * (∏ k, (e k).twist (p k) z ^ 1) ^ expo (5 * top) i := by
  obtain ⟨q, o, l⟩ := (eventually_all.2 fun v => eventually_all.2 fun j => (Continuous.tendsto' (f := fun q : ℝ =>
    unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * ((α k).peak j + q)) (by fun_prop) 0 _ (by simp)).eventually_lt_const (h.lt v j)).exists_gt
  obtain ⟨p, pos, x, y⟩ := exists_round _ (fun k => (α k).peak_nonneg) o
  let d := ∑ k, fun v j => (e k).deg v * (graphTwist * p k j)
  have lt (v j) : d v j * (5 * (2 * q)) < w v j := lt_of_le_of_lt (by
    simp only [d, unitThicknessEdgeWidthCost, Finset.sum_apply]; push_cast; rw [sum_mul, mul_sum]; refine sum_le_sum fun k _ => ?_
    grw [← y k j]; exact le_of_eq (by ring)) (l v j)
  refine ⟨2 * q, by positivity, p, pos, by simpa using x, spare (w - fun v j => d v j * (5 * (2 * q))), .pi fun v => isWide_metric fun j => sub_pos.2 (lt v j), ?_⟩
  filter_upwards [Minors.spare_eq (W := fun v j => d v j * (5 * (2 * q))) (fun _ _ => by dsimp; positivity) fun v j => (lt v j).le,
    Minors.canons_weight d (5 * (2 * q))] with i a b g z
  rw [a, mul_comm]; refine congrArg _ ((congrFun₂ b g z).symm.trans (congrArg (· ^ _) ?_))
  simp only [d, map_sum, AddSubmonoid.coe_finsetSum, Line.sum_ω, pow_one, twist_eq (h.start _).choose_spec _ g]

theorem localSum_single [DecidableEq E] (h : IsForest e) (L : Cuts K (V → Hs₂) (V → LeafGroup)) : localSum L e (fun k => Pi.single k (α k)) = jointKer L e (α ·) :=
  le_antisymm (fun s m => by
    simp only [jointKer, Submodule.mem_iInf, Submodule.mem_comap]
    exact fun δ t Z z l => only_mem_of_fine z ((m univ δ t).mono fun Y k o => by
      simpa using k fun k => ⟨k, mem_univ _, _, rfl, by simpa using l _ (o Y.mem) k⟩)) (h.jointKer_le α)

variable {f : σ → (V → LeafGroup) → (V → Hs₂) → Cl}

omit [DecidableEq V] in
theorem times_mem_box (h : IsTimes f) {L : Cuts K (V → Hs₂) (V → LeafGroup)} {e : Edge V} {δ t s} (m : s ∈ L.boxIdeal (e.dist δ) t) :
    L.times f s ∈ L.boxIdeal (e.dist δ) t :=
  (iSup_le fun j _ l => vanishTo_le_boxIdeal _ _ j (times_mem_vanishTo h (by simp) l) : _ ≤ (L.boxIdeal (e.dist δ) t).comap (L.times f)) m

omit [DecidableEq V] [Fintype E] in
theorem times_mem_localSum (h : IsTimes f) {L : Cuts K (V → Hs₂) (V → LeafGroup)} {c : κ → E → Cell 𝔾} {s} (m : s ∈ localSum L e c) :
    L.times f s ∈ localSum L e c := fun S δ t => (m S δ t).mono fun Z k o =>
  (only_times h Z.measurable s).symm ▸ map_mem_biSup _ (k o) fun k m _ l => mem_biSup k m (times_mem_box h l)

theorem times_mem_jointKer (h : IsTimes f) (k : IsForest e) {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s} :
    s ∈ jointKer L e (α ·) → L.times f s ∈ jointKer L e (α ·) := by
  classical
  rw [← localSum_single k]; exact times_mem_localSum h

variable (L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)) {l : ℕ} {q : Fin l → σ → (V → LeafGroup) → (V → Hs₂) → Cl} {u v : ℝ}

omit [DecidableEq V] [Fintype E] in
theorem lower_mono (ψ : E → Cell 𝔾) : Monotone fun ε => ⨅ k, (e k).ker L.toCuts ((ψ k).lower ε) := fun a b l =>
  iInf_mono fun k s m => Edge.mem_ker.2 fun δ t Z z o => Edge.mem_ker.1 m δ t Z z fun g m =>
    ⟨(o g m).1, Cell.mem_of_le (o g m).2 (fun j => add_pos_of_pos_of_nonneg ((o g m).1 j) le_sup_right) fun j => by dsimp only; gcongr⟩

theorem Roomy.le_hull (h : Roomy w e α) : L.sections (bundle w) ⊓ jointKer L.toCuts e (α ·) ≤ fullHull (⨆ k, L.sections (bundle w) ⊓ (e k).ker L.toCuts (α k)) := by
  classical
  obtain ⟨top, o, p, pos, peak, Θ, wide, same⟩ := h.exists_wide (σ := σ)
  have b (k) := (e k).bears_of_sparse (α k).isCompact_supp (h.sparse k)
  have room : (cross e b p pos).Room (piPolar V) (bundle w) (spare w) (fun (_ : σ) _ _ => 1) top := ⟨o, exists_decaysPolynomially V, h.forest.across b p pos (by simp),
    isMetric_spare w, (IsMetric.const one_pos).isSchwarz, by simpa using keeps_bundle w, _, wide, by simpa only [mul_one] using! same⟩
  have eq := L.T_eq_sections (isMetric_spare w) (keeps_bundle w)
  have fin := L.dim_sections_ne_top (bundle w)
  set T := L.sections (bundle w)
  set Y := ⨆ k, T ⊓ (e k).ker L.toCuts (α k)
  have le (x k) : (Pi.single x (α x) : E → _) k ≤ α k := by by_cases e : k = x <;> simp [e]
  have sub : Y ≤ T ⊓ jointKer L.toCuts e (α ·) := iSup_le fun k => inf_le_inf_left _ (ker_le_jointKer k)
  have f (B) := dim_ne_top_of_le fin (inf_le_left (b := B))
  refine almost_iff_le.1 (.of_dim_le (f _) (le_trans ?_ ((almost_iff_le.2 (inf_le_right (a := T))).dim_le.trans (dim_mono (le_inf sub le_rfl)))))
  refine (ENNReal.toReal_le_toReal (f _) (f _)).1 (le_of_forall_pos_le_add fun δ δ₀ => ?_)
  obtain ⟨ε, near, ε₀ : 0 < ε⟩ := ((eventually_dim_le (B := fullHull Y) fin (C := fun x ε => T ⊓ ⨅ k, (e k).ker L.toCuts (((Pi.single x (α x) : E → _) k).lower ε))
    (fun _ _ => (L.full_sections _).inf (.iInf fun k => Edge.full_ker (h.forest.ne k) ..)) (fun x => monotone_const.inf (lower_mono L _))
    (fun x s m => almost_iff_le.1 (.of_le le_rfl) (Submodule.mem_iSup_of_mem x ⟨(m 1 one_pos).1,
      Diag.mem_ker_of_lower (h.forest.ne x) fun ε p => by simpa using (Submodule.mem_iInf _).1 (m ε p).2 x⟩)) δ₀).and self_mem_nhdsWithin).exists
  obtain ⟨t, t₀, small⟩ := (eventually_all.2 fun k => eventually_all.2 fun j =>
    ((continuous_const_mul (p k j : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const ε₀).exists_gt
  have sh (x k) := (e k).isShape fun j => (Cell.peak_mono (le x k) j).trans (peak k j)
  refine le_trans (ENNReal.toReal_mono (dim_ne_top_of_le fin (iSup_le fun _ => inf_le_left)) ((dim_mono (inf_le_inf (by simpa using eq.ge)
    ((h.forest.jointKer_le α).trans localSum_le_ker))).trans (room.dim_le L fin sh t₀ fun x θ a _ _ φ f Z z out => ?_))) near
  exact Submodule.mem_iSup_of_mem x ⟨L.series_mem _, L.series_mem _, (Submodule.mem_iInf _).2 fun k =>
    series_mem_edge f o.le room.across z (sh x k) (Cell.supp_subset (le x k)) t₀.le (small k) fun g m => out g m k⟩

variable (e) in
structure Rooted (ρ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0) : Prop extends IsWeight ρ where
  axes (δ : E → D'ˣ) (S) : IsAxes (uncurry fun k => (e k).dist (δ k)) S fun z i g => ρ i g z

omit [DecidableEq V] [Fintype E] in
theorem Rooted.across {ρ : σ → _} (h : Rooted e ρ) {U : E → Set Gd} {c : E → ℕ} (b : ∀ k, (e k).Bears (U k) (c k)) (p pos) : (cross e b p pos).Across ρ := fun S θ g k => by
  choose! δ a _ using fun v o => show ∃ _, _ from k v o
  refine (h.axes δ (S ×ˢ univ)).imp fun d k x u => ?_
  obtain ⟨Q, _, A, φ, k, l⟩ := k x u
  have this (x) (u : x ∈ S ×ˢ univ) : uncurry θ x = uncurry (fun k => (e k).dist (δ k)) x := (congrFun (a _ (mem_product.1 u).1) x.2).symm
  exact ⟨Q, ‹_›, A, φ, this x u ▸ k, fun y v => this y v ▸ l y v⟩

variable {μ : PiLine V} {j : Cocycle σ (V → Hs₂) (V → Γ)} {ν : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0}

omit [DecidableEq V] in
theorem times_mem_next (net : IsNet μ u q) (u₀ : 0 < u) (v₀ : 0 < v) (wt : IsWeight ν) (c) (k : ℕ) (s) (m : s ∈ L.T (j * μ.cocycle (v + k * u)) (ν * μ.weight (v + k * u))) :
    L.times (q c) s ∈ L.T (j * μ.cocycle (v + (k + 1 : ℕ) * u)) (ν * μ.weight (v + (k + 1 : ℕ) * u)) := by
  have add := scaledExponent_add (σ := σ) (show 0 ≤ v + k * u by positivity) u₀.le
  rw [show v + k * u + u = v + (k + 1 : ℕ) * u by push_cast; ring] at add
  refine (net.power c).1.times_mem_T_of_le (fun γ => add.mono fun i e => ?_) (wt.mul (μ.isNef _).1) (fun R g => ?_) m
  · ext z; simp [-Nat.cast_add, e, pow_add, mul_assoc]
  filter_upwards [add, (net.power c).1.mem R g] with i e l z r
  grw [l z r]; simp only [Pi.mul_apply, Line.weight, e]; exact le_of_eq (by ring)

set_option maxHeartbeats 500000 in
theorem Roomy.acyclic [Fintype κ] (h : Roomy w e α) {c : κ → E → Cell 𝔾} (le : ∀ x, c x ≤ α) (net : IsNet μ u q) (u₀ : 0 < u) (v₀ : 0 < v) (nef : IsNef ν)
    (keeps : j.Keeps (spare w * ν)) (split : ∀ t, ∃ ω ρ, IsMetric ω ∧ Rooted e ρ ∧ ∀ i g z, ω i g z * ρ i g z = spare w i g z * ν i g z * μ.weight t i g z) :
    Acyclic (fun k => L.T (j * μ.cocycle (v + k * u)) (spare w * ν * μ.weight (v + k * u)) ⊓ localSum L.toCuts e c) (L.times <| q ·) := by
  obtain ⟨top, o, p, pos, peak, Θ, wide, same⟩ := h.exists_wide (σ := σ)
  have b (k) := (e k).bears_of_sparse (α k).isCompact_supp (h.sparse k)
  let T (k : ℕ) := L.T (j * μ.cocycle (v + k * u)) (spare w * ν * μ.weight (v + k * u))
  choose ω ρ met root split using split
  have W := (Minors.nef_spare w).mul nef
  have room (t) : (cross e b p pos).Room (piPolar V) (j * μ.cocycle t) (ω t) (ρ t) top :=
    ⟨o, exists_decaysPolynomially V, (root t).across b p pos, met t, .of_mul (by simpa only [Pi.mul_def, split] using (W.mul (μ.isNef t)).isSchwarz) (met t) (root t).1,
      by simpa only [split] using! keeps.mul (μ.keeps_weight t), _, (wide.mul_right nef).mul_right (μ.isNef t), same.mono fun i e g z => by
        rw [split, e, mul_right_comm (Θ i g z)]; exact mul_right_comm ..⟩
  have fn (c) := (net.power c).1.1
  have maps (c k s) : s ∈ T k → L.times (q c) s ∈ T (k + 1) := times_mem_next L net u₀ v₀ W.1 c k s
  have fin (k) : dim (T k) ≠ ⊤ := L.dim_T_ne_top _ _
  have fin' (k) := dim_ne_top_of_le (fin k) (inf_le_left (b := localSum L.toCuts e c))
  refine almost_of_hom _ (chains_ne_top fin') (map_chains (fun c d => (fn c).commute_times (fn d)) fun c k s m => ⟨maps c k s m.1, times_mem_localSum (fn c) m.2⟩)
    (le_of_forall_gt fun η η₀ => ?_)
  obtain ⟨δ, δ₀, lt⟩ := exists_pos_mul_lt η₀ (Fintype.card (Finset (Fin l)))
  obtain ⟨ε, near, ε₀ : 0 < ε⟩ := ((eventually_all.2 fun S : Finset (Fin l) => eventually_dim_le (B := localSum L.toCuts e c) (fin #S)
    (C := fun x ε => ⨅ k, (e k).ker L.toCuts ((c x k).lower ε)) (fun _ _ => .iInf fun k => Edge.full_ker (h.forest.ne k) ..)
    (fun x => lower_mono L (c x))
    (fun x s m => h.forest.le_localSum c x ((Submodule.mem_iInf _).2 fun k => Diag.mem_ker_of_lower (h.forest.ne k) fun ε p => (Submodule.mem_iInf _).1 (m ε p) k))
    δ₀).and self_mem_nhdsWithin).exists
  obtain ⟨t, t₀, small⟩ := (eventually_all.2 fun k => eventually_all.2 fun j =>
    ((continuous_const_mul (p k j : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const ε₀).exists_gt
  have sh (x k) := (e k).isShape fun j => (Cell.peak_mono (le x k) j).trans (peak k j)
  refine (hom_le_slabs L (fun k : ℕ => room (v + k * u)) sh t₀ (T := T) (Y := fun n => ⨆ x, T n ⊓ ⨅ k, (e k).ker L.toCuts ((c x k).lower ε))
    (fun k => by simp only [split]; rfl) (fun n x θ a φ f Z z out => Submodule.mem_iSup_of_mem x ⟨?_, (Submodule.mem_iInf _).2 fun k =>
      series_mem_edge f o.le (room 0).across z (sh x k) (Cell.supp_subset (le x k)) t₀.le (small k) fun g m => out g m k⟩) fn maps ?_ localSum_le_ker).trans_lt ?_
  · simpa only [split] using! (f.feeds ((room _).isMetric.1.mul (room _).isSchwarz.1) (room _).keeps z).2
  · intro τ wτ inv n f z
    simp only [split]; simp only [mul_right_comm _ (μ.weight _ _ _ _) (τ _ _ _)]
    exact net.koszul u₀ v₀ L (((wide.mul_right n).mul_right nef).congr (piPolar V).ample (W.1.mul wτ)
      fun _ g => same.mono fun i e z _ => by beta_reduce; rw [e, mul_right_comm _ (ν i g z), mul_assoc (Θ i g z) _ (τ i g z)]; rfl) z (keeps.mul_right inv)
  rw [realDim_chains fin', realDim_chains fun k => dim_ne_top_of_le (fin k) inf_le_right, ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ δ fun S _ => ?_).trans_lt (by simpa only [nsmul_eq_mul, card_univ] using lt)
  rw [inf_of_le_left (iSup_le fun _ => inf_le_left)]; linarith [near S]

structure HasIdeal (σ : Scale) (μ : PiLine V) (n : V → Fin 2 → ℕ) (r : (V → LeafGroup) → (V → Hs₂) → ℝ≥0) : Prop where
  same (t) : (μ.cocycle (σ := σ) t).Same (bundle fun a j => n a j * t)
  eq : ∃ ω : (V → LeafGroup) → _, (IsMetric fun _ : σ => ω) ∧ ∀ g z, μ.ω g z = ω g z * r g z

omit [DecidableEq V] in
theorem hasIdeal_canons (n) : HasIdeal σ (canonicalPowerProduct₂ V n).1 n fun _ _ => 1 := ⟨canons_same n, _, (canonicalPowerProduct₂ V n).1.isMetric_ω (Minors.canons_pos n), fun _ _ => (mul_one _).symm⟩

theorem Roomy.koszul_beside (h : Roomy w e α) (net : IsNet μ u q) (u₀ : 0 < u) (v₀ : 0 < v) {μ' n n' r r'} {t : ℝ} (t₀ : 0 ≤ t) (a : HasIdeal σ μ n r) (b : HasIdeal σ μ' n' r')
    (root : ∀ x, Rooted e fun (i : σ) g z => r' g z ^ expo t i * r g z ^ expo x i) {A : ℕ → L.Sub}
    (eq : ∀ k : ℕ, A k = L.sections (bundle (w + (fun a j => n' a j * t) + fun a j => n a j * (v + k * u))) ⊓ L.vanish fun i g z => r' g z ^ expo t i * r g z ^ expo (v + k * u) i)
    (f : Finset (Fin l) → L.Fun) (m : ∀ S, f S ∈ A #S) (z : ∀ S, kos (L.times <| q ·) f S ∈ jointKer L.toCuts e (α ·)) :
    ∀ᶠ d in denominators K, ∃ x : Finset (Fin l) → L.Fun, ∀ S, x S ∈ A #S ∧ MulOpposite.op d • f S - kos (L.times <| q ·) x S ∈ jointKer L.toCuts e (α ·) := by
  classical
  obtain ⟨⟨ω, x, y⟩, ω', x', y'⟩ := And.intro a.eq b.eq
  have met (s) := ((isMetric_spare w).mul (x'.power (.expo t))).mul (x.power (.expo s))
  have split (s) (i : σ) (g z) : spare w i g z * ω' g z ^ expo t i * ω g z ^ expo s i * (r' g z ^ expo t i * r g z ^ expo s i) =
    spare w i g z * μ'.weight t i g z * μ.weight s i g z := by simp only [Line.weight, y, y']; ring
  have keeps := (keeps_bundle (σ := σ) w).mul (μ'.keeps_weight t)
  have W := (Minors.nef_spare (σ := σ) w).mul (μ'.isNef t)
  obtain rfl : A = fun k : ℕ => L.T (bundle w * μ'.cocycle t * μ.cocycle (v + k * u)) (spare w * μ'.weight t * μ.weight (v + k * u)) := funext fun k => by
    have p : 0 ≤ fun a j => n' a j * t := fun _ _ => by dsimp; positivity
    rw [eq, Label.sections_congr ((bundle_add (add_nonneg h.nonneg p) fun _ _ => by dsimp; positivity).trans
      (((bundle_add h.nonneg p).trans (.mul (fun _ => .of_forall fun _ => rfl) (b.same t).symm)).mul (a.same (v + k * u)).symm))]
    refine le_antisymm (fun s ⟨m, τ, wt, l⟩ => Label.mem_T_of_le m (W.mul (μ.isNef _)) (keeps.mul (μ.keeps_weight _))
      (((IsMetric.const one_pos).sup_left wt).div (met (v + k * u))) (l.mono fun R => ((met (v + k * u)).eventually_pos R L.bounded).mono fun i p g m z r => ?_)) fun s m => ?_
    swap; · simp only [Pi.mul_apply, ← split]; rw [← mul_assoc (_ / _), div_mul_cancel₀ _ (p g (subset_closure m) z r).ne']; exact mul_le_mul_left le_sup_left _
    obtain ⟨m, c, l⟩ := (Label.mem_T (W.mul (μ.isNef _)).1).1 m
    exact ⟨m, _, ((IsMetric.size c).mul (met (v + k * u))).1, l.trans fun i g z => by beta_reduce; rw [mul_assoc (size c i), split]⟩
  have a := h.acyclic L (c := fun (_ : Unit) _ => 0) (fun _ _ => bot_le) net u₀ v₀ (μ'.isNef t) keeps fun s => ⟨_, _, met s, root s, split s⟩
  have b := h.acyclic L (c := fun k => Pi.single k (α k)) (fun x k => by by_cases e : k = x <;> simp [e]) net u₀ v₀ (μ'.isNef t) keeps fun s => ⟨_, _, met s, root s, split s⟩
  rw [localSum_single h.forest] at b
  simp only [show localSum L.toCuts e (fun (_ : Unit) _ => 0) = ⊤ from eq_top_iff.2 fun _ _ _ _ _ => .of_forall fun _ h => let ⟨_, _, _, _, h⟩ := h (); h.elim, inf_top_eq] at a
  exact a.quotient b (fun c d => (net.power c).1.1.commute_times (net.power d).1.1) (times_mem_next L net u₀ v₀ W.1) m z

theorem Roomy.koszul_plain (h : Roomy w e α) {n} (net : IsNet (canonicalPowerProduct₂ V n).1 u q) (u₀ : 0 < u) {n' r} {t : ℝ} (t₀ : 0 ≤ t) (b : HasIdeal σ μ n' r)
    (root : Rooted e fun (i : σ) g z => r g z ^ expo t i) {A : ℕ → L.Sub}
    (eq : ∀ k : ℕ, A k = L.sections (bundle (w + (fun a j => n' a j * t) + k • fun a j => n a j * u)) ⊓ L.vanish fun i g z => r g z ^ expo t i)
    (f : Finset (Fin l) → L.Fun) : (∀ S, f S ∈ A #S) → (∀ S, kos (L.times <| q ·) f S ∈ jointKer L.toCuts e (α ·)) →
    ∀ᶠ d in denominators K, ∃ x : Finset (Fin l) → L.Fun, ∀ S, x S ∈ A #S ∧ MulOpposite.op d • f S - kos (L.times <| q ·) x S ∈ jointKer L.toCuts e (α ·) := by
  obtain ⟨v, v₀, lt⟩ := (eventually_all.2 fun a => eventually_all.2 fun j =>
    (Continuous.tendsto' (f := fun v : ℝ => w a j - n a j * v) (by fun_prop) 0 _ (by simp)).eventually_const_lt (h.lt a j)).exists_gt
  have h' : Roomy (fun a j => w a j - n a j * v) e α := { h with lt }
  refine h'.koszul_beside L net u₀ v₀ t₀ (hasIdeal_canons n) b (by simpa using root) (fun k => ?_) f
  simp only [eq, one_pow, mul_one]; refine congrArg (fun w => L.sections (bundle w) ⊓ _) ?_
  ext; simp; ring

theorem Roomy.koszul (h : Roomy w e α) {n} (net : IsNet (canonicalPowerProduct₂ V n).1 u q) (u₀ : 0 < u) (f : Finset (Fin l) → L.Fun) :
    (∀ S, f S ∈ L.sections (bundle (w + #S • fun a j => n a j * u))) → (∀ S, kos (L.times <| q ·) f S ∈ jointKer L.toCuts e (α ·)) →
    ∀ᶠ d in denominators K, ∃ x : Finset (Fin l) → L.Fun, ∀ S, x S ∈ L.sections (bundle (w + #S • fun a j => n a j * u)) ∧
      MulOpposite.op d • f S - kos (L.times <| q ·) x S ∈ jointKer L.toCuts e (α ·) :=
  h.koszul_plain L net u₀ le_rfl (hasIdeal_canons 0) ⟨by simpa using .const 1, (h.forest.isAxes · · (by simp))⟩
    (A := fun k => L.sections (bundle (w + k • fun a j => n a j * u))) (fun k => by
      simp only [one_pow, mul_zero]; erw [add_zero]; exact (inf_of_le_left fun _ m => mem_vanish_one.2 (Label.mem_sections.1 m).1).symm) f

end

end SteinbergForms.Lam.Graphs
