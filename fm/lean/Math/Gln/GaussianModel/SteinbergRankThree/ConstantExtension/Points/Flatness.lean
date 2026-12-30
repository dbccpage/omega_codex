import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.DirectSums
import Gln.GaussianModel.Foundations.CurveSquare.Curve.DistantTranslates
import Gln.GaussianModel.Foundations.Integers.Main

namespace SteinbergRankThree.Constants.Points
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Sheaf GaussianFoundations.Graphs Maass Lin.Sub Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {L : Lin} [World L] {Z : Flow} {ι : Type} [Finite ι] {A B : L.Sub ι} {S : Set Site} {ε : ℝ} {α : Z → ℝ}

def Spread {I : Type} (z : I → Z) : Prop := Pairwise fun a b => 2 < dist (z a) (z b)

section
variable [Sheaves L] [Places L] (c : Curve L Z)

theorem excess_sections_le₇ (a : c.Alg B) (b : Bdl B) (o : On c.σ.sitesᶜ B) (e : 0 < ε) :
    ∃ δ > 0, ∀ α, Thin δ 1 α → ∀ w, exc (c.σ.Γ w (sheaf B)) ((c.K w α).left ι ⊔ B.right (Fin w)) ≤ ε * mass α := by
  refine (Rules.still c a e).imp fun δ h => ⟨h.1, fun α thin w => ?_⟩
  have n := c.σ.const_Γ w (sheaf B)
  obtain ⟨y, h, fine, d, d'⟩ := ((h.2 α thin).and <| Curve.fine.and <| (c.eventually_dom a).and (c.eventually_dom (c.alg_of_const n))).exists
  have r := fine.regular thin.1
  have k := fine.dom_K thin.1 w
  have := c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg a) o) (y.const B) (y.on o) c.C.regularLaws.zero r r.nonneg w
  rw [sub_zero, ← excMod_eq r.integrable r.nonneg b (y.isBundle_point_apply B)] at this
  rw [← y.emb.exc_apply_apply d' (by in_class), y.map_const n]
  simp (disch := in_class) only [PHom.map_sup, PHom.map_left, PHom.map_right, fine.apply_K thin.1]
  exact le_trans (by simp) (this.trans (by simpa using h 1))

theorem inf_kernels (thin : Thin 1 1 α) {I : Type} {z : I → Z} (d : Spread z) (w : ℕ) (s : Finset I) :
    (s.inf fun a => c.tr (z a) (c.K w α)) = c.K w (∑ a ∈ s, Z.shift (z a) α) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n h =>
    have p := IsProfile.sum (s := s) fun a _ => thin.1.shift (z a)
    rw [Finset.inf_insert, Finset.sum_insert n, h, ← c.K_shift thin.1, ← c.K_sup (thin.1.shift _) p]
    congr 1; ext σ
    by_cases e : Z.shift (z a) α σ = 0
    · simpa [e] using p.1 σ
    have : ∑ b ∈ s, Z.shift (z b) α σ = 0 := Finset.sum_eq_zero fun b m => by_contra fun e' => by
      have x := (thin.shift _).near e; have y := (thin.shift _).near e'
      rw [one_mul] at x y
      linarith [dist_triangle_left (z b) (z a) σ, d (ne_of_mem_of_not_mem m n)]
    simpa [this] using (thin.1.shift _).1 σ

theorem exists_neutral_presents_bundle (a : c.Alg B) (b : Bdl B) (o : On c.σ.sitesᶜ B) (e : 0 < ε) :
    ∃ (n w : ℕ) (m : ℝ) (Γ : L.Sub (Fin w × ι)) (K : _), Neutral Γ ∧ c.Alg K ∧ ∀ z : Fin (n + 1) → Z, Spread z →
      Presents c.σ.sites m (3 * ε) Γ (fun a => c.tr (z a) K) fun a => c.tr (z a) B := by
  obtain ⟨δ, d, values⟩ := excess_sections_le₇ c a b o e
  obtain ⟨β, thin, pos⟩ := Rules.exists_thin (Z := Z) (lt_min d one_pos)
  obtain ⟨w, wide⟩ := exists_nat_gt (ht B / ε)
  have w0 : (0 : ℝ) < w := (div_nonneg (Degrees.ht_nonneg b) e.le).trans_lt wide
  obtain ⟨n, many⟩ := exists_nat_gt (w / mass β)
  rw [div_lt_iff₀ (by assumption)] at wide many
  obtain ⟨α, thin, card⟩ : ∃ α : Z → ℝ, Thin (min δ 1) 1 α ∧ (n + 1) * mass α = w :=
    ⟨(w / ((n + 1) * mass β)) • β, thin.of_le (thin.1.smul (by positivity)) fun σ =>
      mul_le_of_le_one_left (thin.1.1 σ) (div_le_one_of_le₀ (by linarith) (by positivity)), by rw [Rules.mass_smul]; field_simp⟩
  have p : 0 < mass α := pos_of_mul_pos_right (card ▸ w0) (by positivity)
  have g := c.σ.const_Γ w (sheaf B)
  have k := c.alg_K w α
  refine ⟨n, w, mass α, _, _, c.C.neutral g, k, fun z spread =>
    Cells.presents ⟨p, by simpa, by simp, fun _ => ?_, ?_⟩ (fun _ => c.on_tr _ o) ?_ fun i => ?_⟩
  · rw [c.rk_tr, c.rk_K thin.1, Nat.card_fin]; exact max_eq_left (by change 0 ≤ _ - mass α; nlinarith [n.cast_nonneg (α := ℝ)])
  · rw [inter_eq_inf, inf_kernels c (thin.mono (min_le_right ..)) spread, ← rk_eq_zero, c.rk_K (.sum fun _ _ => thin.1.shift _)]
    simp only [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum _ fun _ _ => (thin.1.shift _).2]
    change max (_ - ∑ a, mass (Z.shift (z a) α)) 0 = 0
    simp [card]
  · have := c.σ.le_rk_Γ (k := w) (c.σ.dom_sheaf (c.reg_of_alg a) o)
    simp [b] at this ⊢
    linear_combination this + wide.le + rk B * card
  · have := ((c.tr (z i)).exc_apply_apply (c.alg_of_const g) (by in_class)).trans_le (values α (thin.mono (min_le_left ..)) w)
    simpa (disch := in_class) only [PHom.map_sup, PHom.map_left, PHom.map_right, c.tr_const g] using this

theorem exists_presents_alg (a : c.Alg A) (s : S.Countable) (e : 0 < ε) :
    ∃ (T : Set Site) (n w : ℕ) (m : ℝ) (Γ : L.Sub (Fin w × ι)) (K : _), T.Countable ∧ Disjoint S T ∧ Neutral Γ ∧ c.Alg K ∧
      ∀ z : Fin (n + 1) → Z, Spread z → Presents T m ε Γ (fun a => c.tr (z a) K) fun a => c.tr (z a) A := by
  obtain ⟨B, b, d⟩ := Metric.mem_closure_iff.1 a (ε / 4) (by positivity)
  obtain ⟨U, u, code⟩ := exists_on_of_continuous c.continuous
  obtain ⟨V, v, l, l', o, o'⟩ := Site.exists_large <|
    (Site.eventually_subset s).and <| (Site.eventually_subset u).and <| (eventually_on A).and (eventually_on B)
  obtain ⟨g, apart⟩ := c.σ.exists_copy v
  let c' : Curve L Z := { c with σ := c.σ.copy g, off := fun z => On.compl (On.mono (code z) l') apart }
  have tr : c'.tr = c.tr := by unfold Curve.tr; rfl
  obtain ⟨n, w, m, Γ, K, neutral, k, h⟩ := exists_neutral_presents_bundle c' (ε := ε / 4) (c.alg_of_expr b) (c.isBundle_of_expr b) (On.compl o' apart) (by positivity)
  rw [tr] at h
  refine ⟨_, n, w, m, Γ, K, c'.σ.countable, apart.symm.mono_left l, neutral, k, fun z spread => ?_⟩
  rw [show ε = 3 * (ε / 4) + ε / 4 by ring]
  exact (h z spread).of_near (fun _ => c.on_tr _ (On.compl o apart)) fun i => ((c.tr _).dist_eq (c.alg_of_expr b) a).trans_le (dist_comm A B ▸ d.le)

end

variable [HasCopies L] {Θ : Integers.Theta L} (N : Cover Θ Z)

theorem exists_presents (a : N.field A) (s : S.Countable) (e : 0 < ε) :
    ∃ (T : Set Site) (n w : ℕ) (m : ℝ) (Γ : L.Sub (Fin w × ι)), T.Countable ∧ Disjoint S T ∧ Neutral Γ ∧
      ∀ {Ω : Lin} [Tensor Ω] (ξ : PartialFieldEmb N.field Ω) (z : Fin (n + 1) → Z), Spread z → ∃ K, Presents T m ε (ξ Γ) K fun a => ξ (N.act (z a) A) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨T, n, w, m, Γ, K, t, d, neutral, k, h⟩ := exists_presents_alg R.curve (R.alg a) s e
  have := R.ext.neBot_copies R.keeps R.swaps
  have dom := R.ext.eventually_forall_dom (R.curve.continuous_tr K)
  have mem := R.ext.above_iff.1 (R.alg_le_above k)
  have tr : ∀ᶠ c : Copy L' L in R.ext.copies, ∀ u, c (R.curve.tr u K) = N.act u (c K) := eventually_closed
    ((dom.and mem).mono fun c h => isClosed_eq (c.emb.continuous h.1 (R.curve.continuous_tr K)) (N.act.continuous h.2)) (R.eventually_tr k)
  obtain ⟨c, dom, mem, tr, g, dom', fix⟩ := (dom.and <| mem.and <| tr.and <| (R.ext.eventually_dom Γ).and <|
    (R.ext.eventually_forall_dom (R.curve.continuous_tr (R.ext A))).and (R.ext.eventually_forall_fix (N.act.continuous a))).exists
  refine ⟨T, n, w, m, c Γ, t, d, c.neutral g neutral, fun ξ z spread => ?_⟩
  have : Presents T m ε (c Γ) (fun a => c (R.curve.tr (z a) K)) fun a => c (R.curve.tr (z a) (R.ext A)) :=
    (h z spread).map (Absolute.copyEmb c) g (fun _ => dom _) fun _ => dom' _
  simp only [tr, R.tr_ext a, fix] at this
  exact ⟨_, this.map ξ (N.act.constants_le (c.neutral g neutral)) (fun _ => N.act.mem _ mem) fun _ => N.act.mem _ a⟩

end SteinbergRankThree.Constants.Points
