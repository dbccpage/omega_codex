import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.FixedMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CoveredModuleRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Tests.Filtration Finset Filter Topology Transport Compare
open Grand.Limit (Divisors IsConvex majorant)
open Transport.Frame (rowsOf irreg Below IsSharp)
open FormsAsCovers.Shear (tw)
open Hodge (gaugeOf)

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {f : X₀.Hom X pull} {U : P → ℝ}

set_option maxHeartbeats 800000 in
theorem respects_of_follows {L : Compare.Level X pull U} {Y : X.Over} {F : Y.Cx L.H} {Q : Bool → Y.Cx L.H} {N : Bool → Y.Mod L.H} {T : Rel (rowsOf <| Q ·)} {R : Rel N} {p : Plan}
    {γ s} {c y t θ δ : ℝ} {a b : ℝ × ℝ} (follows : p.Follows (y • L.p) γ (losses Q) T R) (fine : IsFine ∅ ((d + 1 : ℝ) • L.p) F) (below : ∀ k, Below (Y.all.rich L.H) L.p c 1 (Q k) F)
    (cz : IsConvex L.Z.1) (m : θ ∈ Set.Ioc 0 (1 / 2)) (small : 2 * (cost d 2 * (c * (3 + cost d 1))) * gaugeOf L.p θ F ≤ δ)
    (old : ∀ u ∈ p.rows, letI x := (u + t) * y; (|a.1 + x| ≤ 1 ∧ |a.2 + x| ≤ 1) ∧ Covers.Respects (N := Covers.total (rowsOf <| Q ·)) L.p T θ δ (L.row (a + (x, x))) (L.row (b + (x, x))) s) :
    Covers.Respects (N := Covers.total (N · |>.twist (t • y • L.p))) L.p (R <| · + t • y • L.p) θ (p.C * δ) (L.row a) (L.row b) s := by
  refine (follows.twist _).respects fun u i => ?_
  have e (a : ℝ × ℝ) : L.row a + u • y • L.p + t • y • L.p = L.row (a + ((u + t) * y, (u + t) * y)) := by simp only [Compare.Level.row, Prod.fst_add, Prod.snd_add]; module
  obtain ⟨⟨x₁, x₂⟩, old⟩ := old u i
  rw [← e, ← e] at old
  refine ⟨respects_twist old, fun g σ q r => ?_⟩
  have dom : Dom (Y.all.rich L.H) (θ • L.p) g := .of_nef r.convex r.narrow
  have row : Dom (Y.all.rich L.H) ((2 : ℝ) • L.p) (L.row a - g + u • y • L.p + t • y • L.p) :=
    (((Dom.of_abs (A := Y.all.rich L.H) (h := L.Q) (show IsConvex L.Q.1 from L.fixed.symm ▸ L.nef) x₁).add (Dom.of_abs (A := Y.all.rich L.H) (h := L.Z) cz x₂)).sub (dom.of_le (y := 1) (ample_level L Y).nef (by linarith only [m.2]))).congr
  have := cost_twist_constant_pos d 2
  refine (sum_le_card_nsmul _ _ (.ofReal (δ / 2)) fun k _ => ENNReal.ofReal_le_ofReal ?_).trans (by rw [← ENNReal.ofReal_nsmul]; simp [mul_div_cancel₀])
  grw [show L.row a + u • y • L.p + t • y • L.p = L.row a - g + u • y • L.p + t • y • L.p + g by abel, cost_lossAt_le_const_mul_loss (A := Y.all.rich L.H) (ample_level L Y).nef row,
    loss_le_gaugeOf (below k) fine (ample_level L Y).nef m r.convex dom r.den r.rank]
  linarith only [small]

variable {l : Filter ι} {L : ι → Compare.Level X pull U} {Y : ι → X.Over} {F : ∀ i, (Y i).Cx (L i).H} {Q : ∀ i, Bool → (Y i).Cx (L i).H} {T : ∀ i, Rel (rowsOf <| Q i ·)} {c η : ℝ}

set_option maxHeartbeats 1000000 in
theorem akin_of_follows {p : Plan} {N : ∀ i, Bool → (Y i).Mod (L i).H} {R : ∀ i, Rel (N i)} {y : ι → ℝ} {t} (row : t ∈ p.rows) (akin : Akin f l L 1 η (fun i k => rowsOf (Q i k)) T)
    (even : IsEvenly l L 1 (fun i k => rowsOf (Q i k)) T) (deep : Hodge.HasDeepSizeBound l (L · |>.p) F) (good : ∀ᶠ i : ι in l, y i ∈ Set.Icc 1 2 ∧ IsConvex (L i).Z.1 ∧ IsFine ∅ ((d + 1 : ℝ) • (L i).p) (F i) ∧
      (∀ k, Below ((Y i).all.rich (L i).H) (L i).p c 1 (Q i k) (F i)) ∧ (sites (Y i) (L i).H).Keeps (R i) ∧
        ∃ γ, p.Follows (y i • (L i).p) γ (losses (Q i)) (T i) (R i) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) (3 / 4), γ (x • (L i).p) ≤ .ofReal η) :
    letI g i := t • y i • (L i).p
    Akin f l L (p.w / 2) (p.C * 2 * η) (fun i k => (N i k).twist (g i)) (fun i a => R i (a + g i)) ∧ IsEvenly l L (p.w / 2) (fun i k => (N i k).twist (g i)) fun i a => R i (a + g i) := by
  have w := p.le
  have shift {y u} (m : y ∈ Set.Icc 1 2) (i : u ∈ p.rows) : (u + t) * y ∈ Set.Icc 0 (1 / 2) := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (p.rows_mem u i) (And.intro (p.rows_mem t row) m)
    exact ⟨by positivity, by grw [m.2]; linarith⟩
  have box {a b : ℝ × ℝ} {x} (m : x ∈ Set.Icc 0 (1 / 2)) (u : (-(p.w / 2), -(p.w / 2)) ≤ a) (v : b ≤ (p.w / 2, p.w / 2)) (s : a.1 ≤ b.1) (t : a.2 ≤ b.2) :
      (|a.1 + x| ≤ 1 ∧ |a.2 + x| ≤ 1) ∧ (-1, -1) ≤ a + (x, x) ∧ b + (x, x) ≤ (1, 1) := by
    simp only [Prod.le_def, abs_le, Prod.fst_add, Prod.snd_add] at u v ⊢
    and_intros <;> linarith only [m.1, m.2, u.1, u.2, v.1, v.2, s, t, w]
  have main : IsEvenly l L (p.w / 2) (fun i k => (N i k).twist (t • y i • (L i).p)) fun i a => R i (a + t • y i • (L i).p) := fun e μ e0 μ0 ε pos => by
    obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos p.C
    obtain ⟨x, x0, small⟩ := exists_pos_mul_lt δ0 (2 * (cost d 2 * (c * (3 + cost d 1))))
    obtain ⟨θ₀, z, even⟩ := even e0 μ0 δ δ0
    obtain ⟨θ, thin, m, n⟩ := ((deep x x0).and (inter_mem (Ioc_mem_nhdsGT one_half_pos) (Ioc_mem_nhdsGT z))).exists
    refine ⟨θ, m.1, even.mono fun s h => ?_⟩
    filter_upwards [h, good, thin] with i h ⟨y, cz, fine, below, _, γ, follows, _⟩ thin a b u v s₁ s₂
    refine (respects_of_follows follows fine below cz m ?_ fun r j => ?_).mono (nef_level (L i)) le_rfl lt.le
    · have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 2; have := (below true).2; grw [thin, small]
    obtain ⟨k, u, v⟩ := box (shift y j) u v (by linarith only [s₁, e0, μ0]) (by linarith only [s₂, μ0])
    exact ⟨k, (h u v (by dsimp; linarith only [s₁]) (by dsimp; linarith only [s₂])).mono (nef_level (L i)) n.2 le_rfl⟩
  refine ⟨⟨?_, good.mono fun i h => keeps_iff.1 fun a => h.2.2.2.2.1 (a + _), ?_, fun a b e u v e0 s₁ s₂ δ pos => ?_⟩, main⟩
  · filter_upwards [good] with i ⟨m, _, _, _, _, γ, follows, le⟩ x ⟨u, v⟩ k
    refine (follows.graph (x := .ofReal η) (fun r j => ?_) k).trans (by simp [ENNReal.ofReal_mul])
    convert le (x + (r + t) * y i) ⟨by linarith only [(shift m j).1, u, w], by linarith only [(shift m j).2, v, w]⟩ using 2; module
  · filter_upwards [good, akin.base] with i ⟨y, cz, fine, below, _, γ, follows, _⟩ base a b e u v e0 s₁ s₂ ε pos
    obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos p.C
    have box r j := box (shift (u := r) y j) u v s₁.le (by linarith only [s₂, e0])
    choose! θ₀ z h using fun r j => base (box r j).2.1 (box r j).2.2 e0 (by dsimp; linarith only [s₁]) (by dsimp; linarith only [s₂]) δ δ0
    obtain ⟨θ, ⟨thin, m⟩, n⟩ := (((((tendsto_gaugeOf fine.thick (nef_level (L i))).const_mul (2 * (cost d 2 * (c * (3 + cost d 1))))).eventually_le_const (u := δ) (by simpa)).and
      (Ioc_mem_nhdsGT one_half_pos)).and (p.rows.eventually_all.2 fun r j => Ioc_mem_nhdsGT (z r j))).exists
    exact ⟨θ, m.1, (p.rows.eventually_all.2 h).mono fun s h => (respects_of_follows follows fine below cz m thin fun r j =>
      ⟨(box r j).1, (h r j).mono (nef_level (L i)) (n r j).2 le_rfl⟩).mono (nef_level (L i)) le_rfl lt.le⟩
  exact (main e0 (lt_min (sub_pos.2 s₁) (sub_pos.2 s₂)) δ pos).imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.mono fun _ h =>
    h u v (le_sub_iff_add_le'.1 (min_le_left ..)) (le_sub_iff_add_le'.1 (min_le_right ..))⟩

set_option maxHeartbeats 1000000 in
theorem exists_smoothed {κ : Type} [Fintype κ] {Y : X.Over} {H} {h : Deg H} {F : Y.Cx H} {Q : Bool → Y.Cx H} {T : Rel (rowsOf <| Q ·)} {ζ y K : ℝ} {τ} {w : ℝ → κ → Y.all.Alg H}
    (am : IsAmple (Y.all.rich H) h) (m : ζ ∈ Set.Ioc 0 (1 / 2)) (inv : (1 - ζ) * y = 1) (n : y ∈ Set.Ioc 1 2) : letI p := plan d
    K = p.C * (#p.steps * (cost d 2 * ((c + 1) * (3 + cost d 1)))) → IsFine ∅ ((d + 1 : ℝ) • h) F →
    (∀ k, IsQuotient (frame Y am) F (Q k) ∧ Below (Y.all.rich H) h c 1 (Q k) F ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, irreg (Q k) (t • h) ≤ η) →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ k, projectionDefect Rk k (T (t • h)) ≤ .ofReal η) → (sites Y H).Keeps T → p.Letters (y • h) (Y.all.rich H) ζ τ w →
    (∀ t ∈ p.steps, ((∃ σ ∈ Y.all.sec ↑(t • ζ • y • h), IsUnit σ ∧ Y.all.of (t • ζ • y • h) σ = τ t) ∧ ∀ k, w t k ∈ Subring.center _) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) (3 / 4), ∀ c : κ → (sites Y H).consts, defect T (x • h) (x • h + t • y • h) (∑ k, c k * w t k) ≤ .ofReal η) →
    ∃ (E : Bool → Y.Cx H) (N : Bool → Y.Mod H) (R : Rel N), letI ε := ζ + K * gaugeOf h ζ F
      y ∈ Set.Icc 1 2 ∧ ((sites Y H).Keeps R ∧ ∃ γ, p.Follows (y • h) γ (losses Q) T R ∧ ∀ x ∈ Set.Icc (-1 : ℝ) (3 / 4), γ (x • h) ≤ .ofReal η) ∧
        ∀ k, p.Smoothed (y • h) (Y.all.rich H) ε (Q k) (E k) ∧ Stands (p.w • y • h) ε (E k) (N k) := by
  intro hK fine good graph keeps letters small
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d 2
  choose A tri band using fun k => (good k).1.1
  obtain ⟨s, le⟩ := (eventually_all.2 fun k => (eventually_ge_atTop (size (y • h) (A k))).and (eventually_ge_atTop (size (y • h) (Q k)))).exists
  obtain ⟨V, has, main⟩ := exists_factors Y (sites Y H) am ⟨m.1.le, m.2⟩ (by rw [smul_smul, inv, one_smul]) (0 : Empty → Empty → _) letters
    (fun t j k => Sites.center_free _ ⟨_, (small t j).1.2 k⟩) s ζ m.1
  have nef : h ∈ (Y.all.rich H).nef := am.nef; have y0 := one_pos.trans n.1
  replace main {E} (band : (frame Y am).Between (-(2 * Real.pi / 3)) (Real.pi / 6) E) (le : size (y • h) E ≤ s)
      (b : Below (Y.all.rich H) h (c + 1) 1 E F) : (plan d).Smoothed (y • h) (Y.all.rich H) (ζ + K * gaugeOf h ζ F) E (smooth V E) := by
    refine { main (X := E) band le with regular := fun g => ((main band le).regular g).trans ?_ }
    grw [Plan.lost, sum_le_card_nsmul _ _ (cost d 2 * ((c + 1) * (3 + cost d 1) * gaugeOf h ζ F)) fun t j => ?_, hK, nsmul_eq_mul]; linarith only
    obtain ⟨σ, mem, unit, e⟩ := (small t j).1.1
    obtain ⟨t0, t1⟩ := (plan d).steps_mem t j; have := m.1
    grw [loss_le (K := 2) nef (.of_abs nef ((abs_of_pos y0).trans_le n.2)), ← e, loss_le_gaugeOf (g := t • ζ • y • h) b fine nef m (((am.smul y0).smul m.1).smul t0).nef ?_ mem
      (by rw [(isUnit_iff_rank ..).1 (unit.map Y.fn)]; linarith only [m.1])]
    rw [smul_smul, smul_smul]; exact .of_abs nef (by grw [abs_of_pos (by positivity), n.2, t1, (plan d).le]; linarith only [m.1])
  obtain ⟨R, follows, k⟩ := Plan.regroup (regroupPermOn (.refl _)) <| has.plain (T := T) (γ := fun a => (⨆ k, .ofReal (irreg (Q k) a) ⊔ projectionDefect Rk k (T a)) ⊔
      ⨆ t ∈ (plan d).steps, ⨆ c : κ → (sites Y H).consts, defect T a (a + t • y • h) (∑ k, c k * w t k))
    (fun k _ => le_sup_of_le_left (le_iSup_of_le k le_sup_left)) (fun k _ => le_sup_of_le_left (le_iSup_of_le k le_sup_right)) keeps
    (fun t j => (letters.gen t j).choose_spec.2.mem) fun t j _ c => le_sup_of_le_right (le_iSup₂_of_le t j (le_iSup_of_le c le_rfl))
  exact ⟨(smooth V <| Q ·), _, R, ⟨n.1.le, n.2⟩, ⟨k, _, follows, fun x j => have e : x ∈ Set.Icc (-1) 1 := ⟨j.1, j.2.trans (by norm_num)⟩
    sup_le (iSup_le fun k => sup_le (ENNReal.ofReal_le_ofReal ((good k).2.2 x e)) (graph x e k)) (iSup₂_le fun t i => iSup_le ((small t i).2 x j))⟩,
    fun k => ⟨main (good k).1.2 (le k).2 ((good k).2.1.mono (by simp)), has.stands (am.smul y0).nef (tri k) fine
      (by rw [smul_smul]; exact .of_abs nef (by grw [abs_of_pos (by positivity), n.2]; simp)) (main (band k) (le k).1 (below_first (good k).2.1 (tri k)))⟩⟩

end FormsAsCovers.Summit.Robustness.Exact
