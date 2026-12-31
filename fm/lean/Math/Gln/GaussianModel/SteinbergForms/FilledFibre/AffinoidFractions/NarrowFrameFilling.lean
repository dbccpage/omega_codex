import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.AbsoluteError

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {V : Finset Rim} {b : Back L} {F : Divisor (m + 1)} {μ ε : ℝ} {c : Rim}

abbrev fewer {U : Finset Rim} (s : U ⊆ V) (X : Grid (gauss m) V) : Grid (gauss m) U :=
  { X with spot_le := fun c i => X.spot_le c (s i), spot_far := fun c i d j => X.spot_far c (s i) d (s j) }

theorem dist_fewer {U : Finset Rim} (s : U ⊆ V) (X : Grid (gauss m) V) (u : (fewer s X).Node) : u.dist = Grid.Node.dist (X := X) (⟨u.1, s u.1.2⟩, u.2) := by
  have e (k) : (fewer s X).dist k = X.dist k := by cases k <;> rfl
  exact funext fun i => congrFun (e _) _

open Classical in
abbrev sublist {U : Finset Rim} (s : U ⊆ V) (X : L.Listing (gauss m) V) : L.Listing (gauss m) U :=
  { X with
    toGrid := fewer s X.toGrid
    apart := X.apart.mono s
    J := {j // (X.node j).1.1 ∈ U}
    fintype := Subtype.fintype _
    node j := (⟨_, j.2⟩, (X.node j).2)
    leaves j := X.leaves j
    piece j := X.piece j
    point j := X.point j
    point_mem j := X.point_mem j
    measurable j := X.measurable j
    leaves_subset j := X.leaves_subset j
    affinoid j := X.affinoid j
    dist_le j := by rw [dist_fewer]; exact X.dist_le j
    unique u g z o l := by
      rw [dist_fewer] at l
      obtain ⟨p, ⟨a, k⟩, n⟩ := X.unique (⟨u.1, s u.1.2⟩, u.2) g o l
      refine ⟨(p.1, ⟨p.2, by rw [a]; exact u.1.2⟩), ⟨Prod.ext (Subtype.ext congr($(a).1.1)) congr($(a).2), k⟩, fun q ⟨x, y⟩ => ?_⟩
      subst x; cases n (q.1, q.2) ⟨rfl, y⟩; rfl
    eq_or_disjoint g k := X.eq_or_disjoint g (Prod.ext (Subtype.ext congr($(k).1.1)) congr($(k).2))
    hasMass j := by rw [dist_fewer]; exact X.hasMass j
    sum_volume u := by
      rw [← X.sum_volume (⟨u.1, s u.1.2⟩, u.2)]
      simp only [indicator_apply, mem_ofPred]
      exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j n => ite_eq_right fun k => n ⟨⟨j, by rw [k]; exact u.1.2⟩, rfl⟩)
        fun j => if_congr (by constructor <;> exact fun a => Prod.ext (Subtype.ext congr($(a).1.1)) congr($(a).2)) rfl rfl }

abbrev part (h : c ∈ V) (X : L.Listing (gauss m) V) : L.Listing (gauss m) {c} := sublist (Finset.singleton_subset_iff.2 h) X

theorem tendsto_part (h : c ∈ V) : Tendsto (part h) (lists L V) (lists L {c}) := by
  rintro s ⟨U, u, r, p, k⟩
  have t : Tendsto (part h) (L.long (gauss m) V) (L.long _ {c}) := by
    unfold long
    refine .inf (tendsto_comap_iff.2 ?_) (tendsto_iInf.2 fun d => tendsto_iInf' ⟨d, Finset.singleton_subset_iff.2 h d.2⟩ (tendsto_comap_iff.2 ?_))
    · exact tendsto_comap
    · exact tendsto_comap.congr fun X => iUnion_congr fun p => by simp only [Grid.Node.class]; rw [dist_fewer (Finset.singleton_subset_iff.2 h) X.toGrid]
  exact ⟨U, u, r, p, (t.eventually k).mono fun X h f => h fun j => f j.1⟩

open Classical in
theorem sum_part (X : L.Listing (gauss m) V) (f : X.J → ℝ) : ∑ c : V, ∑ j : (part c.2 X).J, f j = ∑ j, f j := by
  rw [← Fintype.sum_fiberwise (X.node · |>.1) f]
  exact Finset.sum_congr rfl fun c _ => Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.trans Subtype.val_inj) _ _ fun _ => rfl

local instance (v : Leaf.Vertex m) : v.generic.NeBot := (frequently_true_iff_neBot _).1 (v.exists_affinoid.choose_spec.2.mono fun _ _ => trivial)

theorem not_misses (p : 0 < μ) (h : A.Holds μ c) : ¬A.Misses c := fun k => by
  obtain ⟨q, o, l⟩ := exists_rat_btwn p
  let d : Rim := ⟨c.centre, c.depth + q, add_pos c.pos (mod_cast o)⟩
  have H : A.Holds 0 d := ⟨(max_le_max le_rfl (Leaf.negPower_anti (by simpa [d] using o.le))).trans (h.1.trans (Leaf.negPower_anti (by linarith))), fun x i =>
    calc _ ≤ Leaf.pw q * Leaf.pw (x.2 - μ) := by rw [← Leaf.pw_add]; exact Leaf.negPower_anti (by linarith)
      _ ≤ _ := by
        grw [h.2 x i, Rim.size, mul_max, ← Leaf.pw_add]
        exact max_le_max (mul_le_of_le_one_left zero_le (by simpa using Leaf.negPower_anti o.le)) (by simp [d, add_comm])⟩
  obtain ⟨z, a, e⟩ := ((Grids.generic_set (v := gauss 2) H).and (Grids.same_base ((gauss 2).over d) c.centre).2.2).exists
  exact ((k _ a).trans e.le).not_gt (by simpa [Rim.size, Leaf.Vertex.over, d, -not_le, lt_iff_not_ge] using o)

theorem exists_baseWeightValuation_eventually_eq (β : Rim →₀ ℝ) (c : Rim) : ∃ h, ∀ᶠ z in ((gauss m).over c).generic, baseWeightValuation z.base β = h :=
  ⟨β.sum fun r e => e • -lg (max (c.size r.centre) (Leaf.pw r.depth)), (β.support.eventually_all.2 fun r _ => (Grids.same_base ((gauss m).over c) r.centre).2.2).mono
    fun _ h => Finset.sum_congr rfl fun r i => congr(β r • -lg (max $(h r i) _))⟩

variable (b) in
set_option maxHeartbeats 400000 in
theorem exists_circle (two : 2 ≤ m) (pμ : 0 < μ) (holds : A.Holds μ c) (hF : F ∈ poles (coords m)) (ample : F.Ample) (pε : 0 < ε) (lε : ε ≤ 1 / 4) {κ : ℝ} (pκ : 0 < κ)
    {β₀ : Rim →₀ ℝ} (miss₀ : ∀ r, β₀ r ≠ 0 → A.Misses r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (ν : ℚ≥0) Y R T, ν < δ → Interior (shrink A ν) (coords m) Y → R.cut = 1 → L.sites ⊆ T → T ⊆ R.all → (T \ L.sites).Infinite →
    ∀ᶠ t in affinoidFractionFilter b R (shrink A ν) Y, ∀ q : Request A (coords m), ∀ᶠ X in lists L {c}, X.unit = κ → (∀ j, X.leaves j ⊆ b.home) → ∀ mem : ∀ j, X.piece j ⊆ Y,
      ∃ (S : L.Fun) (r : Bop K), S.On T ∧ r.On T ∧ r.rank ≤ ε ∧ (S.IsSection q.set q.depth ∧
        S.IsBoundedByPow univ q.set fun z => Leaf.pw (low z F + baseWeightValuation z.base β₀ - ε)) ∧ ∀ x y : Bop K, Shrinks x δ → y.On R.farᶜ → Deep 0 y → r * y = r * x →
        t.fractionData.rank * (1 - 18 * ε) ≤ ∑ j, X.share (X.leaves j) * ((t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)).read S * y).count
          (ε + baseWeightValuation (X.point j).2.base β₀) := by
  have near {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, p x) : ∃ x > 0, p x := h.exists_gt
  have tiny (a : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ x in 𝓝 0, a * x < e := ((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_lt_const p
  obtain ⟨w, pw, lw, vol⟩ := near ((tiny c.depth pε).and (tiny (κ * density {c} F 1) pε))
  have pρ : 0 < density {c} F 1 * w := by have := ample 0; have := ample 1; simp only [density, Finset.card_singleton]; positivity
  have up := tendsto_girth (V := {c}) (F := F) (μ := 1) (τ := w)
  obtain ⟨s, ps, small, ratio, s₁, s₂⟩ := near <| ((up.const_mul κ).eventually_lt_const (by rwa [← mul_assoc])).and <|
    ((up.const_mul (1 - ε)).eventually_lt (up.comp (continuous_neg.tendsto' 0 0 neg_zero)) (by nlinarith)).and <|
    (eventually_all.2 fun k => gt_mem_nhds (ample k)).and (gt_mem_nhds pw)
  have pd := girth_pos ample one_pos pw ps.le
  obtain ⟨γ, pγ, lγ⟩ := exists_margin pμ
  obtain ⟨β, a, miss, pos, slope⟩ := exists_slope (A := shrink A γ) (c := c) (half_pos pγ) <| by
    classical exact ⟨holds.1.trans (by simp [shrink]; linarith), Finset.forall_mem_image.2 fun h k => (holds.2 h k).trans' (by simp; linarith)⟩
  obtain ⟨k, pk, lk⟩ := near (tiny (β c) ps)
  have z₀ : β₀ c = 0 := by_contra (not_misses pμ holds <| miss₀ c ·)
  obtain ⟨h₀, e₀⟩ := exists_baseWeightValuation_eventually_eq (m := m) β₀ c
  let ψ (z : Pt (m + 1)) := low z F + baseWeightValuation z.base (.single c w + β₀) + -(w * c.depth + h₀)
  have spare : Spare (shrink A γ) F (γ / 2) (girth F 1 w s) {c} ψ (k • β) (k * a) (k * (γ / 2)) := ⟨half_pos pγ, by simp, hF, (ample · |>.le), pd, fun y i => by
      simp only [map_smul, smul_eq_mul, ← mul_add, ← mul_neg]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos pk.le (slope y i).1, fun n => by grw [(slope y i).2.1 n]⟩,
    _, _, fun _ => rfl, ⟨.inl ⟨rfl, rfl⟩, by simp, by
      classical simpa using ⟨⟨holds.1.trans (by simp [shrink]; linarith), Finset.forall_mem_image.2 fun h k => (holds.2 h k).trans' (by simp; linarith)⟩, by rw [z₀]; positivity⟩,
      fun x i => by
        by_cases n : x = c; · exact .inl (by simpa)
        by_cases o : β₀ x = 0
        exacts [.inr (.inl (miss x n fun z => by simp [z, n, o] at i)), .inr (.inl fun y i => miss₀ x o y (set_anti A γ.cast_nonneg (by simpa using i)))]⟩,
    by rintro (x | x) i; exacts [by simpa [girth], by simp [girth, z₀, show x = c by simpa [sides] using i]; linarith]⟩
  obtain ⟨e, pe, le, le'⟩ := near ((tiny (4 * (m + 1)) pε).and (gt_mem_nhds one_pos))
  obtain ⟨θ, pθ, lθ, lθ'⟩ := near ((tiny 18 (show 0 < e * (k * (γ / 2)) by positivity)).and (gt_mem_nhds pε))
  have pη := mul_pos pε pθ; have pv := volume_pos (m := m) pd c
  simp only [Function.comp, Finset.sum_singleton] at small ratio
  filter_upwards [Ioo_mem_nhdsGT pγ, Ioo_mem_nhdsGT (mul_pos pη (mul_pos pκ pv))] with δ d₁ d₂ ν Y R T lν hY one t₁ t₂ t₃
  filter_upwards [eventually_lower two spare (sub_pos.2 (lν.trans d₁.2)) (by simp) hY ⟨pe, le'⟩ le.le lε pθ lθ.le, eventually_read hY spare.mild pη, eventually_region hY 0]
    with t H read reg q
  have I : Interior A (coords m) (region (shrink A ν) (coords m) t.quality) :=
    (interior_region _).elim fun _ h => ⟨_, add_pos_of_pos_of_nonneg h.1 ν.cast_nonneg, (inner_shrink ..).1 h.2⟩
  obtain ⟨ξ, pξ, inner⟩ := I.union q.interior
  filter_upwards [H, eventually_rack pd pκ, spare.zone, eventually_circle (shrink A γ),
    eventually_frame (A := A) (V := {c}) (β := .single c w + β₀) (d := girth F 1 w s) (d' := girth F 1 w (-s)) two (lt_min pξ pμ)
      (by simpa using ⟨holds.1.trans (by simp), fun h k => (holds.2 h k).trans' (Leaf.negPower_le_negPower.2 (by gcongr; simp))⟩) hF
      (fun x n => miss₀ x fun z => n.not_ge (by simpa [z] using Finsupp.single_nonneg.2 pw.le x)) (by rintro (x | x) <;> simp [girth, s₁, s₂, ps])
      (by rintro (x | x) i; exacts [by simpa [girth], by simpa [girth, z₀, show x = c by simpa [sides] using i]]) pη (-(w * c.depth + h₀)),
    lists_le (Setting.eventually_generic (p := fun _ z => baseWeightValuation z.base β₀ = h₀) (by simpa))] with X H rack zone circle frame e₁ unit home mem
  have flat (j z) (i : z ∈ X.piece j) : ψ z = 0 := by simp [ψ, e₁ j z i, (zone j z i).2 _ hF, Rim.size, (circle j z i).1]
  obtain ⟨J⟩ := rack unit _ T R.cut .rfl t₁ (R.isSwap.left.mono t₂) t₃ R.proj (one ▸ .one) (by simp [one]; linarith)
  have all : (∑ j, J.block j).rank = κ * c.volume m (girth F 1 w s) := J.rank_sum.trans (by simp [one, unit])
  obtain ⟨S, on, cut, sec, bd, count⟩ := frame J _ (max t.quality (q.depth - h₀)) _ (mul_pos pκ (sub_pos.2 ratio)) (R.isSwap.left.mono t₂) (inner_mono inner inf_le_left)
    fun j => ⟨.inl (reg.1 (mem j (X.point_mem j).2)), (flat j _ (X.point_mem j).2).le⟩
  replace sec := (Stable.isSection ..).smul sec (Bop.deep_zero_iff.1 ((Deep.power _).mono pη.le))
  replace bd := (bd.smul (Bop.power K (ε * θ)).1).weaken (w := fun z => Leaf.pw (ψ z)) fun z _ => by grw [deep_iff_nnnorm_le_power.1 (Deep.power (ε * θ)), ← Leaf.pw_add, add_sub_cancel]
  replace on := on.smul (Bop.on_power _ (ε * θ))
  have pure : t.Pure ψ _ := ⟨⟨sec.mono subset_union_left le_sup_left, bd.onto subset_union_left⟩, on.mono (t₂.trans le_sup_left), by rw [map_smul, cut]⟩
  replace count : (1 - ε) * (∑ j, J.block j).rank ≤ (J.read (op (Bop.power K (ε * θ)).1 • S)).count (ε * θ) := by
    rw [map_smul, op_smul_eq_mul, count_mul_power, sub_self, all]
    rw [show R.cut.rank = 1 by simp [one], unit, Finset.sum_singleton] at count; linarith only [count]
  clear cut; generalize op (Bop.power K (ε * θ)).1 • S = S at *
  refine ⟨op (Bop.power K h₀).1 • S, J.read S, on.smul (Bop.on_power ..), J.on_read on .rfl, by grw [← J.sum_read, Bop.rank_mul_le_left, all, small],
    ⟨(sec.mono subset_union_right le_sup_right).smul (deep_iff_nnnorm_le_power.1 (Deep.power _).mono), ((bd.onto subset_union_right).smul _).weaken fun z i => ?_⟩, fun x y sx oy dy eq => ?_⟩
  · have := Potential.log_nonpos_of_le_one (show c.size z.base ≤ 1 from max_le (Roots.norm_lt_one _).le (by simpa using Leaf.negPower_le_negPower.2 (Rat.cast_nonneg.2 c.pos.le)))
    grw [deep_iff_nnnorm_le_power.1 (Deep.power h₀), ← Leaf.pw_add]
    simp only [Leaf.negPower_le_negPower, ψ, map_add, flatWeight_single]; linarith only [lw, mul_le_mul_of_nonneg_left this pw.le]
  refine le_trans (b := ∑ j, X.share (X.leaves j) * ((t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)).read S * y).count ε) ?_ <|
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
      rw [map_smul, op_smul_eq_mul, ((Bop.on_power ∅ _).central y).right_comm, count_mul_power, e₁ j _ (X.point_mem j).2, add_sub_cancel_right])
      (by have := X.covolume_pos; unfold Listing.share; positivity)
  replace H : R.cut.rank * t.fractionData.rank * ((J.read S * y).len θ - 14 * ε * θ * (∑ j, J.block j).rank) ≤ ∑ j, (J.block j).rank * _ :=
    H mem home (fun j z i => by
      simpa [flat j z i, ← mul_add, pk] using (slope _ (set_anti _ (half_pos pγ).le (zone j z i).1.1)).2.2 (circle j z i).1.le (circle j z i).2)
      (J.mono t₂) pure pure (show (∑ j, J.block j).rank - (J.read S).count _ ≤ ε * (∑ j, J.block j).rank by linarith only [count]) oy dy
  replace H := H.trans <| Finset.sum_le_sum (g := fun j => (1 + ε) * θ * (∑ j, J.block j).rank *
      (X.share (X.leaves j) * ((t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)).read S * y).count ε)) fun j _ => by
    have := (J.block j).rank_nonneg; have : 0 ≤ θ - -(ε * θ) := by linarith only [pθ, pη]
    beta_reduce
    grw [((read pure.1 ((J.reading mem 0).pt j)).mul (θ := -(ε * θ)) dy (by simp [flat j _ (X.point_mem j).2])).len_le (sub_nonneg.1 this), Bop.count_mono _ lθ'.le]
    rw [all, J.rank, show R.cut.rank = 1 by simp [one], unit, show X.rim j = c from Finset.mem_singleton.1 (X.node j).1.2]; exact le_of_eq (by ring)
  have p := all ▸ mul_pos pκ pv; have pr := t.fractionData.rank_pos
  have l : (1 - 17 * ε) * θ * (∑ j, J.block j).rank ≤ (J.read S * y).len θ - 14 * ε * θ * (∑ j, J.block j).rank := by
    have o : ε * θ ≤ θ := mul_le_of_le_one_left pθ.le (by linarith only [lε])
    rw [eq]; linarith only [sx.le_len_mul (J.read S) θ, all ▸ d₂.2, (J.read S).mul_count_le o, mul_le_mul_of_nonneg_left count (sub_nonneg.2 o), mul_pos (mul_pos pε pη) p]
  rw [← Finset.mul_sum, show R.cut.rank = 1 by simp [one], one_mul] at H
  refine le_of_mul_le_mul_left (H.trans' ?_) (by positivity)
  grw [← l]; linarith only [mul_pos pr (mul_pos (mul_pos pε pη) p)]

end SteinbergForms.Filling.Stokes.Make
