import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.LevelCompatibility
import Gln.GaussianModel.SteinbergForms.Sheets.Main
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Adic
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.IndependentLegs

noncomputable section
namespace SteinbergForms.Sheets.Inside
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub Zeros
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots)
open SteinbergForms.Sheets.Lines (evalAt)
variable [SteinbergRankThree.Datum] {σ : Scale} {K K' L : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {θ ε r : ℝ} {α β : Type} [Fintype α] [Fintype β]

theorem markSub_eq (H : Matrix α (Unit ⊕ β) (Bop K)) : (toMap H).ker.map .fst = markSub H := by
  have k (x y) : toMap H (Sum.elim x y) = toMap H.toCols₁ x + toMap H.toCols₂ y := by ext; simp [toMap_apply]
  ext x; rw [mem_map_fst, (Equiv.neg _).exists_congr_left]
  simpa [markSub, Lin.Sub.Rel, k, add_neg_eq_zero] using exists_congr fun _ => eq_comm

theorem size_eq (H : Matrix α (Unit ⊕ β) (Bop K)) : size θ H = markLen H ⊤ θ / θ + markLen H ⊥ θ / θ := by simp [size, markLen, matLen, act_cols (H := H), lat]

theorem markLen_map {j : SitedFieldEmbedding K K'} (s : IsScalingEmbedding j 1) {f : Bop K → Bop K'} (e : ∀ a, val (f a) = j.onMap (val a)) (H : Matrix α (Unit ⊕ β) (Bop K)) (Y) :
    markLen (H.map f) (j Y) θ = markLen H Y θ := by
  have k {β : Type} [Fintype β] (A : Matrix α β (Bop K)) : toMap (A.map f) = j.onMap (toMap A) := by ext; simp [toMap_apply, onMap_toMap_apply, e]
  have a : (toMap H.toCols₁).act (lat Y) ≲ ball 0 := .trans (.of_le (Lin.Map.image_mono _ inf_le_right)) (act_toMap_within _)
  have b := act_toMap_within H.toCols₂
  refine .trans ?_ ((s.len_mod _ _ (by within)).trans (div_one _))
  simp [Lin.Map.act, Hom.map_sup, markLen, show (H.map f).toCols₁ = H.toCols₁.map f from rfl, show (H.map f).toCols₂ = H.toCols₂.map f from rfl, k, Lin.Map.image, ← Hom.map_graph]

variable [AdicField σ K] [AdicField σ K'] {𝒦 𝒦' : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P)

section
variable (A : Matrix α β (Form K)) (p : 0 < ε)
include p

theorem eventually_thin (E : ℝ) (l : 4⁻¹ ≤ E) : ∀ᶠ θ in atTop, ∀ᶠ k in 𝒦,
    ¬Thick (E / ℓ ^ k) {z ∈ discOf half k | matLen (A.map (evalAt k z)) θ / θ ≤ rk (toMap (A.map F.value)).range - ε} := by
  have := mt (F.rank_le_iff A).2 (sub_lt_self _ p).not_ge
  simp only [not_forall, ← Ultrafilter.eventually_not] at this
  obtain ⟨θ, q, s, lt, h⟩ := this
  obtain ⟨δ, a, b, le⟩ := exists_slack lt
  filter_upwards [(tendsto_id.const_mul_atTop (r := δ ^ 2 * 4⁻¹) (by positivity)).eventually_ge_atTop (32 * θ * E)] with Θ big
  filter_upwards [h] with k ⟨z, m, no⟩ thick
  exact no ((Fibre.harnackProperty_forms A k Θ q a b (by gcongr) (by rw [← mul_div_assoc]; grw [big]; simp; ring_nf; rfl) thick z m).trans le)

theorem eventually_generic (q : 0 < r) (s : P.Spread F.pt r) : ∀ᶠ θ in atTop, ∀ᶠ i in uiter 𝒦 P.inner, ∀ y, ‖y - F.pt i‖ < r → ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ →
    rk (toMap (A.map F.value)).range - ε < matLen (A.map (evalAt i.1 (level i.1 y))) θ / θ := by
  obtain ⟨E, thick, l⟩ := ((exists_thick_spread q).and (eventually_ge_atTop 4⁻¹)).exists
  refine (eventually_thin F A p E l).mono fun θ h => eventually_uiter.2 ?_
  filter_upwards [h, P.free thick, P.free (eventually_level_mem pos_half)] with k h thick mem
  by_contra no
  simp only [← Ultrafilter.eventually_not, not_forall, not_lt] at no
  obtain ⟨y, no⟩ := no.choice
  refine h (thick (P.inner k) y _ (fun a => ?_) (no.mono fun j ⟨_, a, b⟩ => ⟨(mem _).2 ((le_half (norm_nonneg _)).2 a), b⟩))
  filter_upwards [no, s k (y a)] with j ⟨lt, _⟩ far
  rwa [Leaf.norm_eq_of_lt (b := F.pt (k, j) - y a) (by simpa using lt.trans_le far)]

theorem eventually_circles (q : 0 < r) : ∀ᶠ θ in atTop, ∀ {J : Type} (l : Filter J) (y : J → Roots Cl) (G : J → Fibre P), (∀ x, ∀ᶠ j in l, r ≤ ‖y j - x‖) →
    (∀ j i, ‖(G j).pt i - y j‖ < r) → ∀ ρ > 0, (∀ j, P.Spread (G j).pt ρ) → ∀ᶠ j in l, rk (toMap (A.map F.value)).range - ε < matLen (A.map (G j).value) θ / θ := by
  have depth {r : ℝ} (q : 0 < r) : ∃ E : ℕ, (ℓ : ℝ) ^ (-E : ℝ) ≤ r := (exists_pow_lt_of_lt_one q Leaf.ell_inv_lt).imp fun _ h => by simpa using h.le
  obtain ⟨E, lE⟩ := depth q
  filter_upwards [eventually_thin F A (half_pos p) (E + 1) (by linarith [E.cast_nonneg (α := ℝ)]), eventually_gt_atTop 0] with θ h θ0 J l y G far near ρ pos spread
  obtain ⟨m, lm⟩ := depth pos
  by_contra! no
  obtain ⟨j, bad, apart⟩ := exists_seq_of_forall_finset_exists _ (fun a b => r ≤ ‖y b - y a‖) fun s _ => (no.and_eventually (s.eventually_all.2 fun a _ => far (y a))).exists
  obtain ⟨k, h, bad, mem, tiny⟩ := (h.and ((eventually_all.2 fun n : Fin (m + 1) => eventually_uiter.1 (((G (j n)).tendsto_len A θ0).eventually_le_const
    (lt_of_le_of_lt (bad n) (sub_lt_sub_left (half_lt_self p) _)))).and
      (((eventually_level_mem pos_half).and (eventually_tiny (Real.rpow_pos_of_pos Leaf.ell_gt_zero (-(E + m))))).filter_mono P.free))).exists
  have mono {a b : ℝ} (l : a ≤ b) := Real.rpow_le_rpow_of_exponent_le Leaf.ell_gt.le (neg_le_neg l)
  refine h (thick_of_kernel (I := Fin (m + 1)) (l := P.inner k) (fun n b => level k ((G (j n)).pt (k, b))) (fun a b => (E + if a = b then (m : ℝ) else 0) / ℓ ^ k)
    (by simp [eq_comm]) (fun _ => by positivity) (fun n => (bad n).mono fun _ => .intro ((mem _).2 ((le_half (norm_nonneg _)).2 (Fibre.small ..)))) (fun a b x => ?_) fun a => ?_)
  · split_ifs with e
    · exact (spread _ k _).mono fun _ l => level_far tiny ((mono (by simp)).trans (lm.trans l))
    have : r ≤ ‖y (j a) - y (j b)‖ := (lt_or_gt_of_ne e).elim (fun l => (apart a b l).trans_eq (norm_sub_rev ..)) (apart b a)
    refine .of_forall fun w => level_far (tiny.trans_le (mono (by simp))) ((mono (by simp)).trans (lE.trans (this.trans_eq (Leaf.norm_eq_of_lt ?_).symm)))
    rw [sub_sub_sub_comm, sub_eq_add_neg]
    exact ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (near ..) ((norm_neg _).trans_lt (near ..)))).trans_le this
  rw [← Finset.sum_div, div_mul_eq_mul_div]; gcongr
  simp [Finset.sum_add_distrib]; linarith

end

variable [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {e : Maass.PPoint N.field K} {φ : Z}
  {s : Sheet N e φ 𝒦} {X : L.Sub Unit}

def Mark.total (M : Mark (Form K)) (F : Fibre P) : ℝ := rk (toMap (M.H.map F.value)).range + rk (toMap (M.H.toCols₂.map F.value)).range

theorem Mark.tendsto_dist (M : Mark (Form K)) (F : Fibre P) (p : 0 < θ) (Y) (_ : HasLim (K := fun _ => K) Y) :
    Tendsto (fun i => dist (mark θ (M.at i.1 (F.pt i))) (redMod θ (Y i))) (uiter 𝒦 P.inner) (𝓝 (dist (mark θ (M.H.map F.value)) (redMod θ (P.V.lim Y)))) :=
  tendsto_dist_mark p P.V (M.H.map F.sample) Y

theorem Mark.tendsto_size (M : Mark (Form K)) (F : Fibre P) (p : 0 < θ) :
    Tendsto (fun i => size θ (M.at i.1 (F.pt i))) (uiter 𝒦 P.inner) (𝓝 (size θ (M.H.map F.value))) := (F.tendsto_len M.H p).add (F.tendsto_len M.H.toCols₂ p)

include F in
theorem exists_mark (h : s.FromLines) (m : Θ.field X) (p : 0 < ε) : ∃ (M : Mark (Form K)) (r : ℝ), M.Pins (fun j => e (N.act (φ ^ j) X)) r ∧
    ∀ {P : Power K 𝒦} (F : Fibre P), 2 * r + 1 - rk X ≤ M.total F + 6 * ε ∧ dist (markSub (M.H.map F.value)) (s.leg F X) ≤ 2 * ε := by
  obtain ⟨⟨e', emb⟩, G, A, gen, real⟩ := h
  obtain ⟨E, eq⟩ : ∃ E : ℕ → PartialFieldEmb N.field K, ∀ n {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → e (N.act (φ ^ n) X) = E n X :=
    ⟨fun n => e'.comp (N.act (φ ^ n)) fun _ _ _ => N.act.mem _, fun n _ _ _ k => (emb _ _ (N.act.mem _ k)).symm⟩
  obtain ⟨X', k, near⟩ := Metric.mem_closure_iff.1 (SubField.adjoin_iff_span.1 (gen.ge m)) ε p
  replace m := N.le m
  have mA (p : Equiv.Perm Site × G) : N.field (perm p.1 (A p.2)) := N.le (gen.le (by simp))
  obtain ⟨n, π, T, c, rep⟩ := Class.adjoin_iff_pi.1 k
  have mT := N.act.constants_le c
  have m' : N.field X' := rep ▸ Class.relImage _ mT (N.field.pi (mA <| π ·))
  obtain ⟨α, β, _, _, H, d, pins⟩ : Tracks F (s.leg F X') (E · X') ε := by
    have val {Ω : Lin} [Tensor Ω] (y : PartialFieldEmb N.field Ω) : y X' = ((y T).relImage (.pi fun k => y (perm (π k).1 (A (π k).2)))).map 1 := by
      rw [← rep, y.map_relImage mT (N.field.pi (mA <| π ·)), y.map_pi (mA <| π ·)]; simp
    have mG (g) : N.field (A g) := by simpa using mA (1, g)
    convert tracks_relImage F (fun k => ((real (π k).2).1.copy F (π k).1).1) (e T) 1 p using 2 with i
    · rw [val, leg_neutral s F c]
      simp only [fun g π => ((real g).1.copy F π).2, (s.leg F).map_perm _ (mG _), (real _).2]
    · rw [val, ← eq _ mT, N.act.const _ c]
      simp only [(E i).map_perm _ (mG _), eq _ (mG _)]
  refine ⟨⟨H⟩, rk (toMap (H.map F.value).toCols₂).range + 2 * ε, pins.mono fun c h => h.mono fun j h => h.mono fun k h θ ζ z n => ?_, fun F' => ?_⟩
  · have a := excess_triangle₄ (redMod θ (E j X)) (redMod θ (E j X')) (mark θ (H.map (evalAt k z)))
    have b := (reducedExcess_le_excess (E j X) (E j X') n.pos).trans ((excess_le_dist₂ ..).trans_eq ((E j).dist_eq m m'))
    simp only [excess_redMod_mark_eq_len_sub (H := H.map (evalAt k z)) (fun _ _ => Lines.norm_evalAt n.mem _) n.pos, ← excMod_eq_excess _ _ n.pos, eq _ m] at a ⊢
    linarith [h n]
  obtain ⟨τ, t⟩ := F.exists_transport F'
  obtain ⟨a, b⟩ := t.expr (E := fun F => markSub (H.map F.2.value))
    (((IsMatrix.ker (φ := values K 𝒦) (f := fun F => toMap (H.map F.2.value)) ⟨H, fun _ => rfl⟩).map .fst).congr fun _ => markSub_eq _)
  rw [← τ.dist_eq a (s.mem F m'), b, s.transport t m'] at d
  replace d : dist (markSub (H.map F'.value)) (s.leg F' X) ≤ 2 * ε := by grw [dist_triangle_right _ _ (s.leg F' X'), (s.leg F').dist_eq m m']; linarith
  refine ⟨?_, d⟩
  have a := rk_inf_preimage (toMap (H.map F'.value).toCols₁) ⊤ (toMap (H.map F'.value).toCols₂).range
  have r : (toMap (H.map F'.value)).range = (toMap (H.map F'.value).toCols₁).image ⊤ ⊔ (toMap (H.map F'.value).toCols₂).range := by
    simpa using congr(span $(act_cols (H := H.map F'.value)))
  rw [exc, ← r, top_inf_eq, ← markSub, rk_top, Nat.card_unique, Nat.cast_one] at a
  have b := (excess_le_dist₂ ..).trans d
  grw [exc, ← le_sup_left, (s.leg F').rk_eq m] at b
  have c : rk (toMap (H.map F.value).toCols₂).range = rk (toMap (H.map F'.value).toCols₂).range := F.rank_eq F' H.toCols₂
  change _ ≤ _ + rk (toMap (H.map F'.value).toCols₂).range + _; linarith

set_option maxHeartbeats 400000 in
theorem lim_leg {e' : Maass.PPoint N.field K'} {s' : Sheet N e' φ 𝒦'} (h : s.FromLines) (h' : s'.FromLines) {τ : SitedFieldEmbedding P.V.K K'} (sc : IsScalingEmbedding τ 1)
    (ord : ∀ {ι : σ → Type} (R : Chart ι) a, (τ.comp P.diag).onMap (ordMap K R a) = ordMap K' R a) (first : ∀ X : L.Sub Unit, e' X = τ (P.diag (e X)))
    {P' : Power K' 𝒦'} (F' : Fibre P') (G : ℕ × P'.J → Fibre P) (q : 0 < r) (spread : P'.Spread F'.pt r)
    (near : ∀ i i', (G i).pt i' - F'.pt i ∈ tiny i.1 ∧ ‖(G i).pt i' - F'.pt i‖ < r) (circle : ∀ k, ∃ ρ > 0, ∀ j, P.Spread (G (k, j)).pt ρ) (m : Θ.field X) :
    (P'.V.lim fun i => τ (s.leg (G i) X)) = s'.leg F' X := eq_of_forall_dist_le fun δ p => by
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt p 200
  have F : Fibre P := G (nonempty_of_neBot (uiter 𝒦' P'.inner : Filter _)).some
  have sj : IsScalingEmbedding (τ.comp P.diag) 1 := by simpa using (P.V.isScalingEmbedding₂ one_pos).comp sc
  obtain ⟨f, val⟩ : ∃ f : Bop K →+* Bop K', ∀ a, val (f a) = (τ.comp P.diag).onMap (val a) :=
    ⟨.mk' ⟨⟨fun a => .mk ((τ.comp P.diag).onMap (val a)) (a.exists_divisible.elim fun _ d => ⟨_, Absolute.Valued.divisible_map sj d⟩), Bop.ext (by simp)⟩,
      fun _ _ => Bop.ext (by simp)⟩ fun _ _ => Bop.ext (by simp), fun _ => Bop.val_mk ..⟩
  obtain ⟨M, a, pins, all⟩ := exists_mark F h m p
  obtain ⟨M', a', pins', all'⟩ := exists_mark F' h' m p
  let W : Mark (Form K') := ⟨M.H.map fun a k => ⟨_, map_mem_holo f (fun c l => norm_le_one_iff.2 (show Divisible 0 _ by
    simpa [val] using Absolute.Valued.divisible_map sj (norm_le_one_iff.1 l))) (fun R a => Bop.ext (by rw [val, val_ordOp, val_ordOp, ord])) (a k).2⟩⟩
  have len (k z Y θ) : markLen (W.H.map (evalAt k z)) (τ (P.diag Y)) θ = markLen (M.H.map (evalAt k z)) Y θ := markLen_map sj val (M.H.map (evalAt k z)) Y
  have sz (k y θ) : size θ (W.at k y) = size θ (M.at k y) := by simp only [size_eq, ← len, Lax.map_top, Lax.map_bot]
  replace pins : W.Pins (fun j => e' (N.act (φ ^ j) X)) a := by simpa only [Mark.Pins, first, len] using pins
  clear_value W
  have rank (j : ℕ) := (e'.rk_eq (N.act.mem (φ ^ j) (N.le m))).trans ((N.act _).rk_eq (N.le m))
  refine le_of_tendsto (tendsto_distMod_atTop ..) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_generic F' M'.H p q spread, eventually_generic F' M'.H.toCols₂ p q spread, eventually_circles F M.H p q,
    eventually_circles F M.H.toCols₂ p q, ((tendsto_matLen (M'.H.map F'.value)).add (tendsto_matLen (M'.H.map F'.value).toCols₂)).eventually_const_lt (sub_lt_self _ p)]
    with θ θ0 g₁ g₂ c₁ c₂ (g : _ < size θ _)
  have := PartialFieldEmb.hasLim (fun i => τ.compPartialFieldEmb (s.leg (G i))) (N.le m)
  suffices dist (mark θ (M'.H.map F'.value)) (redMod θ (P'.V.lim fun i => τ (s.leg (G i) X))) ≤ 120 * ε by
    grw [distMod_eq_dist _ _ θ0, dist_triangle_left _ _ (mark θ (M'.H.map F'.value))]
    linarith [dist_mark_le (H := M'.H.map F'.value) (fun _ _ => F'.norm_value_le _) θ0 (s'.leg F' X), (all' F').2]
  refine le_of_tendsto (M'.tendsto_dist F' θ0 (fun i => τ (s.leg (G i) X)) this) ?_
  obtain ⟨n, one⟩ := exists_level_near (fun _ => pins') rank θ0 p
  obtain ⟨n', two⟩ := exists_level_near (M := Bool.rec M' W) (r := Bool.rec a' a) (Bool.rec pins' pins) rank θ0 p
  have c : ∀ᶠ i in uiter 𝒦' P'.inner, M.total F - 2 * ε < size θ (M.H.map (G i).value) := eventually_uiter.2 (.of_forall fun k => by
    obtain ⟨ρ, pos, h⟩ := circle k
    filter_upwards [c₁ _ _ _ (spread k) (fun j i => (near (k, j) i).2) ρ pos h, c₂ _ _ _ (spread k) (fun j i => (near (k, j) i).2) ρ pos h] with j a b
    exact lt_of_eq_of_lt (by rw [Mark.total]; ring) (add_lt_add a b))
  filter_upwards [g₁, g₂, c, (P'.tendsto_fst.mono_right P'.free).eventually_ge_atTop (n + n')] with i g₁ g₂ c big
  have g (y) (a : ‖y - F'.pt i‖ < r) (b : ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) : 2 * a' + 1 - rk X - size θ (M'.at i.1 y) ≤ 8 * ε := by
    have : _ < size θ (M'.at i.1 y) := add_lt_add (g₁ y a b) (g₂ y a b)
    linarith [(all' F').1, Mark.total.eq_1 M' F']
  obtain ⟨Y, _, lim⟩ := P.V.exists_lim (s.leg (G i) X)
  have key : ∀ᶠ i' in uiter 𝒦 P.inner, dist (mark θ (M'.at i.1 (F'.pt i))) (redMod θ (τ (P.diag (Y i')))) ≤ 40 * ε := by
    have d : dist (mark θ (M.H.map (G i).value)) (redMod θ (P.V.lim Y)) < 4 * ε := by
      have t : rk (toMap (M.H.map (G i).value)).range + rk (toMap (M.H.map (G i).value).toCols₂).range = M.total F := congr($((G i).rank_eq F M.H) + $((G i).rank_eq F M.H.toCols₂))
      rw [lim]; linarith [dist_mark_le (H := M.H.map (G i).value) (fun _ _ => (G i).norm_value_le _) θ0 (s.leg (G i) X), (all (G i)).2]
    filter_upwards [(M.tendsto_dist (G i) θ0 Y ‹_›).eventually_le_const d,
      (M.tendsto_size (G i) θ0).eventually_const_lt c, (P.tendsto_fst.mono_right P.free).eventually_ge_atTop i.1]
      with i' d c le
    have z (k) := mem_of_mem_nhds (tiny_mem k)
    specialize one i.1 (fun _ => i.1) (Bool.rec 0 ((G i).pt i' - F'.pt i)) _ (fun b => ⟨by omega, le_rfl, b.rec (z _) (near ..).1⟩) (F'.small i)
    specialize two i'.1 (Bool.rec i.1 i'.1) (fun _ => 0) _ (by simp [z]; omega) ((G i).small i')
    simp only [Fintype.sum_bool, zero_add, sub_add_cancel] at one two
    have : dist (mark θ (W.at i'.1 ((G i).pt i'))) (redMod θ (τ (P.diag (Y i')))) ≤ 4 * ε := by
      rw [dist_mark (H := M.at i'.1 ((G i).pt i')) (fun _ _ => Lines.norm_evalAt ((G i).level_mem ..) _) θ0] at d
      rwa [dist_mark (H := W.at i'.1 ((G i).pt i')) (fun _ _ => Lines.norm_evalAt ((G i).level_mem ..) _) θ0, len, sz, Emb.rk_eq, Emb.rk_eq]
    grw [dist_triangle4 _ (mark θ (M'.at i.1 ((G i).pt i'))) (mark θ (W.at i'.1 ((G i).pt i')))]
    linarith [g (F'.pt i) (by simpa) (F'.small i), g _ (near i i').2 ((G i).small i'), sz i'.1 ((G i).pt i') θ, (all F).1]
  obtain ⟨o, d⟩ := key.exists
  have : distMod θ (τ (P.diag (Y o))) (τ (s.leg (G i) X)) ≤ 80 * ε := by
    rw [sc.distMod_eq _ _ θ0, mul_one, ← lim]
    refine le_of_tendsto (ValuedProd.tendsto_distMod_lim P.V (.of_forall fun _ => one_pos) (fun _ => Y o) Y θ0) (key.mono fun i' l => ?_)
    grw [← sj.distMod_eq _ _ θ0, distMod_eq_dist _ _ θ0, dist_triangle_left _ _ (mark θ (M'.at i.1 (F'.pt i)))]
    simp only [SitedFieldEmbedding.comp_apply]; linarith
  rw [distMod_eq_dist _ _ θ0] at this
  exact ((dist_triangle ..).trans (add_le_add d this)).trans (by linarith)

end SteinbergForms.Sheets.Inside
