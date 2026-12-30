import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Theta
import Gln.GaussianModel.MaassForms.Descent.Limit.Rigidity
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Set Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Maass (Profile)
open Hodge (height)
open Grand.Variety (late Consts)
open scoped Matrix Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {a : Size n} {𝔾 : Subgroup (Label n)} {W t δ η ε s : ℝ} {E : Type} [VField E] {α₀ α α₁ : Profile (FarGroup n)} {B U : Set (V n)}

omit [HasField n] in
theorem exists_plateau (b : IsCompact B) (p : 0 ≤ s) : ∃ ψ : Profile (FarGroup n), (∀ u, ψ (shift u) ≤ s) ∧ ∀ u ∈ B, ψ (shift u) = s := by
  obtain ⟨φ, one, -, c, range⟩ := exists_continuous_one_zero_of_isCompact b isClosed_empty (disjoint_empty _)
  exact ⟨.ofFun (G := FarGroup n) (fun u => s * φ u) (fun u => mul_nonneg p (range u).1) (continuous_const.mul φ.2) c.mul_left,
    fun u => mul_le_of_le_one_right p (range u).2, fun u m => (congrArg (s * ·) (one m)).trans (mul_one s)⟩

omit [HasField n] in
theorem IsThin.about_le (h : IsThin α₀ U α) (le : ∀ u, α₀ (shift u) ≤ s) (top : ∀ u ∈ U + B, α₁ (shift u) = s) (z) {u} (m : u ∈ B) : α.about (z + u) ≤ α₁.about z :=
  Maass.Divisor.le_def.2 fun y => by
    suffices α (shift (y - (z + u))) ≤ α₁ (shift (y - z)) by simpa
    by_cases e : α (shift (y - (z + u))) = 0
    · exact e ▸ α₁.nonneg _
    obtain ⟨g, k⟩ := h.similar
    rw [top _ ⟨_, h.sub (subset_tsupport _ e), u, m, by dsimp only; abel⟩, k]; exact le _

omit [HasField n] in
theorem HasSmallMeanDefect.mono {J : Jets E α W} {D} (h : HasSmallMeanDefect J η δ B D) (l : δ ≤ ε) : HasSmallMeanDefect J η ε B D :=
  ⟨h.1, h.2, h.3.imp fun _ ⟨far, sound, mean⟩ => ⟨⟨far.prob, fun m u i => (far.le m u i).trans (by linarith)⟩,
    fun Z Λ o k => le_trans (by nlinarith [rk_nonneg Z]) (sound Z Λ o k), mean.trans l⟩⟩

theorem Chart.IsSound.healthy [Fact (0 < η)] {C : Chart S W t δ} {val : S.R₁ → E} {ν} (h : C.IsSound val ν ε) (far : Curves.Far B δ ν) (p : 0 < δ) (small : 29 * δ ≤ 1)
    {J : Jets E C.α W} {ϖ : E} (pure : HasOrder s ϖ) (comm : ∀ b, Commute ϖ b) (deep : ε + s ≤ δ * η) (reads : ∀ a, Reads (2 * δ) J a (ϖ * val (C.p (C.cell a)))) :
    HasSmallMeanDefect J η (2 * (2 * δ) + 29 * δ) B fun a => 1 + 29 * δ - size η (ϖ * val (C.p (C.cell a))) / J.unit := by
  obtain ⟨k, wide, rare⟩ := h
  let _ : MeasurableSpace C.ι := ⊤
  refine Equation.healthy reads ((measurable_from_top (f := fun i => size η (ϖ * val (C.p i)))).comp (measurable_to_countable' C.measurable))
    ⟨far.prob, fun m u i => (far.le m u i).trans (by linarith)⟩ (by positivity) (by linarith) small wide
    ((measure_mono fun a b c int => ?_).trans (rare.trans (ENNReal.ofReal_le_ofReal (by linarith))))
  have key := (le_size _ p.le (by linarith)).trans (b c int)
  simp only [Function.comp_apply, ← (comm _).left_comm, ← Finset.mul_sum, pure.rks_mul_left] at key
  exact (rks_mono _ (le_sub_iff_add_le.2 deep)).trans (le_of_mul_le_mul_left (key.trans (by nlinarith)) (by linarith))

variable (L n) in
theorem exists_full (p : 0 < W) : ∃ T, Value.Full (Sht.line (matrices L) n) W T := by
  obtain ⟨T, m, w, -⟩ := (Sht.line (matrices L) n).exists_frame W countable_empty
  obtain ⟨U, c, top, -⟩ := Maass.Descent.Limit.exists_frame_top T (p.trans_eq w.symm)
  exact ⟨U, (Sht.isGeneric _ n).isFull_line T m U c, c.width.trans w, top⟩

variable (h : Facts S 𝓖 K)

noncomputable def chain (P : Places S 𝓖) (j) (side : j ∈ [S.y, S.x] := by simp) : P.Index → Chain n := (exists_jets h P side).choose

theorem isChainAt (P : Places S 𝓖) (j) (side : j ∈ [S.y, S.x] := by simp) : IsChainAt P j (chain h P j side) := (exists_jets h P side).choose_spec.1

noncomputable def heights (a : Size n) (P : Places S 𝓖) (x : P.Index) : ℝ := a (chain h P S.y (by simp) x) + a (chain h P S.x (by simp) x)

theorem heights_nonneg (a P x) : 0 ≤ heights h a P x := add_nonneg (a.nonneg _) (a.nonneg _)

def Parted (a : Size n) (r : ℝ) (A A' : Set (Label n)) : Prop := ∃ θ > 0, ∃ t ≥ 0, ∃ C ≥ 0, ∀ (P : Places S 𝓖) w,
  Under A (t, t) θ r P w → Under A' (t, t) θ r P w → ∀ᵐ x ∂P.μ, ∀ η ∈ w x, η ≤ C * heights h a P x

theorem eventually_moves (b : IsCompact B) (u : U ∈ 𝓝 0) : ∀ᶠ g : Label n in 𝓝 1, ∀ x ∈ B, g.1.1 *ᵥ x - x ∈ U :=
  b.eventually_forall_of_forall_eventually fun x _ =>
    (((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec continuous_snd).sub continuous_snd).tendsto' ((1 : Label n), x) 0 (by simp) u

set_option maxHeartbeats 1600000 in
theorem exists_local (hodge : IsHodge S 𝓖 a 𝔾) (frames : HasFrames S 𝓖) : ∃ r > 0, ∀ᶠ l : Label n × Label n in 𝓝 1, l.1 ≠ l.2 →
    ∃ A ∈ 𝓝 l.1, ∃ A' ∈ 𝓝 l.2, Parted h a r A A' := by
  obtain ⟨α₀, U, cU, frames⟩ := frames
  obtain ⟨Q, cQ, nQ⟩ := exists_compact_mem_nhds (0 : V n)
  have zero := mem_of_mem_nhds nQ
  obtain ⟨M, top⟩ := (α₀.continuous.comp shift.continuous).bddAbove_range_of_hasCompactSupport α₀.hasCompactSupport
  replace top (u : V n) : α₀ (shift u) ≤ M := top ⟨u, rfl⟩
  have pM := (α₀.nonneg _).trans (top 0)
  obtain ⟨α₁, le₁, eq₁⟩ := exists_plateau (cU.add (isCompact_sub (cQ.add cQ) cQ)) pM
  have c₁ : IsCompact (tsupport (α₁ ∘ shift)) := α₁.hasCompactSupport
  obtain ⟨ψ, -, eq₂⟩ := exists_plateau (isCompact_sub ((cQ.add cQ).add c₁) c₁) (add_nonneg pM pM)
  obtain ⟨C, pC, main⟩ := depth_lt α₀ cU cQ nQ a.ne_zero
  have := ψ.mass_nonneg
  obtain ⟨W, frames, one, W₁, W₂⟩ := (frames.and_eventually ((eventually_ge_atTop 1).and ((eventually_ge_atTop (8 * (2 * ψ.mass + 1))).and
    (eventually_ge_atTop (256 * C * (2 * ψ.mass + 1) ^ 2))))).exists
  have pW : 0 < W := by positivity
  obtain ⟨r, pr, er⟩ : ∃ r > 0, r * W = 2 * ψ.mass + 1 := ⟨_, by positivity, div_mul_cancel₀ _ pW.ne'⟩
  rw [← er] at W₁ W₂
  obtain ⟨B₀, c₀, main⟩ := main W one
  obtain ⟨T, full⟩ := exists_full L n pW
  refine ⟨4 * r, by positivity, ?_⟩
  have inv := (continuous_inv.tendsto' (1 : Label n) 1 inv_one).eventually (eventually_moves c₁ nQ)
  filter_upwards [((continuous_snd.inv.mul continuous_fst).tendsto' (1 : Label n × Label n) 1 (by simp)).eventually (eventually_moves c₀ nQ),
    ((eventually_moves c₀ nQ).and inv.eventually_nhds).prod_nhds inv.eventually_nhds] with ⟨l, l'⟩ near ⟨⟨near', nl⟩, nl'⟩ ne
  let f (g : Label n) : V n →+ V n := g.1.1.mulVecLin
  have comp : (f l').comp (f (l'⁻¹ * l)) = f l := AddMonoidHom.ext fun x => (Matrix.mulVec_mulVec ..).trans (congrArg (fun g : Label n => g.1.1 *ᵥ x) (mul_inv_cancel_left l' l))
  obtain ⟨X, B, cB, δ₀, p₀, main⟩ := main (f (l'⁻¹ * l)) (f l') (fun e => ne (inv_mul_eq_one.1 (Subtype.ext (Units.ext (Matrix.mulVec_injective
    (funext fun x => (DFunLike.congr_fun e x).trans (Matrix.one_mulVec x).symm))))).symm) fun x m => ⟨near x m, by rw [← AddMonoidHom.comp_apply, comp]; exact near' x m⟩
  obtain ⟨C', main, pC'⟩ := (((tendsto_id.atTop_div_const (two_pos (α := ℝ))).eventually main).and (eventually_ge_atTop 0)).exists
  obtain ⟨δ, pδ, δ₁, δ₂, δ₃⟩ : ∃ δ > 0, δ ≤ δ₀ / 33 ∧ δ ≤ 1 / 29 ∧ δ ≤ r / 6 := ⟨min (δ₀ / 33) (min (1 / 29) (r / 6)), by positivity, by simp⟩
  obtain ⟨t, pt, frames⟩ := frames δ pδ
  obtain ⟨θ, pθ, nearly⟩ := exists_nearly S full α₁ ψ X (r := r) ((div_lt_iff₀ pW).2 (by linarith))
  let A (l : Label n) := {g : Label n | (∀ x ∈ X, (g⁻¹ * l).1.1 *ᵥ x - x ∈ Q) ∧ ∀ x ∈ tsupport (α₁ ∘ shift), g⁻¹.1.1 *ᵥ x - x ∈ Q}
  have nhd (l : Label n) := ((continuous_inv.mul_const l).tendsto' l 1 (by simp)).eventually (eventually_moves X.finite_toSet.isCompact nQ)
  refine ⟨A l, (nhd l).and nl, A l', (nhd l').and nl', θ, pθ, t, pt.le, 2 * (C' + 2 * t / δ), by positivity, fun P w low low' => ?_⟩
  suffices key : ∀ ε > 0, ∀ᵐ x ∂P.μ, ∀ η > 0, 2 * η ∈ w x → ε + 2 * t * heights h a P x ≤ δ * η → η < C' * heights h a P x by
    filter_upwards [ae_all_iff.2 fun m : ℕ => key (1 / (m + 1)) (by positivity)] with x key η m
    by_contra! big
    have p := heights_nonneg h a P x
    have k : 2 * t * heights h a P x < δ * (η / 2) := (div_lt_iff₀' pδ).1 (by linear_combination big / 2 + mul_nonneg pC' p)
    obtain ⟨i, k⟩ := exists_nat_one_div_lt (sub_pos.2 k)
    have := key i (η / 2) (half_pos (lt_of_le_of_lt (by positivity) big)) (by rwa [mul_div_cancel₀ _ two_ne_zero]) (by linarith)
    linarith [show 0 ≤ 2 * t / δ * heights h a P x by positivity]
  intro ε pε
  obtain ⟨𝓒, count, thin, sound⟩ := frames B cB ∅ countable_empty S.y (by simp) P ε pε
  obtain ⟨𝓒', count', thin', sound'⟩ := frames B cB _ (T.countable.union (count.biUnion fun C _ => C.countable)) S.x (by simp) P ε pε
  have dis {C C'} (m : C ∈ 𝓒) (m' : C' ∈ 𝓒') : Disjoint (T.sites ∪ C.sites) C'.sites := (thin' _ m').2.symm.mono_left (union_subset_union_right _ (subset_biUnion_of_mem m))
  have binds {l} (low : Under (A l) (t, t) θ (4 * r) P w) : ∀ᵐ x ∂P.μ, ∀ C ∈ 𝓒, ∀ C' ∈ 𝓒', ∀ (k : ℕ) (g : Fin k → C.ι × C'.ι),
      k * (3 * (2 * δ) * (C.α.mass / W * (C'.α.mass / W))) ≤ 2 * r ∧
      (∃ z z', ∀ i, ∃ y : X, ∃ u ∈ Q, ∃ u' ∈ Q + Q - Q, (C.cell (z + f l y + u), C'.cell (z' + y + u')) = g i) →
      ∀ τ ∈ w x, ∀ η ∈ Ico 0 τ, ∀ c : Fin k → P.Field x, (∀ i, 0 ≤ v (c i)) → rks η (∑ i, c i * P.val x (C.pair C' (g i))) ≤ 2 * (4 * r) := by
    refine (ae_ball_iff count).2 fun C m => (ae_ball_iff count').2 fun C' m' => ae_all_iff.2 fun k => ae_all_iff.2 fun g => eventually_imp_distrib_left.2 fun ⟨few, z, z', pairs⟩ =>
      ae_column h (by positivity) (show 0 ≤ (t, t) from ⟨pt.le, pt.le⟩) (by nlinarith) low (fun _ => C.deg_pair C' _) fun c poly =>
        (nearly (by linarith) C C' (dis m m') (A l) (z + f l ·) (z' + ·) (fun g mem => ⟨g⁻¹.1.1 *ᵥ z - z', fun y s s' p p' => ?_⟩) g (fun i => ?_) c poly).mono le_rfl (by linarith)
    · refine (add_le_add (le₁ s) (le₁ s')).trans (eq₂ _ ?_).ge
      convert sub_mem_sub (add_mem_add (add_mem_add (mem.1 y y.2) (mem.2 s (subset_tsupport _ p.ne'))) (subset_tsupport (α₁ ∘ shift) p.ne')) (subset_tsupport (α₁ ∘ shift) p'.ne') using 1
      simp only [Matrix.mulVec_add, show f l y = l.1.1 *ᵥ y from rfl, Matrix.mulVec_mulVec, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]; abel
    obtain ⟨y, u, mu, u', mu', e⟩ := pairs i
    exact ⟨y, _, _, (thin C m).1.about_le top eq₁ _ (by simpa using sub_mem_sub (add_mem_add mu zero) zero), (thin' C' m').1.about_le top eq₁ _ mu', e⟩
  have cy := isChainAt h P S.y; have cx := isChainAt h P S.x
  have jets {j} (side : j ∈ [S.y, S.x]) (C : Chart S W t δ) := ((exists_jets h P side).choose_spec.2 pt.le C).and
    (ae_all_iff.2 fun i => hodge.poles cy cx t pt.le _ (deg_factor side pt.le (C.mem i)))
  obtain ⟨𝓜, -, scalar, pole⟩ := hodge.exists_scalars cy cx (t := 2 * t) (by positivity)
  filter_upwards [sound, sound', binds low, binds low', (ae_ball_iff count).2 fun C _ => jets (j := S.y) (by simp) C, (ae_ball_iff count').2 fun C _ => jets (j := S.x) (by simp) C, pole,
    hodge.generic (by simp) cy, hodge.generic (by simp) cx, (ae_ball_iff count).2 fun C _ => (ae_ball_iff count').2 fun C' _ => ae_all_iff.2 fun i : C.ι × C'.ι =>
      P.mul (deg_fst (C.mem i.1)).isFunction (deg_snd (C'.mem i.2)).isFunction]
    with x ⟨D, m, ν, far, good⟩ ⟨D', m', ν', far', good'⟩ bind bind' jet jet' ⟨σ, mσ, s, pure, s₁, s₂⟩ gen gen' mul η pη mem deep
  have : Fact (0 < η) := ⟨pη⟩
  obtain ⟨ϖ, fix, pure⟩ : ∃ ϖ : P.Field x, (∀ γ : 𝔖, γ • ϖ = ϖ) ∧ HasOrder s ϖ :=
    ⟨Ring.inverse (P.val x σ), fun γ => by rw [smul_inverse, ← P.copy, (scalar σ mσ).2], by simpa using pure.inverse⟩
  have comm (b : P.Field x) : Commute ϖ b := (Apart.of_fixed fix).commute
  change s ≤ _ * heights h a P x at s₁; change _ * heights h a P x ≤ _ at s₂
  have int : 0 ≤ v ϖ := le_trans (EReal.coe_nonneg.2 (by linarith)) pure.le
  obtain ⟨⟨J, line, whole, sites, unit, kills⟩, poles⟩ := jet D m
  obtain ⟨⟨J', line', whole', sites', unit', kills'⟩, poles'⟩ := jet' D' m'
  have reads (b) : Reads (2 * δ) J b (ϖ * valueAt P x S.y t (D.p (D.cell b))) :=
    ⟨whole, le_v_mul_of_le (r := 0) pure.le (poles _) (by rw [← heights]; linarith), fun e l => by grw [mul_assoc, rank_mul_le_right, kills b e l]⟩
  have reads' (b) : Reads (2 * δ) J' b (ϖ * valueAt P x S.x t (D'.p (D'.cell b))) :=
    ⟨whole', le_v_mul_of_le (r := 0) pure.le (poles' _) (by rw [← heights]; linarith), fun e l => by grw [mul_assoc, rank_mul_le_right, kills' b e l]⟩
  refine lt_of_lt_of_le (b := id C' / 2 * (height a.exp (chain h P S.y (by simp) x) + height a.exp (chain h P S.x (by simp) x))) ?_
    (by rw [heights, id]; linear_combination C' / 2 * (a.lower gen + a.lower gen'))
  refine main _ _ (thin D m).1 (thin' D' m').1 _ J J' _ _ line line' gen gen' η pη _ _ ((good.healthy far pδ (by linarith) pure comm (by linarith) reads).mono (by linarith))
    ((good'.healthy far' pδ (by linarith) pure comm (by linarith) reads').mono (by linarith)) (16 * r) (by positivity) (le_of_mul_le_mul_left (by linarith) pW) fun g mg z z' => ?_
  obtain ⟨l, rfl, bind⟩ : ∃ l, f l = g ∧ ∀ (k : ℕ) (g : Fin k → D.ι × D'.ι), k * (3 * (2 * δ) * (J.unit * J'.unit)) ≤ 2 * r ∧
      (∃ z z', ∀ i, ∃ y : X, ∃ u ∈ Q, ∃ u' ∈ Q + Q - Q, (D.cell (z + f l y + u), D'.cell (z' + y + u')) = g i) →
      ∀ τ ∈ w x, ∀ η ∈ Ico 0 τ, ∀ c : Fin k → P.Field x, (∀ i, 0 ≤ v (c i)) → rks η (∑ i, c i * P.val x (D.pair D' (g i))) ≤ 2 * (4 * r) := by
    rw [unit, unit']
    obtain rfl | rfl := List.mem_pair.1 mg
    exacts [⟨l, comp.symm, bind D m D' m'⟩, ⟨l', rfl, bind' D m D' m'⟩]
  have pos := mul_pos J.unit_pos J'.unit_pos
  have small : J.unit * J'.unit ≤ 1 := by
    rw [unit, unit']; have := D.pos; have := D'.pos
    exact (mul_le_of_le_one_left (by positivity) ((div_le_one pW).2 (by linarith [D.wide]))).trans ((div_le_one pW).2 (by linarith [D'.wide]))
  obtain ⟨k, many, few⟩ : ∃ k : ℕ, r < k * (3 * (2 * δ) * (J.unit * J'.unit)) ∧ k * (3 * (2 * δ) * (J.unit * J'.unit)) ≤ 2 * r :=
    ⟨_, (div_lt_iff₀ (by positivity)).1 (Nat.lt_succ_floor _), by
      grw [Nat.cast_succ, Nat.floor_le (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), small]; linarith⟩
  obtain ⟨Λ, iΛ, large, obeys⟩ := exists_kernel (η := η) (k := k) (r := 2 * (4 * r)) (s := 48 * δ * (J.unit * J'.unit))
    (M := fun i : X × Q × ↥(Q + Q - Q) => ϖ * valueAt P x S.y t (D.p (D.cell (z + f l i.1 + i.2.1))) * (ϖ * valueAt P x S.x t (D'.p (D'.cell (z' + i.1 + i.2.2)))))
    (fun _ => v_mul_nonneg (reads _).int (reads' _).int) (fun j le g c ic => (size_le_rks _).trans <| le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i _ => by
      rw [Chart.pair, mul D m D' m', mul_assoc (c i), (comm _).mul_mul_mul_comm]; rfl)) <|
      bind j (fun i => (D.cell (z + f l (g i).1 + (g i).2.1), D'.cell (z' + (g i).1 + (g i).2.2))) ⟨by grw [le, few], z, z', fun i => ⟨_, _, (g i).2.1.2, _, (g i).2.2.2, rfl⟩⟩
        _ mem η ⟨pη.le, by linarith⟩ (c · * (ϖ * ϖ)) fun i => v_mul_nonneg (ic i) (v_mul_nonneg int int)) (by positivity) (by linarith)
  replace dis := (disjoint_union_left.1 (dis m m')).2
  refine ⟨Λ, ⟨⟨iΛ, by simp [whole, whole']⟩, sites ▸ sites' ▸ dis.mono D.subset D'.subset, le_trans (by simp [whole, whole']; linarith) large⟩, fun y my u mu u' mu' => ?_⟩
  have lies (D : Chart S W t δ) {J : Jets (P.Field x) D.α W} (e : J.frame.sites = D.T.sites) (j b) : Lies D.sites (ϖ * valueAt P x j t (D.p (D.cell b)), J.K b) :=
    lies_prod.2 ⟨(D.lies (D.cell b)).of fun g k => by rw [smul_mul', fix, valueAt, ← P.copy, ← map_smul, smul_mul', k, S.Θ_scalar], (J.lies_K.apply b).mono (e ▸ D.subset)⟩
  have k := (div_le_iff₀ pos).2 (obeys (⟨y, my⟩, ⟨u, mu⟩, ⟨u', mu'⟩))
  refine ((reads _).share₂_le (reads' _) ((lies D sites ..).apart (lies D' sites' ..) dis) (by linarith) iΛ).trans ?_
  dsimp only at k; linarith

end FormsAsCovers.Blur.Equation
