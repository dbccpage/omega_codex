import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.BoundedBasis
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.KindSequences
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.UpperBounds

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Heights.Complete Filter Topology MeasureTheory RankTwoForms.Congruence.Fibre.Keeps
open RankTwoForms.Integers (Piece DegreeLe Model)

theorem hull_mul_congr {K : Lin} [Tensor K] {P : Type} {w : Weight P} {A B : P → K.Sub Unit} [HasLim A] [HasLim B] (e : ∀ᶠ z in w.ae, A z = B z) (N : K.Sub Unit)
    (V : Samp K P) {Λ : ℝ} (l : 0 ≤ Λ) : (sampledSystem₂ N A * V).hull w Λ = (sampledSystem₂ N B * V).hull w Λ := by
  obtain ⟨S, -, s, n, a⟩ := exists_countable_sites (on_univ N) fun z => on_univ (A z)
  obtain ⟨T, -, t, -, b⟩ := exists_countable_sites (on_univ N) fun z => on_univ (B z)
  obtain ⟨M, C, U, u, d, m, c, -, e'⟩ := V.exists_off (s.union t)
  have : HasLim C := .of_on u c
  have m : On (S ∪ T)ᶜ M := by sites
  have c (z) : On (S ∪ T)ᶜ (C z) := On.mono (c z) (by sites)
  rw [← e', sampledSystem_mul (On.inl n) (On.inl <| a ·) m c, sampledSystem_mul (On.inl n) (On.inr <| b ·) m c,
    Samp.hull_sampled _ (fun z => A z ⊔ C z) _, Samp.hull_sampled _ (fun z => B z ⊔ C z) _]
  exact w.hull_congr_ae (e.mono fun z e => by rw [e])

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (Y : Coordinate W)
  {Φ : Far W} (𝓢 : Component.Surface Φ.K Φ.Pt) (f : SitedFieldEmbedding S.const.lin Φ.K) (𝓒 : Class (Data.lin Φ.K)) {φ : Lattices.Lat → ℝ} (𝒦 : Kinds φ)

theorem map_plain {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f) (s) :
    (Q.plain s).map red = Descent.plain (fun z m => red (Q.value z m)) s := by
  induction s using Multiset.induction with
  | empty => simp [Sample.plain, Descent.plain]
  | cons m s h => simp_all [Sample.plain, Descent.plain, Sample.member, Samp.map_sampled]

structure Stage (k : ℕ) (ℓ : ℝ) where
  X : Heights.Complete.Frame Φ.K Φ.Pt
  (U N : Φ.K.Mod Unit)
  M : Fin 2 → Φ.K.Mod Unit
  valid : X.Valid
  piece : InPiece Y 𝓢 f 𝓒 X (𝒦.n k * 𝒦.r k ^ 2 + ℓ) (𝒦.C k * 𝒦.r k + ℓ)
  large : k ≤ X.κ
  le : U ≤ X.lat
  le_top (j) : M j ≤ N
  mem (j) : 𝓒 (piece.family M N j) ∧ j.elim N M ≤ X.lat ∧ X.lat ≲ j.elim N M

variable {Y 𝓢 f 𝓒 𝒦}

theorem nonempty_leads (R : S.Realises Y) (con : Concrete 𝓢) (type : Descent.IsType φ) (small : ∀ Λ, |φ Λ| ≤ 1 / 4) {ε ℓ : ℕ → ℝ} (s : ∀ k, Stage Y 𝓢 f 𝓒 𝒦 k (ℓ k))
    {𝓜 : Model S Y Φ} (B : ∀ k, 𝓜.Basis f (s k).piece.N ((s k).piece.family (s k).M (s k).N)) (slow : ∀ᶠ k in atTop, 2 * 𝒦.C k ≤ 𝒦.r k)
    (lim : Tendsto ε atTop (𝓝 0)) (pos : ∀ k, 0 < ℓ k) (tiny : ∀ k, 𝒦.C k * ℓ k ≤ 1 / 𝒦.r k ^ 2)
    (chosen : ∀ᶠ k in atTop, Chosen 𝓢 (s k).X (𝒦.r k) (𝒦.C k) (𝒦.n k) (ε k) (ℓ k) ![𝒦.level k, 0] (s k).U (s k).M (s k).N)
    (absorbed : ∀ (c : ∀ k, Fibre.Chart (s k).N) j, Absorbed (Φ.sample R f) 𝓢 𝒦 (fun k => (s k).X) fun k => (c k).fibre (s k).X.kernel ((s k).M j)) :
    Nonempty (Leads 𝓜 𝒦 fun k => ((s k).X, (s k).U)) := by
  choose ψ act pre ae using fun k => (s k).piece.presents.exists_chart ((B k).act.trans ((s k).piece.sup_family (s k).le_top))
  let c (k) : Fibre.Chart (s k).N := ⟨ψ k, ⊤, by simpa using act k⟩
  have (k : ℕ) : HasLim (s k).X.kernel := (s k).valid.hasLim
  have leads (k j) : 𝓜.up ((B k).leads (some j)) = (c k).leads ((s k).M j) := by simp [(B k).up_leads, pre, Chart.leads, c, inf_comm (ball 0), fib_inf_ball_of_nonpos]
  have ker (k) : ∀ᶠ z in 𝓢.g.ae, red ((B k).φ.preimage ((s k).piece.N.kernel Y Φ f z)) = (c k).kernel (s k).X.kernel z :=
    (ae k).mono fun z e => by simp [Chart.kernel, c, e]
  have hull (k Z) {Λ} (l : 0 ≤ Λ) := 𝓢.g.hull_congr_ae ((ker k).mono fun _ => congrArg (Z ⊓ ·)) l
  have le (k) : 4 * ℓ k ≤ 1 / 𝒦.r k ^ 2 := (mul_le_mul_of_nonneg_right (𝒦.le_C k) (pos k).le).trans (tiny k)
  have one (k) := (le k).trans (inv_sq_le 𝒦 k)
  have late {η} (p : 0 < η) : ∀ᶠ k in atTop, 1 / 𝒦.r k ^ 2 ≤ η / 4 := (tendsto_inv_sq 𝒦).eventually_le_const (by positivity)
  have unit (k) : 0 < (s k).X.κ := (s k).valid.κ_pos
  refine ⟨{
    basis := ψ, O k := (s k).piece.N.sys, X k := (B k).X, A k z := (B k).φ.preimage ((s k).piece.N.kernel Y Φ f z), leads k j := (B k).leads (some j)
    ae := con.g ▸ ae, valid k := (s k).valid, has := .of_forall fun k => ⟨(B k).has, (s k).piece.rank⟩
    range k := (c k).image_eq.trans (by simpa only [span_lat, Option.elim] using (span.mono ((s k).mem none).2.1).antisymm ((s k).mem none).2.2.span_le)
    degree := .of_forall fun k => ⟨fun Λ l => ((s k).piece.first Λ l).trans (by linarith [one k]), fun Λ l => ((s k).piece.second Λ l).trans (by linarith [one k]),
      (s k).piece.sys_over (s k).valid⟩
    hasDegree := ⟨2, .of_forall fun k => (B k).degree ((s k).piece.rank ▸ (s k).valid.rank_pos) fun Λ l =>
      ((s k).piece.second Λ l).trans (by nlinarith [one k, 𝒦.le_C k, 𝒦.one_le k])⟩
    within k := act k ▸ (Within.of_le (s k).le).trans ((s k).mem none).2.2
    values := chosen.mono fun k h => ?_
    off k j := On.mono ((B k).on_leads _) (B k).X.disjoint.subset_compl_left
    generates η p := (chosen.and (𝒦.tendsto_r.eventually_ge_atTop η⁻¹)).mono fun k ⟨h, r⟩ => ?_
    near := chosen.mono fun k h => ⟨lat ⊤ ⊓ (ψ k).submodulePreimage ((s k).M 0), inf_le_of_left_le (lat_le_ball _), leads k 0, ?_⟩
    tendsto_κ := tendsto_atTop_mono (fun k => (s k).large) tendsto_natCast_atTop_atTop
    le_hull j η p := ?_, dim_le Λ l η p := ((absorbed c 0).dim_le Λ l η p).mono fun k h => ?_, hull_le t {η Λ} p l := ?_, orders η p := ?_ }⟩
  · rw [act, con.g]; exact h.values.trans (by rw [div_eq_inv_mul, ← one_div]; have := (s k).valid.rank_pos; gcongr; linarith [le k, pos k])
  · have := h.generates (c k)
    have r0 := (s k).valid.rank_pos; have r1 := 𝒦.one_le k; have c4 := 𝒦.le_C k
    rw [← Weight.hull_one, ← hull k _ zero_le_one, Weight.hull_one, ← leads, ← leads, ← 𝓜.up.map_sup, ← con.g] at this
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ((le_div_iff₀ (by positivity)).2 ?_) _) r0.le) this
    calc _ = 𝒦.C k * ℓ k * 𝒦.r k := by ring
      _ ≤ (𝒦.r k)⁻¹ := by grw [tiny]; field_simp; rfl
      _ ≤ η := inv_le_of_inv_le₀ p r
  · rw [(c k).act_coords ((s k).le_top 0)]
    refine (len_mono_right _ le_sup_left ((Within.of_le (h.between 0).le).trans h.within)).trans (((div_le_iff₀ (s k).valid.unit_pos).1 h.near).trans ?_)
    nlinarith [one k, (s k).valid.unit_pos]
  · filter_upwards [chosen, late p, lim.eventually_le_const (show 0 < η / 4 by positivity)] with k h r e
    have := unit k; have := (s k).valid.rank_pos
    rw [con.g, hull k _ (by positivity), leads, ← mul_assoc (𝒦.n k ^ 2)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h.le_hull (c k) j)
    fin_cases j <;> simp <;> linarith [integral_sq_le 𝒦 small type k, le k, min_le_left (∫ Λ, φ Λ ^ 2) (1 / 16)]
  · have := unit k
    rwa [con.g, hull k _ (by positivity), leads, ← Samp.hull_sampled _ ((c k).kernel _) _]
  · obtain ⟨γ, g0, h⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => (absorbed c j).hull_le t p l)).exists
    refine ⟨γ, g0, fun a ha b hb => (eventually_all.2 fun j => h j a ha b hb).mono fun q h t d d' => (eventually_all.2 fun j => h j t d d').mono fun x h j => ?_⟩
    have := unit x.1; have := (inv_pos.2 g0).trans_le ha; have := (inv_pos.2 g0).trans_le hb
    have : HasLim fun z => red ((B x.1).φ.preimage ((s x.1).piece.N.kernel Y Φ f z)) := .of_on (B x.1).X.countable fun z => red.on (𝓜.on_kernel (B x.1).has z)
    refine le_of_eq_of_le ?_ (h j)
    dsimp only
    rw [con.g, hull_mul_congr (ker x.1) _ _ (by positivity), leads, map_plain]; rfl
  · filter_upwards [chosen, late p, slow] with k h r l
    have far := isFar 𝒦 small type l
    have : 1 ≤ 𝒦.C k * 𝒦.r k := one_le_mul_of_one_le_of_one_le far.one_le (𝒦.one_le k)
    exact ⟨_, ⟨le_trans (by linarith) (Nat.le_ceil _), (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩,
      (s k).piece.orders (B k) con h (s k).valid (Fin.forall_fin_two.2 ⟨far, far.zero⟩) (pos k) (by linarith [le k])⟩

end RankTwoForms.Congruence.Fibre.Choice
