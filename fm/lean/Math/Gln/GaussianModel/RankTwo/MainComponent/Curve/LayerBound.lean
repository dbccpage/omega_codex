import Gln.GaussianModel.RankTwo.MainComponent.Curve.RowProportions

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {Y : I → K.Mod Unit} {a b d k σ τ : ℝ}
  {R : Run 𝓢.grids 𝒰} {t : R.ColSet}

namespace Rect
variable (h : 𝓢.Rect 𝒰 N.familySample a b) (l : Y ≤ N.lat) (p : 0 ≤ k) (r : R.Row) (s : Set 𝓢.grids.Ω) (q : 0 ≤ σ) (i : σ ≤ τ)
include h l p q i

theorem lenLe_excess (most : AtMost R.l t d) (least : AtLeast R.l t (τ + b - k)) :
    ((R.row N).cell s).LenLe (R.of Y ⊓ R.van N (one r) ⊤ σ ⊓ R.van N (one r) t τ) (R.van N (one r) ⊤ τ)
      (𝓢.grids.mean.prob s * (τ - σ) * 𝓢.gaussShare 𝒰 N Y k) := .of_forall fun c lt => (lenLe_or_lenGe ..).resolve_right fun ge => by
  have step (u) (u₀ : 0 ≤ u) : ((R.row N).cell s).LenGe (R.of Y ⊓ R.van N (one r) ⊤ (u + σ)) (tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ (u + τ)) c := by
    obtain ⟨t₀, d₀, most₀, least₀⟩ := exists_cols most u₀
    obtain ⟨t₁, d₁, -, least₁⟩ := exists_cols (x := τ + b) (.of_le most₀) (by linarith [h.snd_nonneg])
    have none (j) : (R.C j).ρ.mass ((⊥ : R.RowSet) j) ≤ u := by simpa
    have low := ge.sub_right ((h.plain.near_row (T := ⊤) r least₁).cell s |>.mono (inf_le_inf_right _ (inf_le_of_left_le (inf_le_of_left_le (of_mono l)))) le_rfl).lenLe
    replace low := (low.shorter (eqn_shorter none most₀ (by simp) fun j => (d₁ j).symm)).mono le_rfl (van_mono le_rfl le_top le_rfl)
    replace low := low.sub_left (Y := R.of Y ⊓ R.van N (one r) ⊤ (u + σ) ⊓ R.van N (one r) (t₀ ⊔ t) (u + τ)) <| Near.lenLe <| Near.cell (s := s) <| by
      rw [van_sup']
      exact .inf (.inf ((Near.of_le (by order)).act _ |>.trans (eqn_near none most₀)) ((Near.of_le (by order)).act _ |>.trans (eqn_van none most₀)))
        (.inf (.of_le (eqn_vanishes none most₀ (inf_le_of_left_le (inf_le_of_left_le (of_mono l))) (.inr le_rfl))) ((Near.of_le inf_le_right).act _ |>.trans (eqn_van none most₀)))
    have zero := (h.plain.near_row (T := ⊤) (Θ := u + τ - k) r (least₀.sup least d₀).weaken).tw k
    rw [show ∀ A B : R.Mod, tw k (A ⊓ B) = tw k A ⊓ tw k B from fun _ _ => funext₂ fun _ _ => Hom.map_inf .., tw_van, tw_van, add_sub_cancel] at zero
    refine ((low.sub_right ((zero.sup (.refl _)).cell s |>.mono ?_ le_rfl).lenLe).mono inf_le_left le_rfl).weaken (by simp)
    intro j ω; simp only [Pi.sup_apply (α' := fun _ => _ → K.Mod Unit), Pi.sup_apply (α' := fun _ => K.Mod Unit), Pi.inf_apply]
    rw [sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (van_mono (t' := t₀ ⊔ t) le_rfl le_top le_rfl j ω)]
    exact le_inf (inf_le_right.trans (sup_comm ..).le) (inf_le_of_left_le inf_le_right)
  have all (n : ℕ) : ((R.row N).cell s).LenGe (R.of Y) (tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ (n * (τ - σ) + σ)) (n * c) := by
    induction n with
    | zero => exact (LenGe.zero _ _).weaken (by simp)
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul (n : ℝ) c, show (n + 1) * (τ - σ) + σ = n * (τ - σ) + τ by ring]
      exact ih.add ((step _ (mul_nonneg n.cast_nonneg (sub_nonneg.2 i))).mono (inf_le_inf_left _ le_sup_right) le_rfl) (sup_le_sup_left van_level _)
  obtain ⟨C, sees⟩ := h.sees_cell l p
  obtain ⟨n, big⟩ := exists_lt_nsmul (sub_pos.2 lt) (𝓢.grids.mean.prob s * σ * 𝓢.gaussShare 𝒰 N Y k + C)
  have := (all n).le (sees _ (add_nonneg (mul_nonneg n.cast_nonneg (sub_nonneg.2 i)) q) R r s).1 fun j => div_pos (mul_pos (R.C j).pos (h.rank_pos _)) (R.C j).γ.pos
  rw [nsmul_eq_mul] at big; linarith

theorem lenLe_cell : ((R.row N).cell s).LenLe (R.of Y ⊓ R.van N (one r) ⊤ σ) (R.van N (one r) ⊤ τ)
    (𝓢.grids.mean.prob s * ((∫ x in σ..τ, (x + b - k)⁺) + (τ - σ) * 𝓢.gaussShare 𝒰 N Y k)) := by
  have m : Monotone fun x => (x + b - k)⁺ := by simpa only [add_sub_assoc] using monotone_line (b - k)
  refine (LenLe.integral (Z := R.van N (one r) ⊤) ((m.add_const (𝓢.gaussShare 𝒰 N Y k)).const_mul (𝓢.grids.mean.prob_nonneg s)) i fun σ τ q' i _ => ?_).weaken
    (by simp [intervalIntegral.integral_add m.intervalIntegrable])
  obtain ⟨t, -, most, least⟩ := (R.long_cols _).exists_subset R.fine_cols (posPart_nonneg (τ + b - k))
  refine (LenLe.add (c := 𝓢.grids.mean.prob s * (τ - σ) * (τ + b - k)⁺) (.of_eventually ?_)
    (h.lenLe_excess l p r s (q.trans q') i (.of_le most) (least.weaken (le_posPart _)))).weaken (by linarith)
  filter_upwards [R.on_ker N, R.lies N.lat] with j o n
  have w : WithinEach ((R.of Y ⊓ R.van N (one r) ⊤ σ) j) (R.van N (one r) t τ j) := withinEach (inf_le_of_left_le (of_mono l)) le_rfl j
  refine ⟨w, (Weight.le_mass_mul (c := (τ - σ) * (τ + b - k)⁺ * (R.row N).unit j) _ (fun ω => ?_) w.bdd).trans_eq (by simp [mul_assoc])⟩
  refine (len_mono_left (inf_le_inf_left _ (van_mono (t' := t) le_rfl le_top le_rfl j ω)) _ ((withinEach (inf_le_of_left_le (of_mono l)) le_rfl j).within ω)).trans
    (((R.C j).len_slice_le o (lies_lat.1 n) (l _) i).trans ?_)
  have e (z) : exc (N.source (R.i j)) (N.ker (R.i j) z) = 𝓢.w (N.familySample (R.i j)).rank := by simp [Fam.ker, h.excess_kernel_eq_weight_rank]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (most j) (sub_nonneg.2 i)) ((R.row N).nonneg j))
  have := (R.C j).γ.pos
  simp [e, Axis.mass, field]

end Rect

theorem rowLen_le_of_cells (m : Level) (Θ φ : ℝ → ℝ) (h : ∀ Λ (R : Run 𝓢.grids 𝒰) (r : R.Row),
    ((R.row N).cell {ω | m (𝓢.base ω) = m Λ}).LenLe (R.of Y) (R.van N (one r) ⊤ (Θ (m Λ))) (𝓢.grids.mean.prob {ω | m (𝓢.base ω) = m Λ} * φ (m Λ))) (ε) (e : 0 < ε) :
    ∀ᶠ i in 𝒰, ∃ᶠ C in 𝓢.grids.filter, ∃ r,
      (𝓢.grids.mean fun ω => C.rowLen (N.ker i) (Y i) (Θ (m (𝓢.base ω))) r ω) ≤ ((∫ Λ, φ (m Λ)) + ε) * 𝓢.w (N.familySample i).rank := by
  have elim {p : I → ∀ C : Grid K P 𝓢.grids.Ω, C.ρ → Prop} (h : ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∀ r, p i C r) : ∀ᶠ i in 𝒰, ∃ᶠ C in 𝓢.grids.filter, ∃ r, p i C r :=
    h.mono fun _ h => (h.and 𝓢.grids.nonempty).frequently.mono fun _ h => ⟨h.2.some, h.1 _⟩
  refine elim (Run.elim fun R r => ?_)
  have sum (F : ℝ → 𝓢.grids.Ω → ℝ) : (𝓢.grids.mean fun ω => F (m (𝓢.base ω)) ω) = ∑ x ∈ m.range, 𝓢.grids.mean.restrict {ω | m (𝓢.base ω) = x} (F x) := by
    simp only [Weight.restrict_apply, ← Weight.map_sum]
    exact Weight.congr _ fun ω => by simp [Set.indicator]
  obtain ⟨δ, d, small⟩ := exists_pos_of_lt (f := fun δ => #m.range * δ) (c := ε) (by simpa)
  filter_upwards [R.eventually (.of_forall fun _ => 𝓢.grids.law.and 𝓢.plane_pt), (eventually_all_finset m.range
    (p := fun x j => (𝓢.grids.mean.restrict {ω | m (𝓢.base ω) = x} fun ω => len (Y (R.i j)) (R.van N (one r) ⊤ (Θ x) j ω)) ≤
      (𝓢.grids.mean.prob {ω | m (𝓢.base ω) = x} * φ x + δ) * (R.row N).unit j)).2 (m.forall_mem_range.2 fun Λ => (h Λ R r δ d).mono fun _ h => h.2)] with j ⟨law, plane⟩ h
  have mean := law (r j) (Classical.arbitrary _) _ (Level.bdd (m.map φ) 𝓢.plane)
  rw [𝓢.mean_level] at mean
  simp only [plane, MeasureTheory.SimpleFunc.map_apply, sum fun x _ => φ x] at mean
  refine (Grid.mean_len_le_iff ..).2 ((sum fun x ω => len (Y (R.i j)) (R.van N (one r) ⊤ (Θ x) j ω)).trans_le ((sum_le_sum h).trans ?_))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [← mean, sum_add_distrib] using small.le) ((R.row N).nonneg j)

end RankTwoForms.Component.Surface
