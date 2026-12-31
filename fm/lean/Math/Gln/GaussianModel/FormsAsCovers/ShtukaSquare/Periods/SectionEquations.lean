import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.CoverTotalSpace
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Generation
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section
namespace FormsAsCovers.Blur.Periods
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (vol)
open Toric (points lin)

variable {K F E ι J 𝔾 : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} {Y : Numbers E d} {D D' W : Val E → ℝ}
  {Narrow : ℝ → Set F → Prop} {ε : ℝ} {U : Ultrafilter J}

local notation "R" => UltraPower F late

variable (K Narrow) in
def IsFamily (x : AddChar E F) (S : Set E) (σ : R) : Prop := ∃ s, .mk late s = σ ∧ ∀ δ > 0, ∀ᶠ n in late, ∃ N, Narrow δ N ∧ s n ∈ span Kᵐᵒᵖ (x '' S * N)

variable (Narrow) in
structure IsNarrownessPredicate : Prop where
  mono {δ δ' N} : Narrow δ N → δ ≤ δ' → Narrow δ' N
  copy (g : 𝔖) {δ N} : Narrow δ N → Narrow δ ((g • ·) '' N)

theorem exists_move_all [Countable ι] (J : Site ↪ Site) (s : ι → F) : ∃ g : 𝔖, ∀ i, move J (s i) = g • s i :=
  (exists_move_eq J s).imp fun _ e i => (map_move J (fun s : ι → F => s i) (fun _ _ => rfl) s).symm.trans (congrFun e i)

theorem exists_finite_span {x : AddChar E F} {S N s} (m : s ∈ span Kᵐᵒᵖ (x '' S * N)) : ∃ T ⊆ S, T.Finite ∧ s ∈ span Kᵐᵒᵖ (x '' T * N) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨_, ⟨φ, i, rfl⟩, a, j, rfl⟩ := m; exact ⟨{φ}, by simpa, by simp, subset_span ⟨_, ⟨φ, rfl, rfl⟩, a, j, rfl⟩⟩
  | zero => exact ⟨∅, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨T, l, f, a⟩, T', l', f', b⟩ := And.intro a b
    exact ⟨T ∪ T', union_subset l l', f.union f', add_mem (Submodule.span_mono (by gcongr; simp) a) (Submodule.span_mono (by gcongr; simp) b)⟩
  | smul c _ _ h => exact h.imp fun _ h => ⟨h.1, h.2.1, Submodule.smul_mem _ c h.2.2⟩

theorem map_le_of_keeps (B : Bases K F Y late) {s : ℕ → F} (h : ∀ ε > 0, ∀ᶠ n in late, ∃ N, B.Keeps (W + D) ε N ∧ s n ∈ span Kᵐᵒᵖ (B.x '' points W * N)) :
    (B.Γ D).map (B.act (.mk late s)) ≤ B.Γ (W + D) := (B.map_mk s D).trans_le <| Ambient.of_le_of fun ε p => eventually_pair_iff_eventually_eventually.2 <| (h ε p).mono fun n ⟨N, k, m⟩ => by
  obtain ⟨T, l, f, m⟩ := exists_finite_span m
  exact (k.mul f l).mono fun j => le_trans (excess_le_of_span (tens_subset_span (singleton_subset_iff.2 m) subset_span) subset_span)

theorem exists_sequence [Countable E] [Countable 𝔾] [Countable ι] (B : Bases K F Y U) {γ : 𝔾 → F → F} (base : ∀ g, ∀ δ > 0, ∀ᶠ j in U, Narrow δ (γ g '' B.base j))
    (keeps : ∀ Q, IsPolytope Q → ∀ ε > 0, ∃ δ > 0, ∀ N, Narrow δ N → B.Keeps Q ε N) (h : IsNarrownessPredicate Narrow) (N : ι → Set F) : ∃ B' : Bases K F Y late, B'.x = B.x ∧
      (∀ g, ∀ δ > 0, ∀ᶠ j in late, Narrow δ (γ g '' B'.base j)) ∧ (∀ g, Tendsto (γ g '' B'.base ·) late B'.narrow) ∧
        ∀ Q, IsPolytope Q → ∀ ε > 0, ∃ δ > 0, ∀ i, Narrow δ (N i) → B'.Keeps Q ε (N i) := by
  obtain ⟨𝒢, _, _, two⟩ := exists_sequences (U : Filter J)
  have one {p : J → Prop} (h : ∀ᶠ a in U, p a) : ∀ᶠ f in 𝒢, ∀ᶠ m in late, p (f m) := by simpa using @two (fun a _ => p a) (by simpa)
  have all {α : Type} [Countable α] {p : α → (ℕ → J) → Prop} (h : ∀ a, ∀ᶠ f in 𝒢, p a f) : ∀ᶠ f in 𝒢, ∀ a, p a f := eventually_countable_forall.2 h
  have imp {a : Prop} {p : (ℕ → J) → Prop} (h : a → ∀ᶠ f in 𝒢, p f) : ∀ᶠ f in 𝒢, a → p f := eventually_imp_distrib_left.2 h
  have poly {p : (Val E → ℝ) → (ℕ → J) → Prop} (h : ∀ Q, IsPolytope Q → ∀ᶠ f in 𝒢, p Q f) : ∀ᶠ f in 𝒢, ∀ Q, IsPolytope Q → p Q f :=
    (all fun s : {s : Finset E // s.Nonempty} => h _ ⟨s.1, s.2, rfl⟩).mono fun f h Q ⟨s, n, e⟩ => e ▸ h ⟨s, n⟩
  refine (eventually_const (f := 𝒢)).1 ?_
  filter_upwards [all fun φ => one (B.mem_grid φ),
    poly fun Q q => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l : vol Y Q < w => one ((B.stable q).dimLe Λ p _ (sub_pos.2 l)),
    poly fun Q q => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l : Λ < vol Y Q => imp fun k : (w : ℝ) < 1 => one (stable_lower (B.stable q) p l.le k),
    all fun g => all fun δ : ℚ => imp fun p => one (base g δ p),
    all fun g => poly fun Q q => all fun ε : ℚ => imp fun p : (0 : ℝ) < ε => two (show ∀ᶠ n in U, ∀ᶠ j in U, excess K (B.κ j) (tens (γ g '' B.base n) (B.pad Q j)) (od '' B.pad Q j) ≤ ε from
      let ⟨δ, p, k⟩ := keeps Q q ε p; (base g δ p).mono fun _ h => (k _ h).2),
    all fun i => poly fun Q _ => all fun ε : ℚ => imp fun k : B.Keeps Q ε (N i) => one k.2] with f grid upper lower thin narrow kept
  refine ⟨⟨B.x, B.fixed, B.grid ∘ f, grid, fun _ => B.discrete _, B.base ∘ f, fun _ => B.finite _, B.κ ∘ f, fun _ => B.κ_pos _,
    fun q => isStable_of_rat (by simpa only [add_sub_cancel, comp_apply] using upper _ q) (lower _ q)⟩, rfl, fun g δ p => ?_,
      fun g => (Bases.tendsto_narrow _).2 fun Q q ε p => ?_, fun Q q ε p => ?_⟩ <;> obtain ⟨r, p, l⟩ := exists_rat_btwn p
  · exact (thin g r p).mono fun _ k => h.mono k l.le
  · exact (narrow g Q q r p).mono fun _ k => ⟨(B.finite _).image _, k.mono fun _ k => k.trans l.le⟩
  · exact (keeps Q q r p).imp fun δ k => ⟨k.1, fun i n => ⟨(k.2 _ n).1, (kept i Q q r (k.2 _ n)).mono fun _ k => k.trans l.le⟩⟩

variable [Serves K F] [Fintype ι]

theorem eventually_relation (B : Bases K F Y late) {s : ι → ℕ → F} {φ} {η : ℝ} {m : ℕ} (p : IsPolytope D) (big : 0 < vol Y D) (pη : 0 < η) (pm : 0 < m)
    (h : Rk (B.Γ (lin φ + D)) (⨆ i, (B.Γ D').map (B.act (.mk late (s i)))) ≤ .ofReal (vol Y D * η)) : ∀ᶠ n in late, ∀ᶠ j in late, ∃ (g : 𝔖) (τ : F) (b : ι → F),
      τ ∈ span Kᵐᵒᵖ (B.x '' points D * (g • ·) '' B.base j) ∧ (∀ i, b i ∈ span Kᵐᵒᵖ (B.x '' points D' * (g • ·) '' B.base j)) ∧ 1 - η ≤ m * (3 * η) + ‖τ‖ ∧
        ‖B.x φ * τ - ∑ i, s i n * b i‖ ≤ 3 * η + (m : ℝ)⁻¹ := by
  simp only [B.map_mk, Bases.of_iUnion] at h
  have fin (q : ℕ × ℕ) : (⋃ i, tens {s i q.1} (B.pad D' q.2)).Finite := finite_iUnion fun _ => ((finite_singleton _).image _).mul ((B.finite_pad ..).image _)
  refine (eventually_pair_iff_eventually_eventually.1 (((Ambient.dimLe_of_Rk (fun _ => B.κ_pos _) (fun _ => (B.finite_pad ..).image _) fin (B.isStable_image_od_pad ((Toric.isPolytope_lin φ).add p)).dimLe
    (by positivity) h _ big _ (mul_pos big pη)).and (stable_lower (B.isStable_image_od_pad p) big le_rfl (sub_lt_self 1 pη))).and
      (tendsto_snd_pairFilter.eventually (B.mem_grid φ)))).mono fun n k => k.mono fun j ⟨⟨small, large⟩, grid⟩ => ?_
  obtain ⟨τ, mτ, rank, g, w, nw, -, k⟩ := exists_denominator (K := K) (θ := 3 * η) (Λ := B.κ j * vol Y D) (finite_singleton (B.x φ)) ((B.finite_pad D j).image od) (fin (n, j))
    (by rintro _ rfl _ -; exact .of_fixed (B.fixed · φ)) (mul_pos (mod_cast B.κ_pos j) big) (lt_of_le_of_lt (excess_mono le_rfl (by
      rintro _ ⟨_, rfl, _, ⟨a, i, rfl⟩, rfl⟩
      exact ⟨_, B.mul_mem (Q := lin φ + D) grid i fun _ => le_rfl, by rw [map_mul, (B.scalar φ).odd_eq_self]⟩ : _ ⊆ od '' B.pad (lin φ + D) j) subset_rfl)
        (lt_of_mul_lt_mul_left (small.trans_lt (by linarith [mul_pos big pη])) big.le)) pm
  obtain ⟨y, my, r, mr, e⟩ := Submodule.mem_sup.1 (k _ rfl).2
  have eq (i) : span Kᵐᵒᵖ (tens {s i n} (B.pad D' j)) = (span Kᵐᵒᵖ (od '' B.pad D' j)).map (lmul K (ev (s i n))) := by simp [Submodule.map_span, tens_eq, image_image]
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun i => (span Kᵐᵒᵖ (od '' B.pad D' j)).map (lmul K (ev (s i n)))) y).1
    (by simpa only [Submodule.span_iUnion, eq, Finset.mem_univ, iSup_true] using my)
  choose b mb eb using fun i => (μ i).2
  have := (B.finite j).to_subtype
  obtain ⟨a, ea⟩ := exists_move_all GaussianFoundations.TestsBoundedBy.even (s · n)
  obtain ⟨c, ec⟩ := exists_move_all GaussianFoundations.TestsBoundedBy.odd (Subtype.val : B.base j → F)
  have mem {D z} (m : z ∈ span Kᵐᵒᵖ (od '' B.pad D j)) : a⁻¹ • z ∈ span Kᵐᵒᵖ (B.x '' points D * ((a⁻¹ * c) • ·) '' B.base j) := by
    refine Submodule.span_mono ?_ (copy_mem_span a⁻¹ m)
    rintro _ ⟨_, ⟨_, ⟨_, ⟨ψ, i, rfl⟩, z, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨ψ, i.2, rfl⟩, _, ⟨z, k, rfl⟩, by simp only [map_mul, (B.scalar ψ).odd_eq_self, show od z = c • z from ec ⟨z, k⟩, smul_mul', B.fixed, mul_smul]⟩
  refine ⟨_, _, _, mem mτ, fun i => mem (mb i), by simpa using large.trans rank, le_trans (le_of_eq_of_le ?_ (mr.elim fun _ e => e ▸ rank_mul_le_left .. : ‖r‖ ≤ ‖w‖)) nw⟩
  rw [eq_sub_of_add_eq' e, B.fixed, ← norm_hom (MulSemiringAction.toRingHom 𝔖 F a), MulSemiringAction.toRingHom_apply]
  simp only [smul_sub, Finset.smul_sum, smul_mul', smul_inv_smul, B.fixed, ← ea, ← eb]; rfl

theorem exists_relation (pos : 0 < ε) : ∃ η > 0, ∀ (B : Bases K F Y late), IsNarrownessPredicate Narrow → (∀ δ > 0, ∀ᶠ j in late, Narrow δ (B.base j)) → ∀ {s : ι → R} {φ D D'},
    IsPolytope D → 0 < vol Y D → Rk (B.Γ (lin φ + D)) (⨆ i, (B.Γ D').map (B.act (s i))) ≤ .ofReal (vol Y D * η) → ∃ (τ : R) (b : ι → R),
      IsFamily K Narrow B.x (points D) τ ∧ 1 - ε ≤ ‖τ‖ ∧ (∀ i, IsFamily K Narrow B.x (points D') (b i)) ∧ ‖B.unit φ * τ - ∑ i, s i * b i‖ ≤ ε := by
  obtain ⟨m, pm, lm⟩ := Real.exists_nat_pos_inv_lt (half_pos pos)
  obtain ⟨η, pη, lη⟩ := exists_pos_mul_lt pos (3 * m + 6)
  refine ⟨η, pη, fun B n base s φ D D' p big h => ?_⟩
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  obtain ⟨j, h⟩ := ((eventually_relation B p big pη pm h).mono fun n k => ((base (1 / (n + 1)) Nat.one_div_pos_of_nat).and k).exists).choice
  obtain ⟨g, k⟩ := (h.mono fun _ => And.right).choice
  obtain ⟨τ, k⟩ := k.choice
  obtain ⟨b, k⟩ := k.choice
  have thin {δ : ℝ} (p : 0 < δ) : ∀ᶠ i in late, Narrow δ ((g i • ·) '' B.base (j i)) :=
    (h.and (Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p))).mono fun _ h => n.copy _ (n.mono h.1.1 h.2)
  have : 0 ≤ m * η := by positivity
  refine ⟨_, _, ⟨τ, rfl, fun δ p => ((thin p).and k).mono fun _ h => ⟨_, h.1, h.2.1⟩⟩, ge_of_tendsto (UltraPower.tendsto_rank late τ) (k.mono fun _ h => by linarith [h.2.2.1]),
    fun i => ⟨(b · i), rfl, fun δ p => ((thin p).and k).mono fun _ h => ⟨_, h.1, h.2.2.1 i⟩⟩, ?_⟩
  simp only [comp_apply, Pads.sum_mk, B.unit_eq]
  rw [← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank late _) (k.mono fun _ h => h.2.2.2.trans (by linarith))

variable [Group 𝔾] [DistribMulAction 𝔾 E]

structure Invariant (B : Bases K F Y U) (Narrow : ℝ → Set F → Prop) (γ : 𝔾 → F →ₒ F) : Prop extends IsNarrownessPredicate Narrow where
  one (s) : γ 1 s = s
  mul (g h s) : γ (g * h) s = γ g (γ h s)
  const (g a) : γ g (emb K F a) = emb K F a
  hom_x (g φ) : γ g (B.x φ) = B.x (g • φ)
  base (g) : ∀ δ > 0, ∀ᶠ j in U, Narrow δ (γ g '' B.base j)
  keeps : ∀ Q, IsPolytope Q → ∀ ε > 0, ∃ δ > 0, ∀ N, Narrow δ N → B.Keeps Q ε N
  same (g : 𝔾) : ∀ Q, IsPolytope Q → vol Y (push g Q) = vol Y Q

set_option maxHeartbeats 800000 in
theorem Invariant.generate [Countable E] [Countable 𝔾] [Nonempty ι] {B : Bases K F Y U} {γ : 𝔾 → F →ₒ F} (I : Invariant B Narrow γ) {m} (dim : d = m + 2) {S}
    (ample : ∃ Q, IsPolytope Q ∧ 0 < vol Y Q) (sees : Volume.Sees Y S) {𝔅 : Point S} [MulAction 𝔾 𝔅.C] (fix : 𝔅.Fixed 𝔾) (P : Models ι 𝔾 𝔅 m) {w t C : ℚ} {c : ℝ} {σ : R} (pw : 0 ≤ w) (pt : 0 < t)
    (big : Fintype.card ι * w < w + t) (pε : 0 < ε) (pc : 0 < c) (unit : IsUnit σ) (p : IsPolytope W) (hσ : IsFamily K Narrow B.x (points W) σ)
    (hW : ∀ c, W (𝔅 c) ≤ w * P.lam c + C * 𝔅.e c) : ∃ δ > (0 : ℝ), ∃ (g : ι → 𝔾) (τ : ι → E), (∀ v, τ v ∈ P.twist (g v)) ∧ ∀ φ D D' (C : ℕ), IsPolytope D → IsPolytope D' →
      (∀ c, 𝔅 c φ + D (𝔅 c) ≤ (w + t) * P.lam c + C * 𝔅.e c) → (∀ c, t * P.lam c - δ * P.h c ≤ D' (𝔅 c)) → ∀ᶠ M : ℚ in atTop, ∀ D₁ D₂ (χ : ι → E),
        IsPolytope D₁ → IsPolytope D₂ → M ^ 2 * c ≤ vol Y D₁ → (∀ G ∈ S, D₁ G ≤ D G + M * 𝔅.A G) → (∀ v, ∀ G ∈ S, G (g v • (-(w • τ v) - χ v)) + (D' G + M * 𝔅.A G) ≤ D₂ G) →
          ∃ (τ : R) (b : ι → R), IsFamily K Narrow B.x (points D₁) τ ∧ 1 - ε ≤ ‖τ‖ ∧ (∀ i, IsFamily K Narrow B.x (points D₂) (b i)) ∧
            ‖UltraPower.diag late (B.x φ) * τ - ∑ i, UltraPower.map late (γ (g i)) (σ * UltraPower.diag late (B.x (χ i))) * b i‖ ≤ ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, rfl, thin⟩ := hσ
  choose! N narrow mem using fun (q : ℚ × ℕ) (h : ∃ N, Narrow q.1 N ∧ s q.2 ∈ span Kᵐᵒᵖ (B.x '' points W * N)) => h
  obtain ⟨B', ex, base, lim, keeps⟩ := exists_sequence B I.base I.keeps I.1 N
  let : MulSemiringAction 𝔾 R := {
    smul g := UltraPower.map late (γ g)
    one_smul := (UltraPower.mk_surjective late).forall.2 fun s => (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => I.one _))
    mul_smul g h := (UltraPower.mk_surjective late).forall.2 fun s => by
      change UltraPower.map _ _ _ = UltraPower.map _ _ (UltraPower.map _ _ _); simp only [UltraPower.map_mk, I.mul]
    smul_zero _ := map_zero (UltraPower.map ..), smul_add _ := map_add (UltraPower.map ..), smul_one _ := map_one (UltraPower.map ..), smul_mul _ := map_mul (UltraPower.map ..) }
  have one (N) : γ 1 '' N = N := by simp [I.one]
  let X := B'.total dim sees
  have sym : X.Symmetric 𝔾 := fun g σ _ _ => B'.Rk_push_le (by simpa only [one] using lim 1)
    ⟨⟨.id K, I.const g⟩, (γ g⁻¹).toRingHom, .id K, I.const _, fun s => (I.mul ..).symm.trans (by rw [inv_mul_cancel, I.one])⟩ (ex ▸ I.hom_x g) (lim g) ample (I.same g) σ
  have hσ : X.IsSection (.mk late s) W := ⟨p, fun {D ξ} q m => map_le_of_keeps B' (fun ε pε => by
    obtain ⟨δ, pδ, k⟩ := keeps _ (p.add q) ε pε
    obtain ⟨r, p, l⟩ := exists_rat_btwn pδ
    exact (thin r p).mono fun n h => ⟨_, k _ (I.mono (narrow (r, n) h) l.le), ex ▸ mem (r, n) h⟩) ⟨ξ, m, rfl⟩⟩
  obtain ⟨η, pη, rel⟩ := exists_relation (K := K) (Y := Y) (Narrow := Narrow) (ι := ι) pε
  obtain ⟨δ, pδ, h⟩ := P.generate' sym fix pw pt big (mul_pos pc pη)
  obtain ⟨g, τ, twist, h⟩ := h _ W C unit hσ hW
  refine ⟨δ, pδ, g, τ, twist, fun φ D D' C p p' l l' => ?_⟩
  filter_upwards [h (lin φ + D) D' C (by fun_prop) p' l l', eventually_gt_atTop 0] with M small pM D₁ D₂ χ p₁ p₂ large l₁ l₂
  have pA := 𝔅.isPolytope_A.ratCast_smul pM.le
  rw [← ex]
  refine rel B' I.1 (by simpa only [one] using base 1) p₁ (lt_of_lt_of_le (by positivity) large)
    (le_trans (Rk.mono ?_ (iSup_mono fun v => ?_)) (small.trans (ENNReal.ofReal_le_ofReal (by grw [← mul_assoc, large]))))
  · exact X.mono (by fun_prop) (((Toric.isPolytope_lin φ).add p).add pA) fun G m => (add_le_add le_rfl (l₁ G m)).trans_eq (add_assoc ..).symm
  rintro _ ⟨ξ, m, rfl⟩
  have k := (X.isSection_x (-(w • τ v) - χ v)).smul sym (g v)
  refine ⟨_, X.mono (k.1.add (p'.add pA)) p₂ (l₂ v) (k.2 (p'.add pA) m), ?_⟩
  change X.act (g v • (_ * X.x (χ v))) _ = _
  rw [Total.act_apply, Total.act_apply, ← mul_smul, ← smul_mul', mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel]

end FormsAsCovers.Blur.Periods
