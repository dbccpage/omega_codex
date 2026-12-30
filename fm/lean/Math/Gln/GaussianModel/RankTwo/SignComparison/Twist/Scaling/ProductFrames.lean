import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.BaseProducts
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.Main
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.AlgebraicLatticeAbsorption
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.Defs

noncomputable section
namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Heights Heights.Complete Heights.ExactFrameFilter
open Descent (blocksOf)
variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {W W' : Sys Ω} {s : Leg} {a b z κ Λ ε : ℝ}

theorem eventually_mem_pads {V : Variety Ω (Fin 2)} {α : Type*} {F : Filter α} [F.IsCountablyGenerated] {B : α → Sys Ω} {𝒯} (m : 𝒯 ∈ V.pads z) (z0 : 0 < z)
    (box : ∀ p : ℕ → α, Tendsto p (hyperfilter ℕ) F → V.family.Box (B ∘ p) fun _ => z) :
    ∃ ζ > 0, ∀ y > 0, ∀ᶠ p in F, ∃ t, ∀ O κ, V.IsBaseAt t y (ζ / 2) ζ O κ → (O * B p, κ) ∈ 𝒯 := by
  classical
  obtain ⟨t, ε, e, m⟩ := V.eventually_pads.1 m
  have even : ∀ᶠ q : ℝ × α in 𝓝[>] 0 ×ˢ F, ∀ O : Sys Ω, O.Over V.const V.field → (∀ i, ∀ Λ ≥ 0, (V.height i).tilt O Λ ≤ q.1 / 2) →
      ∃ C, Height.IsBox V.height C (fun _ => z) ε ε ∧ ∏ i, C i = O * B q.2 := eventually_of_seq fun q l => by
    by_contra n
    obtain ⟨O, n⟩ := ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1).choice
    simp only [Classical.not_imp] at n
    have zero (i) (Λ : ℕ) : V.family.tilt O i Λ = 0 := V.family.lim_eq <| by
      simpa [Variety.family] using squeeze_zero' (.of_forall fun n => (V.height i).tilt_nonneg (O n) Λ.cast_nonneg) (n.mono fun _ h => h.2.1 i _ Λ.cast_nonneg)
        (by simpa using (l.fst.mono_right nhdsWithin_le_nhds).div_const 2)
    have r : V.family.Rational O := ⟨n.mono fun _ h => h.1, by simp [zero]⟩
    obtain ⟨_, n, h⟩ := (n.and (((r.even_zero (by simp [Varieties.deg, zero])).box (i := 0) (by simp)).mul (box _ l.snd) ε e)).exists
    exact n.2.2 (by simpa [Variety.family] using h)
  obtain ⟨ζ, ⟨even, near⟩, ζ0 : 0 < ζ⟩ := ((even.curry.and ((t.filter fun p => p.1.Over V.const V.field ∧ 0 ≤ p.2).eventually_all.2 fun p h =>
    eventually_near box (fun _ => z0) (Finset.mem_filter.1 h).2.1 (Finset.mem_filter.1 h).2.2 e)).and self_mem_nhdsWithin).exists
  refine ⟨ζ, ζ0, fun y y0 => ?_⟩
  filter_upwards [even, (Finset.eventually_all _).2 fun p h => near p h y y0] with p even near
  refine ⟨t.image fun q => 1 * (B p * q.1), fun O κ b => m _ _ ⟨even O b.over b.tilt, b.pos, fun q h o l => ?_⟩⟩
  simpa using (near q (Finset.mem_filter.2 ⟨h, o, l⟩) b .one (fun i Λ l => ((V.height i).tilt_one l).trans_le (by positivity)) (Finset.mem_image_of_mem _ h)).hull

section
variable {K : Lin} [Tensor K] [ValuedField K] {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} {Z Z' : Sys (Fun K)} {M : Samp K Q.P}

variable (S f s) in
abbrev back (W : Sys Ω) : Sys (Fun K) := sysOver S (legEmb S f s) ((S.act (Member.ofLegs 1 s)⁻¹).sysMap W)

theorem back_mul : back S s f (W * W') = back S s f W * back S s f W' := by simp [back]

theorem over_back (o : W.Over S.const ⊤) : (back S s f W).Over (var S (legEmb S f s)).const (var S (legEmb S f s)).field :=
  (over_iff_fnField ..).2 (over_sysOver S _ (S.over_act.2 o))

theorem Takes.abs_le (z : Takes S (legEmb S f s) f (.ofLegs 1 s) Z Z') (o : W.Over S.const ⊤) (s0 : (0 : ℝ) < s) (a0 : 0 < a) (b0 : 0 < b) (l : 0 ≤ Λ) (k0 : 0 < κ)
    (h : |(sysOver S f W * Z').hull (var S f).const (s * Λ * κ) / κ - (var S f).hull Z' ![b, s * a] (s * Λ)| ≤ s * ε) :
    letI V := var S (legEmb S f s)
    |(back S s f W * Z).hull V.const (Λ * (s * κ)) / (s * κ) - V.hull Z ![b, a] Λ| ≤ ε := by
  have k := z.hull ((S.over_act (m := (Member.ofLegs 1 s)⁻¹)).2 o) (show 0 ≤ s * Λ * κ by positivity)
  have e := z.hull_eq (a := ![b, a]) (by simp [a0, b0]) l
  rw [show (fun i => (Member.ofLegs 1 s).scale i * ![b, a] i) = ![b, s * a] by ext i; fin_cases i <;> simp [s0],
    show (Member.ofLegs 1 s).scale 0 * (Member.ofLegs 1 s).scale 1 = s by simp [s0]] at e
  rw [show (S.act (.ofLegs 1 s)).sysMap ((S.act (.ofLegs 1 s)⁻¹).sysMap W) = W by simp] at k
  rw [show Λ * (s * κ) = s * Λ * κ by ring, ← k]
  rw [e, ← div_le_iff₀' s0, ← abs_of_pos s0, ← abs_div, abs_of_pos s0] at h
  convert h using 2
  field_simp

theorem Agree.isBoth (g : Agree Z Z') (F : 𝓢.Fits Q) (o : Z'.Over (var S (legEmb S f s)).const (var S (legEmb S f s)).field) (h : IsBoth Q 𝓢 s Z M) :
    IsBoth Q 𝓢 s Z' M := by
  obtain ⟨N, A, B, _, w, γ, rfl, i⟩ := h
  obtain ⟨A', e, rfl⟩ : ∃ A', Fun.const K N ⊓ A = Fun.const K N ⊓ A' ∧ sys (Fun.const K N) A' = Z' := by
    obtain ⟨N', A₀, A', e, x, rfl⟩ := g
    obtain ⟨p, n, rfl⟩ := sys_eq_iff.1 x
    exact ⟨perm p A', by rw [← n, ← Hom.map_inf, e, Hom.map_inf], by rw [← n, sys_perm]⟩
  have h := type_near F s
  obtain ⟨C, c⟩ := h.exists_values (Sys.over_sys.1 ((over_iff_fnField ..).1 o)).2.1
  obtain ⟨T, t, n, a⟩ := Site.exists_large ((eventually_on N).and (eventually_on A'))
  obtain ⟨C, c, oC⟩ := h.exists_values_on c t a
  obtain ⟨U, count, u⟩ : ∃ U : Set Site, U.Countable ∧ (U \ T).Infinite := by
    obtain ⟨U, l, c, u⟩ := Set.Infinite.exists_subset_countable_infinite (s := Tᶜ) fun h => Set.not_countable_univ (α := Site) (by simpa using t.union h.countable)
    exact ⟨U, c, u.mono fun _ m => ⟨m, l m⟩⟩
  have (z : Q.P) : ∃ D, On (T ∪ U) D ∧ N ⊓ D = ⊥ ∧ N ⊓ C z ⊔ D = C z := by
    obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (k := ⊤) (X := N ⊓ C z) auxiliaryOperator_top
    obtain ⟨g, fix, into⟩ := exists_perm_into t u D
    have p := congrArg (perm g ·) d.inf_eq_bot; have q := congrArg (perm g ·) d.sup_eq_top
    simp only [Hom.map_inf, Hom.map_sup, On.fixed n fix, On.fixed (oC z) fix] at p q
    exact ⟨perm g D ⊓ C z, Class.inf _ into (On.inl (oC z)), by rw [inf_comm _ (C z), ← inf_assoc, p]; simp,
      by rw [← sup_inf_assoc_of_le _ inf_le_right, q]; simp⟩
  choose D oD p q using this
  have := HasLim.of_on (t.union count) oD
  have k := (Q.leg s).values_const (𝓢.w + 𝓢.g) N
  have v : (Q.leg s).Values (𝓢.w + 𝓢.g) A' fun z => N ⊓ B z ⊔ D z := Tracks.of_dist c <| by
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (dist_eq_zero.2 e ▸ h.tendsto_dist (Tracks.inf k (values_add F w γ)) (Tracks.inf k c))
    simpa only [q, dist_self, add_zero] using dist_sup_sup (N ⊓ B z) (D z) (N ⊓ C z) (D z)
  refine ⟨N, A', _, inferInstance, Tracks.of_le v (le_sup_left.trans 𝓢.ae_eq.le), Tracks.of_le v (le_sup_right.trans 𝓢.ae_eq.le), rfl, ?_⟩
  convert i using 1
  exact sample_eq_iff.2 ⟨1, by simp, fun z => by rw [perm_one, inf_comm, sup_inf_assoc_of_le _ inf_le_left, inf_comm (D z), p, sup_bot_eq]⟩

variable (S) in
abbrev frameSys (x : Stage Ω) (a b : ℝ) : Sys Ω := x.base S * S.prod (blocksOf (x.δ, x.r) b a)

theorem exists_first (s0 : (0 : ℝ) < s) (z0 : 0 < z) (zb : z < b) (za : z < a / s) {𝒯} (m : 𝒯 ∈ (var S (legEmb S f s)).pads z) :
    ∃ P : ℝ × ℝ → _, (∀ p : ℝ × ℝ, 0 < p.1 → blocksOf p b a = P p + blocksOf p (b - z) (s * (a / s - z))) ∧ ∃ ζ > 0, ∀ y > 0, ∀ᶠ p in 𝓝[>] 0 ×ˢ atTop,
      ∃ t, ∀ O κ, (var S (legEmb S f s)).IsBaseAt t y (ζ / 2) ζ O κ → (O * back S s f (S.prod (P p)), κ) ∈ 𝒯 := by
  have b0 := sub_pos.2 zb; have a0 := mul_pos s0 (sub_pos.2 za)
  have eq : s * (a / s - z) = a - s * z := by field_simp
  have le : s * (a / s - z) ≤ a := by linarith [mul_pos s0 z0]
  let k (δ : ℝ) : Fin 2 → ℕ := ![⌊b / δ⌋₊ - ⌊(b - z) / δ⌋₊, ⌊a / δ⌋₊ - ⌊s * (a / s - z) / δ⌋₊]
  have gives (i) : Tendsto (fun δ => k δ i * δ) (𝓝[>] 0) (𝓝 (![z, s * z] i)) := by
    have {x y : ℝ} (p : 0 < y) (l : y ≤ x) : Tendsto (fun δ : ℝ => (⌊x / δ⌋₊ - ⌊y / δ⌋₊ : ℕ) * δ) (𝓝[>] 0) (𝓝 (x - y)) :=
      ((Leaf.Near.tendsto_floor_mul (p.le.trans l)).sub (Leaf.Near.tendsto_floor_mul p.le)).congr' <|
        eventually_mem_nhdsWithin.mono fun δ (_ : 0 < δ) => by dsimp only; rw [Nat.cast_sub (by gcongr), sub_mul]
    fin_cases i
    exacts [by simpa [k] using this b0 (sub_le_self b z0.le), by simpa [k, eq] using this a0 le]
  refine ⟨fun p => blocks p.1 p.2 (k p.1 0) (k p.1 1), fun p _ => ?_, eventually_mem_pads m z0 fun p t => ?_⟩
  · simp only [blocksOf, blocks, k]
    rw [add_add_add_comm, ← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 2 <;> refine (Nat.sub_add_cancel ?_).symm <;> gcongr; linarith
  have pos := (t.fst.eventually (p := (0 < ·)) self_mem_nhdsWithin).and (t.snd.eventually_gt_atTop 0)
  refine box_up <| (S.box_members (𝓕 := S.variety.family) (fun _ => rfl) (k := fun i n => k (p n).1 i)
    (m := fun i n => ![skew (p n).1 (p n).2, (skew (p n).1 (p n).2).mirror] i * (Member.ofLegs 1 s)⁻¹) (fun i => ?_) fun i j => ?_).congr (.of_forall (by simp [blocks]))
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 <| (((gives i).comp t.fst).pos_mul_atTop (by fin_cases i <;> simp [s0, z0]) t.fst.inv_tendsto_nhdsGT_zero).congr' ?_
    exact pos.mono fun n h => by simp [h.1.ne']
  have h := ((gives i).comp t.fst).div_const (![1, (s : ℝ)] j)
  by_cases e : j = i <;> simp only [e, ↓reduceIte]
  on_goal 1 => refine ((show ![z, s * z] i / ![1, (s : ℝ)] j = z by subst e; fin_cases j <;> simp [s0.ne']) ▸ h).congr' ?_
  on_goal 2 => refine (h.div_atTop t.snd).congr' ?_
  all_goals
    filter_upwards [pos] with n ⟨d, r⟩
    fin_cases i <;> fin_cases j <;> simp [d, r, s0] at e ⊢ <;> ring

theorem frequently_stage (s0 : (0 : ℝ) < s) (z0 : 0 < z) (zb : z < b) (za : z < a / s) {𝒯} (m : 𝒯 ∈ (var S (legEmb S f s)).pads z) (e : 0 < ε) {ι : Type*}
    (t : Finset ι) {Z : ι → Sys (Fun K)} {Λ : ι → ℝ} (h : ∀ i ∈ t, (Z i).Over (var S f).const (var S f).field ∧ 0 ≤ Λ i) :
    ∀ᶠ ζ in 𝓝[>] 0, ∃ᶠ x in stages S, ∃ (W₁ W₂ : Sys Ω) (κ : _), W₁.Over S.const ⊤ ∧ W₂.Over S.const ⊤ ∧ (back S s f W₁, κ) ∈ 𝒯 ∧ Agree (frameSys S x a b) (W₁ * W₂) ∧
      ∀ i ∈ t, Near (var S f) ![b - z, s * (a / s - z)] ζ ε (Z i) (Λ i) (sysOver S f W₂) x.κ := by
  classical
  have b0 := sub_pos.2 zb; have a0 := mul_pos s0 (sub_pos.2 za)
  obtain ⟨P, sum, ζ₁, ζ₁0, pad⟩ := exists_first s0 z0 zb za m
  obtain ⟨σ₁, σ₁0, first⟩ := Exact.exists_isPieceBase (S.toMap (legEmb S f s)) ζ₁0
  filter_upwards [t.eventually_all.2 fun i m => eventually_near (V := var S f) (F := 𝓝[>] 0 ×ˢ atTop)
    (B := fun p => sysOver S f (S.prod (blocksOf p (b - z) (s * (a / s - z))))) (fun p t => box_up (box_blocksOf S t b0 a0))
    (Fin.forall_fin_two.2 ⟨b0, a0⟩) (h i m).1 (h i m).2 e, self_mem_nhdsWithin] with ζ near (ζ0 : 0 < ζ) no
  obtain ⟨w, no, w0, w1⟩ := ((Heights.eventually_stages.1 no).and (Exact.small (c := ζ / 4) (by positivity))).exists
  obtain ⟨η, no, e0, e1⟩ := (no.and (Exact.small ζ0)).exists
  obtain ⟨σ₂, σ₂0, second⟩ := Exact.exists_isPieceBase (S.toMap f) (half_pos e0)
  obtain ⟨σ, σ0, c, ⟨c0, c1⟩, mul⟩ := exists_mul_base S e0 σ₁0 σ₂0
  obtain ⟨y, no, y0, y1⟩ := ((no σ σ0).and (Exact.small (half_pos ζ0))).exists
  obtain ⟨x, small, x0, x1⟩ := ((ExactFrameFilter.small (· * (Member.ofLegs 1 s).size) (σ₁ * (c * y)) (by simp only [zero_mul]; positivity)).and (Exact.small (half_pos ζ₁0))).exists
  obtain ⟨δ, ⟨no, near⟩, δ0 : 0 < δ⟩ := ((no.and ((pad _ (mul_pos σ₁0 x0)).and
    (t.eventually_all.2 fun i m => near i m _ (mul_pos σ₂0 (mul_pos c0 y0)))).curry).and self_mem_nhdsWithin).exists
  obtain ⟨r, ⟨no, ⟨t₁, pad⟩, near⟩, r1⟩ := ((no.and near).and (eventually_ge_atTop 1)).exists
  obtain ⟨t₀, no⟩ := no.exists
  obtain ⟨O₁, κ₁, ⟨b₁, l, piece, share, total⟩, base₁⟩ := first x x0 ∅ t₁
  have o := (S.over_act (m := .ofLegs 1 s)).2 b₁.over
  obtain ⟨O₂, κ, b₂, base⟩ := second _ (mul_pos c0 y0) (t₀.image ((S.act (.ofLegs 1 s)).sysMap O₁ * ·))
    (t.image fun i => sysOver S f (S.prod (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊)) * (sysOver S f (S.prod (blocksOf (δ, r) (b - z) (s * (a / s - z)))) * Z i))
  obtain ⟨O, agree, b₀⟩ := mul (s := l.map (· * Member.ofLegs 1 s)) y0 o (S.act_prod .. ▸ (Symmetry.act S (.ofLegs 1 s)).isPieceOf piece) (by simpa [S.rank_prod] using share)
    ((Legs.total_mul_le l (.ofLegs 1 s)).trans ((mul_le_mul_of_nonneg_right total (Member.ofLegs 1 s).size_pos.le).trans small.le)) (fun _ => Finset.mem_image_of_mem _) b₂
  rw [toMap_eq_sysOver] at base base₁
  refine no O κ b₀ ⟨_, O₂ * S.prod (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊) * S.prod (blocksOf (δ, r) (b - z) (s * (a / s - z))), κ₁,
    o.mul (S.over_prod (P (δ, r))), (b₂.over.mul (S.over_prod _)).mul (S.over_prod _), ?_, ?_, fun i m => ?_⟩
  · rw [back_mul, back, show (S.act (.ofLegs 1 s)⁻¹).sysMap ((S.act (.ofLegs 1 s)).sysMap O₁) = O₁ by simp]
    exact pad _ _ (base₁.mono le_rfl le_rfl x1 le_rfl)
  · refine (congrArg (Agree _) ?_).mp ((agree.mul_right (S.prod (blocks δ r ⌊w / δ⌋₊ ⌊w / δ⌋₊))).mul_right (S.prod (blocksOf (δ, r) b a)))
    rw [sum (δ, r) δ0, S.prod_add, mul_assoc _ O₂, mul_mul_mul_comm]
  rw [sysOver_mul, sysOver_mul]
  refine near i m (base.mono le_rfl le_rfl (by nlinarith) (by linarith)) ?_ (fun i Λ l => ?_) (Finset.mem_image_of_mem _ m) <;> rw [← toMap_eq_sysOver]
  · exact (S.toMap f).over_sys (S.over_prod _)
  · exact ((S.toMap f).tilt_sys i (S.over_prod _) l).trans_le ((S.tilt_prod _ i l).trans ((degree_blocks_le_two_mul δ0 r1 w0 i).trans (by linarith)))

end

variable {E : Lin} [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Component.Surface ℋ.K ℋ.Q.toSample.P} (F : ℋ.Fits 𝓢)
  {U : Set Site}
include F

theorem isBoth_back {M} (h : ℋ.IsLattice 0 ((fn S j).sysMap W) M) (o : W.Over S.const ⊤) : IsBoth ℋ.Q.toSample 𝓢 s (back S s ((ℋ.emb 0).comp j) W) M := by
  obtain ⟨_, ⟨N, A, B, b, e, rfl⟩, i⟩ := h
  have zero : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Fin.forall_fin_two, ← Prod.zero_eq_mk]
  replace e := (congrArg (Fun.map (ℋ.emb 0)).sysMap e).trans (map_sysOver (f := j) _ W)
  obtain ⟨N', A', c, eq, n, a⟩ : ∃ N' A', S.const N' ∧ sys N' A' = (S.act (Member.ofLegs 1 s)⁻¹).sysMap W ∧
      fnOver S ((ℋ.emb 0).comp j) (S.act (.ofLegs 1 s) N') = Fun.const _ (ℋ.emb 0 N) ∧ fnOver S ((ℋ.emb 0).comp j) (S.act (.ofLegs 1 s) A') = Fun.map (ℋ.emb 0) A := by
    obtain ⟨N', A', rfl⟩ := W.exists_rep
    rw [SitedFieldEmbedding.sysMap_sys, sysOver_sys] at e
    obtain ⟨g, n, a⟩ := sys_eq_iff.1 e.symm
    refine ⟨S.act (Member.ofLegs 1 s)⁻¹ (perm g N'), S.act (Member.ofLegs 1 s)⁻¹ (perm g A'), by simpa using (Sys.over_sys.1 o).1, by rw [← SitedFieldEmbedding.sysMap_sys, sys_perm], ?_, ?_⟩
    exacts [by simpa [fnOver] using n, by simpa [fnOver] using a]
  refine ⟨ℋ.emb 0 N, fnOver S _ A', B, b.hasLim, (F.fits.generic.values_twist (.act S (.ofLegs 1 s))).2 ?_, (F.fits.gauss.values_twist (.act S (.ofLegs 1 s))).2 ?_, ?_, i⟩
  · erw [a]; simpa only [Sample.Values, zero, mul_one, F.w_eq] using b.points
  · erw [a]; simpa only [Sample.Values, zero, mul_one, F.g_eq] using b.gauss
  · rw [back, ← eq, sysOver_sys, ← n]; exact congrArg (sys · _) (((Symmetry.act S (.ofLegs 1 s)).fnOver_emb c).trans (fnOver_const S _ c).symm)

theorem frequently_frame {p : Stage Ω → Prop} (h : ∃ᶠ x in stages S, p x) (c : U.Countable) (s) (a b : ℝ) : ∃ᶠ X in copies (seeded ℋ a b), X.Valid ∧ Disjoint U X.sites ∧
    ∃ x, p x ∧ x.κ = X.κ ∧ (frameSys S x a b).Over S.const ⊤ ∧ IsBoth ℋ.Q.toSample 𝓢 s (back S s ((ℋ.emb 0).comp j) (frameSys S x a b)) X.toSample₂ := fun no => by
  obtain ⟨x, h, v, no⟩ := (h.and_eventually ((Heights.eventually_valid (S := S)).and (eventually_comap.1 (eventually_map.1 (eventually_copies.1 no))))).exists
  obtain ⟨M, s, -⟩ := F.exists_isSeed v 0 Set.countable_empty
  have alg := (s.toHolds.isAlg F).mul (isAlg_plain 𝓢 (blocksOf (x.δ, x.r) b a))
  obtain ⟨N, n, d, -, eq⟩ := Space.exists_off alg.rank alg.pos c
  have o : (frameSys S x a b).Over S.const ⊤ := v.over_base.mul (S.over_prod _)
  refine no ⟨x, M, v, s⟩ rfl ⟨N, x.κ⟩ (Prod.ext eq rfl) ⟨n, v.κ⟩ ⟨⟨n, v.κ⟩, d, x, h, rfl, o, isBoth_back F ?_ o⟩
  rw [map_mul, Heights.sysMap_prod]
  exact (eq.trans (congrArg _ (plain_zero (n := fun i δ => ⌊![b, a] i / δ⌋₊) (x.δ, x.r)).symm)) ▸ s.lattice.mul (ℋ.isLattice_plain 0 _)

theorem frequently_split (t : Finset (Sys (Fun ℋ.K) × ℝ)) (s0 : (0 : ℝ) < s) (z0 : 0 < z) (zb : z < b) (za : z < a / s) (e : 0 < ε) (c : U.Countable) {𝒯} :
    letI V := var S (legEmb S ((ℋ.emb 0).comp j) s)
    𝒯 ∈ V.pads z → (∀ p ∈ t, p.1.Over V.const V.field ∧ 0 ≤ p.2) → ∃ᶠ y in after F.frames (seeded ℋ a b), Disjoint U y.1.sites ∧ ∃ (W₁ W₂ W₃ : Sys _) (κ : _),
      (W₁.Over V.const V.field ∧ W₂.Over V.const V.field ∧ W₃.Over V.const V.field) ∧ (W₁, κ) ∈ 𝒯 ∧ IsBoth ℋ.Q.toSample 𝓢 s (W₁ * W₂) y.1.toSample₂ ∧
      IsBoth ℋ.Q.toSample 𝓢 s W₃ y.2.toSample₂ ∧ ∀ p ∈ t, |(W₂ * p.1).hull V.const (p.2 * (s * y.1.κ)) / (s * y.1.κ) - V.hull p.1 ![b - z, a / s - z] p.2| ≤ ε ∧
        |(W₃ * (W₂ * p.1)).hull V.const (p.2 * (s * y.2.κ)) / (s * y.2.κ) - V.hull p.1 ![b - z, a / s - z] p.2| ≤ ε := fun pad h no => by
  choose! Z takes using fun p m => exists_takes F.fits.generic (h p m).1
  have l (p m) := mul_nonneg s0.le (h p m).2
  have e' := half_pos (mul_pos s0 e)
  obtain ⟨ζ, ⟨no, k⟩, ζ0⟩ := ((((eventually_after ..).1 no).and (frequently_stage s0 z0 zb za pad e' t fun p m => ⟨(takes p m).snd, l p m⟩)).and self_mem_nhdsWithin).exists
  obtain ⟨X, ⟨x, d, _, ⟨W₁, W₂, κ, o₁, o₂, pad, agree, near⟩, eq, -, both⟩, no⟩ := ((frequently_frame F k c s a b).and_eventually no).exists
  obtain ⟨_, k⟩ := (frequently_near ζ0 ζ0 e' t fun p m => ⟨((over_iff_fnField ..).2 (over_sysOver S _ o₂)).mul (takes p m).snd, l p m⟩).exists
  obtain ⟨T, ⟨y, d', _, near', eq', o₃, both'⟩, no⟩ := ((frequently_frame F k x.countable s ζ ζ).and_eventually (copies_mono (seeded_le_frames_filter F ζ0 ζ0) no)).exists
  rw [eq] at near; rw [eq'] at near'
  refine no d' ⟨d, _, _, _, κ, ⟨over_back o₁, over_back o₂, over_back o₃⟩, pad, ?_, both', fun p m => ⟨?_, ?_⟩⟩
  · rw [← back_mul]
    exact Agree.isBoth (by rw [back, back, sysOver_eq, sysOver_eq]; exact (agree.map _).map _) F.fits (over_back (o₁.mul o₂)) both
  · exact (takes p m).abs_le o₂ s0 (sub_pos.2 za) (sub_pos.2 zb) (h p m).2 x.κ_pos ((near p m).hull.trans (by linarith))
  rw [← mul_assoc, ← back_mul]
  refine (takes p m).abs_le (o₃.mul o₂) s0 (sub_pos.2 za) (sub_pos.2 zb) (h p m).2 y.κ_pos ?_
  have u := (near' p m).hull
  rw [show ![ζ, ζ] = fun _ => ζ by ext i; fin_cases i <;> rfl] at u
  rw [sysOver_mul, mul_assoc]
  exact (abs_sub_le ..).trans ((add_le_add u (near p m).later).trans (add_halves _).le)

end RankTwoForms.Same.Twist.Scale
