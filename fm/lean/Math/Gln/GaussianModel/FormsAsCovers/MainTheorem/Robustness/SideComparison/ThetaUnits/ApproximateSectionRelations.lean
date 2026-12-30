import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.VaryingLabel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.ThetaTranslations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.ExactSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ComplementarySections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves.Kept Join
open Grand.Variety (emb late)
open Diagonal (Native)
open Diagonal.Seeds (twice twice_mk)
open Diagonal.True (subset_field)
open FormsAsCovers.Blur.True (thetas)
open Bridge (span₀)
open scoped ENNReal NNReal Pointwise Grand.Volume
variable {P I M : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c)

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

abbrev below := D.footed.ready.B.toFibration

def bottom : Subsemiring D.slow.self.Fn :=
  have base := D.isBase (ι := Empty) (E := nofun) (h := nofun) nofun
  have zero : D.footed.Comes 0 := zero_smul ℝ D.footed.size ▸ D.footed.comes_size.smul le_rfl
  { carrier := {s | ∃ u, D.footed.Comes u ∧ s ∈ D.exact u}
    zero_mem' := ⟨0, zero, by simpa using base.const 0⟩
    one_mem' := ⟨0, zero, by simpa using base.const 1⟩
    mul_mem' := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, a.add b, base.mul x y⟩
    add_mem' := by
      rintro _ _ ⟨_, a, x, z, i, rfl⟩ ⟨_, b, y, w, j, rfl⟩
      exact ⟨_, a.sup b, add_mem (Compare.mem_sections_of_le₂ le_sup_left x) (Compare.mem_sections_of_le₂ le_sup_right y), z + w, fun p => add_mem (i p) (j p), map_add ..⟩ }

theorem embed_mem_bottom {a u} (m : a ∈ D.lower) (h : D.footed.Comes u) (k : D.slow.self.embed a ∈ D.slow.self.secs u) : D.slow.self.embed a ∈ D.bottom :=
  ⟨u, h, k, fun _ => a, fun _ => m, rfl⟩

def pole (φ : Grand.Test (Fin n) ℝ) (p : P) : ℝ := (D.χ (D.pr p)).G (c.Θ.γ 0 - φ)

theorem order_eq {ψ : Exponent n} {φ} (e : (c.γ 0).1 + ψ.val = φ) : D.order ψ = D.pole φ := by
  ext; simp [pole, Moving.order, ← e, c.terms]

theorem x_mem (ψ : D.outline.E) : IsConvex (D.order ψ) ∧ D.slow.self.embed (D.outline.x () ψ) ∈ D.slow.self.secs (D.order ψ) := by
  obtain ⟨m, φ, x, e⟩ := (D.chart_x ψ).exists
  replace x := x 1
  rw [one_smul, one_smul] at x
  exact e ▸ x ▸ ⟨Divisors.unit_mem (D.slow.unit m φ), Far.Halves.scalar_mem (X := D.slow) φ⟩

abbrev tilt (κ : ℚ) (k : ℕ) (g : c.𝔾) : P → ℝ := (κ : ℝ) • D.pole (c.γ k) - D.pole (g.1 • (c.γ 0).1)

theorem exists_tilt (κ k g) : ∃ ψ : D.outline.E, D.order ψ = D.tilt κ k g := by
  obtain ⟨⟨φ, a, x⟩, ψ, b, y⟩ := And.intro (D.terms 1 k) (D.terms g 0)
  rw [OneMemClass.coe_one, one_smul] at x
  refine ⟨⟨κ • φ - ψ, sub_mem (D.outline.E.smul_mem κ a) b⟩, ?_⟩
  dsimp only
  rw [map_sub, map_rat_smul, D.order_eq x, D.order_eq y, ← Rat.cast_smul_eq_qsmul ℝ]

def HasMargin (U : P → ℝ) (κ : ℚ) : Prop := ∃ b ∈ Ioo (0 : ℝ) 1, ∃ m,
  D.slow.ExcessTendstoZero D.footed.size atTop (fun k => U + (κ : ℝ) • D.pole (c.γ k)) fun _ => b • D.π (c.Θ.Q D.χ m)

variable {D} in
theorem bounds {U κ} {t : ℚ} (cv : IsConvex U) (margin : D.HasMargin U κ) (pos : 0 ≤ t) (g : c.𝔾) :
    letI 𝓜 := range ((D.slow.chart D.below.stage).x <| D.below.exp ·)
    D.outline.shape.Bounds (c := c.toSetup) D.sub () atTop (fun k => (t : ℝ) • (U + D.tilt κ k g)) t 𝓜 𝓜 ⟨_, c.stable g (c.γ 0)⟩ := by
  classical
  obtain ⟨⟨b, ⟨b0, b1⟩, m, low⟩, ψ, mem, eq⟩ := And.intro margin (D.terms g 0)
  obtain ⟨s, theta, hodge⟩ := D.hodge b⁻¹ ((one_lt_inv₀ b0).2 b1)
  let v : D.outline.E →+ P → ℝ := D.order.comp D.outline.E.subtype.toAddMonoidHom
  have t0 : (0 : ℝ) ≤ t := mod_cast pos
  have le (s : Finset D.outline.E) {A} : span₀ v s ≤ A ↔ 0 ≤ A ∧ ∀ φ ∈ s, v φ ≤ A := Finset.fold_op_rel_iff_and (r := fun a b : P → ℝ => b ≤ a) sup_le_iff
  have shift : span₀ v s ≤ span₀ v ((insert 0 s).image (· - ⟨ψ, mem⟩)) + D.pole (g.1 • (c.γ 0).1) := by
    simpa only [le, Finset.forall_mem_image, Finset.forall_mem_insert, map_sub, map_zero, sub_le_iff_le_add, ← D.order_eq eq] using!
      ((le ((insert 0 s).image (· - ⟨ψ, mem⟩))).1 le_rfl).2
  refine D.outline.shape.bounds (c := c.toSetup) (s := (insert 0 s).image (· - ⟨ψ, mem⟩)) D.sub v (D.x_mem · |>.1) (D.x_mem · |>.2) (Finset.forall_mem_image.2 fun φ i => ?_) pos
    (fun k => Divisors.smul_mem t0 (Divisors.add_mem cv ((D.exists_tilt κ k g).elim fun φ e => e ▸ (D.x_mem φ).1))) (monomials_base D.below 0) (monomials_base D.below)
    ((union_self _).le.trans (range_subset_iff.2 fun φ => ⟨subset_field _ (.inl (.inl (D.below.le ⟨_, D.below.maps.x φ⟩))), ((D.slow.chart _).smul_x · _)⟩)) ?_
    (Polytopes.smul_mem_thetas (Blur.True.absDet_special _ (c.le g.2)) (c.mem 0))
  · refine mem_of_eq_of_mem (show g.1 • (c.γ 0).1 + (φ.1.val - ψ.val) = (c.γ 0).1 + φ.1.val by rw [← eq]; abel) ?_
    obtain rfl | i := Finset.mem_insert.1 i; exacts [by simpa using c.mem 0, theta φ i]
  refine (((low.trans ((((hodge m).base (D.negligible D.size_mem _ D.comes_legs) (fun p => Polytopes.legs_nonneg D.χ (D.pr p)) D.footed.size_nonneg).smul b0.le).late _)).base D.box
    D.footed.size_nonneg D.below.Z_nonneg).smul t0).mono (.of_forall fun k p => le_max_of_le_left ?_)
  have := mul_le_mul_of_nonneg_left (shift p) t0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ b0.ne', Nat.cast_zero] at this ⊢
  change _ ≤ _ - t * span₀ v s p
  linarith

theorem _root_.FormsAsCovers.Summit.Robustness.Join.AbsorbsTranslations.isClose {θ : c.V} (h : AbsorbsTranslations θ.1 (c.γ 0).1) {e : ℚ} (pos : 0 < e) (t : ℚ) : ∀ᶠ x : GL (Fin n) 𝔸 in 𝓝 1,
    ∀ g g₀ : c.𝔾, g.1 * g₀.1 = x → IsClose (c := c.toSetup) ⟨_, c.stable g₀ (c.γ 0)⟩ e t g := (h (-t / e : ℚ)).mono fun _ k g g₀ eq => by
  subst eq
  have sec {v : c.V} (m : v.1 ∈ thetas n) : power c.toSetup (e • v) ∈ (Blur.ModuleRanks.sections c.R).sec e :=
    c.M.X.tower.scalar_mem (a := Blur.True.real fun _ => e) (c := fun _ => c.M.x _) (.of_forall fun _ => (Blur.True.approx_rat ..).symm ▸ (c.M.scalars pos.le).ge ⟨_, ⟨v, m, rfl⟩, rfl⟩)
  let o : c.V := ⟨_, c.stable (g * g₀) (c.γ 0)⟩
  refine ⟨e • θ, e • (θ + (-t / e) • (o - c.γ 0)), t • o, (c.M.hom_x ..).trans (congrArg _ (Subtype.ext ((smul_comm g.1 (t : ℝ) _).trans (congrArg _ (mul_smul ..).symm)))),
    ?_, sec h.mem, sec (k (Blur.True.absDet_special _ (c.le (g * g₀).2)))⟩
  match_scalars <;> field_simp <;> ring

structure Keeps (g : c.𝔾) (𝓐 : Finset 𝕊) (e₀ : ℚ) (l : Filter I) {A : I → Native D.slow} (φ : ∀ i, X.self.Fn × X.self.Fn →+* Module.End (A i).R (A i).N) (term : I → ℕ)
    (δ B : ℝ≥0) (𝓢 : Finset ℚ) (Φ : ℚ → Bool → ∀ i, (A i).Sub) : Prop where
  acts (i s) : (A i).y s = φ i (s, twice (D.label (D.lift g⁻¹)) s)
  full : ∀ t ∈ 𝓢, ∀ b i, (A i).Full (Φ t b i)
  near : ∀ t ∈ 𝓢, ∀ᶠ i in l, 𝔤 (Φ t false i) ⊥ ≤ B ∧ 𝔤 (Φ t true i) (Φ t false i) ≤ δ
  steps : ∀ t ∈ 𝓢, ∀ u, D.footed.Comes u → ∀ s ∈ D.exact u, ∀ᶠ i in l, Φ t false i ≤ (Φ t true i).comap ((A i).y s)
  ratios : letI := D.hosts.consts; ∀ r ∈ 𝓢, ∀ t ∈ 𝓢, r ≤ t → ∀ b,
    HasRatios (c := c.toSetup) D.hosts.Z (D.π ∘ c.Θ.Q D.χ) D.hosts.fn g 𝓐 e₀ l φ term δ (t - r) (Φ r b) (Φ t b)

variable {D} in
theorem Keeps.centred {g 𝓐 e₀} {l : Filter I} {A φ term δ B 𝓢 Φ} (h : D.Keeps (A := A) g 𝓐 e₀ l φ term δ B 𝓢 Φ) {U W : ∀ i, (A i).Sub} {i s} (t) (k : U i ≤ (W i).comap ((A i).y s)) :
    centred (c := c.toSetup) D.hosts.fn g φ t U i ≤ (centred (c := c.toSetup) D.hosts.fn g φ t W i).comap ((A i).y s) := by
  have central (p : c.M.X.F →ₒ X.self.Fn) (b) : Commute (p (letter (c := c.toSetup) (-t) 1)) b :=
    (Apart.of_fixed fun g => by simp only [letter, map_one, mul_one, ← map_smul p, (c.M.scalar _).2 g]).commute
  rintro _ ⟨ξ, m, rfl⟩
  refine ⟨_, k m, ?_⟩
  rw [h.acts]
  exact DFunLike.congr_fun ((Commute.prod (x := (_, _)) (y := (_, _)) (central (D.hosts.fn.comp (c.M.acts.hom g)) _) (central _ _)).map (φ i)).eq ξ

theorem label_surjective (g) : Function.Surjective (twice (D.label g)) := Summit.mk₂_surjective.forall.2 fun z =>
  ⟨Summit.mk₂ (D.label g⁻¹ <| z ·), (twice_mk ..).trans (congrArg _ (funext fun p =>
    DFunLike.congr_fun ((D.label_mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, D.label_one]) : _ = OpHom.id _) (z p)))⟩

variable {D} [NeZero d] {𝒱 : Filter M} {l : Filter I} {g : M → c.𝔾} {g₁ : Blur.Diagonal.Label n} {𝓐 : M → Finset (Op (Sht (matrices L) n))} {A : M × I → Native D.slow}
  {φ : ∀ i, X.self.Fn × X.self.Fn →+* Module.End (A i).R (A i).N} {term : I → ℕ} {e₀ κ r t : ℚ} {δ B : ℝ≥0} {𝓢 : Finset ℚ} {Φ : ℚ → Bool → ∀ i, (A i).Sub} {U : P → ℝ}

set_option maxHeartbeats 1600000 in
theorem within (keeps : ∀ m, D.Keeps (g m) (𝓐 m) e₀ l (A := (A ⟨m, ·⟩)) (φ ⟨m, ·⟩) term δ B 𝓢 (Φ · · ⟨m, ·⟩)) (e0 : 0 < e₀) (δ0 : δ ≠ 0)
    (runs : Tendsto term l late) (all : Tendsto 𝓐 𝒱 atTop) (lim : Tendsto (g · |>.1) 𝒱 (𝓝 g₁.1)) (cv : IsConvex U) (margin : D.HasMargin U κ) (mr : r ∈ 𝓢) (mt : t ∈ 𝓢) (le : r ≤ t)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ m in 𝒱, ∀ᶠ k in atTop, ∀ᶠ a in (D.slow.self.nearby (((t - r : ℚ) : ℝ) • (U + D.tilt κ k (g m)))).comap D.slow.self.embed,
      a ∈ D.outline.shape.rest () → ∀ᶠ i in 𝒱.curry l, letI W t := Far.Halves.Kept.centred (c := c.toSetup) D.hosts.fn (g i.1) φ t (Φ t false) i
        Compare.Within (A i) ε (9 * δ) ((W r).map ((A i).y (D.slow.self.embed a))) (W t) := by
  let _ := D.hosts.consts
  obtain ⟨θ, sways⟩ := D.sways
  have close := (((lim.comp tendsto_snd).inv.mul (lim.comp (tendsto_fst (g := 𝒱)))).mono_right (congrArg 𝓝 (inv_mul_cancel g₁.1)).le).eventually
    ((sways.isClose (half_pos e0) (t - r)).and (sways.isClose (half_pos e0) (t - t)))
  filter_upwards [close.curry] with m close
  let W (t b i) := Far.Halves.Kept.centred (c := c.toSetup) D.hosts.fn (g (Prod.fst i)) φ t (Φ t b) i
  have near (a : 𝕊) : ∀ᶠ m in 𝒱, ∃ x ∈ 𝓐 m, ‖onShtukas (c := c.toSetup) (g m)⁻¹ a - x‖ ≤ e₀ := by
    have : Tendsto (fun m => (⟨_, Blur.True.special_le (c.le (g m)⁻¹.2), Blur.True.absDet_special _ (c.le (g m)⁻¹.2)⟩ : Blur.Diagonal.Label n)) 𝒱 (𝓝 g₁⁻¹) := tendsto_subtype_rng.2 lim.inv
    filter_upwards [this.eventually (Blur.Diagonal.eventually_translate g₁⁻¹ a (Rat.cast_pos.2 e0)), all.eventually_ge_atTop {Blur.Diagonal.translate g₁⁻¹ a}] with m k i
    exact ⟨_, Finset.singleton_subset_iff.1 i, (norm_sub_rev ..).trans_le k⟩
  have follow {r} (mr : r ∈ 𝓢) (le : r ≤ t) (k : ∀ᶠ m' in 𝒱, IsClose (c := c.toSetup) ⟨_, c.stable (g m) (c.γ 0)⟩ (e₀ / 2) (t - r) (g m')⁻¹) (b) :
      Follows c.toSetup (D.outline.shape.f ()) (𝒱.curry l) A δ (t - r) (W r b) (W t b) ⟨_, c.stable (g m) (c.γ 0)⟩ :=
    follows (X := D.slow) (X' := X) (p := fun g => twice (D.label (D.lift g⁻¹))) (p' := .id _) D.hosts.holds
      (fun a ⟨k, e⟩ => mem_of_eq_of_mem (congrArg X.self.embed ((D.hom_emb a).trans e.symm)) ⟨_, X.self.const_mem_sec fun _ => UltraPower.diag late k,
        (Summit.Model.Over.fn_const ..).trans (X.self.full.change.const k).symm⟩)
      (.of_forall fun m => (keeps m).ratios r mr t mt le b) e0 runs k near (D.outline.shape.below ()) (fun _ => D.label_surjective _) Function.surjective_id (fun i => (keeps i.1).acts i.2)
      fun g a => ⟨congrArg X.self.embed (D.hom_emb a).symm, (twice_mk _ fun _ => _).trans (congrArg X.self.embed ((congrArg _ (D.hom_emb a).symm).trans (D.label_emb g⁻¹ a)))⟩
  have steps {t 𝔅} (mt : t ∈ 𝓢) (sub : 𝔅 ⊆ (D.bottom : Set D.slow.self.Fn)) : Steps (𝒱.curry l) A 𝔅 (W t) :=
    ⟨fun b i k => (keeps i.1).centred (U := (Φ t b ⟨i.1, ·⟩)) (W := (Φ t b ⟨i.1, ·⟩)) t ((keeps i.1).full t mt b i.2 k), fun γ s i => (show ∃ u, D.footed.Comes u ∧ s ∈ D.exact u from sub i).elim fun u ⟨comes, i⟩ =>
      eventually_curry_iff.2 (.of_forall fun m => ((keeps m).steps t mt u comes _ ((D.isBase (ι := Empty) (E := nofun) (h := nofun) nofun).copy γ s i)).mono fun _ =>
        (keeps m).centred (U := (Φ t false ⟨m, ·⟩)) (W := (Φ t true ⟨m, ·⟩)) t)⟩
  have mul {S T : Set D.slow.self.Fn} (a : S ⊆ D.bottom) (b : T ⊆ D.bottom) : S * T ⊆ D.bottom := mul_subset_iff.2 fun _ i _ j => D.bottom.mul_mem (a i) (b j)
  have move (J) : ∀ s ∈ D.bottom, QuaternionForms.move J s ∈ D.bottom := fun s => .imp fun _ => .imp_right fun i =>
    (QuaternionForms.exists_move_eq J s).elim fun γ e => e ▸ (D.isBase (ι := Empty) (E := nofun) (h := nofun) nofun).copy γ s i
  have chart : baseSections D.below ⊆ D.bottom := by
    rintro _ ⟨⟨a, rfl⟩, Q, poly, m⟩
    obtain ⟨⟨u, comes, le⟩, z, rfl⟩ := And.intro (D.chart_le poly) (Summit.mk₂_surjective a)
    exact ⟨u, comes, Compare.mem_sections_of_le₂ le m, _, fun p => subset_field _ (.inr ⟨z p, rfl⟩), (twice_mk ..).symm⟩
  have scalars : D.slow.self.embed '' range ((D.slow.chart D.below.stage).x <| D.below.exp ·) ⊆ D.bottom := by
    rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
    obtain ⟨u, comes, le⟩ := D.chart_le (show IsPolytope fun G : Val _ => G ψ from isPolytope_iff.2 ⟨{ψ}, by simp, by simp⟩)
    exact D.embed_mem_bottom (subset_field _ (.inr ⟨_, D.below.maps.x ψ⟩)) comes (Compare.mem_sections_of_le₂ le (Far.Halves.scalar_mem _))
  have clears := D.outline.shape.clears (𝔉 := fun _ => ∅) (l := []) (fun _ z _ => D.outline.left z) nofun
  have rest : Variety.tens (D.slow.self.embed '' D.outline.low * (Submodule.span D.slow.self.Cᵐᵒᵖ (baseSections D.below) : Set _)) (Diagonal.True.tensAll (fun _ : Unit => ∅) []) ⊆ D.bottom := by
    refine Variety.tens_subset.2 fun a i b (e : b = 1) => D.bottom.mul_mem (move _ _ (mul (image_subset_iff.2 fun b m => ?_) (fun s m => ?_) i)) (move _ _ (e ▸ one_mem _))
    · obtain ⟨u, comes, k⟩ := D.low_mem b m; exact D.embed_mem_bottom (subset_field _ (.inl m)) comes k
    refine Submodule.span_induction (p := fun s _ => s ∈ D.bottom) chart (zero_mem _) (fun _ _ _ _ => add_mem) (fun k s _ ⟨u, comes, i⟩ => ⟨u, comes, ?_⟩) m
    have base := D.isBase (ι := Empty) (E := nofun) (h := nofun) nofun
    exact add_zero u ▸ base.mul i (base.const k.unop)
  refine (D.bounds cv margin (sub_nonneg.2 le) (g m)).within (U := W r false) (W := W t false) (W' := W t true) (m := B) D.absorbs (List.nodup_singleton _) (fun _ => .head _) clears
    (ENNReal.coe_ne_zero.2 δ0) ENNReal.coe_ne_top ?_ ⟨W t, W t, rfl, rfl, steps mt (mul scalars rest), steps mt (mul scalars rest), fun b =>
      sub_self t ▸ follow mt le_rfl (close.mono fun _ k => k.2 _ _ rfl) b⟩
    (eventually_curry_iff.2 (.of_forall fun m => ((keeps m).near t mt).mono fun i k => ⟨?_, (QuaternionForms.Gauge.map_le ..).trans k.2⟩)) pos
  · have sub := mul ((image_mul D.slow.self.embed).trans_subset (mul scalars scalars)) rest
    exact ⟨W r, W t, rfl, rfl, steps mr sub, steps mt sub, follow mr le (close.mono fun _ k => k.1 _ _ rfl)⟩
  exact (QuaternionForms.Gauge.anti_right _ (Submodule.map_bot _).le).trans ((QuaternionForms.Gauge.map_le ..).trans k.1)

end FormsAsCovers.Summit.Robustness.Whole.Data
