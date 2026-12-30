import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.PolynomialApproximateEquationsSample
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.SmallImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.LongShifts
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.DirectImages

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000
open Fixed (multiples IsTight)
open FormsAsCovers.Blur.True (real)
open Gens (all)

variable {ι : Type} [Fintype ι] {A : Set (Label n)} {θ ε : ℝ} {Δ : ℝ≥0∞} {B : ℚ}

theorem excess_range {S : Square L n} (f : ι → (ℝ × ℝ) × S.R) (𝔟 D) : S.space₂.excess (.range f) 𝔟 D ≤ ∑ i, S.space₂.excess {f i} 𝔟 D := by
  simpa only [Space₂.excess, Space₂.ideal, iSup_range, iSup_singleton] using S.G.iSup_le_sum ..

theorem excess_right {S : Square L n} (E F D) (f u : S.R) : S.space₂.excess {(E, f)} {(E + F, f * u)} D ≤ S.G (S.Γ (D - E)) (S.im u (D - E - F)) := by
  rw [Space₂.excess, ideal_single, ideal_single, ← sub_sub]; exact (S.G.anti_right (im_mul ..).ge).trans (S.G.map_le ..)

theorem isUnit_denom {S : Square L n} {E σ} (h : S.IsDenom E σ) : IsUnit σ := let ⟨τ, _, e⟩ := h.2
  isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by simpa [e] using Laurent.rank_mul_le_right τ σ))

variable (Q mem) in
theorem eventually_unit (E D) (p : 0 < Δ) : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ Set.Icc 0 (δ, δ), ∀ y ∈ Set.Icc 0 (δ, δ), ∀ u ∈ (𝕊).sec y, IsUnit u →
    ∀ f, (𝕊).space₂.excess {(E + x, f)} {(E + x + y, f * u)} D ≤ Δ := by
  let l (D : ℝ × ℝ) := Q.tower.v * (max D.1 0 ^ (𝕊).d * max D.2 0 ^ (𝕊).d)
  have pv := Q.tower.v_pos
  have len (D) : (𝕊).G ((𝕊).Γ D) ⊥ = .ofReal (l D) := (Q.tower.Rk_Γ _).trans (by rw [Tower.len, Fin.prod_univ_two]; rfl)
  have mono : Monotone l := fun _ _ ⟨_, _⟩ => by unfold l; gcongr
  have : Continuous fun δ : ℝ => ENNReal.ofReal (l (D - E) - l (D - (E + (δ, δ)) - (δ, δ))) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine ((this.tendsto 0).eventually_le_const (u := Δ) (by simpa [Prod.mk_zero_zero])).mono fun δ h x mx y my u m unit f => (excess_right ..).trans (le_trans ?_ h)
  have := (𝕊).G.add_of_le (im_le m (D - (E + x) - y)) bot_le
  rw [add_sub_cancel, len, show (𝕊).G ((𝕊).im u _) ⊥ = _ from (Q.tower.Rk_map unit _).trans (len _)] at this
  grw [ENNReal.eq_sub_of_add_eq (by simp) this, ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (mono (by grw [← mx.1, add_zero])) (mono (by grw [mx.2, my.2])))

def graded {ι : Type} (f : ι → (Fin 2 → ℚ) × (𝕊).R) : Gens (𝕊).R := .range fun i => (((f i).1 0, (f i).1 1), (f i).2)

theorem ideal_graded {ι : Type} (f : ι → (Fin 2 → ℚ) × (𝕊).R) (a b : ℚ) : (𝕊).space₂.ideal (𝕊).Γ (graded f) (a, b) = multiples Q.tower f ![a, b] :=
  iSup_range.trans (iSup_congr fun _ => congrArg (Q.tower.im _) (funext (Fin.forall_fin_two.2 ⟨(Rat.cast_sub ..).symm, (Rat.cast_sub ..).symm⟩)))

variable (Q mem A θ B) in
def lowDegreeEquations : Set ((Fin 2 → ℚ) × UltraPower Q.F late) := {p | p.2 ∈ (𝕊).eqns A θ (p.1 0, p.1 1) ∧ 0 ≤ p.1 ∧ p.1 0 ≤ B}

theorem deg_real (E : Fin 2 → ℚ) : HodgeSquare.deg (E 0, E 1) = real E := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem mem_sec {E : Fin 2 → ℚ} {f : UltraPower Q.F late} : f ∈ Q.tower.𝒜 (real E) ∧ f ∈ Q.pair.poly ↔ (show (𝕊).R from f) ∈ (𝕊).sec (E 0, E 1) := by rw [← deg_real]; rfl

variable (Q mem A θ B) in
theorem isTight : IsTight Q.tower (lowDegreeEquations Q mem A θ B) :=
  ⟨fun m => (mem_sec.2 m.1.1).1, fun c m => ⟨⟨mem_sec.1 ⟨by simpa only [zero_add] using Q.tower.mul_mem (Q.tower.const_mem c) (mem_sec.2 m.1.1).1,
    Q.pair.poly.mul_mem (Q.const_mem c).2 m.1.1.2⟩, m.1.2.mul_left (Q.const_mem c).2⟩, m.2⟩, fun m =>
      ((Steady.jump_mem Q.tower fun _ => (mem_sec.2 m.1.1).1).and ((Fixed.fastSubsequence_poly m.1.1.2).and (Steady.nearly_fastSubsequence Q.pair m.1.2))).mono fun _ h => ⟨⟨mem_sec.1 ⟨h.1, h.2.1⟩, h.2.2⟩, m.2⟩⟩

theorem excess_le_gap {ι : Type} (f : ι → (Fin 2 → ℚ) × (𝕊).R) (b : ℚ) : (𝕊).space₂.excess (deep 𝕊 A θ) (graded f) (B, b) ≤ Fixed.gap Q.tower (lowDegreeEquations Q mem A θ B) f ![B, b] := by
  refine ((𝕊).G.triangle _ ((𝕊).space₂.ideal (𝕊).Γ (graded (mem := mem) fun p : lowDegreeEquations Q mem A θ B => p.1) (B, b)) _).trans
    ((add_le_of_nonpos_left (le_of_eq ?_)).trans ((congrArg₂ (𝕊).G.of (ideal_graded ..) (ideal_graded ..)).trans_le le_self_add))
  refine (𝕊).G.iSup_eq_zero.2 fun ⟨E, f⟩ => (𝕊).G.iSup_eq_zero.2 fun m => nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun Δ p => ?_)
  obtain ⟨δ, pδ, near⟩ := (eventually_unit Q mem E (B, b) p).exists_gt
  obtain ⟨x, x₁, x₂⟩ := exists_rat_btwn (lt_add_of_pos_left E.1 pδ); obtain ⟨y, y₁, y₂⟩ := exists_rat_btwn (lt_add_of_pos_left E.2 pδ)
  have pos : 0 ≤ ((x : ℝ), (y : ℝ)) - E := sub_nonneg.2 ⟨x₁.le, y₁.le⟩
  have d := IsDenom.theta (S := 𝕊) pos
  replace near := near 0 ⟨le_rfl, pδ.le, pδ.le⟩ _ ⟨pos, sub_le_iff_le_add.2 ⟨x₂.le, y₂.le⟩⟩ _ d.1 (isUnit_denom d) f
  have eq := And.intro ((𝕊).mul_mem m.1 d.1) (m.2.mul_right ((𝕊).poly_mem d.1))
  dsimp only at eq; generalize f * (𝕊).theta _ = g at eq near
  rw [add_zero, Space₂.excess, ideal_single, ideal_single] at near; rw [add_sub_cancel] at near eq
  refine ((𝕊).G.anti_right ?_).trans near
  by_cases! neg : ∃ i, first i (x, y) < 0
  · rw [Models.graded_eq_zero (Q := Q) (mem := mem) (a := (x, y)) eq.1 neg.choose_spec]; rintro _ ⟨ξ, -, rfl⟩; exact Set.mem_of_eq_of_mem (zero_smul (𝕊).R ξ) (zero_mem _)
  obtain l | l := le_or_gt x B
  · exact le_iSup₂_of_le (((x : ℝ), (y : ℝ)), g) ⟨⟨(![x, y], g), eq, Fin.forall_fin_two.2 ⟨neg true, neg false⟩, l⟩, rfl⟩ le_rfl
  exact Submodule.map_le_iff_le_comap.2 ((Q.tower.Γ_eq_bot fun h => (h 0).not_ge (sub_nonpos.2 (Rat.cast_le.2 l.le))).trans_le bot_le)

theorem exists_small {K F σ : Type} [OpField K] [OpField F] [Variety.Consts K F] [Fintype σ] [Nonempty σ] {d : ℕ} [NeZero d] {X : Tower K F late σ d} {f : ι → (σ → ℚ) × UltraPower F late}
    {g : ℕ → UltraPower F late} {E T I} (mf : ∀ i, (f i).2 ∈ X.𝒜 (real (f i).1)) (mg : ∀ m, g m ∈ X.𝒜 (real E)) (low : multiples X f T ≤ I) (lt : Rk I (multiples X f T) < Δ)
    (h : ∀ᶠ j in Steady.fast, multiples X (fun i => ((f i).1, Steady.fastSubsequence j (f i).2)) T ≤ I ∧ multiples X (fun _ : Unit => (E, Steady.jump j g)) T ≤ I) :
    ∃ m, Rk (multiples X (fun _ : Unit => (E, g m)) T) I ≤ Δ := by
  by_contra! large
  let D (i : ι ⊕ Unit) := i.elim (f · |>.1) fun _ => E
  let x (i : ι ⊕ Unit) : ℕ → UltraPower F late := i.elim (fun i _ => (f i).2) fun _ => g
  have mx : ∀ i m, x i m ∈ X.𝒜 (real (D i)) := Sum.rec (fun i _ => mf i) fun _ => mg
  obtain ⟨j, lim, sec, sub⟩ := ((IsTight.tendsto_multiples mx T).and <| (eventually_all.2 (Steady.jump_mem X <| mx ·)).and h).exists
  rw [ENNReal.tendsto_toReal_iff (fun m => Fixed.ne_top (Fixed.multiples_le (f := fun i => (D i, x i m)) (mx · m) _) _)
    (Fixed.ne_top (Fixed.multiples_le (f := fun i => (D i, Steady.jump j (x i))) sec _) _)] at lim
  refine ((Rk.triangle I _ ⊥).trans_lt (ENNReal.add_lt_add_right (Fixed.ne_top (Fixed.multiples_le mf T) _) lt)).not_ge
    ((ge_of_tendsto' lim fun m => ?_).trans (Rk.mono_left (iSup_sum.trans_le (sup_le sub.1 sub.2))))
  rw [show multiples X (fun i => (D i, x i m)) T = multiples X f T ⊔ multiples X (fun _ : Unit => (E, g m)) T from iSup_sum, Gauge.sup_left, add_comm, sup_bot_eq]
  exact add_le_add le_rfl ((large m).le.trans (Rk.anti_right low))

variable (Q mem A θ) in
theorem exists_precision (E : Fin 2 → ℚ) (a b : ℚ) (p : 0 < Δ) :
    ∃ δ > 0, ∀ f ∈ (𝕊).sec (E 0, E 1), (𝕊).Nearly A (θ - δ) δ f → (𝕊).space₂.excess {(((E 0 : ℝ), (E 1 : ℝ)), f)} (deep 𝕊 A θ) (a, b) ≤ Δ := by
  by_contra! bad
  choose f mf near large using fun m : ℕ => bad _ (Nat.one_div_pos_of_nat (n := m))
  choose z poly e using fun m => Pair.mem_poly.1 (mf m).2
  have tight := isTight Q mem A θ a
  obtain ⟨S, lt⟩ := (tight.eventually_finset ![a, b] p).exists
  have sub {ι : Type} (f : ι → (Fin 2 → ℚ) × UltraPower Q.F late) (h : ∀ i, (f i).2 ∈ (𝕊).eqns A θ ((f i).1 0, (f i).1 1)) :
      multiples Q.tower f ![a, b] ≤ (𝕊).space₂.ideal (𝕊).Γ (deep 𝕊 A θ) (a, b) := (ideal_graded (mem := mem) f a b).ge.trans ((𝕊).space₂.ideal_mono (Set.range_subset_iff.2 h))
  obtain ⟨m, small⟩ := exists_small (X := Q.tower) (f := fun p : S => p.1.1) (g := f) (E := E) (T := ![a, b]) (Δ := Δ) (fun p => tight.mem p.1.2) (fun m => (mem_sec.2 (mf m)).1) (sub _ fun p => p.1.2.1)
    (((congrArg _ (ideal_graded ..)).ge.trans (excess_le_gap (mem := mem) (fun p : S => p.1.1) b)).trans_lt lt) <| by
      filter_upwards [Steady.jump_mem Q.tower (x := f) fun m => (mem_sec.2 (mf m)).1, Steady.jump_mk z, eventually_all.2 fun p : S => tight.fastSubsequence p.1.2,
        Steady.eventually_fast <| .of_forall fun m => Pair.nearly_mk.1 ((congrArg _ (e m)).mpr (near m)) _ (Nat.one_div_pos_of_nat (n := m))] with j sec eq old new
      replace eq := (congrArg (Steady.jump j) (funext e)).symm.trans eq
      refine ⟨sub _ fun p => (old p).1, sub _ fun _ => ⟨mem_sec.1 ⟨sec, (Pair.mem_poly (P := (𝕊).toPair)).2 ⟨fun m => z m (j m), fun m => poly m (j m), eq.symm⟩⟩,
        (congrArg ((𝕊).Nearly A θ 0) eq).mpr <| Pair.nearly_mk.2 fun δ p => ?_⟩⟩
      filter_upwards [new, Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos p))] with m h (l : _ ≤ _)
      exact h.mono (by linarith) (by linarith)
  refine (large m).not_ge (le_of_eq_of_le (congrArg ((𝕊).G · _) (.trans ?_ (ideal_graded (mem := mem) (fun _ : Unit => (E, f m)) a b))) small)
  rw [graded, Set.range_const]

variable (Q mem A θ) in
theorem eventually_precise (E : Fin 2 → ℚ) (a b : ℚ) (p : 0 < Δ) : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ Set.Icc 0 (δ, δ), ∀ f ∈ (𝕊).sec (((E 0 : ℝ), (E 1 : ℝ)) + x), (𝕊).Nearly A (θ - δ) δ f →
    (𝕊).space₂.excess {(((E 0 : ℝ), (E 1 : ℝ)) + x, f)} (deep 𝕊 A θ) (a, b) ≤ Δ := by
  obtain ⟨w, pw, narrow⟩ := ((Rat.continuous_coe_real.tendsto' 0 0 Rat.cast_zero).eventually (eventually_unit Q mem (E 0, E 1) (a, b) (ENNReal.half_pos p.ne'))).exists_gt
  obtain ⟨η, pη, small⟩ := exists_precision Q mem A θ (E · + w) a b (ENNReal.half_pos p.ne')
  filter_upwards [eventually_le_nhds pη, eventually_le_nhds (Rat.cast_pos.2 pw)] with δ l k x mx f m near
  have pos : 0 ≤ ((w : ℝ), (w : ℝ)) - x := sub_nonneg.2 (mx.2.trans ⟨k, k⟩)
  have d := IsDenom.theta (S := 𝕊) pos
  have e : ((E 0 : ℝ), (E 1 : ℝ)) + x + (((w : ℝ), (w : ℝ)) - x) = (((E 0 + w : ℚ) : ℝ), ((E 1 + w : ℚ) : ℝ)) := by simp
  refine ((𝕊).G.triangle ..).trans ((add_le_add (narrow x ⟨mx.1, sub_nonneg.1 pos⟩ _ ⟨pos, sub_le_self _ mx.1⟩ _ d.1 (isUnit_denom d) f) ?_).trans_eq (ENNReal.add_halves Δ))
  rw [e]; exact small _ (e ▸ (𝕊).mul_mem m d.1) ((near.mul_right ((𝕊).poly_mem d.1)).mono (by linarith) l)

variable (Q A θ) in
include mem in
theorem isNear : IsNear M.X Q.tower Q.y Q.x fun δ => Q.pair.Nearly A (θ - δ) δ where
  toIsProd := Fixed.isProd Q mem
  late {δ δ' z} h l := ⟨_, half_pos (sub_pos.2 l), (Pair.nearly_mk.1 h _ (half_pos (sub_pos.2 l))).mono fun m h J a b g near => by
    have : Q.pair.Nearly A (θ - δ') (δ + (δ' - δ) / 2) (UltraPower.diag late (z m)) := Pair.nearly_mk.2 fun _ _ => .of_forall fun _ => h.mono (by linarith) (by linarith)
    simpa only [sub_sub_cancel] using (((this.move J).mul_right (mul_mem (Pair.fst_mem a) (Pair.snd_mem b))).sub (.of_norm near)).mono le_rfl (show _ ≤ δ' by linarith)⟩
  factor a b h := (h.move _).mul_right (mul_mem (Pair.fst_mem (P := Q.pair) a) (Pair.snd_mem (P := Q.pair) b))
  sample := by
    classical
    rintro w _ ⟨a, -, b, -, rfl⟩ δ f τ i h m
    have ring := m.mono fun k => Submodule.span_induction (p := fun s _ => s ∈ Q.ring) (by
      rintro s (m | rfl); swap; exact mul_mem (Q.y_mem _) (Q.x_mem _)
      obtain ⟨_, ⟨_, ⟨a, -, rfl⟩, rfl⟩, _, ⟨_, ⟨b, -, rfl⟩, rfl⟩, rfl⟩ := (Fixed.isProd Q mem).pad .. ▸ m
      exact mul_mem (Variety.map_ev Q.y a ▸ Q.y_mem _) (Variety.map_oddEmbedding Q.x b ▸ Q.x_mem _)) (zero_mem _) (fun _ _ _ _ => add_mem)
        fun c _ _ m => mul_mem m (Set.mem_of_eq_of_mem (Q.isSquare.y_emb c.unop).symm (Q.y_mem _))
    obtain ⟨g, e⟩ := exists_move_eq odd (UltraPower.mk late τ)
    exact (h.move _).mul_right (Set.mem_of_eq_of_mem e (Pair.copy_poly g (Q.mem_poly.2 ⟨fun k => if τ k ∈ Q.ring then τ k else 0, fun k => by dsimp only; split_ifs <;> simp [*],
      True.mk_congr (ring.mono fun _ h => by simp [h])⟩)))

theorem Box.len_ideal {S : Square L n} {K : Type} [OpField K] [Algebra ℚ K] {P : ι → Type} [∀ i, Fintype (P i)] {v : (Σ i, P i) → V} (B : Box v ε) {E} (units : Hall.IsUnits E)
    (κ : K →+* S.R) (const : ∀ c, κ c ∈ S.sec 0) (f : ∀ i, P i → S.R) (comm : ∀ i p c, Commute (f i p) (κ c)) (F : ι → ℝ × ℝ) (D) :
    S.G (S.space₂.ideal S.Γ (.range fun i => (F i, ∑ p, f i p)) D) ⊥ ≤
      S.G (S.space₂.ideal S.Γ (.range fun i => (F i, ∑ p, κ (B.shift E ⟨i, p⟩) * f i p)) D) ⊥ + .ofReal ε * ∑ i, S.G (S.Γ (D - F i)) ⊥ := by
  classical
  let act := (Module.toModuleEnd S.Λ S.Amb).comp κ
  let on : K →+* Module.End S.Λ (ι → S.Amb) := .mk' ⟨⟨fun c => (act c).compLeft ι, by rw [map_one]; rfl⟩, fun _ _ => by simp only [map_mul]; rfl⟩ fun _ _ => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add]; rfl
  have app (c ξ i) : on c ξ i = κ c • ξ i := rfl
  have len := S.G.pi (fun i => S.Γ (D - F i)) fun _ => ⊥
  rw [Submodule.pi_univ_bot] at len
  have row (f : ι → S.R) : S.space₂.ideal S.Γ (.range fun i => (F i, f i)) D = (Submodule.pi .univ fun i => S.Γ (D - F i)).map (∑ i, S.act (f i) ∘ₗ .proj i) := by
    simp only [Space₂.ideal, iSup_range, ← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
    exact iSup_congr fun i => congrArg (Submodule.map · _) (LinearMap.ext fun ξ => by simp [Pi.single_apply])
  rw [row, row, ← len]
  convert B.len_le units S.G on (fun p => S.act (f p.1 p.2) ∘ₗ .proj p.1) act (fun p c ξ => by simp [app, act, smul_smul, (comm ..).eq]) (Y := .pi .univ fun i => S.Γ (D - F i))
    (fun c ξ m i _ => by simpa using! S.smul_mem (const c) (m i trivial)) (by simp [len, S.finite]) using 4 <;>
      refine LinearMap.ext fun _ => ?_ <;> simp [Fintype.sum_sigma, Finset.sum_smul, app, smul_smul, (comm ..).eq]

theorem len_wings {S : Square L n} {u t : S.R} (unit : IsUnit u) (c : ∀ f, Commute t f) (f s : ι → S.R) (F F' : ι → ℝ × ℝ) (D) :
    S.G (S.space₂.ideal S.Γ (.range fun i => (F i, f i)) D) ⊥ ≤
      ∑ i, S.space₂.excess {(F i, f i)} {(F' i, f i * (s i * t))} D + S.G (S.space₂.ideal S.Γ (.range fun i => (F' i, u * f i * s i)) D) ⊥ := by
  obtain ⟨u, rfl⟩ := unit
  refine (S.G.triangle ..).trans (add_le_add ((excess_range _ (.range fun i => (F' i, f i * (s i * t))) D).trans (Finset.sum_le_sum fun i _ =>
    S.space₂.excess_mono subset_rfl (Set.singleton_subset_iff.2 ⟨i, rfl⟩))) (le_trans (S.G.mono ?_ (Submodule.map_bot _).le) (S.G.map_le (S.act (t * u⁻¹)) ..)))
  exact S.space₂.ideal_le_iff.2 (Set.forall_mem_range.2 fun i ξ m => ⟨_, S.space₂.smul_mem_ideal (p := (F' i, _)) ⟨i, rfl⟩ m, by simp [smul_smul, mul_assoc, ← (c (s i)).eq, (c (f i)).left_comm]⟩)

end FormsAsCovers.Summit.Robustness.Slow
