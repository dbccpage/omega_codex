import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.WordErrorRemoval
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre Hodge Hodge.Variety Gauss.Lists
open Frobenius (push)
open scoped ENNReal NNReal

@[simps] def Shape.map {F F' : Lin} [Tensor F] [Tensor F'] (e : SitedFieldEmbedding F F') (σ : Shape F) : Shape F' := ⟨e σ.A, e σ.C, σ.a, σ.r⟩

theorem Letters.nef {F : Lin} [Tensor F] [Complete F] (V : Hodge.Variety F) (a : Letters F) : Nef (a.cls V) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa [cls_one] using nef_cls (V := V) 1
  | add a b h k => simpa using h.add k
  | single X t => rw [cls_single]; exact (nef_cls X).smul t.2

theorem Lists.volume_mono {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {ξ a b : V.Cl} {t : ℝ} (x : Nef ξ) (y : Nef a) (z : Nef b) (l : a ≤ b)
    (p : 0 ≤ t) : (ξ + t • a) ⬝ (ξ + t • a) ≤ (ξ + t • b) ⬝ (ξ + t • b) :=
  have le := add_le_add (le_refl ξ) (smul_le_smul_of_nonneg_left l p)
  ((x.add (y.smul p)).dot_le le).trans ((dot_comm ..).trans_le ((x.add (z.smul p)).dot_le le))

theorem Lists.le_of_degree {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {H a : V.Cl} {t : ℝ} (h : Nef H) (one : H ⬝ H = 1) (x : Nef a)
    (l : 2 * (H ⬝ a) ≤ t) : a ≤ t • H := by
  have degree : 0 ≤ H ⬝ a := by simpa using h.dot_le x.nonneg
  have volume : 0 ≤ a ⬝ a := by simpa using x.dot_le x.nonneg
  refine sub_nonneg.1 (nonneg_of_sq (h.timelike (by simp [one])) ?_ ?_) <;> simp only [sub_dot, dot_sub, smul_dot, dot_smul, one, dot_comm a H] <;> nlinarith

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {δ ε : ℝ}

def Setting.IsLimit (𝓢 : Setting 𝓜 x) (A : 𝓜.Fn.Sub Unit) (δ : ℝ) (ζ : 𝓢.B.Pt) : Prop :=
  ∃ l : Filter 𝓢.B.Rat, l.NeBot ∧ Steady l (𝓢.old A) δ ∧ Tendsto Rat.type l (𝓝 ζ.type)

def Setting.Bounds (𝓢 : Setting 𝓜 x) (U : Subgroup Gt) (ζ : 𝓢.B.Pt) (τ : Shape 𝓢.F) (c ε : ℝ) : Prop := ∀ X, ∀ s ≥ 0, 𝓢.V.Finite X →
  ((fun u => push (𝓢.ρ.toAction u) X) '' U).Finite →
    (∀ u ∈ U, ∃ u' ∈ U, 𝓢.ρ.onType u' ζ.type = 𝓢.ρ.onType u ζ.type ∧ τ.Packs ζ (push (𝓢.ρ.toAction u') X) s) →
      (c * s) ^ 2 ≤ (𝓢.V.cls X + (ε * c * s) • 𝓢.v.H) ⬝ (𝓢.V.cls X + (ε * c * s) • 𝓢.v.H)

variable [𝓜.v.Pointed]

theorem Lists.Packed.kills [SmallTileData 𝔾] {A₀ N A' C : 𝓜.Fn.Sub Unit} {δ₀ c : ℝ} {τ} (h : Packed 𝓜.v τ c N A' C ε) (tame : Tame 𝓜.v A₀ δ₀) (d₀ : 0 < δ₀)
    (A) (d : 0 < δ) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (ζ), 𝓢.IsLimit A δ ζ →
      (τ.map 𝓢.old).Kills ζ (𝓢.old N) (𝓢.old A') τ.a c (ε * exc (𝓢.old N) (𝓢.old A')) := by
  have key (q : Question 𝓜.v) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (ζ), 𝓢.IsLimit A δ ζ →
      ∀ Y, ∀ᶠ τ in 𝓝 ζ.type, q.Holds (𝓢.plainType τ) Y := by
    obtain ⟨p, fills⟩ := q.fills
    obtain ⟨η, fills, lt⟩ := exists_between fills
    filter_upwards [eventually_holds tame d₀ A d { q with δ := η, fills := ⟨p, fills⟩ }] with x h 𝓢 M ζ ⟨l, _, steady, limit⟩ Y
    have c (η : ℝ) := (show Continuous fun τ : 𝓢.B.Test → ℝ => η + ∑ j, τ (𝓢.old (q.K j), q.sub (B := 𝓢.plain) Y) by fun_prop).tendsto ζ.type
    exact (c q.δ).eventually_const_le ((ge_of_tendsto ((c η).comp limit) (h 𝓢 M l steady Y)).trans_lt (add_lt_add_left lt _))
  obtain ⟨t, h⟩ := h.exists
  filter_upwards [eventually_plain h, t.eventually_all.2 fun q _ => key q] with x h key 𝓢 M ζ limit
  replace key (Y) : ∀ᶠ τ in 𝓝 ζ.type, Answers t (𝓢.plainType τ) Y := t.eventually_all.2 fun q m => key q m 𝓢 M ζ limit Y
  have lists (r) : ∀ᶠ E in successive (comap Rat.type (𝓝 ζ.type)) r, ∃ Y, NearlyGenericIntersection t C 𝓢.plain r Y ∧
      ∀ y ∈ E, Answers t (𝓢.plainType y.type) ⊤ ∧ Y ≤ y.x (𝓢.old C) := by
    induction r with
    | zero => exact ⟨_, .nil, nofun⟩
    | succ r h => exact eventually_successive_succ.2 (h.mono fun E ⟨Y, f, h⟩ => (((key ⊤).and (key Y)).comap _).mono fun y a =>
      ⟨_, f.cons (y.restrict 𝓢.old 𝓢.keeps_const) a.2, List.forall_mem_cons.2 ⟨⟨a.1, inf_le_left⟩, fun z m => (h z m).imp_right inf_le_right.trans⟩⟩)
  refine ⟨_, univ_mem, (lists τ.r).mono fun E ⟨Y, f, all⟩ => ⟨_ ⊓ Y, inf_le_left, ?_⟩⟩
  rw [← 𝓢.old.map_inf, 𝓢.old.excess_hom_eq]
  exact ⟨sub_le_iff_le_add.1 ((one_sub_mul ..).ge.trans ((h 𝓢).2 _ le_rfl Y f (ζ.restrict 𝓢.old 𝓢.keeps_const) (key Y).self_of_nhds)), fun y m w _ _ θ p l =>
    (h 𝓢).1 (y.restrict 𝓢.old 𝓢.keeps_const) (all y m).1 (w.restrict 𝓢.old 𝓢.keeps_const) θ p l _ (inf_le_right.trans (all y m).2)⟩

variable {s : 𝓜.v.Stage} {ψ : Profile 𝔾} {Λ : Cell 𝓜.Fn} {A : 𝓜.Fn.Sub Unit} {η t : ℝ}

theorem Lists.Gauge.bounds [SmallTileData 𝔾] (g : Gauge η t ψ s Λ) {m R : ℝ} {r : ℕ} (heavy : HasStableMass 𝓜.v g.Δ m) (near : Near Λ A δ) (square : R ^ 2 = r * m) (pos : 0 ≤ ε * R)
    (light : 2 * (𝓜.v.H ⬝ g.Δ.letters.cls 𝓜.v.variety) ≤ ε * R) {𝓢 : Setting 𝓜 x} (M : Multiplicity 𝓢.V) {ζ} (limit : 𝓢.IsLimit A δ ζ)
    (gauss : IsGauss 𝓢.ρ (𝓢.old A) δ s.level.toSubgroup ζ) : 𝓢.Bounds s.level.toSubgroup ζ (.map 𝓢.old ⟨g.A, g.C, g.a, r⟩) (R / g.c) ε := by
  intro U u nonneg finite few packs
  obtain ⟨l, _, -, limit⟩ := limit
  have := neBot_of_le limit.le_comap
  have c := 𝓢.toOver.carries
  have same (y : 𝓢.B.Rat) (w) := order_map 𝓢.old 𝓢.keeps_const g.Δ y w
  have tube : Near g.Δ A δ := fun _ _ y w n => near y w (g.tube y w n)
  have mass := Shape.mass_le (Γ := .smul g.c⁻¹ (g.Δ.map 𝓢.old)) (σ := .map 𝓢.old ⟨g.A, g.C, g.a, r⟩) gauss s.level.compact (dense_finite_top 𝓢.field_eq)
    (fun u m => (𝓢.toAction_baseChange_eq_baseChange_act u g.A).trans (congrArg _ (𝓜.v.act_of_mem m (s.field_eq.le g.field)))) (heavy.valid.map c)
    ((heavy.old M).scale (heavy.valid.map c) (inv_pos.2 g.pos))
    (fun y w => (inv_smul_le_iff_of_pos g.pos).2 ((same y w).trans_le (g.order (y.restrict 𝓢.old 𝓢.keeps_const) (w.restrict 𝓢.old 𝓢.keeps_const))))
    (fun y w n => (tube.smul g.c⁻¹).old y w n) finite few nonneg packs
  have bound : (g.Δ.map 𝓢.old).letters.cls 𝓢.V ≤ (ε * R) • 𝓢.v.H := by
    refine le_of_degree 𝓢.v.tower.nef_H 𝓢.v.tower.H_dot_H (Letters.nef _ _) (le_trans (le_of_eq ?_) light)
    rw [Cell.letters_map, c.cls_letters heavy.valid.finite_letters]
    have one : (1 : Scaling 𝔾).scale = 1 := rfl
    rw [show 𝓢.v.H = c.cl 𝓜.v.H by simp [one], Hom.cl_dot]; simp [one]
  rw [Cell.letters, map_smul, NNReal.smul_def, smul_smul] at mass
  convert mass.trans (volume_mono (nef_cls U) (Letters.nef _ _) (𝓢.v.tower.nef_H.smul pos) bound (by positivity)) using 1
  · simp only [Shape.map_r, mul_pow, div_pow, square]; push_cast; ring
  · rw [smul_smul]; congr 3 <;> push_cast <;> ring

theorem Lists.le_of_round {w b : ℝ} (p : 0 < η) (small : η ≤ 1 / 5) (wide : 0 < w) (e : 0 < ε) (tiny : η * (10 * w) ≤ ε) (long : 2 * w / ε ≤ b / w) :
    ⌈b / w⌉₊ * (w - ε) ≤ (1 - η) * b * (1 - 4 * η) := by
  have pos : 0 < b / w := lt_of_lt_of_le (by positivity) long
  have one : (⌈b / w⌉₊ - 1) * w ≤ b := (le_div_iff₀ wide).1 (sub_le_iff_le_add.2 (Nat.ceil_lt_add_one pos.le).le)
  have two : 2 * w ≤ ⌈b / w⌉₊ * ε := (div_le_iff₀ e).1 (long.trans (Nat.le_ceil _))
  linarith [mul_le_mul_of_nonneg_left one (show 0 ≤ 1 - 5 * η by linarith), mul_le_mul_of_nonneg_left tiny ⌈b / w⌉₊.cast_nonneg, mul_pos p wide,
    mul_pos (pow_pos p 2) ((div_pos_iff_of_pos_right wide).1 pos)]

theorem Lists.IsCell.packs [SmallTileData 𝔾] (z : IsCell s ψ) {A₀ δ₀} (tame : Tame 𝓜.v A₀ δ₀) (d₀ : 0 < δ₀) (A) (d : 0 < δ)
    {X : Sys 𝓜.Fn} {w : ℝ} (wide : 0 < w)
    (volume : w ^ 2 = s.variety.cls X ⬝ s.variety.cls X) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ r : ℕ in atTop, ∀ᶠ t in atTop, ∀ g : Gauge η t ψ s Λ,
      ∃ (n : ℕ) (Q : _), (0 < n ∧ s.variety.Finite Q ∧ s.variety.cls Q ≤ (ε * n) • s.H) ∧
        ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (ζ), 𝓢.IsLimit A δ ζ → ∃ u ≥ 0,
          (Shape.map 𝓢.old ⟨g.A, g.C, g.a, r⟩).Packs ζ (push 𝓢.old (X ^ n * Q)) u ∧ n * (w - ε) ≤ (1 - η) * (t * √(r * ψ.area)) / g.c * u := by
  have area := area_pos.2 z.ne_zero
  have finite : s.variety.Finite X := not_not.1 fun n => by simp [cls_of_not n, wide.ne'] at volume
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 5 by norm_num), Ioc_mem_nhdsGT e, Ioc_mem_nhdsGT (show 0 < ε / (10 * w) by positivity)]
    with η ⟨p, small⟩ ⟨_, less⟩ ⟨_, tiny⟩
  filter_upwards [z.exists_packing finite (show 0 < η / 4 by positivity), eventually_gt_atTop 0] with r packing many
  have root : 0 < √(r * ψ.area) := by positivity
  have square := Real.sq_sqrt (show 0 ≤ r * ψ.area by positivity)
  generalize √(r * ψ.area) = R at root square
  filter_upwards [packing, ((tendsto_id.atTop_mul_const root).atTop_div_const wide).eventually_ge_atTop (2 * w / ε), eventually_gt_atTop 0]
    with t packing long pos g
  obtain ⟨Q, N, A', Y, fin, narrow, eq, new, defect, unit⟩ := packing ⌈t * R / w⌉₊ (by
    rw [← square, ← volume, ← mul_pow, ← mul_pow, mul_comm R]; gcongr ?_ ^ 2; exact (div_le_iff₀ wide).1 (Nat.le_ceil _))
  have good := (eq ▸ (finite.pow _).mul fin).over
  obtain ⟨C, packed⟩ := g.packed good new defect unit
  obtain ⟨const, -, rank⟩ := Sys.over_sys.1 good
  have gc : (0 : ℝ) < g.c := g.pos
  refine ⟨⌈t * R / w⌉₊, Q, ⟨by positivity, fin, narrow.trans ?_⟩, (packed.kills tame d₀ A d).mono fun x kills 𝓢 M ζ limit =>
    ⟨(1 - 4 * η) * g.c, mul_nonneg (by linarith) gc.le, ?_, (le_of_round p small wide e ((le_div_iff₀ (by positivity)).1 tiny) long).trans_eq ?_⟩⟩
  · rw [smul_smul, mul_comm]; exact smul_le_smul_of_nonneg_right (by gcongr; linarith) s.nef_H.nonneg
  · rw [← eq, show push 𝓢.old (sys N A') = _ from Cell.image_sys]
    exact (kills 𝓢 M ζ limit).packs (𝓢.keeps_const const) (by simpa) p (by linarith)
  · dsimp only [id]; field_simp

theorem exists_shape (contacts : 𝓜.v.HasContacts) (s : 𝓜.v.Stage) (a : s.field A) (d : 0 < δ) {ι : Type} [Finite ι]
    {X : ι → Sys 𝓜.Fn} (big : ∀ i, 0 < s.variety.cls (X i) ⬝ s.variety.cls (X i)) (e : 0 < ε) :
    ∃ (τ : Shape 𝓜.Fn) (c : ℝ) (n : ι → ℕ) (Q : ι → Sys 𝓜.Fn), 0 < c ∧
      (∀ i, 0 < n i ∧ s.variety.Finite (Q i) ∧ s.variety.cls (Q i) ≤ (ε * n i) • s.H) ∧
      ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (ζ), 𝓢.IsLimit A δ ζ →
        (∀ i, ∃ t ≥ 0, (τ.map 𝓢.old).Packs ζ (push 𝓢.old (X i ^ n i * Q i)) t ∧ n i * (√(s.variety.cls (X i) ⬝ s.variety.cls (X i)) - ε) ≤ c * t) ∧
        (IsGauss 𝓢.ρ (𝓢.old A) δ s.level.toSubgroup ζ → 𝓢.Bounds s.level.toSubgroup ζ (τ.map 𝓢.old) c ε) := by
  obtain ⟨_, A₀, δ₀, d₀, tame⟩ := exists_tame contacts
  obtain ⟨ψ, Λ, z, valid, vanishes, near⟩ := exists_near 𝓜.field_eq (Set.finite_singleton A) (s := s) (by simpa) d
  have area := area_pos.2 z.ne_zero
  obtain ⟨η, packs, p, small⟩ := ((eventually_all.2 fun i => z.packs (Λ := Λ) tame d₀ A d (Real.sqrt_pos.2 (big i)) (Real.sq_sqrt (big i).le) e).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have one := sub_pos.2 small
  obtain ⟨L, gauge⟩ := z.exists_gauge (m := (1 - η) ^ 2 * ψ.area) valid vanishes p small.le (mul_lt_of_lt_one_left area (by nlinarith))
  obtain ⟨r, packs, thin, many⟩ := ((eventually_all.2 packs).and ((((Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const area)).const_mul_atTop (mul_pos e one)).eventually_ge_atTop (2 * ‖𝓜.v.H‖ * L)).and
      (eventually_gt_atTop 0))).exists
  obtain ⟨t, packs, pos⟩ := ((eventually_all.2 packs).and (eventually_gt_atTop 0)).exists
  obtain ⟨g, heavy, light⟩ := gauge t pos
  choose n Q good packs using fun i => packs i g
  have gc : (0 : ℝ) < g.c := g.pos
  refine ⟨⟨g.A, g.C, g.a, r⟩, (1 - η) * (t * √(r * ψ.area)) / g.c, n, Q, by positivity, good, (eventually_all.2 packs).mono fun x h 𝓢 M ζ limit =>
    ⟨fun i => h i 𝓢 M ζ limit, g.bounds heavy (near A rfl) ?_ (by positivity) ?_ M limit⟩⟩
  · rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  · grw [le_abs_self (𝓜.v.H ⬝ _), abs_dot_le, light, ← mul_assoc, ← mul_assoc, thin]; dsimp; linarith

end SteinbergRankThree.Gauss
