import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Shift

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda
open FormsAsCovers.Summit.Products.Lat (Stage)
open FormsAsCovers.Summit.Products.Lat.Frame.Tiny (near_add)

section
variable {B : Ground} {A : B.Tame tripleUltrafilter} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {Z : Sites T A} [HasLengths M]

omit [HasLengths M] in
theorem Sect.rank_one (a) : (1 : Sect Y H).rank M a = dim M a := (congrArg (reach _ a · 1) (add_zero a)).trans (reach_one ..)

theorem loss_triangle (U : GradedSubmodules M) (l : a ≤ b) (k : b ≤ c) : Split.loss U a c ≤ Split.loss U a b + Split.loss U b c ∧ Split.loss U b c ≤ Split.loss U a b + Split.loss U a c := by
  have eq {a b : Deg H} {σ : Sect Y H} (s : σ.s = 1) (e : a + σ.e = b) : σ.rank (GradedSubmodules.quot U) a = Split.bar U a b := by rw [Sect.rank, s, e]; exact Split.dim_range_equation_eq_bar ..
  have := Sect.frobenius (M := GradedSubmodules.quot U) ⟨_, 1, Y.all.one (sub_nonneg.2 k)⟩ 1 ⟨_, 1, Y.all.one (sub_nonneg.2 l)⟩ a
  simp only [one_mul, _root_.mul_one, Sect.rank_one, add_sub_cancel] at this
  rw [eq rfl (add_sub_cancel ..), eq rfl (add_sub_cancel ..), eq (b := c) (one_mul 1) (by simp), show dim _ b = _ from Split.dim_top_quot_eq_row U b] at this
  simp only [Split.loss]; constructor <;> linarith [Split.bar_le_left U a b, Split.bar_mono (U := U) l k le_rfl]

theorem Face.sees {U : GradedSubmodules M} (q : Face o U Z) : Sees q.Q q.inner (fun i => o + T.deg (i, i)) (· ^ 2) := fun _ _ _ _ _ _ _ p c m => by
  obtain ⟨_, _, _, ⟨W⟩⟩ := q.standard
  simpa only [add_assoc] using! Sites.tendsto_blockRank W q.clears q.big q.taut q.R p c fun j i => ⟨p i, c j, fun _ => m j i⟩

theorem Face.tendsto_rank {S : Odd M} (q : Face o (S.ker 1) Z) (σ : Sect Y H) (p : Cvx a.1) (c : Cvx σ.e.1) :
    Tendsto (fun i : ℕ => σ.rank M (a + (o + T.deg (i, i))) / i ^ 2) atTop (𝓝 (Mx.rk (q.inner.act a (a + σ.e) fun _ => σ.s))) := by
  have same a : σ.rank q.Q a = σ.rank M a := by
    refine .trans ?_ (Products.Rough.length_map_of_injective (LinearMap.ker_eq_bot.1 ((q.ker (a + σ.e)).trans congr($(S.ker_one).1 _))) (mul M a (a + σ.e) σ.s).hom.range)
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, mul, q.π.comm, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (q.onto a))]; rfl
  simpa only [same] using q.sees.tendsto_rank σ p c

end

variable {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {σ π ρ τ : ∀ n, Sect (W.Y n) H} {g p q : Products.Lat.Point} {δ m : ℝ} {D : ι → Deg H}

variable (S) in
structure View (n : ι) where
  {K : Type}
  [field : OpField K] [consts : Consts (W.Y n).C K] [serves : Serves (W.Y n).C K]
  {E : Yoneda.Exchange (W.Y n).C K} {T : NearSectionPair H E} {B : Ground} {A : B.Tame tripleUltrafilter} {Z : Sites T A} {M : (W.Y n).Mod H}
  [lengths : HasLengths M]
  {odd : Odd M} {o : Deg H} {w : ℝ}
  V : Face o (odd.ker 1) Z
  pos : 0 < w
  sees : Sees (GradedSubmodules.quot (S.N n)) V.inner (fun i => F.deg (S.far i) n) (S.unit n · / w)
  passes {t : (W.Y n).Ring} {b c : Deg H} : Cvx (b - o).1 → Cvx (c - o).1 → (W.Y n).IsBroad ↑(c - b) t → Passes M t b c

attribute [instance] View.field View.consts View.serves View.lengths

variable (S σ D g δ) in
structure SplitsRowsNear : Prop where
  loss {a : ι → Deg H} : F.Near g a → ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (a n).1 → ∀ᶠ i : ℕ in atTop, letI x := a n + (V.o + V.T.deg (i, i))
    ∀ v ∈ Set.Icc 0 (D n), Cvx (a n + v).1 → Split.loss (V.odd.ker (1 * σ n)) x (x + v) ≤ δ * V.w * i ^ 2
  soft {a ν : ι → Deg H} : F.Near g a → F.Tiny ν → (∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n) → ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (a n).1 → ∀ᶠ i : ℕ in atTop,
    letI x := a n + (V.o + V.T.deg (i, i)); Split.loss (V.odd.ker (1 * σ n)) x (x + ν n) ≤ δ * V.w * i ^ 2
  square {a : ι → Deg H} : F.Near g a → ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (a n).1 → ∀ᶠ i : ℕ in atTop,
    letI x := a n + (V.o + V.T.deg (i, i)); (σ n).rank V.M x ≤ (σ n * σ n).rank V.M x + δ * V.w * i ^ 2
  parted {a : ι → Deg H} : F.Near g a → ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (a n - (σ n).e).1 → ∀ᶠ i : ℕ in atTop,
    Parted (V.odd.ker 1) (V.odd.ker (1 * σ n)) (V.odd.rest 1 (σ n)) (a n + (V.o + V.T.deg (i, i))) (δ * V.w * i ^ 2)

variable (S ρ σ g δ) in
def Parts : Prop := ∀ {a}, F.Near g a → ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (a n - (σ n).e).1 → ∀ᶠ i : ℕ in atTop,
  Parted (V.odd.ker (ρ n)) (V.odd.ker (ρ n * σ n)) (V.odd.rest (ρ n) (σ n)) (a n + (V.o + V.T.deg (i, i))) (δ * V.w * i ^ 2)

theorem Parts.mono {ε} (h : Parts S σ ρ g δ) (l : δ ≤ ε) : Parts S σ ρ g ε := fun a => (h a).mono fun _ h V c => (h V c).mono fun i =>
  have le : δ * V.w * i ^ 2 ≤ ε * V.w * i ^ 2 := by have := V.pos; gcongr
  .imp (·.trans le) (·.trans le)

theorem SplitsRowsNear.mono {ε} (h : SplitsRowsNear S σ g δ D) (l : δ ≤ ε) : SplitsRowsNear S σ g ε D := by
  have le {n} (V : View S n) (i : ℕ) : δ * V.w * i ^ 2 ≤ ε * V.w * i ^ 2 := by have := V.pos; gcongr
  exact ⟨fun a => (h.loss a).mono fun _ h V c => (h V c).mono fun i h v x y => (h v x y).trans (le V i),
    fun a b c => (h.soft a b c).mono fun _ h V c => (h V c).mono fun i h => h.trans (le V i),
    fun a => (h.square a).mono fun _ h V c => (h V c).mono fun i h => h.trans (add_le_add le_rfl (le V i)),
    fun a => (h.parted a).mono fun _ h V c => (h V c).mono fun i => .imp (·.trans (le V i)) (·.trans (le V i))⟩

variable (F σ p) in
def HasDeg : Prop := F.Near p (σ · |>.e) ∧ ∀ n, Cvx (σ n).e.1

theorem HasDeg.mul (h : HasDeg F σ p) (k : HasDeg F τ q) : HasDeg F (σ * τ) (p + q) := ⟨near_add h.1 k.1, fun n => (h.2 n).add (k.2 n)⟩
theorem HasDeg.pow (h : HasDeg F σ p) (l : ℕ) : HasDeg F (σ ^ l) (l • p) := ⟨near_pow h.1 l, fun n => Sect.e_pow (σ := σ n) l ▸ convex_nsmul (h.2 n) l⟩

theorem eventually_rank_le (soft : IsSoft S) {g' a b} (x : HasDeg F σ p) (y : HasDeg F τ q) (s : Short S g m) (t : Short S g' m) (u : F.Near g a) (v : F.Near g' b) (pos : 0 < δ)
    (le : gen S σ g ≤ gen S τ g' + δ) : ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (a n).1 → Cvx (b n).1 → ∀ᶠ i : ℕ in atTop,
      (σ n).rank V.M (a n + (V.o + V.T.deg (i, i))) ≤ (τ n).rank V.M (b n + (V.o + V.T.deg (i, i))) + 4 * δ * V.w * i ^ 2 := by
  filter_upwards [s.eventually soft x.1 u pos, t.eventually soft y.1 v pos] with n f k V ca cb
  filter_upwards [eventually_gt_atTop 0, ((V.V.tendsto_rank _ ca (x.2 n)).sub (V.V.tendsto_rank _ cb (y.2 n))).eventually_le_const (u := 4 * δ * V.w)
    (by nlinarith [abs_le.1 (f V.pos V.sees ca (x.2 n)), abs_le.1 (k V.pos V.sees cb (y.2 n)), V.pos])] with i _ h
  rwa [← sub_div, div_le_iff₀ (by positivity), sub_le_iff_le_add'] at h

theorem parts (soft : IsSoft S) {x c} (u : HasDeg F ρ q) (v : HasDeg F σ p) (comm : Commute ρ σ) (mid : g + p = c) (pos : 0 < δ)
    (h : ∀ y ∈ [(ρ * σ, g), (ρ * σ * σ, g), (ρ * σ, c)], Short S y.2 m ∧ gen S y.1 y.2 - x ∈ Set.Icc 0 δ) : Parts S σ ρ c (4 * δ) := fun {a} near => by
  simp only [List.forall_mem_cons, Set.mem_Icc] at h
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  have w := u.mul v
  have low : F.Near g fun n => a n - (σ n).e :=
    (Products.Lat.Frame.Tiny.add near (Products.Lat.Frame.Tiny.neg v.1)).congr fun n => by simp only [← mid, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, F.deg_add]; abel
  filter_upwards [eventually_rank_le soft w (w.mul v) h₁.1 h₂.1 low low pos (by linarith [h₁.2.2, h₂.2.1]),
    eventually_rank_le soft w (w.mul v) h₃.1 h₂.1 near low pos (by linarith [h₃.2.2, h₂.2.1])] with n f k V cv
  filter_upwards [f V cv cv, k V (convex_add cv (v.2 n)) cv] with i f k
  refine V.odd.parted (a := a n - (σ n).e + (V.o + V.T.deg (i, i))) (congrFun comm n) (by abel) ?_ ?_ <;> rw [V.odd.row_ker rfl, V.odd.row_ker rfl]
  exacts [f, k]

theorem cleaves (soft : IsSoft S) {x c} (u : HasDeg F ρ q) (v : HasDeg F π p) (eq : ρ * π = σ) (mid : g + (q + p) = c) (broad : ∀ n, (W.Y n).IsBroad ↑((π n).e - D n) (π n).s) (pos : 0 < δ)
    (h : ∀ y ∈ [(σ, g), (σ * σ, g), (σ, c), (π * σ, c), (ρ, c + p), (σ * σ, c)], Short S y.2 m ∧ gen S y.1 y.2 - x ∈ Set.Icc 0 δ) : SplitsRowsNear S σ c (8 * δ) D := by
  simp only [List.forall_mem_cons, Set.mem_Icc] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := h
  have w : HasDeg F σ (q + p) := eq ▸ u.mul v
  refine ⟨fun {a} near => ?_, fun {a ν} near tiny cv => ?_, fun {a} near => (by ring : 4 * (2 * δ) = 8 * δ) ▸
    (eventually_rank_le soft w (w.mul w) h₃.1 h₆.1 near near (mul_pos two_pos pos) (by linarith [h₃.2.2, h₆.2.1])).mono fun _ h V c => h V c c, fun {a} near => ?_⟩
  · filter_upwards [eventually_rank_le soft u (v.mul w) h₅.1 h₄.1 (near_add near v.1) near pos (by linarith [h₅.2.2, h₄.2.1])] with n h V cv
    filter_upwards [h V (cv.add (v.2 n)) cv] with i h e mem ce
    have up {a : Deg H} (c : Cvx a.1) : Cvx (a + V.T.deg (i, i)).1 := c.add (V.T.isConvex ⟨i.cast_nonneg, i.cast_nonneg⟩)
    subst eq; rw [one_mul]; rw [Pi.add_apply, add_right_comm] at h
    exact (V.odd.loss_le (o := V.o) h (u.2 n) (v.2 n) (convex_of (up cv)) (convex_of (up ce)) mem.1 mem.2 fun _ _ x y l => V.passes x y ((broad n).mono l)).trans_eq (by ring)
  · let z n : Sect (W.Y n) H := ⟨ν n, 1, (W.Y n).all.one (cv n).2⟩
    have small : HasDeg F z 0 := ⟨tiny.congr (by simp [z, Products.Lat.Frame.deg]), (cv · |>.1)⟩
    have same : gen S σ c ≤ gen S (σ * z) c + δ := le_of_tendsto_of_tendsto (h₃.1.tendsto _).2 ((h₃.1.tendsto _).2.add_const δ) <| eventually_pairs_of_eventually_atTop <|
      (soft (F.near_deg c) tiny _ pos).and (soft (near_add (F.near_deg c) w.1) tiny _ pos) |>.mono fun n h => .of_forall fun i => by
        have fin a := ((show HasLengths (GradedSubmodules.quot (S.N n)) from inferInstance) a).1
        have l := h.2 (cv n).1 1 (z n).mem isUnit_one i
        rw [add_right_comm _ (ν n), loss_eq (fin _) (fin _), Pi.add_apply, add_right_comm _ (σ n).e] at l
        simp only [ratio, Pi.mul_apply]; rw [div_add' _ _ _ (unit_pos n i).ne']; refine div_le_div_of_nonneg_right ?_ (unit_pos n i).le
        generalize F.deg c n + F.deg (S.far i) n = c at l
        have f := Sect.frobenius (M := GradedSubmodules.quot (S.N n)) (z n) 1 (σ n) c
        simp only [one_mul, _root_.mul_one, Sect.rank_one, show z n * σ n = σ n * z n from Sect.ext (add_comm ..) (Commute.one_left _)] at f
        change _ + dim _ (_ + (z n).e) - 2 * (z n).rank (GradedSubmodules.quot (S.N n)) _ ≤ _ at l
        linarith [show (z n).rank _ (c + (σ n).e) ≤ _ from reach_le_right (fin _)]
    filter_upwards [eventually_rank_le soft w (w.mul small) h₃.1 h₃.1 near near pos same,
      eventually_rank_le soft w (w.mul small) h₃.1 h₃.1 (add_zero c ▸ near_add near small.1) near pos same] with n f k V ca
    filter_upwards [f V ca ca, k V (ca.add (cv n).1) ca] with i f k
    rw [Pi.add_apply, add_right_comm] at k
    rw [one_mul, Split.loss, V.odd.row_ker rfl, V.odd.row_ker rfl, V.odd.bar_ker (le_add_of_nonneg_right (cv n).2)]
    simp only [Sect.rank, Pi.mul_apply, Sect.e_mul, show (σ n * z n).s = (σ n).s from _root_.mul_one _, add_comm (σ n).e, ← add_assoc _ (z n).e] at f k
    change reach _ (_ + (z n).e) (_ + (z n).e + _) _ ≤ _ at k; simp only [z] at f k; linarith
  refine Parts.mono (ρ := 1) (parts (m := m) (x := x) soft (w.pow 0) w (.one_left _) mid pos ?_) (by linarith only [pos]) near
  simp only [List.forall_mem_cons, pow_zero, one_mul]; exact ⟨h₁, h₂, h₃, nofun⟩

theorem exists_cleaves (N₁ : ℕ) {μ₁ : ℝ} (pos : 0 < μ₁) : ∃ K₁ : ℕ, ∀ N₂, ∀ μ₂ > (0 : ℝ), ∃ K₂ : ℕ, ∀ {P ι : Type} [Divisors P] {d} {X : Summit.Model P d} {H}
    {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {ρ τ : ∀ n, Sect (W.Y n) H} {Γ₁ Γ₂ : Finset Products.Lat.Point} {p q m} {D₁ D₂ : ι → Deg H},
    IsSoft S → Commute ρ τ → HasDeg F ρ p → HasDeg F τ q → (∀ n, (W.Y n).IsBroad ↑((ρ n).e - D₁ n) (ρ n).s ∧ (W.Y n).IsBroad ↑((τ n).e - D₂ n) (τ n).s) →
    Γ₁ ⊆ Γ₂ → #Γ₁ ≤ N₁ → #Γ₂ ≤ N₂ → 0 < m → (∀ g ∈ Γ₂, ∀ s ≤ K₁, ∀ t ≤ K₂, s = 0 ∨ g ∈ Γ₁ → Short S (g + s • p + t • q) m) →
    ∃ s ≤ K₁, ∃ k ≤ s, ∃ t ≤ K₂, ∃ l ≤ t, (∀ g ∈ Γ₂, ∀ s ≤ K₁, s = 0 ∨ g ∈ Γ₁ → SplitsRowsNear S (τ ^ l) (g + s • p + t • q) (8 * (μ₂ * m)) D₂) ∧
      ∀ g ∈ Γ₁, SplitsRowsNear S (ρ ^ k * τ ^ l) (g + s • p + t • q) (8 * (2 * (μ₁ + μ₂) * m)) (D₁ + D₂) ∧ Parts S (ρ ^ k) (τ ^ l) (g + s • p + t • q) (4 * (2 * (μ₁ + μ₂) * m)) := by
  refine (exists_shifts N₁ pos).imp fun K₁ h N₂ μ₂ pos' => (h N₂ μ₂ pos').imp ?_
  intro K₂ h P ι _ d X H F W S ρ τ Γ₁ Γ₂ p q m D₁ D₂ soft comm u v broad sub few₁ few₂ m0 short
  obtain ⟨T₁, L₁, T₂, L₂, ⟨z₁, le₁⟩, ⟨z₂, le₂⟩, two, one⟩ := h soft comm u.1 v.1 sub few₁ few₂ m0.le short
  have spans T {L} (z : 0 < L) : ∃ l, l + 1 = 2 * L ∧ Spans T L T (l + 1) ∧ Spans T L T (l + 1 + (l + 1)) ∧ Spans T L (T + (l + 1)) (l + 1) ∧
      Spans T L (T + (l + 1)) (1 + (l + 1)) ∧ Spans T L (T + (l + 1) + 1) l ∧ Spans T L (T + (l + 1)) (l + 1 + (l + 1)) :=
    ⟨2 * L - 1, by omega, ⟨by omega, by omega, 0, by omega⟩, ⟨by omega, by omega, 0, by omega⟩, ⟨by omega, by omega, 3, by omega⟩, ⟨by omega, by omega, 3, by omega⟩,
      ⟨by omega, by omega, 3, by omega⟩, by omega, by omega, 3, by omega⟩
  obtain ⟨⟨k, _, a₁, a₂, a₃, a₄, a₅, a₆⟩, l, _, b₁, b₂, b₃, b₄, b₅, b₆⟩ := And.intro (spans T₁ z₁) (spans T₂ z₂)
  refine ⟨T₁ + (k + 1), by omega, k + 1, le_add_self, T₂ + (l + 1), by omega, l + 1, le_add_self, fun g mem s o c => ?_, fun g mem => ?_⟩
  · obtain ⟨x, h⟩ := two g mem s o c
    have key {t l σ c'} (b : Spans T₂ L₂ t l) (e : τ ^ l = σ) (f : g + s • p + t • q = c' := by module) : Short S c' m ∧ gen S σ c' - x ∈ Set.Icc 0 (μ₂ * m) :=
      e ▸ f ▸ ⟨short g mem s o t (by have := b.2.1; omega) c, h b⟩
    refine cleaves (g := g + s • p + T₂ • q) (m := m) (x := x) soft (v.pow l) v (pow_succ ..).symm (by module) (broad · |>.2) (by positivity) ?_
    simp only [List.forall_mem_cons]; exact ⟨key b₁ rfl, key b₂ (pow_add ..), key b₃ rfl, key b₄ (by rw [pow_add, pow_one]), key b₅ rfl, key b₆ (pow_add ..), nofun⟩
  obtain ⟨x, h⟩ := one g mem
  have key {s k t l σ c} (a : Spans T₁ L₁ s k) (b : Spans T₂ L₂ t l) (e : ρ ^ k * τ ^ l = σ) (f : g + s • p + t • q = c := by module) :
      Short S c m ∧ gen S σ c - x ∈ Set.Icc 0 (2 * (μ₁ + μ₂) * m) := e ▸ f ▸ ⟨short g (sub mem) s (by have := a.2.1; omega) t (by have := b.2.1; omega) (.inr mem), h a b⟩
  have mul a b c e : ρ ^ (a + b) * τ ^ (c + e) = ρ ^ a * τ ^ c * (ρ ^ b * τ ^ e) := by rw [pow_add, pow_add, (comm.pow_pow ..).mul_mul_mul_comm]
  refine ⟨?_, parts (g := g + T₁ • p + (T₂ + (l + 1)) • q) (m := m) (x := x) soft (v.pow _) (u.pow _) (comm.pow_pow ..).symm (by module) (by positivity) ?_⟩; swap
  · simp only [List.forall_mem_cons]
    exact ⟨key a₁ b₃ (comm.pow_pow ..), key a₂ b₃ (by rw [(comm.pow_pow ..).eq, mul_assoc, ← pow_add]), key a₃ b₃ (comm.pow_pow ..), nofun⟩
  refine cleaves (g := g + T₁ • p + T₂ • q) (m := m) (x := x) soft ((u.pow k).mul (v.pow l)) (u.mul v) (by rw [mul, pow_one, pow_one]) (by module)
    (fun n => ((broad n).1.mul (broad n).2).mono (le_of_eq (by simp; abel))) (by positivity) ?_
  simp only [List.forall_mem_cons]; exact ⟨key a₁ b₁ rfl, key a₂ b₂ (mul ..), key a₃ b₃ rfl, key a₄ b₄ (by rw [mul, pow_one, pow_one]), key a₅ b₅ rfl, key a₆ b₆ (mul ..), nofun⟩

theorem eventually_halved {J : Type} {Γ : Finset J} {g : J → _} {a : J → ι → Deg H} (h : ∀ j ∈ Γ, (SplitsRowsNear S (ρ * σ) (g j) δ D ∧ Parts S σ ρ (g j) δ) ∧ F.Near (g j) (a j)) :
    ∀ᶠ n in F.𝒰, ∀ V : View S n, Cvx (σ n).e.1 → (∀ j ∈ Γ, Cvx (a j n - (σ n).e).1) → Halved V.o V.T V.odd (ρ n) (σ n) (Γ.image (a · n)) 0 (D n) (δ * V.w) := by
  filter_upwards [Γ.eventually_all.2 fun j m => ((h j m).1.2 (h j m).2).and ((h j m).1.1.loss (h j m).2)] with n h V c cv
  refine ((Γ.eventually_all.2 fun j m => ((h j m).1 V (cv j m)).and ((h j m).2 V (convex_add (cv j m) c))).mono fun i h => ?_).frequently
  simp only [add_right_comm _ (V.o + _), one_mul, Pi.mul_apply] at h; simpa only [forall_mem_image, add_zero, ← add_assoc] using h

theorem SplitsRowsNear.loses (h : SplitsRowsNear S σ g δ D) {a ν} (near : F.Near g a) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n) :
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * σ n)) V.Z) {u v : Deg H}, letI b := a n + u; letI c := a n + ν n + v
      Cvx (a n).1 → Cvx b.1 → Cvx c.1 → 0 ≤ u → u ≤ v → v ≤ D n → rank J.inner b b + rank J.inner c c - 2 * rank J.inner b c ≤ 3 * (δ * V.w) := by
  filter_upwards [h.loss near, h.soft near tiny cv, h.loss (a := a + ν) ((Products.Lat.Frame.Tiny.add near tiny).congr fun _ => add_sub_right_comm ..)]
    with n p q r V J u v x y z l₁ l₂ l₃
  have up := le_add_of_nonneg_right (a := a n) (cv n).2
  refine le_of_tendsto (((J.tendsto_row y).add (J.tendsto_row z)).sub ((J.tendsto_bar y z (add_le_add up l₂)).const_mul 2)) ?_
  filter_upwards [p V x, q V x, r V (x.add (cv n).1), eventually_gt_atTop 0] with i p q r _
  specialize p u ⟨l₁, l₂.trans l₃⟩ y; specialize r v ⟨l₁.trans l₂, l₃⟩ z
  rw [← add_div, ← mul_div_assoc, ← sub_div, div_le_iff₀ (by positivity), add_assoc _ V.o, add_assoc _ V.o]
  generalize V.o + V.T.deg (i, i) = o, V.odd.ker (1 * σ n) = U at p q r
  simp only [Pi.add_apply, add_right_comm _ o] at p q r
  have key {a b c : Deg H} (l : a ≤ b) (k : b ≤ c) := loss_triangle U (add_le_add l (le_refl o)) (add_le_add k le_rfl)
  change Split.loss U _ _ ≤ _
  linarith [(key up (le_add_of_nonneg_right (l₁.trans l₂))).1, (key (le_add_of_nonneg_right l₁) (add_le_add up l₂)).2]

end FormsAsCovers.Summit.Prime.Interior
