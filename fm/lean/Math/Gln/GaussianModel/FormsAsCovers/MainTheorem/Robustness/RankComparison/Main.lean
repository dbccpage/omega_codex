import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.ComparableQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.TestsToRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SmallSubmodules

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open scoped NNReal

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ}

def HasNearQuotientTests (f : X₀.Hom X pull) (l : Filter ι) (L : ι → Level X pull U) (t : ∀ i, Test (L i).H) (o : ℕ) (a ε : ℝ) : Prop :=
  ∀ ⦃κ : Type⦄ ⦃𝓚 : Filter κ⦄ [𝓚.NeBot] ⦃s⦄, Tendsto s 𝓚 l → ∀ ⦃Y : κ → X.Over⦄ ⦃F : ∀ j, (Y j).Cx (L (s j)).H⦄ ⦃Q : ∀ j, Bool → (Y j).Cx (L (s j)).H⦄ ⦃T c η m⦄, 0 < η →
    Hodge.HasDeepSizeBound 𝓚 (fun j => (L (s j)).p) F → Akin f 𝓚 (L <| s ·) 1 η (fun j k => rowsOf (Q j k)) T → Exact.IsEvenly 𝓚 (L <| s ·) 1 (fun j k => rowsOf (Q j k)) T →
    (∀ᶠ j in 𝓚, letI L := L (s j); IsFine ∅ ((d + 1 : ℝ) • L.p) (F j) ∧ ∀ k, Exact.IsQuotient (Exact.frame _ (Exact.ample_level L _)) (F j) (Q j k) ∧
      Below ((Y j).all.rich L.H) L.p c 1 (Q j k) (F j) ∧ (kind _ L.H L.D).Has L.p (Q j k) ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, irreg (Q j k) (x • L.p) ≤ η) ∧ size L.p (Q j k) ≤ m) →
    ∀ᶠ j in 𝓚, letI x k := value (t (s j)) ((tw _ _ (-(o • (L (s j)).p))).obj (Q j k)); |x true - x false| ≤ a * η + ε * m

theorem exists_scale (x : ℝ) {g δ : ℝ} (p : 0 < g) (q : 0 < δ) : ∃ (n : ℕ) (θ : ℝ), x < n * (δ / 4) ∧ (n + 1) * θ ≤ g ∧ θ ∈ Set.Ioc 0 (1 / 2) ∧ 3 * (δ / 4) + x * θ ≤ δ := by
  obtain ⟨n, many⟩ := exists_lt_nsmul (div_pos q four_pos) x
  have lim (c : ℝ) : Tendsto (c * ·) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, a, b, c⟩ := (((lim (n + 1)).eventually_le_const p).and (((lim x).eventually_le_const (div_pos q four_pos)).and (Ioc_mem_nhdsGT one_half_pos))).exists
  exact ⟨n, θ, nsmul_eq_mul n (δ / 4) ▸ many, a, c, by linarith⟩

theorem Built.ComplexesOfQuotients.size_le {L : Level X pull U} {𝕋} {B : Built L 𝕋} {η x c s o K W} (h : B.ComplexesOfQuotients η x c o K W) (one : 1 ≤ o) (long : d + 1 ≤ K) (k)
    (old : ∀ j ≤ last d K, len ((W k).obj ((j + 1 + (d + 1)) • L.p)) ≤ s) : size L.p ((tw _ _ (o • L.p)).obj (B.Q k)) ≤ cost d (o - 1 : ℕ) * ((d + 1) * (s + (4 + 9 * c) * η)) := by
  have am := Exact.ample_level L 𝕋.base.flat; have := cost_twist_constant_pos d (o - 1 : ℕ)
  grw [size_twists am.nef (dom_nsmul am.nef (o - 1)).1 (v := L.p) (by rw [← succ_nsmul, Nat.sub_add_cancel one]), size_eq_sum]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ (s + (4 + 9 * c) * η) fun i l => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ])
  rw [Finset.mem_range] at l
  rw [Tests.Mods.row_tw, ← succ_nsmul]
  have := (h.linked k).ex_le _ (n := i + 1 + (d + 1)) ⟨by omega, by unfold last; omega⟩
  grw [← add_smul, ← add_smul, old _ (by unfold last; omega), add_smul] at this
  exact ((h.close k).row_le (Finset.mem_Icc.2 (by omega))).trans ((add_le_add_left ((congrArg ENNReal.toReal (Rk.top_bot_quotient _)).trans_le this) _).trans (by linarith only))

theorem Built.ComplexesOfQuotients.twisted {L : Level X pull U} {𝕋} {B : Built L 𝕋} {η x c o K W} (h : B.ComplexesOfQuotients η x c o K W) (k) : letI Q := (tw _ _ (o • L.p)).obj (B.Q k)
    Below (𝕋.base.flat.all.rich L.H) L.p (2 * (2 * ((d + 1) * cost d o) * c) * cost d o) 1 Q B.F ∧ (kind _ L.H L.D).Has L.p Q := have am := Exact.ample_level L 𝕋.base.flat
  ⟨by simpa only [mul_one] using (Below.twist am.nef (dom_nsmul am.nef o).1 _).trans (h.below k),
    (h.has k).thick_below am.nef (Below.twist am.nef (dom_nsmul am.nef o).1 _), fun y i => Exact.sec_twisted ((h.has k).kill y i) _, nofun⟩

omit [NeZero d] in
theorem value_back {Y : X.Over} {H} (t : Test H) (h : Deg H) (o k : ℕ) (Q : Y.Cx H) :
    Transport.value t ((tw _ _ (-((o + k) • h))).obj ((tw _ _ (o • h)).obj Q)) = Transport.value t ((tw _ _ (-(k • h))).obj Q) :=
  congrArg t (funext fun a => by simp only [Frame.chi_shift]; congr 1; module)

theorem akin_of_mirrors {f : X₀.Hom X pull} {l : Filter ι} {L : ι → Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {B h A τ m Z η x} {b : ℝ≥0} {Q : ∀ i, Bool → (𝕋 i).base.flat.Cx (L i).H}
    {R : ∀ i, Exact.Rel (rowsOf <| Q i ·)} (family : Diagonal.IsSlowFamily B U l (L · |>.Z.1) h A τ m Z) (mirrors : ∀ᶠ i in l, Mirrors (L i) τ η x (A i) (Z i) (Q i) (R i))
    (large : Diagonal.IsLarge U) (up : ∀ i, 0 ≤ (L i).Z.1) (le : ∀ D, B D ⊆ X.self.secs D) (bound : ∀ᶠ i in l, Grand.ParametrisedFamilies.gauge _ (Z i (τ, τ)) ⊥ ≤ b)
    (cleared : ∀ i, AreCleared B (L i).Z fun e => .map f.change.hom ((X₀.self.nearby (e • (L i).z.1)).comap X₀.self.embed)) :
    Akin f l L 1 η (fun i k => rowsOf (Q i k)) R ∧ Exact.IsEvenly l L 1 (fun i k => rowsOf (Q i k)) R := by
  have even : Exact.IsEvenly l L 1 (fun i k => rowsOf (Q i k)) R := fun y g y0 p δ q => by
    obtain ⟨k, u, h₁, h₂, h₃, h₄⟩ := exists_scale x (half_pos p) q
    exact ⟨u, h₃.1, (eventually_letter family large up y0 (half_pos p) h₃.1).mono fun _ l => (l.and mirrors).mono fun j ⟨l, m⟩ a b p q _ _ =>
      (m.letters h₁ h₂ h₃ l ⟨y0, le_rfl⟩ p (by constructor <;> dsimp <;> linarith) q).mono (L _).ample.nef le_rfl h₄⟩
  refine ⟨⟨mirrors.mono fun _ m t o k => (m.graph t o k).2, mirrors.mono fun _ m => m.const, ?_, fun a b y p q y0 u v δ z =>
      (even y0 (lt_min (sub_pos.2 u) (sub_pos.2 v)) δ z).imp fun _ => .imp_right fun k => k.mono fun _ k => k.mono fun _ k => k p q (by grw [min_le_left]; simp) (by grw [min_le_right]; simp)⟩, even⟩
  filter_upwards [mirrors, eventually_base family large up le bound] with j m base a b y p q y0 u v δ z
  have g := half_pos (lt_min (sub_pos.2 u) (sub_pos.2 v))
  obtain ⟨k, u, h₁, h₂, h₃, h₄⟩ := exists_scale x g z
  exact ⟨u, h₃.1, (eventually_map.1 (base (cleared _) y0 g h₃.1)).mono fun _ l =>
    (m.letters h₁ h₂ h₃ l ⟨le_rfl, y0⟩ p (by constructor <;> dsimp <;> linarith only [min_le_left (b.1 - a.1) (b.2 - (a.2 + y)), min_le_right (b.1 - a.1) (b.2 - (a.2 + y))])
      q).mono (L _).ample.nef le_rfl h₄⟩

section

variable {L : Level X pull U} {𝕋 : EvenSiteBaseChange X.self} {V : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] {φ : X.self.all.Alg L.H →+* Module.End 𝕋.base.Cᵐᵒᵖ V}

structure IsSuited (n₀ R n : ℕ) (η : ℝ≥0) (B s : ℝ) (G : Sub (X.self.all.deg L.H) φ) (N : Bool → Sub (X.self.all.deg L.H) φ) : Prop where
  bed : HasFreeCover B G N
  small : AreSmall X.self L.D ((n₀ + 1 : ℝ)⁻¹ • L.p)
  regular : ∀ x ∈ Set.Icc (1 / 2 : ℝ) n, Ranks.koszulHomologyLength₃ L.ample.axes (G.sp (N false)) (x • L.p) ≤ η
  size : ∀ j ∈ Set.Icc 1 n, len ((G.sp (N false)).obj (j • L.p)) ≤ s
  kills : ∃ J ≤ G, (∀ j ∈ Set.Icc 1 n₀, ∀ g : Deg L.H, g.1 ∈ L.D → G.row (j • L.p) ≤ J.row (j • L.p + g)) ∧ ∀ k, Rk (J.row (R • L.p)) ((N k).row (R • L.p)) ≤ η

theorem IsNearIsoToQuotients.len_le {G : Sub (X.self.all.deg L.H) φ} {N : Bool → Sub (X.self.all.deg L.H) φ} {a Z} {η : ℝ≥0} (h : IsNearIsoToQuotients (G.row a) Z (N · |>.row a) η) (fin : G.IsFinite) (j k) :
    len ((G.sp (N j)).obj a) ≤ len ((G.sp (N k)).obj a) + ↑(η + η) := by
  simp only [IsNearIsoToQuotients, gauge_eq] at h
  rw [fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal]
  refine ENNReal.toReal_le_add (c := ↑(η + η)) (show Rk _ _ ≤ Rk _ _ + _ from ?_) (fin.ne_top _) (by simp)
  grw [Rk.triangle _ (Z ⊓ G.row a ⊔ (N j).row a), (h j).1, Rk.sup_self, Rk.triangle _ (Z ⊓ (N k).row a), (h k).2, Rk.inf_inf, Rk.self, zero_add, add_left_comm]; rfl

end

set_option maxHeartbeats 800000 in
theorem exists_compares {C₀ z} (w : Framing d C₀) (late : d + 2 ≤ w.o) {K} (long : w.o + 1 ≤ K)
    (sharp : ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : IsAmple (Y.all.rich H) k), IsSharp (Y.all.rich H) k C₀ z (Exact.frame Y am)) :
    ∃ n₀ : ℕ, ∀ᶠ R : ℕ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d₀} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull U} {f : X₀.Hom X pull}
      {𝒰 : Ultrafilter ι} {L : ι → Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)]
      {φ : ∀ i, X.self.all.Alg (L i).H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} {G : ∀ i, Sub (X.self.all.deg (L i).H) (φ i)}
      {N : ∀ i, Bool → Sub (X.self.all.deg (L i).H) (φ i)} {m : Mover X} {η : ℝ≥0} {B s a ε : ℝ} {t : ∀ i, Test (L i).H} (_ : Alike (φ := φ) f 𝒰 m G N n η), 0 ≤ s → 0 ≤ a → 0 ≤ ε →
      HasNearQuotientTests f 𝒰 L t (w.o + (2 * d + 3)) a ε →
      (∀ᶠ i : ι in 𝒰, IsSuited n₀ R n η B s (G i) (N i)) →
      ∃ S ∈ 𝒰, ∀ ⦃κ : Type⦄ ⦃𝒱 : Ultrafilter κ⦄ ⦃v : κ → ι⦄, (∀ᶠ j : κ in 𝒱, v j ∈ S) → ∀ μ : TestRanks w.o K 𝒱 (L <| v ·) (𝕋 <| v ·) C₀ fun j => t (v j), ∀ b,
        letI σ k := (μ.meter b).final fun j => m.turn.moved.obj ((G (v j)).sp (N (v j) k))
        |σ true - σ false| ≤ C * (η + a * η + ε * (s + η)) := by
  obtain ⟨e, e1, c, c0, n₀, built⟩ := exists_mirrors w late long sharp
  obtain ⟨n₁, def₁⟩ : ∃ n, last d K + (3 * K ^ 2 + 4 * reward d K) + 1 + (d + 1) = n := ⟨_, rfl⟩
  refine ⟨n₀, (eventually_gt_atTop (n₀ + n₁ + (w.o + 2 * d + 4))).mono fun R far => ?_⟩
  obtain ⟨r, r0, n₂, absorb⟩ := exists_absorbs d R
  obtain ⟨y, def₂⟩ : ∃ y, e * ((d + 2) * r) = y := ⟨_, rfl⟩
  have up : r ≤ y := by grw [← def₂, e1, one_mul]; exact le_mul_of_one_le_left r0.le (by linarith [d.cast_nonneg (α := ℝ)])
  obtain ⟨C, ⟨l₁, l₂⟩, l₃, l₄⟩ := (((eventually_ge_atTop (6 * rankComparisonConstantCost d K c * y + 2 * n₁ * n₁ * r)).and (eventually_ge_atTop ((15 + 13 * c) * y))).and
    ((eventually_ge_atTop (cost d (w.o - 1 : ℕ) * (d + 1))).and (eventually_ge_atTop (cost d (w.o - 1 : ℕ) * (d + 1) * (28 + (4 + 9 * c) * y))))).exists
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop n₂, eventually_ge_atTop R] with n big top P P₀ ι _ _ d₀ X X₀ pull U f 𝒰 L 𝕋 V _ _ φ G N m η B s a ε t A s0 a0 ε0 settles good
  have pos : (0 : ℝ) < η := A.pos
  have y0 := r0.trans_le up
  have _ i S := hasLengths_mod (N := S) (A.finite i)
  obtain ⟨b, bound⟩ := A.bounded (n + (n + 1))
  obtain ⟨x, x', built⟩ := built B b ((d + 2) * (r * η)) (by positivity)
  rw [show e * ((d + 2) * (r * η)) = y * η by rw [← def₂]; ring] at built
  suffices ∃ θ, ∀ᶠ i : ι in 𝒰, Compared w.o K n₁ m θ (y * η) x c (r * η) (s + 28 * η)
      (a * ((15 + 13 * c) * (y * η)) + ε * (cost d (w.o - 1 : ℕ) * ((d + 1) * (s + 28 * η + (4 + 9 * c) * (y * η))))) (G i) (N i) (t i) by
    obtain ⟨θ, all⟩ := this
    refine ⟨_, all, fun κ 𝒱 v h μ b => (μ.compare sharp (mul_pos y0 pos) (G := fun j => G (v j)) (fun _ => A.finite _) (mul_pos r0 pos).le def₁.le h b).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right l₁ pos.le, mul_le_mul_of_nonneg_right l₂ (mul_nonneg a0 pos.le), mul_le_mul_of_nonneg_right l₃ (mul_nonneg ε0 s0),
      mul_le_mul_of_nonneg_right l₄ (mul_nonneg ε0 pos.le)]
  have bed := good.mono fun _ => (·.bed); have small := good.mono fun _ => (·.small); have reg := good.mono fun _ => (·.regular); have kills := good.mono fun _ => (·.kills)
  obtain ⟨κ, 𝓚, σ, θ, Z, _, slow, tied⟩ := A.exists_tied
  have lim : Tendsto σ 𝓚 𝒰 := fun S k => slow (p := fun _ i => i ∈ S) fun _ => k
  have size : ∀ᶠ i : ι in 𝒰, ∀ j ∈ Set.Icc 1 n, ∀ k, len (((G i).sp (N i k)).obj (j • (L i).p)) ≤ s + 28 * η := by
    refine Ultrafilter.frequently_iff_eventually.1 (lim.frequently ((tied.ties.and (lim.eventually good)).frequently.mono fun i ⟨ties, good⟩ j o k => ?_))
    have := IsNearIsoToQuotients.len_le (G := G (σ i)) (N := N (σ i)) (a := (j : ℝ) • (L (σ i)).p) (ties j ⟨(Nat.one_le_cast.2 o.1).trans' (by norm_num), Nat.cast_le.2 o.2⟩) (A.finite _) k false
    rw [Nat.cast_smul_eq_nsmul] at this; push_cast at this; linarith only [this, good.size j o]
  have _ i : Nonempty (Sub (X.self.all.deg (L i).H) (φ i)) := ⟨G i⟩
  obtain ⟨J, kills⟩ := Filter.skolem.1 kills
  replace absorb := ((absorb A big reg).and kills).mono fun i k => k.1 k.2.1 k.2.2.2
  have row {x : ℝ} {k : ℕ} (p : 1 / 2 ≤ x) (q : x ≤ k) (l : k + (d + 1) < R) : x ∈ Set.Ico (1 / 2 : ℝ) (R - (d + 1)) := ⟨p, by rify at l; linarith only [q, l]⟩
  have old : ∀ᶠ i : ι in 𝒰, ∀ j ∈ Set.Icc 1 n₁, ∀ k, (∀ S ∈ [N i k, J i ⊔ N i k], len (((G i).sp S).obj (j • (L i).p)) ≤ s + 28 * η) ∧
      Rk ((J i).row (j • (L i).p)) ((N i k).row (j • (L i).p)) ≤ ENNReal.ofReal (r * η) := by
    filter_upwards [size, absorb] with i size absorb j ⟨p, q⟩ k
    replace size := size j ⟨p, by omega⟩ k
    refine ⟨List.forall_mem_cons.2 ⟨size, List.forall_mem_singleton.2 ((len_drop (A.finite i) (J i)).trans size)⟩, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact (absorb j (row (one_half_lt_one.le.trans (Nat.one_le_cast.2 p)) (Nat.cast_le.2 q) (by omega))).1 k
  have ready : ∀ᶠ i : ι in 𝒰, IsReady (r * η) B (G i) (J i ⊔ N i ·) n₀ := by
    filter_upwards [bed, small, kills, absorb] with i bed small kills absorb
    exact ⟨bed.mono fun _ => le_sup_right, small, fun j o g p _ => le_sup_of_le_left (kills.2.1 j o g p), fun x o => (absorb x (row o.1 o.2 (by omega))).2.1⟩
  replace ready := ready.mono fun i k θ => k.turn θ (A.proper i) (A.gives i) A.sound A.fix (A.finite i) (mul_pos r0 pos).le
  replace ready := ready.mono fun i k θ => built (A.proper i) (k θ)
  obtain ⟨T, all⟩ := Filter.skolem.1 (ready.mono fun _ => Classical.skolem.1)
  clear ready built
  obtain ⟨_, family⟩ := tied.slow
  have last : (w.o + 2 * d + 4 : ℝ) ≤ n := mod_cast (by omega)
  have families : ∀ᶠ j : κ in 𝓚, IsFamily n (y * η) b (((A.y (σ j)).comp (θ j).fn).comp (Twister.even X).fn) (G (σ j)) (J (σ j) ⊔ N (σ j) ·) w.o (Z j) := by
    filter_upwards [tied.ties, lim.eventually bound, lim.eventually absorb] with j ties bound absorb
    refine ⟨family.mono j, family.full j, tied.le j _, bound, fun x ⟨p, q⟩ => ?_⟩
    exact ((absorb x (row (k := w.o + 2 * d + 4) (by linarith only [p]) (mod_cast q) (by omega))).2.2 (ties x ⟨by linarith only [p], q.trans last⟩)).mono
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right up pos.le))
  replace families := (families.and (lim.eventually kills)).mono fun j k =>
    k.1.shadows (A.proper _) (((A.gives _).trans (θ j)).trans (.even X)) (fun i => sup_le k.2.1 (A.sub _ i)) inf_le_both last
  replace families := (families.and (lim.eventually all)).mono fun j k => (k.2 (θ j)).2 k.1.choose_spec
  obtain ⟨Q, mirrors⟩ := Filter.skolem.1 families
  obtain ⟨akin, even⟩ := akin_of_mirrors (f := f) (L := (L <| σ ·)) (𝕋 := (𝕋 <| σ ·)) family mirrors A.large (fun _ => (A.proper _).base.1) (@A.base.le)
    ((lim.eventually bound).mono fun j k => (gauge_eq ..).trans_le ((Rk.mono_left (tied.le j (n, n))).trans k)) fun _ => A.cleared _
  replace size := (all.and old).mono fun i h θ k => (h.1 θ).1.size_le (s := s + 28 * η) (by omega) (by omega) k fun j l => by
    rw [Mover.len_obj, ← len_spaces, ← show _ = spaces _ from (A.finite _).sp_eq _]; exact (h.2 _ ⟨by omega, by omega⟩ k).1 _ (.tail _ (.head _))
  have main := settles lim (F := fun j => (T (σ j) (θ j)).F) (by positivity)
    (fun ε p => (eventually_tame x p).mono fun y l => (lim.eventually all).mono fun _ k => ((k _).1.tame y l.1).trans l.2) akin even <|
    ((lim.eventually (all.and size)).and mirrors).mono fun j h => have o := (h.1.1 (θ j)).1
      ⟨o.fine.1, fun k => ⟨o.quot k, (o.twisted k).1, (o.twisted k).2, fun t i => (h.2.graph t i k).1, h.1.2 (θ j) k⟩⟩
  by_contra none
  obtain ⟨j, bad, main, all, old⟩ := ((slow fun θ => Ultrafilter.eventually_not.2 (not_exists.1 none θ)).and (main.and (lim.eventually (all.and old)))).exists
  exact bad ⟨J _, T _, old, (all · |>.1), by simpa only [value_back] using main⟩

end FormsAsCovers.Summit.Robustness.Compare
