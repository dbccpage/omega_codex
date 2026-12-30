import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.KoszulExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Finset Tests.Filtration Tests.Sec
open Summit.Model (dim IsExactAt koszul)
open Summit.Model.Over hiding IsOver loss thin
open RamanujanBound (Axes Koszul.sign elen)

variable {P : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {Y Y' Y'' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {C : ℝ}

theorem exists_toric {g : P → ℝ} {Q} (near : X.Near g Q) : ∃ (s : ∀ n, Finset (X.E n)) (c : Fin (d + 1) → Coefficients X),
    (∀ n, ∀ φ ∈ s n, ∀ G : Val _, G φ ≤ Q n G) ∧ ∀ Y : X.Over, ∃ y, Y.all.IsChart g y ∧ ∀ i, (y i).1 = toric Y s (c i) := by
  choose s le ge using fun n => isPolytope_iff.1 (near.2 n)
  replace ge n (G : Val _) : ∃ φ ∈ s n, Q n G ≤ G φ := (ge n G).imp fun _ h => ⟨h.1, by simp [h.2]⟩
  choose x h m using fun n => Summit.Model.exists_plain_params (X.chart n).variety (near.2 n) (le n) (ge n)
  have this (i : Fin (d + 1)) (n : ℕ) : ∃ c : X.E n → ℕ → X.k, (x n i).1 = ∑ φ ∈ s n, (X.chart n).variety.unit φ * emb _ _ (UltraPower.mk late (c φ)) := by
    obtain ⟨f, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 (m n i)
    choose c k using fun φ => (UltraPower.mk_surjective late).exists.1 (f φ).2
    exact ⟨c, by rw [← e, AddSubmonoidClass.coe_finsetSum]; exact sum_congr rfl fun φ _ => ((X.chart n).variety.commute_unit φ _).symm.trans (congrArg _ (k φ).symm)⟩
  choose c e using this
  refine ⟨s, c, le, fun Y => ?_⟩
  let f := UltraPower.map late Y.change.hom
  have fix : ∀ n i (g : 𝔖), g • (x n i).1 = (x n i).1 := fun n i g =>
    congrFun (X.self.hasSwaps.fix g ⟨fun _ => (x n i).1, Subring.mem_center_iff.2 fun z => funext fun k => Subring.mem_center_iff.1 (x n i).2 (z k)⟩) 0
  have cen : ∀ n i, f (x n i).1 ∈ Subring.center _ := fun n i => Subring.mem_center_iff.2 fun _ =>
    (Apart.commute (.of_fixed fun g => (map_smul f g _).symm.trans (congrArg f (fix n i g)))).symm
  have mem {n D z} (m : z ∈ (X.chart n).variety.𝒜 D) : f z ∈ (Y.variety n).𝒜 D := ((X.chart n).change Y.change).mem (X.chart n).axioms m
  refine ⟨_, ⟨Q, fun n i => ⟨_, cen n i⟩, near, fun n => Cover.Model.isParams_of_reaches (φ := ((↑) : s n → _)) (near.2 n) (fun i => mem ((h n).mem i)) (fun φ => le n φ φ.2)
    (fun G => let ⟨φ, m, e⟩ := ge n G; ⟨⟨φ, m⟩, e⟩) fun φ => ?_, rfl⟩, fun i => funext fun n => ?_⟩
  · obtain ⟨b, m, e⟩ := Cover.Model.reaches (h n) (le n φ φ.2)
    exact ⟨(f <| b ·), (mem <| m ·), ((map_sum f ..).trans (sum_congr rfl fun _ _ => map_mul ..)).symm.trans ((congrArg f e).trans (UltraPower.map_mk ..))⟩
  · refine (congrArg f (e i n)).trans ((map_sum ..).trans (sum_congr rfl fun φ _ => (map_mul ..).trans (congrArg₂ _ (UltraPower.map_mk ..) ?_)))
    simp only [f, emb_mk, UltraPower.map_mk, Function.comp_def, Y.change.const]

def signed {A : Type} [AddCommGroup A] (c : Fin (d + 1) → A) (U T : Finset (Fin (d + 1))) : A := ∑ i ∈ U, if U.erase i = T then Koszul.sign i U • c i else 0

theorem signed_cases (U T : Finset (Fin (d + 1))) : #U = #T + 1 ∨ ∀ {A : Type} [AddCommGroup A] (c : Fin (d + 1) → A), signed c U T = 0 :=
  or_iff_not_imp_left.2 fun n _ _ _ => sum_eq_zero fun _ m => ite_eq_right fun e => n (by rw [← e, card_erase_add_one m])

theorem isExactAt_iff [∀ a, IsLat Y.C (M.obj a)] {𝔸 : Axes (Y.all.deg H) d} {f : Coefficients X →+ Y.Ring} (m : ∀ c, f c ∈ Y.all.sec 𝔸.h) {c : Fin (d + 1) → _}
    (e : ∀ i, 𝔸.x i = Y.all.of 𝔸.h (f (c i))) (a) : IsExactAt 𝔸 M a ↔
      ∑ T : Finset (Fin (d + 1)), dim M (a + #T • 𝔸.h) ≤ 2 * mapRank fun U T => mul M (a + #T • 𝔸.h) (a + #U • 𝔸.h) (f (signed c U T)) := by
  have act U T v : mul M (a + #T • 𝔸.h) (a + #U • 𝔸.h) (f (signed c U T)) v = signed (fun i => M.act _ (a + #U • 𝔸.h) (𝔸.x i) v) U T := by
    obtain k | k := signed_cases U T
    · let φ := AddMonoidHom.mk' (fun c => Y.all.of 𝔸.h (f c)) fun _ _ => by rw [map_add, of_add (m _) (m _)]
      rw [Summit.Model.Over.mul, show a + #U • 𝔸.h - (a + #T • 𝔸.h) = 𝔸.h by rw [k]; module, show Y.all.of 𝔸.h (f (signed c U T)) = φ _ from rfl]
      simp only [signed, ← sum_filter, map_sum, map_zsmul, e]; simp [φ]
    · have zero (g : Deg H) : Y.all.of g 0 = 0 := by simpa using of_add (F := Y.all) (g := g) (zero_mem _) (zero_mem _)
      simp [k, Summit.Model.Over.mul, zero]
  have rank : mapRank (fun U T => mul M (a + #T • 𝔸.h) (a + #U • 𝔸.h) (f (signed c U T))) = (Rk (koszul 𝔸 M (a + #· • 𝔸.h)).range ⊥).toReal := by
    refine congrArg (fun f : _ →ₗ[Y.Cᵐᵒᵖ] _ => (Rk f.range ⊥).toReal) (LinearMap.ext fun v => funext fun U => ?_)
    rw [Summit.Model.koszul_apply, LinearMap.pi_apply, LinearMap.sum_apply]
    exact (sum_congr rfl fun T _ => act U T (v T)).trans (sum_comm.trans (by simp))
  have sum := (Rk.pi (fun T : Finset (Fin (d + 1)) => (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj (a + #T • 𝔸.h)))) fun _ => ⊥).symm
  have le := LinearMap.range_le_ker_iff.2 (LinearMap.ext (Summit.Model.koszul_koszul (𝔸 := 𝔸) (M := M) (g := a)) : koszul 𝔸 M _ ∘ₗ koszul 𝔸 M _ = 0)
  rw [Submodule.pi_top, Submodule.pi_univ_bot, ← Rk.range_add_ker (koszul 𝔸 M _), ← Rk.add_of_le le bot_le] at sum
  have fin (T : Finset (Fin (d + 1))) (_ : T ∈ univ) : Rk (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj (a + #T • 𝔸.h))) ⊥ ≠ ⊤ := Rk_ne_top Module.Finite.fg_top _
  have l := ENNReal.add_ne_top.1 (sum ▸ ENNReal.sum_ne_top.2 fin); have k := ENNReal.add_ne_top.1 l.2
  rw [rank, show ∑ T : Finset (Fin (d + 1)), dim M (a + #T • 𝔸.h) = _ from (ENNReal.toReal_sum fin).symm, sum, ENNReal.toReal_add l.1 l.2, ENNReal.toReal_add k.1 k.2,
    two_mul, add_le_add_iff_left, add_le_iff_nonpos_left, ← ENNReal.le_ofReal_iff_toReal_le k.1 le_rfl, ENNReal.ofReal_zero, le_zero_iff]
  exact ⟨fun h => Rk.eq_zero (Function.Exact.linearMap_ker_eq h).le, fun h => LinearMap.exact_iff.2 (le_antisymm (Summit.Model.saturated_range _ h) le)⟩

theorem Twist.ring_plain (s) : (Twist.plain Y).ring s = Y.flat.fn s := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s; exact congrArg Y.flat.fn (funext fun _ => ultraMap_mk _ (Twist.plain Y).rank _)

variable (X) in
def FlatIsExact (C : ℝ) : Prop := ∀ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ ⦃M : Y.Mod H⦄ (L : Flat fun _ => M) ⦃h⦄, IsAmple (Y.all.rich H) h →
  IsExact (Y.all.rich H) (C • h) M → ∀ ⦃𝔸 : Axes (Y.flat.all.deg H) d⦄, IsAmple (Y.flat.all.rich H) 𝔸.h → (Y.flat.all.axes H).NoZero (.range 𝔸.x) →
    ∀ ⦃a⦄, Dom (Y.flat.all.rich H) h a → Dom (Y.flat.all.rich H) h (a + (d + 1) • 𝔸.h) → IsExactAt 𝔸 L.mod a

abbrev axesOf {g : Deg H} (k : IsAmple (Y.all.rich H) g) (y : Fin (d + 1) → Subring.center Y.Ring) : Axes (Y.all.deg H) d :=
  k.axesOf (fun i => Y.all.of g (y i)) (fun _ => of_mem ..) fun i z => (Subring.mem_center_iff.1 (Y.all.cen g (y i)).2 z).symm

theorem noZero_axesOf {g : Deg H} (k : IsAmple (Y.all.rich H) g) {y} (h : Y.all.IsChart g y) : (Y.all.axes H).NoZero (.range (axesOf k y).x) := fun j => by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (-((d + 1) • g))).exists
  obtain ⟨s, m, e⟩ := exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem j))
  obtain ⟨b, p, rfl⟩ := Summit.Model.exists_sum_of_koszul (s := s) (N := fun j => Y.all.sec ((n • (convex P).polar H + -((d + 1) • g)).1 + j • g.1))
    (Y.sec_le (neg_add_cancel_right (n • H.1) ((d + 1) • g.1)).ge m) fun _ => koszul_of_isChart h c
  replace p i : b i ∈ Y.all.sec ↑(n • (Y.all.axes H).h - g) := Y.sec_le (le_of_eq (by change n • H.1 + -((d + 1) • g.1) + _ = n • H.1 - g.1; module)) (p i)
  refine ⟨n, e ▸ Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => Y.all.of (n • (Y.all.axes H).h - g) (b i), .trans ?_ (of_sum fun i _ => ?_).symm⟩⟩
  exacts [sum_congr rfl fun i _ => (of_mul (p i) (mem_of_isChart h i) (sub_add_cancel ..)).symm, by simpa using! Y.all.mul (p i) (mem_of_isChart h i)]

theorem Twist.inherits (T : Twist Y) (L : Flat fun _ => M) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M) (one : 1 ≤ C) (flat : FlatIsExact X C)
    (rank : ∀ {α : Type} [Fintype α] {a : α → Deg H} {g Q} {s : ∀ n, Finset (X.E n)} {c : α → α → _}, X.Near g Q → (∀ n, ∀ φ ∈ s n, ∀ G : Val _, G φ ≤ Q n G) →
      (∀ j i, g ≤ (a j - a i).1 ∨ c j i = 0) → (∀ j, Summit.Model.Over.IsOver M (a j)) →
      mapRank (fun j i => mul L.mod (a i) (a j) (toric Y.flat s (c j i))) ≤ mapRank fun j i => mul (T.mod L) (a i) (a j) (toric T.base s (c j i))) :
    Inherits C M (T.mod L) := by
  have key {g : Deg H} (k : IsAmple (Y.all.rich H) g) : ∃ x y, Y.flat.all.IsChart g x ∧ T.base.all.IsChart g y ∧
      ∀ a, (∀ U : Finset (Fin (d + 1)), Summit.Model.Over.IsOver M (a + #U • g)) →
        IsExactAt (axesOf (Y := Y.flat) k x) L.mod a → IsExactAt (axesOf (Y := T.base) k y) (T.mod L) a := by
    obtain ⟨Q, near⟩ := X.exists_near (u := g.1) k.nef
    obtain ⟨s, c, le, all⟩ := exists_toric near
    obtain ⟨⟨x, u, e⟩, y, v, f⟩ := And.intro (all Y.flat) (all T.base)
    refine ⟨x, y, u, v, fun a plain h => (isExactAt_iff (toric_mem near le _) (fun i => congrArg (T.base.all.of g) (f i)) a).2 ?_⟩
    have := (isExactAt_iff (toric_mem near le _) (fun i => congrArg (Y.flat.all.of g) (e i)) a).1 h
    refine le_trans (by simp only [T.dim_mod, L.dim_mod, rk_act_one]; rfl) (this.trans (mul_le_mul_of_nonneg_left (rank near le (fun U V => ?_) plain) two_pos.le))
    exact (signed_cases U V).imp (fun e => (congrArg Subtype.val (show g = a + #U • g - (a + #V • g) by rw [e]; module)).le) (· c)
  refine ⟨inferInstance, T.dim_mod L, T.isOver L, T.areThick L big thick, T.kernels L big, fun {h} am plain ex g k => ?_, fun plain reg a c => ?_⟩
  · obtain ⟨x, y, u, v, key⟩ := key k
    refine ⟨axesOf k y, rfl, noZero_axesOf k v, fun a p q => key a (fun U => plain _ ?_) (flat L am ex (𝔸 := axesOf (Y := Y.flat) k x) k (noZero_axesOf (Y := Y.flat) k u) p q)⟩
    have l : (#U : ℝ) / (d + 1) ≤ 1 := div_le_one_of_le₀ (mod_cast card_finset_fin_le U) (by positivity)
    refine Dom.of_le (x := 1) am.nef (((p.smul (sub_nonneg.2 l)).add (q.smul (x := #U / (d + 1)) (by positivity))).congr (e' := ?_)) one
    match_scalars <;> field_simp; ring
  have k : IsAmple (Y.all.rich H) ((convex P).polar H) := .polar
  obtain ⟨x, y, u, v, key⟩ := key k
  have s := IsAmple.same (A := Y.flat.all.rich H) (𝔸' := axesOf (Y := Y.flat) k x) k (noZero_axesOf _ u)
  have t := IsAmple.same (A := T.base.all.rich H) (𝔸' := axesOf (Y := T.base) k y) k (noZero_axesOf _ v)
  have good := L.isRegular fun g c => by
    simpa only [(Summit.Model.isExactAt_of_good (𝔸 := Y.all.axes H) H.2 reg c).fault (L.finite default)] using tendsto_const_nhds
  have := (Summit.Model.good_iff_exact (𝔸 := axesOf (Y := T.base) k y) (M := T.mod L) (g := a)).2 (fun n => key _ (fun _ => plain _)
    (Summit.Model.isExactAt_of_good H.2 (fun g c => Language.good_of_noZero s.1 s.2 (good g c)) (Divisors.add_mem c (nsmul_mem H.2 n)))) 0
  exact Language.good_of_noZero t.2 t.1 (by rwa [zero_smul, add_zero] at this)

theorem Inherits.trans {M' : Y'.Mod H} {M'' : Y''.Mod H} (h : Inherits C M M') (k : Inherits C M' M'') (one : 1 ≤ C) : Inherits (C * C) M M'' :=
  ⟨k.space, fun a => (k.dim a).trans (h.dim a), fun o => k.isOver (h.isOver o), k.thick,
    fun o p c l => k.kernels (h.isOver o) (half_pos p) c (h.kernels o (half_pos p) (Divisors.add_mem c (Divisors.smul_mem (half_pos p).le H.2))
      (by rwa [add_assoc, ← add_smul, add_halves])), fun am o e => by
      have p := am.smul (one_pos.trans_le one)
      rw [mul_smul] at o e
      exact k.exact am (fun a l => h.isOver (o a (Dom.of_le (x := 1) p.nef (by rw [one_smul]; exact l) one))) (h.exact p o e),
    fun o r => k.regular (h.isOver <| o ·) (h.regular o r)⟩

theorem HasCompanionCharts.hasLimits' {p} (h : HasCompanionCharts X n₀ p) (one : 1 ≤ C) (flat : FlatIsExact X C) : ∃ e, HasLimits X n₀ (C * C) (p · e) := by
  obtain ⟨S, e, h⟩ := h
  refine ⟨e, fun Y H M big fin thick R Q D r q z t pos low high good moves => ?_⟩
  have exists_flat {Y : X.Over} {M : Y.Mod H} (fin : ∀ a, elen (M.obj a) ≠ ⊤) := nonempty_flat (M := fun _ => M) big fun a =>
    (ENNReal.exists_nat_gt (fin a)).imp fun _ h _ => h.le
  obtain ⟨⟨T⟩, ⟨L⟩⟩ := And.intro (inferInstance : Nonempty (S.Twisted Y)) (exists_flat fin thick)
  have first := T.inherits L big thick one flat fun near le => T.mapRank_le L near le big thick
  obtain ⟨N⟩ := exists_flat (M := T.mod L) (fun _ => Rk_ne_top Module.Finite.fg_top _) first.thick
  have second := (Twist.plain T.base).inherits N big first.thick one flat fun {_ _ a _ _ s c} near le deg _ => by
    have mem j i : toric T.base.flat s (c j i) ∈ T.base.flat.all.sec ↑(a j - a i) :=
      (deg j i).elim (sec_le _ · (toric_mem near le _ _)) fun e => by rw [e, map_zero]; exact zero_mem _
    rw [mapRank_flat N mem, Twist.mapRank_eq N (Twist.plain T.base) mem]; simp only [Twist.ring_plain]; rfl
  obtain ⟨u, u0, lt⟩ := exists_rat_btwn (half_pos pos)
  have poly := (X.chart n₀).polytope.ratCast_smul (Rat.cast_pos.1 u0).le
  have nonneg G : 0 ≤ (X.chart n₀).H G := (X.chart n₀).variety.H_nonneg G
  have more {R : Val _ → ℝ} : R ≤ R + (u : ℝ) • (X.chart n₀).H := fun G => le_add_of_nonneg_right (mul_nonneg u0.le (nonneg G))
  have sub : R + (u : ℝ) • (X.chart n₀).H + (u : ℝ) • (X.chart n₀).H ≤ Q := low.trans' fun G => by dsimp; nlinarith [nonneg G]
  have le : R + (u : ℝ) • (X.chart n₀).H ≤ D := (more.trans sub).trans (high.trans' fun G => le_add_of_nonneg_right (mul_nonneg pos.le (nonneg G)))
  obtain ⟨B, finite, spans⟩ := plain_spans N big first.thick r (r.add poly) u0 le_rfl
  have absorbs := T.absorbsPads (good := good) (fun n l => (h n l).imp fun A k => (moves _ A.isCompanion k).imp fun _ h => ⟨h.1, Pads.sections_mono _ sub h.2⟩)
    ((r.add poly).add poly) ((z.trans more).trans more) q pos ((add_le_add sub le_rfl).trans high)
  have this (k : ℕ × ℕ × ℕ) : ∃ (U : Ultra n₀ tripleUltrafilter M (T.mod L)) (A : ℕ × ℕ × ℕ → Set Y.Ring), (∀ᶠ q in tripleUltrafilter, good (A q)) ∧ U.Spans (D ∘ X.val n₀) (combs (B k)) A := by
    obtain ⟨τ, θ, -, A, -, ok, h⟩ := absorbs.exists_units (r.add poly) u0 le_rfl (finite k) (spans.mem k)
    exact ⟨T.ultra L big thick θ fun φ => Twist.HasWeight.fix (Z := T.shifts) (by simpa [S.exp_eq] using T.scalar n₀ φ), fun q => A q ∩ Y.all.sec (D ∘ X.val n₀),
      ok.mono fun _ h => by simpa only [Set.inter_eq_left.2 h.2] using h.1, T.spans L big thick θ (X.isConvex q) ((combs_le (spans.mem k)).trans (sec_le _ fun _ => le _))
        (fun _ => Set.inter_subset_right) fun m => ⟨τ, fun i => h _ (ok.mono fun _ h => Set.subset_inter le_rfl h.2) _ (m i)⟩⟩
  choose U A ok k using this
  exact ⟨_, _, _, _, _, _, first.trans second one, mem_bind'.2 (univ_mem' ok), spans.trans k fun _ => le _⟩

theorem flatIsExact : FlatIsExact X 676 := fun _ _ _ L _ am e _ k no _ p q => have := k.same no; L.isExactAt am e p q

theorem HasCompanionCharts.hasLimits {p} (h : HasCompanionCharts X n₀ p) : ∃ e, HasLimits X n₀ (676 * 676) (p · e) := h.hasLimits' (by norm_num) flatIsExact

end FormsAsCovers.Summit.Transport
