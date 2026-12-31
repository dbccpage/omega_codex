import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.OddVectorSpan
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open FormsAsCovers.Language.Thick (coh)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (M : Y.Mod H) (o : Deg H) {a b p : Deg H} {K θ : ℝ} {s : Y.Ring}
local notation "𝐡" => Tests.Space.polar H

theorem exists_even_of_odd {C V κ : Type} (F : Type) [OpField C] [OpField F] [Consts C F] [Serves C F] [AddCommGroup V] [Module Cᵐᵒᵖ V] [IsLat C V] {val : κ → C} (onto : Function.Surjective val)
    (ρ : κ → Module.End Cᵐᵒᵖ V) {A : Submodule Cᵐᵒᵖ V} (le : A ≤ Rk.closure (.span _ {v | ∀ c, ρ c v = op (Variety.ev (val c)) • v})) :
    ∃ (n : ℕ) (ι : A →ₗ[Cᵐᵒᵖ] Fin n → C), Rk ι.ker ⊥ = 0 ∧ ∀ c (v w : A), w.1 = ρ c v → ι w = Variety.ev (val c) • ι v := by
  obtain ⟨O, eq⟩ : ∃ O, Rk.closure (.span Cᵐᵒᵖ {v | ∀ c, ρ c v = op (Variety.ev (val c)) • v}) = O := ⟨_, rfl⟩
  rw [eq] at le
  have mem {v} (h : ∀ c, ρ c v = op (Variety.ev (val c)) • v) : v ∈ O := eq.le (Rk.le_closure _ (Submodule.subset_span h))
  let _ : Consts C C := ⟨.id _⟩
  have : Serves C C := ⟨fun g T x a b => (Serves.out (K := C) (F := F) g T (emb C F <| x ·) a b).imp fun _ => .imp_right <| .imp_right fun e n =>
    (emb C F).injective (by simpa only [map_mul, map_smul] using! e n)⟩
  obtain ⟨n, bound⟩ := ENNReal.exists_nat_gt (Rk.ne_top O ⊥)
  let T (g : 𝔖) : AddSubgroup (O × O) := .ofSub {v | ∃ S : Set C, S.Countable ∧ ∀ c, letI k : C := Variety.ev (val c)
      (∀ x ∈ S, k * x = TestsBoundedBy.spare g • x * k) → ρ c v.1 = op k • v.2.1} ⟨0, ∅, by simp⟩
    fun _ ⟨S, x, h⟩ _ ⟨S', y, k⟩ => ⟨_, x.union y, fun c e => by simp [h c fun _ m => e _ (.inl m), k c fun _ m => e _ (.inr m)]⟩
  let N := {v : O | ∀ c, ρ c v = op (Variety.ev (val c)) • v.1}
  have sub : N ⊆ Far.Halves.odds C T := fun v h g k => ⟨{k}, by simp, fun c e => by simp only [Submodule.coe_smul, map_smul, h c, smul_smul, ← op_mul, e k rfl]⟩
  have dense : Rk ⊤ (.span Cᵐᵒᵖ N) = 0 := by
    rw [← Rk.map_eq O.injective_subtype, Submodule.map_subtype_top]
    exact Rk.le_closure_iff.1 (eq.ge.trans (Rk.closure_mono (Submodule.span_le.2 fun v h => ⟨⟨v, mem h⟩, Submodule.subset_span h, rfl⟩)))
  obtain ⟨ι, null, even⟩ := Far.Halves.exists_even (T := T) (O.ker_subtype ▸ saturated_bot.comap _) (fun g y ⟨S, x, h⟩ => by
    obtain ⟨c, u, e⟩ := onto.exists.1 (Weak.exists_swap (C := C) g x)
    exact Subtype.ext ((u.map Variety.ev).op.smul_eq_zero.1 ((h c e).symm.trans (map_zero _))))
    ((Rk.top_bot_subtype _).trans_le bound.le) (bot_unique ((Rk.anti_right (Submodule.span_mono sub)).trans dense.le))
  refine ⟨n, ι ∘ₗ Submodule.inclusion le, bot_unique ((Rk.anti_right (Submodule.ker_inclusion _ _ le).le).trans ((Rk.comap_le _ ι.ker ⊥).trans null.le)), fun c v w e => ?_⟩
  let f : Module.End Cᵐᵒᵖ O := (ρ c).restrict (eq ▸ (Rk.closed_closure _).comap (ρ c) ((Rk.closure_left ..).trans (Rk.eq_zero (Submodule.span_le.2 fun v h =>
    Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (h c) (eq.ge (O.smul_mem _ (mem h))))))) : O ≤ O.comap (ρ c))
  have all : ⊤ ≤ (ι ∘ₗ f - Variety.ev (val c) • ι).ker := saturated_bot.comap _ (Rk.zero_trans dense (Rk.eq_zero (Submodule.span_le.2 fun v h => by
    obtain ⟨w, e⟩ := even v (sub h)
    change ι (f v) - Variety.ev (val c) • ι v = 0
    rw [show f v = op (Variety.ev (val c)) • v from Subtype.ext (h c), map_smul, e, sub_eq_zero]; exact funext fun i => (commute_evenEmbedding_oddEmbedding _ (w i)).eq.symm)))
  exact (congrArg ι (Subtype.ext e : Submodule.inclusion le w = f (Submodule.inclusion le v))).trans (sub_eq_zero.1 (@all (Submodule.inclusion le v) trivial))

def raised (a : Deg H) (θ : ℝ) : Submodule Y.Cᵐᵒᵖ (M.obj a) := ⨆ s ∈ Y.all.sec ↑(a - θ • 𝐡 - o), (mul M o a s).hom.range

def grownRow (a : Deg H) : Submodule Y.Cᵐᵒᵖ (M.obj a) := Rk.closure (⨆ θ : Set.Ioi (0 : ℝ), raised M o a θ)

def oddRow (a : Deg H) : Submodule Y.Cᵐᵒᵖ (M.obj a) := Rk.closure (.span _ {v | IsOdd M v})

variable {M o}

theorem mul_mem_odd [∀ a, IsLat Y.C (M.obj a)] (lies' : ∀ᶠ x : ℝ in 𝓝 0, IsOver M (o + x • (a - o))) (m : s ∈ Y.all.sec ↑(a - o)) (v) : mul M o a s v ∈ oddRow M a := by
  obtain rfl | ⟨V, Q, near, le, m⟩ := m
  · simp [Over.mul, show Y.all.of (a - o) 0 = 0 from of_sum (I := ∅) (s := fun _ : Unit => (0 : Y.Ring)) nofun]
  obtain ⟨n, plain, z⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).comp (tendsto_add_atTop_nat d)).eventually lies').and (eventually_gt_atTop 0)).exists
  obtain ⟨e, cv, rfl⟩ : ∃ e, IsConvex e ∧ (n + d) • e = V :=
    ⟨_, Divisors.smul_mem (c := ((n + d : ℕ) : ℝ)⁻¹) (by positivity) near.1, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]⟩
  have part (k : ℕ) : k • e ≤ (k / (n + d : ℕ) : ℝ) • (a - o).1 := by grw [← le]; exact le_of_eq (by match_scalars; field_simp)
  obtain ⟨c, eq, _, f, even⟩ : ∃ c, o + (d / (n + d : ℕ) : ℝ) • (a - o) = c ∧ IsOver M c := ⟨_, rfl, plain⟩
  have low : d • e ≤ (c - o).1 := by rw [← eq, add_sub_cancel_left]; exact part d
  have high : n • e ≤ (a - c).1 := (part n).trans_eq (by rw [← eq]; push_cast; match_scalars <;> field_simp <;> ring)
  obtain ⟨y, chart, mem, -⟩ := Y.all.params cv
  suffices ∀ k j, j + k = n → ∀ x : Subring.center Y.Ring, x.1 ∈ Y.all.sec (j • e) → ∀ t ∈ Y.all.sec ((k + d) • e), mul M o a (x.1 * t) v ∈ oddRow M a by
    simpa using this n 0 (zero_add n) 1 (Y.all.one (by simp)) s (.inr ⟨_, Q, near, le_rfl, m⟩)
  intro k
  induction k with
  | succ k ih =>
    intro j sum x i t m
    obtain ⟨t, m', rfl⟩ := exists_sum_of_koszul (N := fun l => Y.all.sec (k • e + l • e)) (Y.sec_le (le_of_eq (by module)) m) fun _ =>
      koszul_of_isChart chart (Nat.cast_smul_eq_nsmul ℝ k e ▸ Divisors.smul_mem k.cast_nonneg cv)
    replace m (l) : t l ∈ Y.all.sec ((k + d) • e) := add_smul k d e ▸ m' l
    have more (l) : x.1 * y l ∈ Y.all.sec ((j + 1) • e) := succ_nsmul e j ▸ Y.all.mul i (mem l)
    simp only [Finset.mul_sum, fun l => Subring.mem_center_iff.1 (y l).2 (t l), ← mul_assoc]
    rw [Over.mul, of_sum fun l _ => Y.sec_le (le_trans (le_of_eq (by rw [← sum]; module)) le) (Y.all.mul (more l) (m l)), map_sum]
    change ModuleCat.Hom.hom _ v ∈ _
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact sum_mem fun l _ => ih (j + 1) (by omega) (x * y l) (more l) _ (m l)
  | zero =>
    rintro j (rfl : j = n) x i t m
    replace i := Y.sec_le high i
    rw [← mul_mul (Y.sec_le low (by simpa using m)) i]
    generalize mul M o c t v = w
    obtain ⟨E, lies, shows⟩ := IsEven.exists_odd (ρ := fun k v => mul M c c (Y.const k) v) even (UltraPower.mk_surjective late)
    have inj := LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot even.1))
    choose g e using fun j => show (E · j) ∈ f.range from saturated_iff_fg.2 (Submodule.fg_range f) shows.dense ⟨Pi.single j 1, by simp; rfl⟩
    have top : w ∈ Submodule.span Y.Cᵐᵒᵖ (.range g) := (Free.range_comb g).le ⟨f w, inj (.trans (by ext; simp [e, Matrix.mulVec, dotProduct]) (shows.fix w))⟩
    refine (Submodule.span_le (p := (oddRow M a).comap (mul M c a x).hom)).2 (Set.range_subset_iff.2 fun j => Rk.le_closure _ (Submodule.subset_span fun k => ?_)) top
    rw [← map_smul, mul_mul i (const_mem_sub k a), Subring.mem_center_iff.1 x.2, ← mul_mul (const_mem_sub k c) i]
    exact congrArg _ (inj (by rw [even.2, map_smul, e]; exact funext fun i => ((lies_ev _).apart ((lies.apply i).apply j) disjoint_halves).commute))

theorem areThick_multiple {N : Y.Mod H} {w} (h : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (m : IsMultiple w M N) (l : w ≤ 1) (x : ∀ a, elen (M.obj a) ≠ ∞) (y : ∀ a, elen (N.obj a) ≠ ∞) :
    AreUniformlyThick tripleUltrafilter.1 fun _ => N := fun a ε q => (h a ε q).imp fun _ => .imp_right (·.mono fun _ k θ j t u v => le_trans (by
  have := loss_nonneg M (a - θ • 𝐡) a t
  rw [loss_eq (x _) (x _)] at this ⊢
  rw [loss_eq (y _) (y _), m.dim, m.dim, m.reach]; nlinarith) (k θ j t u v))

theorem isExactAt_of_bijective {N : Y.Mod H} {𝔸 : Axes (Y.all.deg H) d} (f : N ⟶ M) (k : ∀ U : Finset (Fin (d + 1)), Function.Bijective (f.app (a + U.card • 𝔸.h)))
    (h : IsExactAt 𝔸 M a) : IsExactAt 𝔸 N a := by
  let e := LinearEquiv.piCongrRight fun U => LinearEquiv.ofBijective (f.app _).hom (k U)
  have comm : koszul 𝔸 M (a + Finset.card · • 𝔸.h) ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ koszul 𝔸 N (a + Finset.card · • 𝔸.h) := LinearMap.ext fun v => funext fun U =>
    show koszul 𝔸 M _ (e v) U = f.app _ (koszul 𝔸 N _ v U) by
      rw [koszul_apply, koszul_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => ((map_zsmul (f.app (a + U.card • 𝔸.h)).hom ..).trans (congrArg (Koszul.sign i U • ·) congr($(f.comm _ (a + U.card • 𝔸.h) (𝔸.x i)) (v (U.erase i))))).symm
  exact (Function.Exact.iff_of_ladder_linearEquiv comm comm).1 h

section
variable (big : X.IsBig H)
include big

theorem mem_raised (z : 0 ≤ θ) : s ∈ Y.all.sec ↑(a - θ • 𝐡 - o) → s ∈ Y.all.sec ↑(a - o) := (Y.sec_le (sub_le_sub_right (sub_le_self a.1 (smul_nonneg z big.nonneg)) o.1) ·)

omit big in
theorem mem_grown (z : 0 < θ) (m : s ∈ Y.all.sec ↑(a - θ • 𝐡 - o)) (v) : mul M o a s v ∈ grownRow M o a :=
  Rk.le_closure _ (Submodule.mem_iSup_of_mem ⟨θ, z⟩ (Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem m ⟨v, rfl⟩)))

theorem grown_keeps (m : s ∈ Y.all.sec ↑(b - a)) : grownRow M o a ≤ (grownRow M o b).comap (mul M a b s).hom :=
  (Rk.closed_closure _).comap _ ((Rk.closure_left ..).trans (Rk.eq_zero (iSup_le fun θ => iSup₂_le fun _ n => Set.range_subset_iff.2 fun v =>
    (congrArg (· ∈ grownRow M o b) (mul_mul (mem_raised big θ.2.le n) m v)).mpr (mem_grown θ.2 (Y.sec_le (le_of_eq (by push_cast; module)) (Y.all.mul m n)) v))))

variable (M o) in
abbrev grown : Y.Mod H := .mk' (fun a => .of _ (grownRow M o a)) (fun a b x m => ModuleCat.ofHom ((M.act a b x).hom.restrict (of_value m ▸ grown_keeps big (value_mem m))))
  (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun a b c x y m n _ => by
    obtain ⟨⟨s, k, rfl⟩, t, l, rfl⟩ := And.intro (exists_of m) (exists_of n)
    ext; simp [← of_mul l k (sub_add_sub_cancel c b a), ← act_of _ k l]

variable (M o) in
def fromGrown : grown M o big ⟶ M := GrMod.homMk (fun a => ModuleCat.ofHom (grownRow M o a).subtype) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl

variable [∀ a, IsLat Y.C (M.obj a)]

theorem finite_grown (a) : elen ((grown M o big).obj a) ≠ ∞ := (Rk.top_bot_subtype _).trans_ne (Rk.ne_top _ _)

theorem ker_grown (a b s) : dim (grown M o big) a - reach (grown M o big) a b s ≤ dim M a - reach M a b s := by
  rw [← ker_eq (finite_grown big a), ← ker_eq (Rk.ne_top _ _)]
  exact ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.mono (fun v m => (map_mul_apply (fromGrown M o big) v).symm.trans (congrArg Subtype.val m)) (Submodule.ker_subtype _).le).trans
    (Rk.comap_le (grownRow M o a).subtype (mul M a b s).hom.ker ⊥))

theorem isPlain_grown (lies' : ∀ a : Deg H, ∀ᶠ x : ℝ in 𝓝 0, IsOver M (o + x • a)) : IsPlain (grown M o big) := by
  refine ⟨fun a => Saturated.isLat_of_fg (X := grownRow M o a) saturated_bot (saturated_iff_fg.1 (Rk.closed_closure _)), fun a => ?_⟩
  have le : grownRow M o a ≤ oddRow M a := Rk.closed_closure _ ((Rk.closure_left ..).trans (Rk.eq_zero (iSup_le fun θ => iSup₂_le fun _ m =>
    Set.range_subset_iff.2 (mul_mem_odd (lies' _) (mem_raised big θ.2.le m)))))
  obtain ⟨n, ι, null, even⟩ := exists_even_of_odd Y.Fn (UltraPower.mk_surjective late) (fun c => (mul M a a (Y.const c)).hom) le
  exact ⟨n, ι, null, fun c v => even c v _ (map_mul_apply (b := a) (s := Y.const c) (fromGrown M o big) v)⟩

theorem areThick_grown (h : AreUniformlyThick tripleUltrafilter.1 fun _ => M) : AreUniformlyThick tripleUltrafilter.1 fun _ => grown M o big := fun a ε z => by
  have p := div_pos z three_pos
  obtain ⟨δ, pos, small⟩ := h a _ p
  have anti : Antitone fun θ : Set.Ioi (0 : ℝ) => raised M o a θ := fun _ _ l => biSup_mono fun _ m =>
    Y.sec_le (sub_le_sub_right (sub_le_sub_left (smul_le_smul_of_nonneg_right (Subtype.coe_le_coe.2 l) big.nonneg) a.1) o.1) m
  obtain ⟨⟨x, x0⟩, near⟩ := iInf_lt_iff.1 (((Rk.iSup_right (X := grownRow M o a) (i := ⟨1, Set.mem_Ioi.2 one_pos⟩) anti.directed_le (Rk.ne_top _ _)).symm.trans
    (Rk.closure_self _)).trans_lt (ENNReal.ofReal_pos.2 p))
  refine ⟨_, lt_min pos (half_pos x0), small.mono fun _ small θ m s i u => ?_⟩
  rw [Set.mem_Ioc, le_min_iff] at m
  replace small := small θ ⟨m.1, m.2.1⟩ s i (by linarith [min_le_left δ (x / 2)])
  have lt : 0 < x - θ := by linarith
  have sub : raised M o a x ≤ (grownRow M o (a - θ • 𝐡)).map (mul M _ a 1).hom := iSup₂_le fun t n => Set.range_subset_iff.2 fun v =>
    have n : t ∈ Y.all.sec ↑(a - θ • 𝐡 - (x - θ) • 𝐡 - o) := Y.sec_le (le_of_eq (by push_cast; module)) n
    ⟨_, mem_grown lt n v, (mul_mul (mem_raised big lt.le n) (Y.all.one (by simpa using! smul_nonneg m.1.le big.nonneg)) v).trans (by rw [one_mul])⟩
  have len := ENNReal.toReal_le_add ((Rk.triangle _ _ ⊥).trans (add_le_add near.le ((Rk.mono sub (Submodule.map_bot _).le).trans (Rk.map_le ..)))) ENNReal.ofReal_ne_top (Rk.ne_top _ _)
  rw [← Rk.top_bot_subtype, ← Rk.top_bot_subtype (grownRow ..), ENNReal.toReal_ofReal p.le] at len
  change dim (grown M o big) a ≤ _ + dim (grown M o big) _ at len
  rw [loss_eq (Rk.ne_top _ _) (Rk.ne_top _ _)] at small
  rw [loss_eq (finite_grown big _) (finite_grown big _)]
  linarith [ker_grown (M := M) (o := o) big (a - θ • 𝐡) a s, reach_le_right (M := M) (a := a - θ • 𝐡) (b := a) (s := s) (Rk.ne_top _ _)]

theorem grown_top (h : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (am : IsAmple (Y.all.rich H) (a - o))
    (ex : ∀ 𝔸, Transport.Same (Y.all.axes H) 𝔸 → Cvx 𝔸.h → Cvx (a - o - 𝔸.h) → IsExactAt 𝔸 M (o - d • 𝔸.h)) : grownRow M o a = ⊤ := by
  refine top_unique (Rk.closed_closure _ (bot_unique (ENNReal.le_of_forall_pos_le_add fun ε z _ => le_add_left ?_)))
  obtain ⟨δ, pos, small⟩ := h a ε z
  obtain ⟨θ, ⟨θ0, c⟩, m⟩ := ((eventually_narrow am one_half_pos).and (Ioc_mem_nhdsGT pos)).exists
  have k := ample_of (a := a - θ • 𝐡 - o) am one_half_pos c.congr Y
  have one := Y.all.one (smul_nonneg θ0.le big.nonneg)
  refine (Rk.anti_right (Set.range_subset_iff.2 ?_)).trans ((ENNReal.toReal_le_toReal (Rk.ne_top ⊤ (mul M (a - θ • 𝐡) a 1).hom.range) ENNReal.coe_ne_top).1
    ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (eventually_const.1 small θ m 1 one (by simp [pos.le]))))
  refine (ex k.axes inferInstance (cvx k) ((Cvx.polar.smul θ0.le).congr (by rw [k.axes_h]; module))).onto (sub_add_cancel ..) (c := a - θ • 𝐡) (by rw [k.axes_h]; module)
    ((grownRow M o a).comap (mul M _ a 1).hom).toAddSubgroup fun i v => ?_
  have n := value_mem (k.axes.mem i)
  rw [← of_value (k.axes.mem i)]
  exact (congrArg (· ∈ grownRow M o a) (mul_mul n (by rwa [sub_sub_cancel]) v)).mpr (mem_grown θ0 (by rwa [one_mul]) v)

end

variable (X) in
set_option maxHeartbeats 1000000 in
theorem exists_deep (z : 0 ≤ K) : ∀ᶠ K' : ℝ in atTop, ∀ {Y : X.Over} {H} {p : Deg H} {𝒵 ω s} {E : Y.Cx H}, X.IsBig H → IsAmple (Y.all.rich H) p → Transport.IsFine 𝒵 (K' • p) E →
    Transport.HasModulus p ω s E → Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ M : Y.Mod H, IsDeep p K (s * ω ·) 𝒵 M s ∧ (∀ a, In K p a → dim M a = E.obj.chi a) ∧
      ∃ (N : _) (f : Transport.Frame.rowsOf E ⟶ N) (g : M ⟶ N), (∀ a, Rk (f.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (f.app a).hom.range = 0) ∧ ∀ a, In (K + d + 1) p a → Function.Bijective (g.app a) := by
  filter_upwards [eventually_ge_atTop (13 * ((2 * d + 3) * (K + d + 2)))] with K' far Y H p 𝒵 ω s E big am fine mod lim
  have cp := cvx am
  have d0 := d.cast_nonneg (α := ℝ)
  have sub {a} (i : In (K + d + 3) p a) : In (13 * ((2 * d + 3) * (K + d + 2))) p a := i.mono cp (by nlinarith)
  have short := fine.of_subset (k := (13 : ℝ) • ((2 * d + 3) * (K + d + 2)) • p) fun a i => In.mono (by rwa [smul_smul] at i) cp far
  obtain ⟨⟨_, m₀, -, -, thick, -⟩, M, f, m, _, lies, null⟩ := And.intro (short.exists_module (am.smul (by positivity))) (exists_hull (Transport.Frame.finite_rowsOf E))
  replace m : Transport.Frame.Scales 1 E M := ⟨zero_le_one, m, fun _ => Rk.ne_top _ _⟩
  replace lies (a i) := lies a (short.lies.rows i)
  replace thick := areThick_multiple (thick _) (w := 1) (fun _ _ _ _ a b x => by rw [m.2 a b x, m₀.2 a b x, one_mul, one_mul]) le_rfl m₀.3 m.3
  have ex (𝔸) (_ : Transport.Same (Y.all.axes H) 𝔸) {a} (u : In ((2 * d + 3) * (K + d + 2)) p a) (v : In ((2 * d + 3) * (K + d + 2)) p (a + (d + 1) • 𝔸.h)) : IsExactAt 𝔸 M a :=
    Transport.Frame.isExactAt_of_defect (A := Y.all.rich H) u v fun a w => (Transport.Frame.gap_eq 𝔸 m.3 a).1.trans
      (ENNReal.ofReal_eq_zero.2 (by simpa using (m.gap_le fun p l => (short.regular.irreg (w p l)).le).2))
  obtain ⟨o, eq⟩ : ∃ o, o = -((K + d + 2) • p) := ⟨_, rfl⟩
  have low : In (K + d + 2) p o := eq ▸ (In.of (cp.smul (by positivity)) Cvx.zero.congr).neg
  have bij {a} (i : In (K + d + 1) p a) : Function.Bijective ((fromGrown M o big).app a) := ⟨Subtype.val_injective, fun v => ⟨⟨v, (grown_top big thick
    (ample_of am one_pos (i.1.congr (by rw [eq]; module)) Y) fun 𝔸 same x y =>
      have step : In (2 * (K + d) + 3) p 𝔸.h := .of x ((y.add i.2).congr (by rw [eq]; module))
      ex 𝔸 same (((low.add (step.smul d0).neg).mono cp (by nlinarith)).congr (K := (2 * d + 3) * (K + d + 2)))
        (((low.add step).mono cp (by nlinarith)).congr (K := (2 * d + 3) * (K + d + 2)))).ge trivial⟩, rfl⟩⟩
  have same {a} (i : In (K + d + 1) p a) : dim (grown M o big) a = len ((coh 0 E).obj a) :=
    (dim_of_iso _ ((ConcreteCategory.isIso_iff_bijective _).2 (bij i))).symm.trans ((m.dim_eq a).trans (one_mul _))
  have ker (a v t) : dim (grown M o big) a ≤ reach (grown M o big) a (a + v) t + Transport.lossAt a (a + v) (Y.all.of v t) E := by
    have x := Transport.isoError_le_lossAt 0 a (a + v) (Y.all.of v t) E
    have y := m.reach_eq a (a + v) t
    rw [isoError_eq] at x; rw [add_sub_cancel_left] at y
    linarith [ker_grown (M := M) (o := o) big a (a + v) t, m.dim_eq a, m.dim_eq (a + v), reach_le_right (a := a) (s := t) (m.finite (a + v))]
  have row {n} (l : n ≤ d) : In (K + d + 1) p (n • p) := ((In.of (K := n) (cp.smul n.cast_nonneg) Cvx.zero.congr).mono cp (by rify at l; linarith)).congr
  have range {a} (i : In K p a) : In K' p a := (sub (i.mono cp (by linarith))).mono cp far
  refine ⟨grown M o big, ⟨isPlain_grown big fun a => ?_, areThick_grown big thick, fun a ε q => ?_, fun g k => ⟨k.axes, rfl, Transport.Same.left, fun a x y => ?_⟩,
    le_trans (Finset.sum_le_sum fun n i => (same (row (Finset.mem_range_succ_iff.1 i))).trans_le (Transport.len_le_row ..)) ((Transport.size_eq_sum ..).ge.trans mod.size),
    fun n l θ i t j u => (ker ..).trans (add_le_add le_rfl (le_trans ?_ ((Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, t, j, u, rfl⟩ (of_mem ..)).trans (mod.thin θ i)))),
    fun w i _ a b x y e => ?_⟩, fun a i => (same (i.mono cp (by linarith))).trans (eq_of_abs_sub_nonpos ((Transport.Frame.abs_chi_le E a).trans (fine.regular.irreg (range i)).le)).symm,
    M, f, _, null, fun _ => bij⟩
  · obtain ⟨x, i, pos⟩ := ((am.eventually a).and (eventually_gt_atTop 0)).exists
    filter_upwards [Metric.closedBall_mem_nhds 0 (inv_pos.2 pos)] with t l
    have k : In (|t| * x) p (t • a) := by
      have := In.smul (K := x) i (abs_nonneg t)
      obtain e | e := abs_choice t
      exacts [this.congr (by rw [e]), this.neg.congr (by rw [e]; module)]
    exact lies _ (by rw [smul_smul]; exact sub ((low.add k).mono cp (by linarith [show |t| * x ≤ 1 from (le_inv_mul_iff₀' pos).1 ((mem_closedBall_zero_iff.1 l).trans (mul_one _).ge)])))
  · obtain ⟨x, i⟩ := (am.eventually a).exists
    obtain ⟨θ, l, m⟩ := ((((lim.const_mul s).const_mul (Transport.cost d x)).eventually_le_const (u := ε) (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
    have k : Kernels (grown M o big) a (θ • p) ε := fun t j u => (ker ..).trans (add_le_add le_rfl ((Transport.cost_lossAt_le_const_mul_loss am.nef i ..).trans ((mul_le_mul_of_nonneg_left
      ((Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, t, j, u, rfl⟩ (of_mem ..)).trans (mod.thin θ m)) (Transport.cost_twist_constant_pos ..).le).trans l)))
    exact (eventually_narrow am m.1).mono fun δ c => k.anti (finite_grown big _) (show Cvx _ from c.2.congr)
  · replace x : In K p a := x
    replace y : In K p (a + (d + 1) • g) := y
    refine isExactAt_of_bijective (fromGrown M o big) (fun U => bij ?_) (ex _ inferInstance (x.mono cp (by nlinarith)) (y.mono cp (by nlinarith)))
    have l : (U.card : ℝ) / (d + 1) ≤ 1 := div_le_one_of_le₀ (mod_cast card_finset_fin_le U) (by positivity)
    exact (((x.smul (sub_nonneg.2 l)).add (y.smul (x := U.card / (d + 1)) (by positivity))).mono cp (by linarith)).congr (by rw [k.axes_h]; match_scalars <;> field_simp; ring)
  · rw [Transport.loss_eq_sum]
    exact Finset.single_le_sum (f := fun n => Transport.lossAt (n • p) (n • p + θ • p) _ E) (fun _ _ => (isoError_nonneg _).trans (Transport.isoError_le_lossAt 0 ..)) (Finset.mem_range_succ_iff.2 l)
  have iso {a} (i : In K p a) := (ConcreteCategory.isIso_iff_bijective _).2 (bij (i.mono cp (by linarith)))
  rw [← reach_of_iso _ (iso x) (iso y), m.reach_eq, fine.lies.kills w i a (range x) b (range y) e, mul_zero]

end FormsAsCovers.Summit.Robustness.Covers
