import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulHomologyInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.FreeSheafCover

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Filter Topology
open Transport (Ultra IsAmple Same)
open Summit.Model.Over (Flat Kernels spread unspread mul)
open First (mat mat_apply copied limAll)

local notation "I" => ℕ × ℕ × ℕ

variable {P κ : Type} [Divisors P] [Fintype κ] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {a b a₀ t : Deg H} {ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem exists_steady (s : IsSheaf M) (Z : GradedSubmodules (power M κ)) (am : IsAmple (Y.all.rich H) t) (first : IsConvex (a - t).1) (pos : 0 < ε) : ∃ b : Deg H, ∃ θ > (0 : ℝ),
    IsConvex (b - (a - t)).1 ∧ IsConvex (a - (θ • 𝐡 + b)).1 ∧ Kernels M b (θ • 𝐡 + θ • 𝐡) ε ∧ dm (Z.1 (θ • 𝐡 + b)) ≤ dm (Z.1 b) + ε := by
  obtain ⟨J, big⟩ := exists_nat_gt (dm (Z.1 a) / ε)
  obtain ⟨x, x0, le⟩ := id am
  have polar : IsConvex (𝐡 : Deg H).1 := H.2
  obtain ⟨θ, θ0, small, thin⟩ := (eventually_mem_nhdsWithin.and ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (J : ℝ)).eventually_le_const (u := x) (by simpa)).and
    (s.toSheaf.eventually_kernels (a := a) (convex_add first am.cv) (convex_add polar polar rfl) (div_pos pos d.cast_add_one_pos)))).exists
  obtain ⟨j, m, l⟩ := exists_lt_of_sum_lt (s := range J) (f := fun j => dm (Z.1 (a - j • θ • 𝐡)) - dm (Z.1 (a - (j + 1) • θ • 𝐡))) (g := fun _ => ε) (by
    rw [sum_range_sub' fun j : ℕ => dm (Z.1 (a - j • θ • 𝐡)), zero_smul, sub_zero, sum_const, card_range, nsmul_eq_mul]
    exact (sub_le_self _ (ex_nonneg ..)).trans_lt ((div_lt_iff₀ pos).1 big))
  have step := convex_smul polar (le_of_lt θ0)
  have near : IsConvex (a - (j + 1) • θ • 𝐡 - (a - t)).1 := convex_add (show IsConvex (t - x • 𝐡).1 from le) (convex_smul polar (t := x - (j + 1) * θ)
    (sub_nonneg.2 (le_trans (mul_le_mul_of_nonneg_right (mod_cast mem_range.1 m) (le_of_lt θ0)) small)))
  rw [smul_add] at thin
  refine ⟨a - (j + 1) • θ • 𝐡, θ, θ0, near, convex_of (convex_nsmul step j), (thin.lower (a := a - (j + 1) • θ • 𝐡) s.regular (s.toSheaf.finite _) (s.toSheaf.finite _) (convex_add near first)
    (convex_of (convex_nsmul step (j + 1)))).mono (mul_div_cancel₀ _ (by positivity)).le, ?_⟩
  rw [show θ • 𝐡 + (a - (j + 1) • θ • 𝐡) = a - j • θ • 𝐡 by module]; linarith only [l]

theorem same_of_left {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 𝔹 : Axes 𝒜 d}
    {A : Language.Rich 𝔸} (am : IsAmple A 𝔹.h) (no : 𝔸.NoZero (.range 𝔹.x)) : Same 𝔸 𝔹 := ⟨no, fun i =>
  have _ : Same 𝔸 𝔸 := .refl
  (tendsto_natCast_atTop_atTop.eventually (am.eventually ((d + 1) • 𝔸.h))).exists.imp fun n l =>
    Transport.mem_span A.mem l.2 (Nat.cast_smul_eq_nsmul ℝ n 𝔹.h ▸ SetLike.pow_mem_graded n (𝔹.mem i))⟩

theorem mapRank_unit {K : Type} [OpField K] {U V : ModuleCat.{0} Kᵐᵒᵖ} (u : U ⟶ V) : Transport.mapRank (fun _ _ : Unit => u) = dm u.hom.range := by
  change dm (mat fun _ _ : Unit => u.hom).range = _
  rw [First.range_mat, iSup_const, ← length_map_of_injective (f := .proj (R := Kᵐᵒᵖ) (φ := fun _ : Unit => V) ()) fun _ _ e => funext fun _ => e, ← LinearMap.range_comp]; rfl

theorem coef_congr {R S V : Type} [CommRing R] [CommRing S] [AddCommGroup V] {x : Fin d → R} {y : Fin d → S} {A B : Finset (Fin d)} (f : R →+ V) (g : S →+ V)
    (e : #A = #B + 1 → ∀ i, f (x i) = g (y i)) : f (Koszul.coef x A B) = g (Koszul.coef y A B) := by
  simp only [Koszul.coef, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun i m => ?_
  rcases eq_or_ne (A.erase i) B with rfl | n
  · simp [-zsmul_eq_mul, e (card_erase_add_one m).symm]
  · simp [n, n.symm]

variable [∀ a, IsLat Y.C (M.obj a)]

theorem le_subspaceCopy_of_excess_nonpos [∀ a, IsLat Y'.C (M'.obj a)] {w} (f : Copy w M M') (p : IsConvex a.1) {V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)} {W} (z : ex W (copied f V) ≤ 0) : W ≤ copied f V := by
  obtain ⟨u, -, -, e⟩ := First.exists_le_range_excess_eq_zero f p V
  rw [e] at z ⊢; exact saturated_iff_fg.2 (Submodule.fg_range _) ((Rk.real_eq_zero_iff).1 (z.antisymm (ex_nonneg ..)))

theorem limAll_diag {w} (f : Copy w M M') (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) (v) : limAll f (u.compLeft κ) v = fun i => f.lim a b u (v i) := by
  classical
  rw [show u.compLeft κ = mat fun j i => if j = i then u else 0 from LinearMap.ext fun v => funext fun j => by simp [DFunLike.ite_apply], First.limAll_mat]
  ext; simp [apply_ite (f.lim a b), DFunLike.ite_apply]

set_option maxHeartbeats 400000 in
theorem koszulDefect_subspaceCopy [∀ a, IsLat Y'.C (M'.obj a)] (f : Copy 1 M M') {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : Deg H → S} [GradedRing 𝒜] {k}
    {z : Fin k → Subring.center (Y.all.Alg H)} {y : Fin k → Subring.center B} {act p q r} (Z : GradedSubmodules (power M κ))
    (W : GradedSubmodules (power (⟨M'.obj, act, p, q, r⟩ : GrMod 𝒜 (ModuleCat.{0} Y'.Cᵐᵒᵖ)) κ)) (cv : ∀ T : Finset (Fin k), IsConvex (a + #T • t).1)
    (eq : ∀ T : Finset (Fin k), W.1 (a + #T • t) = copied f (Z.1 _)) (comm : ∀ i a b, b - a = t → (act a b (y i)).hom = f.lim a b (M.act a b (z i)).hom) :
    submoduleKoszulLength y t W a = submoduleKoszulLength z t Z a := by
  have _ : HasLengths (⟨M'.obj, act, p, q, r⟩ : GrMod 𝒜 (ModuleCat.{0} Y'.Cᵐᵒᵖ)) := inferInstanceAs (HasLengths M')
  choose u le null range using fun T => First.exists_le_range_excess_eq_zero f (cv T) (Z.1 _)
  replace range (T) := (eq T).trans (range T)
  rw [submoduleKoszulLength_eq_sum_dim_sub_mapRank (Z := W) (fun T j i => f.lim _ _ (First.entries (u T) j i)) (range · |>.le) fun T => Rk.real_eq_zero (range T).ge,
    submoduleKoszulLength_eq_sum_dim_sub_mapRank (Z := Z) (First.entries <| u ·) (by simpa only [First.mat_entries]) (by simpa only [First.mat_entries])]
  refine congrArg₂ (· - 2 * ·) (sum_congr rfl fun T _ => (congrArg dm (eq T)).trans ((First.length_subspaceCopy f (cv T) _).trans (one_mul _)))
    (.trans (congrArg Transport.mapRank (funext₂ fun A B => ?_)) ((f.rank (α := Finset (Fin k) × κ) (β := Finset (Fin k) × κ) _ (cv ·.1) (cv ·.1)).trans (one_mul _)))
  refine ModuleCat.hom_ext (.trans (congrArg (· ∘ₗ f.lim _ _ (First.entries (u B.1) A.2 B.2)) ?_)
    (f.comp (cv _) (cv _) (First.entries (u B.1) A.2 B.2) (M.act _ _ (Koszul.coef z A.1 B.1).1).hom).symm)
  exact coef_congr (ModuleCat.homAddEquiv.toAddMonoidHom.comp ((act _ _).comp (Subring.center _).subtype.toAddMonoidHom))
    ((f.lim _ _).comp (ModuleCat.homAddEquiv.toAddMonoidHom.comp ((M.act _ _).comp (Subring.center _).subtype.toAddMonoidHom))) fun e i => comm i _ _ (by rw [e]; module)

theorem mem_subspaceCopy {w} (f : Copy w M M') (p : IsConvex a.1) (lim : (I → M.obj a) →+ M'.obj a) (sends : ∀ u v, f.lim a a u (lim v) = lim (u <| v ·))
    (onto : ∀ x, ∃ v, ∀ u, f.lim a a u x = f.lim a a u (lim v)) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) (x) :
    x ∈ copied f V ↔ ∃ v : I → κ → M.obj a, (∀ q, v q ∈ Rk.closure V) ∧ (fun i => lim (v · i)) = x := by
  obtain ⟨u, le, null, e⟩ := First.exists_le_range_excess_eq_zero f p V
  have key (v : I → κ → M.obj a) : limAll f u (fun i => lim (v · i)) = fun j => lim fun q => u (v q) j := funext fun j => by
    conv_rhs => rw [← First.mat_entries u]
    simp only [limAll, mat_apply, sends, ← map_sum]; exact congrArg lim (funext fun _ => Finset.sum_apply ..)
  rw [e, le_antisymm ((Rk.closure_mono le).trans (saturated_iff_fg.2 (Submodule.fg_range u)).closure_eq.le) (Rk.le_closure_iff.2 ((Rk.real_eq_zero_iff).1 null))]
  constructor
  · rintro ⟨y, rfl⟩
    choose v h using fun i => onto (y i)
    exact ⟨fun q => u (v · q), fun _ => ⟨_, rfl⟩, (key fun q i => v i q).symm.trans (funext fun j => by simp only [limAll, mat_apply, h])⟩
  · rintro ⟨_, m, rfl⟩
    choose v h using m
    exact ⟨_, (key v).trans (by simp only [h])⟩

def copyOfUltra {n₀} (U : Ultra n₀ tripleUltrafilter M M') : Copy 1 M M' where
  lim a b := .mk' (fun u => (U.lim a b fun _ => ModuleCat.ofHom u).hom) fun _ _ => congrArg ModuleCat.Hom.hom (map_add (U.lim a b) ..)
  comp _ _ u v := congrArg ModuleCat.Hom.hom (U.comp (fun _ => ModuleCat.ofHom u) fun _ => ModuleCat.ofHom v)
  rank u _ _ := (tendsto_nhds_unique (U.rank fun _ => u) tendsto_const_nhds).trans (one_mul _).symm
  hom := Roofs.shifted U
  app _ _ _ _ := rfl

variable (L : Flat fun _ => M)

def wide : GrMod (Y.wide.deg H) (ModuleCat.{0} Y.flat.Cᵐᵒᵖ) :=
  { L.wide.map (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 Y.flat.C regroup⁻¹).op) with obj := (spread L.mod).obj }

def limVec (a) : (I → M.obj a) →+ (spread L.mod).obj a := L.lim a

abbrev limitNearSectionAct (a b : Deg H) (s : Y.flat.Fn) : (spread L.mod).obj a →ₗ[Y.flat.Cᵐᵒᵖ] (spread L.mod).obj b := ((wide L).act a b (Y.wide.of (b - a) s)).hom

theorem wideAction_limVec {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (k : Y.seq s ∈ Y.wideSec ↑(b - a)) (v) :
    limitNearSectionAct L a b (Y.seq s) (limVec L a v) = limVec L b fun q => mul M a b (s q) (v q) := Summit.Free.act_lim L m k v

theorem limVec_surjective : Function.Surjective (limVec L a) := L.lim_surjective

theorem wideAction_mul {c : Deg H} {s t} (m : s ∈ Y.wideSec ↑(b - a)) (n : t ∈ Y.wideSec ↑(c - b)) (v) : limitNearSectionAct L b c t (limitNearSectionAct L a b s v) = limitNearSectionAct L a c (t * s) v := Summit.Free.act_act L m n v

theorem mul_spread {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) (v) : mul (spread L.mod) a b s v = limitNearSectionAct L a b (Y.flat.fn (Y.flat.toEven s)) v :=
  (Summit.Model.Over.unspread_mul L.mod m v).trans congr($((Y.flatMap H).res_act L.wide (Summit.Model.Over.toEven_mem m)) v)

theorem exists_axes (am : IsAmple (Y.all.rich H) t) : ∃ (𝔸 : _) (x : Fin (d + 1) → Subring.center Y.Ring), Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = t ∧
    ∀ i, (x i).1 ∈ Y.all.sec t ∧ 𝔸.x i = Y.all.of t (x i) := by
  obtain ⟨x, chart, m, -⟩ := Y.all.params am.cv
  obtain ⟨n, l⟩ := (tendsto_natCast_atTop_atTop.eventually ((IsAmple.polar (A := Y.all.rich H)).eventually ((d + 1) • t))).exists
  replace l : IsConvex (n • 𝐡 - (d + 1) • t : Deg H).1 := convex_of l.minus (by rw [Nat.cast_smul_eq_nsmul]; rfl)
  refine ⟨am.axesOf (Y.all.of t <| x ·) (fun _ => Tests.Filtration.of_mem ..) fun i y => (Subring.mem_center_iff.1 (Y.all.cen t (x i)).2 y).symm, x,
    same_of_left am fun j => ⟨n, ?_⟩, rfl, fun i => ⟨m i, rfl⟩⟩
  obtain ⟨s, k, e⟩ := Tests.Filtration.exists_of (SetLike.pow_mem_graded n ((Y.all.axes H).mem j))
  obtain ⟨b, p, rfl⟩ := Summit.Model.exists_sum_of_koszul (N := fun j => Y.all.sec ((n • 𝐡 - (d + 1) • t : Deg H).1 + j • t.1))
    (Y.sec_le (sub_add_cancel (n • 𝐡 : Deg H).1 ((d + 1) • t.1)).ge k) fun _ => Summit.Model.Over.koszul_of_isChart chart l
  have eq : n • 𝐡 - (d + 1) • t + d • t + t = n • 𝐡 := by module
  rw [← e]
  refine (sum_induction _ (fun s => s ∈ Y.all.sec (n • 𝐡 : Deg H) ∧ Y.all.of (n • 𝐡) s ∈ Ideal.span (.range (Y.all.of t <| x ·)))
    (fun _ _ u v => ⟨add_mem u.1 v.1, Tests.Filtration.of_add u.1 v.1 ▸ add_mem u.2 v.2⟩) ⟨zero_mem _, by
      rw [left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (Tests.Filtration.of_add (zero_mem (Y.all.sec (n • 𝐡 : Deg H))) (zero_mem _)))]; exact zero_mem _⟩
    fun i _ => ⟨eq ▸ Y.all.mul (p i) (m i), ?_⟩).2
  rw [Tests.Filtration.of_mul (g := n • 𝐡 - (d + 1) • t + d • t) (p i) (m i) eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

set_option maxHeartbeats 800000 in
theorem exists_wide_axes (am : IsAmple (Y.flat.all.rich H) t) : ∃ 𝔸 𝔹, Same (Y.wide.axes H) 𝔸 ∧ Same (Y.flat.all.axes H) 𝔹 ∧ 𝔸.h = t ∧ 𝔹.h = t ∧
    ∀ i a v, (wide L).act a (a + t) (𝔸.x i) v = (spread L.mod).act a (a + t) (𝔹.x i) v := by
  obtain ⟨𝔹, y, same, rfl, hy⟩ := exists_axes am
  have am' : IsAmple (Y.wide.rich H) 𝔹.h := am
  obtain ⟨𝔸, e, x⟩ : ∃ 𝔸 : Axes (Y.wide.deg H) d, 𝔸.h = 𝔹.h ∧ 𝔸.x = (Y.flatMap H).alg ∘ 𝔹.x :=
    ⟨am'.axesOf ((Y.flatMap H).alg <| 𝔹.x ·) (fun i => (Y.flatMap H).alg_mem _ _ (𝔹.mem i)) fun i => by rw [(hy i).2]; exact (Y.isProper_flat H).commute (hy i).1, rfl, rfl⟩
  refine ⟨𝔸, 𝔹, same_of_left (e ▸ am') fun j => Summit.Model.pow_mem_trans (Y.isProper_flat H).commute_x ((Y.wide.axes H).central j)
    ((Y.isProper_flat H).axes.5 j) fun i => (same.left i).imp fun n m => ?_, same, e, rfl, fun i a v => ?_⟩
  · rw [x, Set.range_comp, ← Ideal.map_span, ← map_pow]; exact Ideal.mem_map_of_mem _ m
  have := mul_spread L (a := a) (b := a + 𝔹.h) (s := y i) (by rw [add_sub_cancel_left]; exact (hy i).1) v
  rw [Summit.Model.Over.toEven_central, limitNearSectionAct, mul, add_sub_cancel_left] at this
  rw [x, Function.comp_apply, (hy i).2, (Y.flatMap H).alg_of (hy i).1]; exact this.symm

def restrictedSubmodule (W : GradedSubmodules (power (wide L) κ)) : GradedSubmodules (power (spread L.mod) κ) := ⟨W.1, fun a b x v k => by
  obtain ⟨s, m, e⟩ := Summit.Model.exists_part a b x
  rw [e, Submodule.mem_comap]; exact mem_of_eq (GradedSubmodules.act_mem W k b (Y.wide.of (b - a) (Y.flat.fn (Y.flat.toEven s)))) (funext fun i => mul_spread L m (v i))⟩

theorem koszulDefect_restrictedSubmodule (W : GradedSubmodules (power (wide L) κ)) {𝔸 : Axes (Y.wide.deg H) d} {𝔹 : Axes (Y.flat.all.deg H) d}
    (comm : ∀ i a v, (wide L).act a (a + t) (𝔸.x i) v = (spread L.mod).act a (a + t) (𝔹.x i) v) : submoduleKoszulLength 𝔹.cen t (restrictedSubmodule L W) a = submoduleKoszulLength 𝔸.cen t W a :=
  koszulDefect_eq_of_act_eq (N := spread L.mod) (act := (wide L).act) (p := (wide L).3) (q := (wide L).4) (r := (wide L).5) (z := 𝔸.cen) (z' := 𝔹.cen) W (restrictedSubmodule L W) rfl comm

structure Limits where
  U : Ultra 0 tripleUltrafilter M (spread L.mod)
  sends (a b : Deg H) (u v) : U.lim a b u (limVec L a v) = limVec L b fun q => u q (v q)
  sheaf : IsSheaf M
  big : X.IsBig H

namespace Limits

variable {L} (U : Limits L) [∀ a, IsLat Y.flat.C ((spread L.mod).obj a)] {V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a₀)}

instance : HasLengths (wide L) := inferInstanceAs (HasLengths (spread L.mod))

abbrev space (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) := copied (copyOfUltra U.U) V

theorem mem (p : IsConvex a.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) (x) :
    x ∈ U.space V ↔ ∃ v : I → κ → M.obj a, (∀ q, v q ∈ Rk.closure V) ∧ (fun i => limVec L a (v · i)) = x :=
  mem_subspaceCopy (copyOfUltra U.U) p (limVec L a) (fun u => U.sends a a fun _ => ModuleCat.ofHom u) (fun x => (limVec_surjective L x).imp fun _ e _ => by rw [e]) V x

theorem le_of_null (p : IsConvex a.1) {V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)} {W} (z : ex W (U.space V) ≤ 0) : W ≤ U.space V := le_subspaceCopy_of_excess_nonpos _ p z

theorem seq_le (Z : GradedSubmodules (power M κ)) (p : IsConvex a.1) (q : IsConvex b.1) {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (k : Y.seq s ∈ Y.wideSec ↑(b - a)) :
    U.space (Z.1 a) ≤ (U.space (Z.1 b)).comap ((limitNearSectionAct L a b (Y.seq s)).compLeft κ) := fun x n => by
  obtain ⟨v, l, rfl⟩ := (U.mem p ..).1 n
  exact (U.mem q ..).2 ⟨_, fun q => GradedSubmodules.act_mem (closed Z) (l q) b (Y.all.of (b - a) (s q)), funext fun i => (wideAction_limVec L m k _).symm⟩

set_option maxHeartbeats 800000 in
theorem ex_le (Z : GradedSubmodules (power M κ)) (p : IsConvex a.1) (q : IsConvex b.1) {θ : ℝ} (pos : 0 < θ) (thin : Kernels M a (θ • 𝐡 + θ • 𝐡) ε) {s} (m : s ∈ Y.wideSec ↑(b - (θ • 𝐡 + a))) :
    ex (U.space (Z.1 (θ • 𝐡 + a))) ((U.space (Z.1 b)).comap ((limitNearSectionAct L _ b s).compLeft κ)) ≤ dm (Z.1 (θ • 𝐡 + a)) - dm (Z.1 a) + Fintype.card κ * ε := by
  have cv : IsConvex (θ • 𝐡 : Deg H).1 := convex_smul (a := 𝐡) H.2 pos.le
  obtain ⟨τ, β, mτ, mβ, unit, e⟩ := Transport.exists_fraction U.big m pos
  have deg : θ • 𝐡 + a - a = θ • 𝐡 := add_sub_cancel_right ..
  replace mτ (q) : τ q ∈ Y.all.sec ↑(θ • 𝐡 + a - a) := deg.symm ▸ mτ q
  have sum : (b - (θ • 𝐡 + a) : Deg H).1 + θ • H.1 = (b - a).1 := congrArg Subtype.val (show b - (θ • 𝐡 + a) + θ • 𝐡 = b - a by module)
  have wτ := (Summit.Model.Over.NearSection₂.of_mem U.big mτ).mem U.big (deg.symm ▸ cv)
  have wβ : Y.seq β ∈ Y.wideSec ↑(b - a) := by rw [← e, ← sum]; exact Summit.Model.Over.mul_mem_wideSec m (by rwa [deg] at wτ)
  have ker : dm (limitNearSectionAct L a (θ • 𝐡 + a) (Y.seq τ)).ker ≤ ε := by
    have one := L.le_rank (b := θ • 𝐡 + a) (r := ε) U.big (fun _ => U.sheaf.plain.isOver a) pos (by rwa [deg]) (.of_forall fun _ => by rwa [deg]) wτ unit
    have two := U.U.rank fun q (_ _ : Unit) => mul M a (θ • 𝐡 + a) (τ q)
    simp only [mapRank_unit] at two
    rw [tendsto_nhds_unique (L.tendsto_reach mτ) two, ← Summit.Model.Over.dim_spread, show (U.U.lim _ _ _).hom = limitNearSectionAct L a (θ • 𝐡 + a) (Y.seq τ) from
      LinearMap.ext ((limVec_surjective L).forall.2 fun v => (U.sends _ _ _ v).trans (wideAction_limVec L mτ wτ v).symm)] at one
    linarith! only [one, dim_range_eq_sub_dim_ker (limitNearSectionAct L a (θ • 𝐡 + a) (Y.seq τ))]
  refine (ex_mono (A' := (U.space (Z.1 a)).map ((limitNearSectionAct L a _ (Y.seq τ)).compLeft κ)) le_rfl (Submodule.map_le_iff_le_comap.2 fun x k => ?_)).trans ?_
  · rw [Submodule.mem_comap, Submodule.mem_comap]
    exact mem_of_eq (Submodule.mem_comap.1 (U.seq_le Z p q (fun q => sum ▸ mβ q) wβ k)) (funext fun i => (wideAction_mul L wτ m (x i)).trans (congrArg (limitNearSectionAct L a b · (x i)) e))
  rw [ex_of_le (Submodule.map_le_iff_le_comap.2 (U.seq_le Z p (convex_add cv p rfl) mτ wτ)), dim_map_eq_sub_dim_inf_ker, First.length_subspaceCopy _ p, First.length_subspaceCopy _ (convex_add cv p rfl), one_mul, one_mul, ← sub_add]
  exact add_le_add le_rfl ((dim_submodule_mono (U' := .pi .univ fun _ : κ => (limitNearSectionAct L a (θ • 𝐡 + a) (Y.seq τ)).ker) (inf_le_of_right_le (LinearMap.ker_compLeft ..).le)).trans (by grw [length_pi_eq_card_mul, ker]))

set_option maxHeartbeats 800000 in
theorem stable (p : IsConvex a₀.1) (am : IsAmple (Y.all.rich H) (a - a₀)) (q : IsConvex b.1) {s} (m : s ∈ Y.wideSec ↑(b - a)) : letI G := GradedSubmodules.gen (M := power M κ) V
    U.space (G.1 a) ≤ (U.space (G.1 b)).comap ((limitNearSectionAct L a b s).compLeft κ) := by
  refine Submodule.map_le_iff_le_comap.1 (U.le_of_null q (le_of_forall_pos_le_add fun η pos => ?_))
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos ((d + 1) * (1 + Fintype.card κ) : ℝ)
  obtain ⟨t, ample, ht⟩ : ∃ t, IsAmple (Y.all.rich H) t ∧ a = a₀ + (2 * (d + 1) : ℝ) • t :=
    ⟨_, am.smul (show 0 < (2 * (d + 1) : ℝ)⁻¹ by positivity), by rw [smul_inv_smul₀ (by positivity), add_sub_cancel]⟩
  have first : IsConvex (a - t - t).1 := convex_add p (convex_nsmul ample.cv (2 * d)) (by rw [ht]; module)
  obtain ⟨c, θ, θ0, lo, hi, thin, grow⟩ := exists_steady U.sheaf (GradedSubmodules.gen V) ample first pos
  have pc : IsConvex c.1 := convex_add lo first; have pc' := convex_add (convex_smul (a := 𝐡) H.2 θ0.le) pc rfl; have pa : IsConvex a.1 := convex_add am.cv p
  obtain ⟨𝔸, x, _, eq, hx⟩ := exists_axes (show IsAmple (Y.all.rich H) (a - (θ • 𝐡 + c)) by convert ample.add (show a - t - _ ∈ _ from hi) using 1; module)
  have gen := First.subspaceCopy_mono (copyOfUltra U.U) (gen_le_iSup (M := power M κ) (V := V) (b := a) (c := θ • 𝐡 + c) (z := 𝔸.cen) 𝔸.mem (by rw [eq, add_sub_cancel]) fun y =>
    Transport.mem_span (A := Y.all.rich H) (show IsConvex 𝔸.h.1 from convex_add hi ample.cv (by rw [eq]; module))
      (show IsConvex (_ - _ : Deg H).1 from convex_of (convex_nsmul (convex_add lo (convex_smul (a := 𝐡) H.2 θ0.le) rfl) (d + 1)) (by rw [eq, ht]; module)))
  rw [First.subspaceCopy_iSup _ pa] at gen
  grw [ex_map, zero_add, ← small, mul_assoc]
  refine (ex_mono gen le_rfl).trans ((ex_iSup_le ..).trans ((sum_le_card_nsmul _ _ ((1 + Fintype.card κ) * ε) fun i _ => ?_).trans (by simp)))
  have wx := Summit.Model.Over.steady_mem (hx i).1
  have main := U.ex_le (GradedSubmodules.gen V) pc q θ0 thin (s := s * Y.steady (x i)) (sub_add_sub_cancel b a (θ • 𝐡 + c) ▸ Summit.Model.Over.mul_mem_wideSec m wx)
  refine le_trans ?_ (main.trans (by linarith only [grow]))
  rw [First.subspaceCopy_map _ pc' pa, ex_map]
  refine ex_mono le_rfl fun y k => ?_
  rw [Submodule.mem_comap, Submodule.mem_comap]
  refine mem_of_eq (Submodule.mem_comap.1 k) (funext fun j => .trans (congrArg (limitNearSectionAct L a b s) ?_) (wideAction_mul L wx m (y j)))
  obtain ⟨v, e⟩ := limVec_surjective L (y j)
  refine (congrFun (limAll_diag _ (M.act _ _ (𝔸.x i)).hom y) j).trans ?_
  rw [(hx i).2, ← e]; exact (U.sends _ _ _ v).trans (wideAction_limVec L (fun _ => (hx i).1) wx v).symm

set_option maxHeartbeats 800000 in
theorem submoduleKoszulLength_steadyCenter_eq {𝔸 : Axes (Y.all.deg H) d} {x : _ → Subring.center Y.Ring} (hx : ∀ i, (x i).1 ∈ Y.all.sec 𝔸.h ∧ 𝔸.x i = Y.all.of 𝔸.h (x i)) {Z : GradedSubmodules (power M κ)}
    {W : GradedSubmodules (power (wide L) κ)} (cv : ∀ T : Finset (Fin (d + 1)), IsConvex (a + #T • 𝔸.h).1) (eq : ∀ T : Finset (Fin (d + 1)), W.1 (a + #T • 𝔸.h) = U.space (Z.1 _)) :
    submoduleKoszulLength (fun i => Y.wide.cen 𝔸.h (Summit.Model.Over.steadyCenter (x i))) 𝔸.h W a = submoduleKoszulLength 𝔸.cen 𝔸.h Z a := by
  refine koszulDefect_subspaceCopy (copyOfUltra U.U) (act := (wide L).act) (p := (wide L).3) (q := (wide L).4) (r := (wide L).5) Z W cv eq fun i a b row => ?_
  refine LinearMap.ext ((limVec_surjective L).forall.2 fun v => .trans ?_ (U.sends a b (fun _ => M.act a b (𝔸.x i)) v).symm)
  have := wideAction_limVec L (a := a) (b := b) (s := fun _ => x i) (fun _ => row.symm ▸ (hx i).1) (Summit.Model.Over.steady_mem (row.symm ▸ (hx i).1)) v
  simp only [limitNearSectionAct, mul, row, ← (hx i).2] at this; exact this

set_option maxHeartbeats 800000 in
theorem exists_limit_gradedSubmodule [NeZero d] (p : IsConvex a₀.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a₀)) : letI G := GradedSubmodules.gen (M := power M κ) V; letI N := koszulPassCostBound (d + 1) (d + 1) (d + 1)
    ∃ W : GradedSubmodules (power (spread L.mod) κ), (∀ a, IsAmple (Y.all.rich H) (a - a₀) → W.1 a = U.space (G.1 a)) ∧ ∀ ⦃h⦄, IsAmple (Y.all.rich H) h →
      ∃ 𝔹, Same (Y.flat.all.axes H) 𝔹 ∧ 𝔹.h = h ∧
        ∀ ⦃c δ⦄, IsConvex (c - a₀ - (N + 1) • h).1 → 0 ≤ δ → IsNear (GradedSubmodules.mod G) h (ray h c N) δ → submoduleKoszulLength 𝔹.cen h W c ≤ 2 ^ N * δ := by
  obtain ⟨W, eq⟩ := exists_inside (M := power (wide L) κ) {a | IsConvex a.1} fun a => U.space ((GradedSubmodules.gen (M := power M κ) V).1 a)
  replace eq (a) (am : IsAmple (Y.all.rich H) (a - a₀)) := eq a (convex_add am.cv p) fun b q x k => by
    obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of k; exact U.stable p am q m
  refine ⟨restrictedSubmodule L W, eq, fun h am => ?_⟩
  obtain ⟨𝔸', 𝔹, _, same, e, e', comm⟩ := exists_wide_axes L (t := h) am
  obtain ⟨𝔸, x, _, rfl, hx⟩ := exists_axes am
  refine ⟨𝔹, same, e', fun c δ first pos near => ?_⟩
  refine (koszulDefect_restrictedSubmodule L W comm).trans_le
    (pass_one (A := Y.wide.rich H) (z := fun i => Y.wide.cen 𝔸.h (Summit.Model.Over.steadyCenter (x i))) 𝔸' e am.nef (fun _ => Tests.Filtration.of_mem ..) pos fun a m => ?_)
  have above (T : Finset (Fin (d + 1))) : IsAmple (Y.all.rich H) (a + #T • 𝔸.h - a₀) := by
    obtain ⟨j, l, rfl⟩ := m
    convert (am.add (show c - a₀ + j • 𝔸.h - 1 • 𝔸.h ∈ _ from convex_ray first am.cv ⟨j, l, rfl⟩ 1)).add (nsmul_mem am.nef #T) using 1; module
  exact (U.submoduleKoszulLength_steadyCenter_eq hx (fun T => convex_add (above T).cv p) fun T => eq _ (above T)).trans_le (isNear_iff.1 near 𝔸 rfl a m)

end Limits

end FormsAsCovers.Summit.Products.Rough
