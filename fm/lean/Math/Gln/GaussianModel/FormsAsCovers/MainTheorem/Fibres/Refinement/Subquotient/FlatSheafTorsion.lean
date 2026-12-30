import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GenericDefect
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.DegreeAlongLeg
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.GenericClosure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.RowRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Grand Grand.Variety Filter Topology Model Model.Over Products Products.Rough Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Free (act)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} (J : Site ↪ Site) {a b g Φ z z' : Deg H} {e : ℝ}

def mover : Y.Ring →+* Y.Ring := (moveHom J).compLeft ℕ

abbrev left : Y.Ring →+* Y.flat.Fn := Y.steady.comp (mover Y J)

variable {Y} {M : Y.Mod H} (L : Flat fun _ => M) {s : Y.Ring}

theorem exists_mover (s) : ∃ g : 𝔖, mover Y J s = g • s := (exists_move_on J (Set.countable_range s)).imp fun _ e => funext fun n => e _ ⟨n, rfl⟩

theorem mover_mem {D} (m : s ∈ Y.all.sec D) : mover Y J s ∈ Y.all.sec D := let ⟨g, e⟩ := exists_mover J s; e ▸ Y.hasSwaps.copy g m

theorem mover_eq (s) : mover Y J s = QuaternionForms.move J s := funext fun n => (map_move J (fun s : Y.Ring => s n) (fun _ _ => rfl) s).symm

theorem lies_mover (s) : Lies (.range J) (mover Y J s) := mover_eq J s ▸ (lies_move J (Nominal.lies s)).mono (Set.image_subset_range ..)

theorem lies_left (s) : Lies (.range J) (left Y J s) := Prime.Yoneda.lies_mk₃ fun _ => by
  exact (lies_mover J s).of fun g e => (UltraPower.smul_mk late g (mover Y J s)).trans (congrArg Y.fn e)

theorem left_central (x : Subring.center Y.Ring) : left Y J x = Y.steady x := let ⟨g, e⟩ := exists_mover J x.1; congrArg Y.steady (e.trans (Prime.Yoneda.smul_center g x))

variable (Y H) in
abbrev leftMap : Y.all.Map Y.wide H H := ⟨.id _, left Y J, (steady_mem <| mover_mem J ·)⟩

abbrev moved : GrMod (Y.all.deg H) (ModuleCat.{0} Y.flat.Cᵐᵒᵖ) := (leftMap Y H J).res L.wide

instance : HasLengths (moved J L) := fun a => ⟨Rk.ne_top (M := L.mod.obj a) _ _⟩

theorem moved_act (m : s ∈ Y.all.sec g) (eq : a + g = b) : ((moved J L).act a b (Y.all.of g s)).hom = act L a b (left Y J s) := by
  obtain rfl := eq_sub_of_add_eq' eq
  exact congrArg _ ((leftMap Y H J).res_act L.wide m)

variable {J L} in
def subs (N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) (h : ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ Y.all.sec ↑(b - a) → N a ≤ (N b).comap (act L a b (left Y J s))) : GradedSubmodules (moved J L) :=
  ⟨N, fun a b x v m => show (moved J L).act a b x v ∈ N b by
    induction x using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y p q => rw [map_add]; exact add_mem p q
    | @homogeneous g x =>
      obtain rfl | ne := eq_or_ne g (b - a)
      · obtain ⟨s, k, eq⟩ := exists_of x.2; rw [← eq]; exact (congrArg (· v ∈ N b) (moved_act J L k (add_sub_cancel ..))).mpr (h k m)
      rw [GrMod.act_of_ne _ x.2 (mt eq_sub_of_add_eq ne)]; exact zero_mem _⟩

theorem moved_exact (reg : IsRegular M) {k} {x : Fin k → _} {δ : Deg H} (h : Lat.Divides Y x g δ) (c : IsConvex g.1) (p : IsConvex a.1) :
    Function.Exact (Whole.diff (moved J L) (Y.all.cen g <| x ·) g a) (Whole.diff (moved J L) (Y.all.cen g <| x ·) g a) := by
  have key {a b g : Deg H} (x : Subring.center Y.Ring) (m : x.1 ∈ Y.all.sec g) (e : b - a = g) : (moved J L).act a b (Y.all.of g x) = L.old.act a b (Y.all.of g x) := by
    subst e; rw [Map.res_act _ _ m, Map.res_act _ _ m]; exact congrArg (L.wide.act a b <| Y.wide.of _ ·) (left_central J x)
  have same : Whole.diff (moved J L) (Y.all.cen g <| x ·) g a = Whole.diff L.old (Y.all.cen g <| x ·) g a := LinearMap.ext fun v => funext fun U =>
    (Whole.diff_apply ..).trans <| .trans (Finset.sum_congr rfl fun i m => congrArg (Koszul.sign i U • ·.hom (v _))
      (key (a := a + (U.erase i).card • g) (b := a + U.card • g) (x i) (h.mem i) (by rw [← Finset.card_erase_add_one m]; module))) (Whole.diff_apply (M := L.old) ..).symm
  rw [same]
  exact Whole.exact_of_noZero (M := L.old) (z := fun j => Y.all.cen g (x j)) (Δ := {a : Deg H | IsConvex a.1}) (fun _ => of_mem ..) h.noZero
    (fun _ p n => ⟨Divisors.add_mem p ((convex P).Convex.nsmul_mem c n), Divisors.add_mem p (nsmul_mem H.2 n)⟩)
    (fun _ => good_of_fault fun g c => (tendsto_nhds_unique (L.tendsto_fault g) tendsto_const_nhds).trans ((isExactAt_of_good H.2 reg c).fault (L.finite 0))) p

variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)]

omit [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] in
theorem dm_top_moved_eq_dim (a) : dm (⊤ : Submodule Y.flat.Cᵐᵒᵖ ((moved J L).obj a)) = dim M a := tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds

theorem dim_ker_act_moved (c : IsConvex g.1) (m : s ∈ Y.all.sec g) (a) :
    dm ((moved J L).act a (a + g) (Y.all.of g s)).hom.ker = dim M a - reach M a (a + g) (mover Y J s) := by
  have r := tendsto_nhds_unique (Prime.Yoneda.len_seq (a := a) (b := a + g) (s := fun _ => mover Y J s) L (fun _ => by simpa using mover_mem J m) (by simpa using c)) tendsto_const_nhds
  exact (congrArg (fun f => dm (LinearMap.ker f)) (moved_act J L m rfl)).trans ((sub_sub_cancel ..).symm.trans
    (congrArg₂ (· - ·) (dm_top_moved_eq_dim J L a) ((dim_range_eq_sub_dim_ker (act L a (a + g) (left Y J s))).symm.trans r)))

set_option maxHeartbeats 800000 in
theorem isTorsion_of (reg : IsRegular M) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (big : X.IsBig H) (h : Slant X Φ.1 z.1 z'.1 e) {T : GradedSubmodules (moved J L)}
    (null : ∀ ⦃a : Deg H⦄, IsConvex a.1 → Rate (fun u => dm (T.1 (a + twists Φ z z' u))) 0)
    (top : ∀ ⦃a : Deg H⦄ ⦃V⦄, IsConvex a.1 → IsKept (moved J L) V → Tendsto (fun n : ℕ => dm (V (a + n • (z + z'))) / n ^ 2) atTop (𝓝 0) → V a ≤ T.1 a) : IsTorsion Φ z z' T := by
  have x : IsLeg X z.1 := h.legs _ (by simp); have y : IsLeg X z'.1 := h.legs _ (by simp)
  have legs (n : ℕ) : IsConvex (n • (z + z')).1 := nsmul_add z z' n ▸ Divisors.add_mem (x.nsmul n).isConvex (y.nsmul n).isConvex
  have key {a g : Deg H} {k} (s : Fin k → Y.Ring) (p : IsConvex a.1) (q : IsConvex g.1) (ker : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, letI b := a + n • (z + z')
      dm (⨅ j, ((moved J L).act b (b + g) (Y.all.of g (s j))).hom.ker) ≤ ε * n ^ 2) (v) (m : ∀ j, (moved J L).act a (a + g) (Y.all.of g (s j)) v ∈ T.1 _) : v ∈ T.1 a := by
    refine top (V := fun b => ⨅ j, (T.1 (b + g)).comap ((moved J L).act b _ (Y.all.of g (s j))).hom) p (fun b c t n => Submodule.map_le_iff_le_comap.2 fun w o =>
      (Submodule.mem_iInf _).2 fun j => (congrArg (· ∈ T.1 (c + g)) (act_comm t n (of_mem ..) (add_sub_cancel ..) rfl w)).mpr (GradedSubmodules.act_mem T ((Submodule.mem_iInf _).1 o j) ..))
      (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (div_nonneg (ex_nonneg ..) (sq_nonneg _)), fun ε pos => ?_⟩) ((Submodule.mem_iInf _).2 m)
    filter_upwards [ker _ (half_pos pos), eventually_gt_atTop 0, (((null (a := a + g) (Divisors.add_mem p q)).comp tendsto_atTop_diagonal).const_mul (k : ℝ)).eventually_lt_const
      ((mul_zero _).trans_lt (half_pos pos))] with n le n0 lt
    dsimp only [Function.comp_apply] at lt
    rw [show a + g + twists Φ z z' (0, n, n) = a + n • (z + z') + g by ext; simp [twists]; ring, mul_div, div_lt_iff₀ (by positivity)] at lt
    generalize a + n • (z + z') = b at le lt
    rw [div_lt_iff₀ (by positivity)]
    refine ((ex_triangle ..).trans (add_le_add ((ex_iInf_le ..).trans (Finset.sum_le_card_nsmul _ _ (dm (T.1 (b + g))) fun j _ =>
      (ex_map _ _ ⊥).ge.trans (dim_submodule_mono (Submodule.map_le_iff_le_comap.2 (iInf_le _ j))))) le)).trans_lt ?_
    rw [Finset.card_fin, nsmul_eq_mul]; linarith
  refine ⟨⟨moved_exact J L reg, fun a k s p m unit v o => key (fun _ : Fin 1 => s) p (legs k) (fun ε pos => ?_) v fun _ => o,
    fun a g t p q div => key (t ·) p q fun ε pos => .of_forall fun n => (Rk.real_eq_zero fun v m => ?_).trans_le (by positivity)⟩, null, fun a p => ?_⟩
  · filter_upwards [eventually_kernels reg x y p thick big k pos] with n l
    exact (dim_submodule_mono (iInf_le _ 0)).trans ((dim_ker_act_moved J L (legs k) m _).trans_le (sub_le_iff_le_add'.2 (l _ (mover_mem J m) (unit.map _))))
  · exact sees_of_exact (z := fun j => Y.all.cen g (t j)) (fun _ => of_mem ..) (moved_exact (a := a + n • (z + z')) (δ := d • g) J L reg div q (Divisors.add_mem p (legs n)))
      rfl ((Submodule.mem_iInf _).1 m)
  obtain ⟨A, B, C, D, eq⟩ := exists_affine reg x y p
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have i := inv.comp (tendsto_fst (g := (atTop : Filter ℕ))); have j := inv.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  refine ⟨_, ((((((i.mul j).const_mul A).add (j.const_mul B)).add (i.const_mul C)).add_const D).congr' ?_).mono_left prod_atTop_atTop_eq.ge⟩
  filter_upwards [(eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)] with v ⟨_, _⟩
  rw [dm_top_moved_eq_dim, show twists Φ z z' _ = v.1 • z + v.2 • z' by ext; simp [twists], eq]; dsimp; field_simp

open Prime.Yoneda in
theorem isTorsion {F : Type} [OpField F] [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) (reg : IsRegular M) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (big : X.IsBig H)
    (h : Slant X Φ.1 z.1 z'.1 e) (same : ∀ i j : ℕ, ∃ n φ, (X.val n · φ) = (T.deg (i, j) - (i • z + j • z')).1) {K : GradedSubmodules (moved J L)} (eq : ∀ ⦃a : Deg H⦄, IsConvex a.1 → K.1 a = T.generic (L := L) ⊥ a)
    (null : ∀ ⦃a : Deg H⦄, IsConvex a.1 → Grows (fun v => dm (T.generic (L := L) ⊥ (a + T.deg v))) 0) : IsTorsion Φ z z' K := by
  refine isTorsion_of J L reg thick big h (fun a c => (null c).congr fun v => ?_) fun a V c kept lim => (NearSectionPair.Small.of lim fun n => ?_).le.trans (eq c).ge
  · obtain ⟨n, φ, k⟩ := same v.1 v.2
    exact congrArg (· / _) ((dim_eq_of_unit_twist (b := a + T.deg (v.1, v.2)) K (k.trans (by ext; simp [twists]))).trans
      (congrArg dm (eq (Divisors.add_mem c (T.isConvex (by simp [Prod.le_def])))))).symm
  obtain ⟨i, φ, k⟩ := same n n
  replace k : (X.val i · φ) = (a + T.deg (n, n) - (a + n • (z + z'))).1 := by rwa [add_sub_add_left_eq_sub, nsmul_add]
  generalize a + T.deg (n, n) = b, a + n • (z + z') = c at k
  have down : (Lat.unit Y (-φ)).1 ∈ Y.all.sec ↑(c - b) := Lat.unit_mem Y fun p => by simp [congrFun k p]
  have keep {a b : Deg H} {x : Subring.center Y.Ring} (m : x.1 ∈ Y.all.sec ↑(b - a)) : Submodule.map (act L a b (Y.steady x)) (V a) ≤ V b := by
    rw [← left_central J, ← moved_act J L m (add_sub_cancel ..)]; exact kept (y := Y.all.cen _ x) (of_mem ..)
  refine (dim_submodule_mono (U' := V b) (iSup_le fun x => keep x.2)).trans ((length_map_of_injective (f := act L b c (Y.steady (Lat.unit Y (-φ))))
    (Function.LeftInverse.injective (g := act L c b (Y.steady (Lat.unit Y φ))) fun v => ?_) _).ge.trans (dim_submodule_mono (U' := V c) (keep down)))
  rw [Free.act_act L (steady_mem down) (steady_mem (Lat.unit_mem Y k.le)), ← map_mul, ← Subring.coe_mul, ← Lat.unit_add, add_neg_cancel, Lat.unit_zero, Subring.coe_one, map_one, Free.act_one]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
