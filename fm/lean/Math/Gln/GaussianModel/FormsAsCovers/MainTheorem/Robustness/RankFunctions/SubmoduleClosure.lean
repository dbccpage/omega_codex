import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AmbientModules

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open Submodule (span)
open Products.Rough (ex_eq')

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

section
variable {α β : Type} (φ : K →+* L) {U V : Submodule Kᵐᵒᵖ (α → K)}

def push : (α → K) →ₛₗ[φ.op] α → L := ⟨⟨(φ ∘ ·), fun _ _ => funext fun _ => map_add φ ..⟩, fun _ _ => funext fun _ => _root_.map_mul φ ..⟩

def grow (U : Submodule Kᵐᵒᵖ (α → K)) : Submodule Lᵐᵒᵖ (α → L) := span _ (push φ '' U)

theorem gc_grow : GaloisConnection (grow (α := α) φ) (.comap (push φ)) := fun _ _ => Submodule.span_le.trans Set.image_subset_iff

theorem grow_span (S : Set (α → K)) : grow φ (span _ S) = span _ (push φ '' S) := eq_of_forall_ge_iff fun _ => by
  rw [gc_grow, Submodule.span_le, Submodule.span_le, Set.image_subset_iff]; rfl

theorem grow_img [Fintype β] (W : Matrix α β K) : grow φ (Mx.img W) = Mx.img (W.map φ) := by
  rw [Mx.img_eq_span, Mx.img_eq_span, grow_span, ← Set.range_comp]; rfl

variable {φ} in
theorem grow_map {f : (α → K) →ₗ[Kᵐᵒᵖ] β → K} {f' : (α → L) →ₗ[Lᵐᵒᵖ] β → L} (e : ∀ v, push φ (f v) = f' (push φ v)) (U) : grow φ (.map f U) = (grow φ U).map f' := by
  simp only [grow, Submodule.map_span, Submodule.map_coe, Set.image_image, e]

theorem push_mulVec [Fintype α] (W : Matrix β α K) (v) : push φ (W *ᵥ v) = W.map φ *ᵥ push φ v := funext (φ.map_mulVec W v)

variable [Fintype α]

theorem dim_img_eq_rank [Fintype β] (W : Matrix α β K) : dm (Mx.img W) = Mx.rk W := rfl

theorem dim_grow_of_fg (u : U.FG) : dm (grow φ U) = dm U := by
  obtain ⟨W, rfl⟩ := Mx.exists_eq_img u
  rw [grow_img]; exact Weak.Action.rk_map φ W

theorem ex_grow (u : U.FG) (v : V.FG) : ex (grow φ U) (grow φ V) = ex U V := by
  rw [ex_eq', ex_eq' U, ← (gc_grow φ).l_sup, dim_grow_of_fg φ v, dim_grow_of_fg φ (u.sup v)]

theorem keeps_grow {S : Type} [Ring S] {sec : (P → ℝ) → AddSubgroup S} {G : Degrees H} {n Z} {R : Rows K G n sec} (k : R.Keeps Z) : (R.map φ).Keeps (grow φ <| Z ·) :=
  ⟨fun {a v} c m => (gc_grow φ _ (LinearMap.eqLocus (Mx.lin ((R.map φ).act a a 1)) .id)).2 (fun v m => (push_mulVec ..).symm.trans (congrArg (push φ) (k.one c m))) m,
    fun {a b s v} p q m n => (gc_grow φ _ (.comap (Mx.lin ((R.map φ).act a b s)) (grow φ (Z b)))).2 (fun v n => Submodule.subset_span ⟨_, k.mem p q m n, push_mulVec ..⟩) n⟩

variable {m n : ℕ}

def both (U : Submodule Kᵐᵒᵖ (Fin m → K)) (V : Submodule Kᵐᵒᵖ (Fin n → K)) : Submodule Kᵐᵒᵖ (Fin (m + n) → K) := (U.prod V).comap split.toLinearMap

theorem ex_both (U U' : Submodule Kᵐᵒᵖ (Fin m → K)) (V V' : Submodule Kᵐᵒᵖ (Fin n → K)) : ex (both U V) (both U' V') = ex U U' + ex V V' :=
  (congrArg ENNReal.toReal ((Rk.comap_eq split.surjective ..).trans (Rk.prod ..))).trans (ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _))

theorem grow_both (U : Submodule Kᵐᵒᵖ (Fin m → K)) (V : Submodule Kᵐᵒᵖ (Fin n → K)) : grow φ (both U V) = both (grow φ U) (grow φ V) := by
  have key (p : (Fin m → K) × (Fin n → K)) : push φ (split.symm p) = split.symm (push φ p.1, push φ p.2) := by
    obtain ⟨v, rfl⟩ := split.surjective p
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]; rfl
  simp only [both, Submodule.comap_equiv_eq_map_symm, LinearMap.prod_eq_sup_map, Submodule.map_sup, ← Submodule.map_comp, (gc_grow φ).l_sup]
  exact congrArg₂ _ (grow_map (fun v => (key _).trans (by simp)) _) (grow_map (fun v => (key _).trans (by simp)) _)

abbrev left : (Fin (m + n) → K) →ₗ[Kᵐᵒᵖ] Fin m → K := .funLeft _ _ (Fin.castAdd n)

abbrev right : (Fin (m + n) → K) →ₗ[Kᵐᵒᵖ] Fin n → K := .funLeft _ _ (Fin.natAdd m)

theorem mem_both {U V} {v : Fin (m + n) → K} : v ∈ both U V ↔ left v ∈ U ∧ right v ∈ V := .rfl

end

variable (𝕋) in
abbrev steady : 𝕋.base.C →+* 𝕋.base.flat.C := mk₃.comp (Pi.constRingHom ..)

abbrev regroupRingHom : K →+* K := MulSemiringAction.toRingHom 𝔖 K regroup

variable (𝕋) in
def values : 𝕋.base.C →+* 𝕋.base.flat.C := (regroupRingHom.comp (steady 𝕋)).comp od

theorem action_map (big : X.IsBig H) (A B : Weak.Ready (ample H) 𝕋) {t} {ψ : Deg H → Deg H} (e : ∀ a, ψ a = a + t) (up : ∀ {a}, ample H a → ample H (ψ a))
    {u : ∀ a, Matrix (Fin (B.n (ψ a))) (Fin (A.n a)) 𝕋.base.C} (o : ∀ a i j, Lies (.range TestsBoundedBy.odd) (u a i j)) (p : ample H a) (q : ample H b)
    (h : ∀ {a b : Deg H} {s}, ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → u b * A.R.act a b s = B.R.act (ψ a) (ψ b) s * u a) {s} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) :
    Summit.Model.limitMatrix (fun _ => u b) * (A.action big).act a b s = (B.action big).act (ψ a) (ψ b) s * Summit.Model.limitMatrix fun _ => u a := by
  obtain rfl := funext e
  exact A.action_map big B o up p q h m

namespace Space
variable (A : Space H 𝕋) {B : Space H 𝕋} [big : Fact (X.IsBig H)]

abbrev Fam := ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (Fin (A.n a) → 𝕋.base.C)

abbrev whole : A.Fam := fun a => Mx.img (A.R.act a a 1)

def rows : Rows 𝕋.base.flat.C (ample H) A.n 𝕋.base.flat.all.sec := (A.ready.action big.out).map regroupRingHom

def wide : Rows 𝕋.base.flat.C (ample H) A.n Y.wide.sec := (A.ready.wideMat big.out).map regroupRingHom

def plus (U : A.Fam) : A.Fam := letI : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩; Weak.Action.plus A.toAction U

def cl (U : A.Fam) (a : Deg H) := grow (values 𝕋) (A.plus U a)

variable {A} {U V : A.Fam} {θ : ℝ}

omit big in
theorem keeps_whole : A.R.Keeps A.whole := ⟨fun _ ⟨u, e⟩ => by rw [← e, Mx.lin_apply, mulVec_mulVec, A.R.mul_one (A.R.one _)],
  fun {a b s v} _ _ m _ => ⟨A.R.act a b s *ᵥ v, by rw [Mx.lin_apply, mulVec_mulVec, A.R.one_mul m]⟩⟩

omit big in
theorem fg_plus : (A.plus U a).FG := let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩
  saturated_iff_fg.1 (Gauge.Closed.iInf fun n : ℕ => Weak.Action.saturated_under A.toAction (a := a) (θ := 1 / (n + 1)) U)

omit big in
theorem plus_le : A.plus U a ≤ A.whole a := (iInf_le _ 0).trans inf_le_left

omit big in
theorem cl_mono (l : U ≤ V) : A.cl U a ≤ A.cl V a :=
  (gc_grow _).monotone_l (iInf_mono fun _ => inf_le_inf_left _ (Submodule.comap_mono (Rk.closure_mono (l _))))

theorem rows_one (l : a.1 ≤ b.1) : A.rows.act a b 1 = (A.R.act a b 1).map (values 𝕋) := by
  rw [rows, Rows.map_act, Weak.Ready.action_one _ _ l]
  exact Matrix.ext fun i j => congrArg (regroupRingHom <| steady 𝕋 ·) (lift_of_odd (A.odd_one (Y.all.one (sub_nonneg.2 l)) i j))

variable (k : A.R.Keeps U)
include k

theorem mem_plus (c : IsConvex a.1) {v} : v ∈ A.plus U a ↔ v ∈ A.whole a ∧ ∀ θ > (0 : ℝ), ∀ b, b = a + θ • 𝐡 → A.R.act a b 1 *ᵥ v ∈ Rk.closure (U b) :=
  let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩
  ⟨fun m => ⟨plus_le m, fun _ p _ e => Weak.Action.plus_le (A := A.toAction) k big.out c p e m⟩, fun h => (Submodule.mem_iInf _).2 fun _ => ⟨h.1, h.2 _ (by positivity) _ rfl⟩⟩

theorem le_plus (c : IsConvex a.1) : U a ≤ A.plus U a := let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩; Weak.Action.le_plus (A := A.toAction) k big.out c

theorem keeps_plus : A.R.Keeps (A.plus U) := let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩; Weak.Action.keeps_plus (A := A.toAction) k big.out

theorem plus_mem {s} (g : ample H a) (l : ample H (b - a)) (m : s ∈ Y.all.sec ↑(b - a)) : Rk ((A.plus U a).map (Mx.lin (A.R.act a b s))) (U b) = 0 :=
  let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩; l.elim fun _ l => Weak.Action.plus_mem (A := A.toAction) k big.out g (Weak.isConvex_of_ample g) l.1 l.2 m

theorem eventually_plus (g : ample H a) {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, dm (A.plus U (a + θ • 𝐡)) ≤ dm (A.plus U a) + ε := by
  let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩
  filter_upwards [Weak.Action.eventually_plus (A := A.toAction) k big.out g (Weak.isConvex_of_ample g) (div_pos p three_pos)] with θ l
  have : ex (A.plus U (a + θ • 𝐡)) ((A.plus U a).map (Mx.lin (A.R.act a _ 1))) ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) l
  linarith only [this, ex_triangle (A.plus U (a + θ • 𝐡)) ((A.plus U a).map (Mx.lin (A.R.act a _ 1))) ⊥,
    (dim_map_eq_sub_dim_inf_ker (Mx.lin (A.R.act a (a + θ • 𝐡) 1)) (A.plus U a)).trans_le (sub_le_self _ (ex_nonneg ..))]

theorem tendsto_plus (g : ample H a) : Tendsto (fun θ : ℝ => dm (U (a + θ • 𝐡))) (𝓝[>] 0) (𝓝 (dm (A.plus U a))) := Metric.tendsto_nhds.2 fun ε p => by
  have c := Weak.isConvex_of_ample g
  filter_upwards [eventually_plus k g (half_pos p), A.upper g (half_pos p), self_mem_nhdsWithin] with θ up ⟨_, low⟩ (z : 0 < θ)
  have one := Y.all.one (big.out.smul z).nonneg
  let f := Mx.lin (A.R.act a (a + θ • 𝐡) 1)
  have h₁ : dm ((A.plus U a).map f) ≤ dm (U (a + θ • 𝐡)) :=
    (dim_submodule_mono (U' := Rk.closure (U (a + θ • 𝐡))) (by rintro _ ⟨v, m, rfl⟩; exact ((mem_plus k c).1 m).2 θ z _ rfl)).trans_eq (congrArg ENNReal.toReal (Rk.closure_left ..))
  have h₂ : dm ((A.whole a).map f) = Mx.rk (A.R.act a (a + θ • 𝐡) 1) := by rw [← Mx.img_mul, A.R.mul_one (Summit.Model.Over.mem_step (u := θ • 𝐡) one a)]; rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [p, up, dim_submodule_mono (le_plus k (Summit.Model.isConvex_add c z.le rfl)), h₁, h₂, dim_map_eq_sub_dim_inf_ker f (A.plus U a), dim_map_eq_sub_dim_inf_ker f (A.whole a), low 1 one isUnit_one,
    dim_submodule_mono (inf_le_inf_right f.ker (plus_le (U := U))), show dm (A.whole a) = A.R.dim a from rfl]

theorem tendsto_cl (k' : A.R.Keeps V) (l : V ≤ U) (g : ample H a) : Tendsto (fun θ : ℝ => ex (U (a + θ • 𝐡)) (V _)) (𝓝[>] 0) (𝓝 (ex (A.cl U a) (A.cl V a))) := by
  rw [ex_of_le (cl_mono l), cl, cl, dim_grow_of_fg _ fg_plus, dim_grow_of_fg _ fg_plus]
  exact ((tendsto_plus k g).sub (tendsto_plus k' g)).congr fun _ => (ex_of_le (l _)).symm

theorem keeps_cl : A.rows.Keeps (A.cl U) ∧ A.wide.Keeps (A.cl U) := by
  choose W e using fun a => Mx.exists_eq_img (fg_plus (U := U) (a := a))
  have piece := A.keeps_moved (W := W) (funext e ▸ keeps_plus k)
  have right ⦃b : Deg H⦄ (_ : IsConvex b.1) (g : ample H b) ε (p : ε > 0) : ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk ((W (b + θ • 𝐡)).map od) ≤ Mx.rk ((W b).map od) + ε := by
    simpa only [Weak.Action.rk_map, e, dim_img_eq_rank] using (eventually_plus k g p).frequently
  rw [show A.cl U = fun a => grow regroupRingHom (Mx.img (Summit.Model.limitMatrix fun _ => (W a).map od)) from funext fun a => by rw [cl, e, grow_img, grow_img]; rfl]
  exact ⟨keeps_grow _ ⟨fun c m => by rw [A.ready.action_one big.out le_rfl]; exact Weak.Ready.proj_piece (A := A.ready) piece c _ m,
    fun p q m => Weak.Ready.action_mem big.out (A := A.ready) piece right (fun _ _ _ => lies_range_odd_oddEmbedding _) p q m _⟩, keeps_grow _ (Weak.Ready.keeps_wide big.out (A := A.ready) piece right)⟩

omit k

variable (A B) in
structure Pick where
  idx (a : Deg H) : Fin (B.n a) → Fin (A.n a)
  comm {a b : Deg H} (s : Y.Ring) (v) : (A.R.act a b s *ᵥ v) ∘ idx b = B.R.act a b s *ᵥ (v ∘ idx a)

abbrev Pick.lin (f : Pick A B) (a) : (Fin (A.n a) → K) →ₗ[Kᵐᵒᵖ] Fin (B.n a) → K := .funLeft _ _ (f.idx a)

variable (A B) in
abbrev fst : Pick (A.sum B) A := ⟨fun _ => Fin.castAdd _, fun _ v => congrArg Prod.fst (split_blk _ _ v)⟩

variable (A B) in
abbrev snd : Pick (A.sum B) B := ⟨fun _ => Fin.natAdd _, fun _ v => congrArg Prod.snd (split_blk _ _ v)⟩

namespace Pick
variable (f : Pick A B) {V : B.Fam}

theorem rows {s} (p : ample H a) (q : ample H b) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (v) : f.lin b (A.rows.act a b s *ᵥ v) = B.rows.act a b s *ᵥ f.lin a v := by
  let u (K : Type) [OpField K] a : Matrix (Fin (B.n a)) (Fin (A.n a)) K := (1 : Matrix _ (Fin (A.n a)) K).submatrix (f.idx a) id
  have app (K : Type) [OpField K] a v : u K a *ᵥ v = v ∘ f.idx a := funext fun _ => congrFun (one_mulVec v) _
  have one {K L : Type} [OpField K] [OpField L] (φ : K →+* L) a : (u K a).map φ = u L a := by rw [← submatrix_map, Matrix.map_one _ φ.map_zero φ.map_one]
  have lim a : (Summit.Model.limitMatrix fun _ => u 𝕋.base.C a).map regroupRingHom = u 𝕋.base.flat.C a := one (regroupRingHom.comp (steady 𝕋)) a
  have comm a b s : u 𝕋.base.C b * A.R.act a b s = B.R.act a b s * u 𝕋.base.C a := Summit.Model.mulVec_ext fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, app, app, f.comm]
  have := congrArg (·.map regroupRingHom *ᵥ v) (action_map big.out A.ready B.ready (ψ := id) (t := 0) (by simp) id (u := u _) (fun a i j => one (K := 𝕋.base.C) od a ▸ lies_range_odd_oddEmbedding _) p q
    (fun {a b s} _ _ _ => by simpa only [Matrix.map_mul, one] using! congrArg (·.map lifted) (comm a b s)) m)
  simpa only [Matrix.map_mul, lim, ← mulVec_mulVec, app] using! this

omit big in
theorem lin_act (s v) : f.lin b (A.R.act a b s *ᵥ v) = B.R.act a b s *ᵥ f.lin a v := f.comm s v

abbrev map (U : A.Fam) : B.Fam := fun a => (U a).map (f.lin a)

abbrev part (U : A.Fam) (V : B.Fam) : A.Fam := fun a => U a ⊓ (V a).comap (f.lin a)

variable (k : A.R.Keeps U)
include k

omit big in
theorem keeps_map : B.R.Keeps (f.map U) :=
  ⟨by rintro a _ c ⟨v, m, rfl⟩; exact (f.comm 1 v).symm.trans (congrArg (· ∘ _) (k.one c m)), by rintro a b s _ p q m ⟨v, n, rfl⟩; exact ⟨_, k.mem p q m n, f.comm s v⟩⟩

omit big in
theorem keeps_part (k' : B.R.Keeps V) : A.R.Keeps (f.part U V) :=
  ⟨fun c m => k.one c m.1, fun p q m n => ⟨k.mem p q m n.1, show f.lin _ _ ∈ V _ by rw [lin_act]; exact k'.mem p q m n.2⟩⟩

theorem map_cl (c : IsConvex a.1) : (A.cl U a).map (f.lin a) ≤ B.cl (f.map U) a := by
  rw [cl, ← grow_map (f := f.lin a) fun _ => rfl]
  refine (gc_grow _).monotone_l ?_
  rintro _ ⟨v, m, rfl⟩
  obtain ⟨⟨w, e⟩, m⟩ := (mem_plus k c).1 m
  refine (mem_plus (f.keeps_map k) c).2 ⟨⟨f.lin a w, by rw [← e, Mx.lin_apply, Mx.lin_apply, lin_act]⟩, fun θ p b e => ?_⟩
  rw [← lin_act, ← Submodule.mem_comap, ← Rk.closure_comap]
  exact Rk.closure_mono (Submodule.le_comap_map (f.lin b) (U b)) (m θ p b e)

theorem left_exact (k' : B.R.Keeps V) (c : IsConvex a.1) : dm (A.cl U a ⊓ (B.cl V a).comap (f.lin a)) ≤ dm (A.cl (f.part U V) a) := by
  have e := ex_grow (values 𝕋) ((fg_plus (U := U) (a := a)).map (f.lin a)) (fg_plus (U := V))
  rw [grow_map (f' := f.lin a) fun _ => rfl, ex_map, ex_map, ex_eq, ex_eq (A.plus U a), dim_grow_of_fg _ fg_plus, sub_right_inj] at e
  refine e.trans_le ((dim_submodule_mono ?_).trans (dim_grow_of_fg _ fg_plus).ge)
  rintro v ⟨m, n⟩
  refine (mem_plus (f.keeps_part k k') c).2 ⟨plus_le m, fun θ p b e => ?_⟩
  rw [Rk.closure_inf, Rk.closure_comap]
  exact ⟨((mem_plus k c).1 m).2 θ p b e, show f.lin b _ ∈ Rk.closure (V b) by rw [lin_act]; exact ((mem_plus k' c).1 n).2 θ p b e⟩

theorem ker_le (k' : B.R.Keeps V) (c : IsConvex a.1) : ex (A.cl U a ⊓ (B.cl V a).comap (f.lin a)) (A.cl (f.part U V) a) ≤ 0 := by
  rw [ex_of_le (le_inf (cl_mono fun _ => inf_le_left) (Submodule.map_le_iff_le_comap.1 ((f.map_cl (f.keeps_part k k') c).trans
    (cl_mono fun _ => Submodule.map_le_iff_le_comap.2 inf_le_right)))), sub_nonpos]
  exact f.left_exact k k' c

theorem coker_le (g : ample H a) : ex (B.cl (f.map U) a) ((A.cl U a).map (f.lin a)) ≤ 0 := by
  have c := Weak.isConvex_of_ample g
  have zero : B.R.Keeps ⊥ := ⟨fun _ m => by simp [(Submodule.mem_bot _).1 m], fun _ _ _ m => by simp [(Submodule.mem_bot _).1 m]⟩
  have := tendsto_nhds_unique (tendsto_plus (f.keeps_map k) g) (((tendsto_plus k g).sub (tendsto_plus (f.keeps_part k zero) g)).congr fun _ => (dim_map_eq_sub_dim_inf_ker ..).symm)
  have l := (dim_submodule_mono (inf_le_inf_left (A.cl U a) (LinearMap.ker_le_comap (f.lin a)))).trans (f.left_exact k zero c)
  rw [← dim_grow_of_fg (values 𝕋) fg_plus, ← dim_grow_of_fg (values 𝕋) (fg_plus (U := U)), ← dim_grow_of_fg (values 𝕋) (fg_plus (U := f.part U ⊥))] at this
  rw [ex_of_le (f.map_cl k c), dim_map_eq_sub_dim_inf_ker]
  unfold cl at *; linarith only [this, l]

end Pick

theorem keeps_both {V : B.Fam} (k : A.R.Keeps U) (k' : B.R.Keeps V) : (A.sum B).R.Keeps fun a => both (U a) (V a) :=
  ⟨fun c m => split.injective ((split_blk ..).trans (Prod.ext (k.one c m.1) (k'.one c m.2))),
    fun p q m n => show split (blk _ _ *ᵥ _) ∈ (U _).prod (V _) by rw [split_blk]; exact ⟨k.mem p q m n.1, k'.mem p q m n.2⟩⟩

theorem cl_both {V : B.Fam} : (A.sum B).cl (fun a => both (U a) (V a)) a = both (A.cl U a) (B.cl V a) := by
  refine (congrArg _ (Submodule.ext fun v => ?_)).trans (grow_both ..)
  have closed b w : w ∈ Rk.closure (both (U b) (V b)) ↔ (split w).1 ∈ Rk.closure (U b) ∧ (split w).2 ∈ Rk.closure (V b) := by
    rw [both, LinearMap.prod_eq_inf_comap, Rk.closure_comap, Rk.closure_inf, Rk.closure_comap, Rk.closure_comap]; rfl
  have all : v ∈ (A.sum B).whole a ↔ (split v).1 ∈ A.whole a ∧ (split v).2 ∈ B.whole a := by
    simp only [Mx.mem_img, ← split.injective.eq_iff (b := v), sumRows_act, split_blk, Prod.ext_iff]
    exact ⟨fun ⟨_, p, q⟩ => ⟨⟨_, p⟩, _, q⟩, fun ⟨⟨x, p⟩, y, q⟩ => ⟨split.symm (x, y), by simp [p, q]⟩⟩
  refine (Submodule.mem_iInf _).trans (.trans ?_ ((Submodule.mem_iInf _).and (Submodule.mem_iInf _)).symm)
  refine (forall_congr' fun n => (all.and (closed ..)).trans ?_).trans forall_and
  erw [split_blk]; exact and_and_and_comm

end Space

end FormsAsCovers.Summit.Robustness.Values
