import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.Relation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.DirectSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellData

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Pairs
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Summit.Prime.Strong (AmpleRowModule piMod flatten)
open Robustness.Values (Bed Hall)
open Robustness.Compare (LiesOn IsNearIsoToQuotients)

variable {K P ι α J : Type} [OpField K] [Grand.Limit.Divisors P] [Fintype ι] [DecidableEq ι] [Fintype α] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {S : Set Site} {η : ℝ}
  {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ : Change 𝕐.C 𝕐.Fn 𝕋.base.C 𝕋.base.Fn} {a b : Deg H}

def Stays (S : Set Site) (U : Submodule Kᵐᵒᵖ (α → K)) : Prop := ∀ g : 𝔖, (∀ t ∈ S, g t = t) → ∀ v ∈ U, spare g • v ∈ U

theorem exists_avoid (few : S.Countable) : ∃ j : Site ↪ Site, ∀ t, j t ∉ S :=
  let ⟨j⟩ := (Cardinal.mk_compl_of_infinite _ (few.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).ge; ⟨j.trans (.subtype _), (j · |>.2)⟩

theorem Stays.liesOn {U : Submodule Kᵐᵒᵖ (α → K)} (k : Stays S U) (few : S.Countable) (fg : U.FG) : LiesOn (.range odd ∪ even '' S) U := by
  obtain ⟨W, rfl⟩ := Mx.exists_eq_img fg
  obtain ⟨V, count, l⟩ := exists_lies fun i j => W i j
  obtain ⟨⟨i, p⟩, j, q⟩ := And.intro (exists_avoid (few.union (count.preimage even.injective))) (exists_avoid (count.preimage odd.injective))
  obtain ⟨⟨D, d₁, d₂⟩, E, e₁, e₂⟩ := And.intro (Strong.exists_spare i (N := S) fun t n => p t (.inl n)) (Strong.exists_spare (j.trans odd) q)
  obtain ⟨g, eq⟩ := Site.exists_extend (few.union (count.preimage even.injective)) D.injective.injOn
  let γ := MulSemiringAction.toRingHom 𝔖 K (spare g)
  have le : Mx.img (W.map γ) ≤ Mx.img W := (Mx.img_eq_span _).trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => k g (fun t n => (eq t (.inl n)).trans (d₁ t n)) _ (Mx.col_mem W j)))
  replace le := le.antisymm (saturated_iff_fg.2 (Mx.fg_img _) ((Weak.Rk_eq_sub le).trans (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (Weak.Action.rk_map γ W).ge))))
  refine ⟨(W.map γ).map (moveHom E : K →+* K), fun x y => (lies_move E (((l.apply x).apply y).image (spare g))).mono ?_, ?_⟩
  · rintro _ ⟨_, ⟨t, n, rfl⟩, rfl⟩
    by_cases o : spare g t ∈ V; swap; exact .inl ⟨_, (e₂ _ o).symm⟩
    rw [e₁ _ o]
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t; swap; simp
    rw [TestsBoundedBy.spare_even, eq t (.inr n)] at o ⊢
    by_cases m : t ∈ S; exacts [by simp [d₁ t m, m], (p t (.inr (d₂ t m ▸ o))).elim]
  rw [← Robustness.Values.grow_img, le, Robustness.Values.grow_img, (saturated_iff_fg.2 fg).closure_eq]
  exact congrArg _ (Matrix.ext fun x y => Weak.Mean.move_self ((l.apply x).apply y) e₁)

variable (H 𝕋 χ) in
structure Leaf where
  Γ : AmpleRowModule H 𝕋 χ
  V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)
  val (a : Deg H) : V.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Γ.n a) → 𝕋.base.C
  of : Γ.R.IsRowMatrixModel V val
  (X Y : Generic.Part V)
  le : X ≤ Y
  inj {a : Deg H} : Weak.ample H a → Function.Injective (val a)
  odd {a : Deg H} : Weak.ample H a → ∀ Z ∈ [X, Y], ((Z.row a).map (val a)).FG ∧ Weak.Invariant ((Z.row a).map (val a))

section
variable {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {s : 𝕐.all.Alg H} (m : s ∈ 𝕐.all.deg H (b - a))
include m

theorem pi_act {M : ι → RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (v : (piMod M).obj a) (i) : ((piMod M).act a b s).hom v i = ((M i).act a b s).hom (v i) := by
  rw [RamanujanBound.GrMod.mk'_act m]; rfl

theorem sub_act (Y : Generic.Part V) (v : Y.row a) : ((Y.sub.act a b s).hom v).1 = (V.act a b s).hom v := by rw [Y.act_sub m]; rfl

theorem mod_act (Y X : Generic.Part V) (v : Y.row a) :
    (X.row b).mkQ.submoduleMap (Y.row b) ((Y.sub.act a b s).hom v) = ((Y.mod X).act a b s).hom ((X.row a).mkQ.submoduleMap (Y.row a) v) := by rw [Y.act_sub m, Generic.Part.act_mod m]; rfl

end

variable (T : ι → Leaf H 𝕋 χ) (side : ι → Bool)

abbrev total := piMod (T · |>.Y.sub)

abbrev half (j : Bool) := piMod fun l : {l // side l = j} => (T l).Y.mod (T l).X

def toHalf (j) : total T ⟶ half T side j := RamanujanBound.GrMod.homMk (fun a => ModuleCat.ofHom (.pi fun l => ((T l).X.row a).mkQ.submoduleMap ((T l).Y.row a) ∘ₗ .proj (φ := (T · |>.Y.row a)) l.1))
  fun a b s m => by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun l => ?_)
    exact (congrArg (((T l).X.row b).mkQ.submoduleMap ((T l).Y.row b)) (pi_act m v l.1)).trans ((mod_act m (T l).Y (T l).X (v l)).trans
      (pi_act (M := fun l : {l // side l = j} => (T l).Y.mod (T l).X) m (fun l => ((T l).X.row a).mkQ.submoduleMap _ (v l)) l).symm)

theorem toHalf_onto (j) : Function.Surjective ((toHalf T side j).app a).hom := fun w => by
  choose v e using fun l : {l // side l = j} => ((T l).X.row a).mkQ.submoduleMap_surjective ((T l).Y.row a) (w l)
  exact ⟨fun l => if k : side l = j then v ⟨l, k⟩ else 0, funext fun l => (congrArg (((T l).X.row a).mkQ.submoduleMap _) (dite_eq_left l.2)).trans (e l)⟩

theorem mem_ker {j v} : v ∈ ((toHalf T side j).app a).hom.ker ↔ ∀ l, side l = j → (v l).1 ∈ (T l).X.row a :=
  funext_iff.trans (Subtype.forall.trans (forall₂_congr fun _ _ => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)))

def chart (a) := flatten ∘ₗ LinearMap.piMap fun l => (T l).val a ∘ₗ ((T l).Y.row a).subtype

theorem chart_injective (g : Weak.ample H a) : Function.Injective (chart T a) := fun v w e => funext fun l => Subtype.ext ((T l).inj g (funext fun r => by
  simpa only [chart, LinearMap.comp_apply, Strong.flatten_apply] using! congrFun e ((label fun l => (T l).Γ.n a).symm ⟨l, r⟩)))

theorem isLat (g : Weak.ample H a) : IsLat 𝕋.base.C ((total T).obj a) :=
  have fin (l : ι) : Module.Finite 𝕋.base.Cᵐᵒᵖ ((T l).Y.row a) := .of_fg (Submodule.fg_of_fg_map_injective _ ((T l).inj g) ((T l).odd g _ (by simp)).1)
  have : IsLat 𝕋.base.C (chart T a).range := .of_fg (Submodule.fg_range _); .of_equiv (LinearEquiv.ofInjective _ (chart_injective T g))

theorem liesOn_chart (g : Weak.ample H a) (few : S.Countable) {U : Submodule _ ((total T).obj a)} (sat : Saturated U)
    (k : ∀ γ : 𝔖, (∀ t ∈ S, γ t = t) → ∀ v ∈ U, ∀ w : (total T).obj a, (∀ l, (T l).val a (w l).1 = spare γ • (T l).val a (v l).1) → w ∈ U) :
    LiesOn (.range odd ∪ even '' S) (U.map (chart T a)) := by
  have := isLat T g
  refine Stays.liesOn (fun γ fix _ ⟨v, m, e⟩ => ?_) few ((saturated_iff_fg.1 sat).map _)
  choose w n eq using fun l => ((T l).odd g (T l).Y (by simp)).2 γ _ ⟨_, (v l).2, rfl⟩
  exact ⟨fun l => ⟨_, n l⟩, k γ fix v m _ eq, e ▸ congrArg flatten (funext eq)⟩

theorem liesOn_ker (g : Weak.ample H a) (j) : LiesOn (.range odd) (((toHalf T side j).app a).hom.ker.map (chart T a)) := by
  have mem l v : v ∈ (T l).X.row a ↔ (T l).val a v ∈ ((T l).X.row a).map ((T l).val a) := (SetLike.ext_iff.1 (Submodule.comap_map_eq_of_injective ((T l).inj g) _) v).symm
  simpa using liesOn_chart T g Set.countable_empty (U := ((toHalf T side j).app a).hom.ker) (by
    rw [show ((toHalf T side j).app a).hom.ker = ⨅ l : {l // side l = j}, (((T l).X.row a).map ((T l).val a)).comap ((T l).val a ∘ₗ ((T l).Y.row a).subtype ∘ₗ .proj (φ := (T · |>.Y.row a)) l.1) from
      Submodule.ext fun v => (mem_ker T side).trans (((Submodule.mem_iInf _).trans (Subtype.forall.trans (forall₂_congr fun l _ => (mem l _).symm))).symm)]
    exact fun Z z => le_iInf fun l => (saturated_iff_fg.2 ((T l).odd g (T l).X (by simp)).1).comap _ (le_zero_iff.1 ((Rk.anti_right (iInf_le _ l)).trans z.le)))
    fun γ _ v m w e => (mem_ker T side).2 fun l k => (mem l _).2 (e l ▸ ((T l).odd g _ (by simp)).2 γ _ ((mem l _).1 ((mem_ker T side).1 m l k)))

theorem exists_hall_of_firm : ∃ (Γ : Bed H 𝕋) (f : _), Γ.R.IsRowMatrixModel (total T) f ∧ (∀ a S (U : Submodule _ ((total T).obj a)), LiesOn S (U.map (chart T a)) → LiesOn S (U.map (f a))) ∧
    ∀ a, Γ.R.dim a ≤ ∑ l, (T l).Γ.R.dim a ∧ ∀ v ω, 0 ≤ ω → (∀ l, Weak.StrongHallCondition χ (T l).Γ.R a v ω) → Hall Γ.R a v (Fintype.card ι * ω) := by
  let f : total T ⟶ piMod (T · |>.V) := RamanujanBound.GrMod.homMk (fun a => ModuleCat.ofHom (.piMap fun l => ((T l).Y.row a).subtype)) fun a b s m => by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun l => ?_)
    exact (congrArg Subtype.val (pi_act m v l)).trans ((sub_act m (T l).Y (v l)).trans (pi_act (M := (T · |>.V)) m (v · |>.1) l).symm)
  obtain ⟨Γ, val, ⟨-, lies⟩, of, less⟩ := (AmpleRowModule.sum (T · |>.Γ)).exists_chart (AmpleRowModule.of _ (T · |>.of)) f fun a => by
    by_cases g : Weak.ample H a; swap; exact ⟨0, (absurd · g)⟩
    obtain ⟨W, l, e⟩ := liesOn_chart T g Set.countable_empty (U := ⊤) (fun _ _ => le_top) (by simp)
    choose Q eq using fun i j => exists_oddEmbedding_eq (by simpa using l i j : Lies (.range odd) (W i j))
    obtain rfl : (Matrix.of Q).map od = W := Matrix.ext eq
    obtain ⟨B, reg, -⟩ := Mx.regular (.of Q)
    rw [Submodule.map_top] at e
    refine ⟨.of Q * B, fun _ => { ker := Rk.eq_zero (LinearMap.ker_eq_bot.2 (chart_injective T g)).le, fix := fun w => ?_, dense := le_zero_iff.1 ?_ }⟩
    · obtain ⟨x, l⟩ := e.ge (Rk.le_closure _ ⟨w, rfl⟩)
      exact (congrArg _ l.symm).trans (.trans (by rw [Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul, reg]) l)
    rw [Matrix.map_mul]; exact (Rk.mono_left ((Mx.img_mul_le ..).trans e.le)).trans ((Rk.closure_left ..).trans (Rk.eq_zero le_rfl)).le
  exact ⟨Γ, val, of, fun a S U => lies (fun _ f => LiesOn S (U.map f)), fun a => ⟨(less a).1.trans (rk_diagOf _).le, fun v ω z k => (less a).2 _ _ (AmpleRowModule.hall _ z k)⟩⟩

structure Leaf.Row (T : Leaf H 𝕋 χ) (x y : 𝕋.base.C) (a : Deg H) where
  {n : ℕ}
  down : Matrix (Fin n) (Fin (T.Γ.n a)) 𝕋.base.C
  col : Matrix (Fin n) Unit 𝕋.base.C
  p : 𝕋.base.C
  odd : (∀ i j, Lies (.range TestsBoundedBy.odd) (down i j)) ∧ ∀ i j, Lies (.range TestsBoundedBy.odd) (col i j)
  keeps : x ∣ p * x ∧ y ∣ p * y
  onto (t : 𝕋.base.C) : ∃ v, down *ᵥ T.val a v = col *ᵥ fun _ => t
  top (v) : v ∈ T.Y.row a ↔ ∃ t, y ∣ t ∧ down *ᵥ T.val a v = col *ᵥ fun _ => t
  bot {v t} : (down *ᵥ T.val a v = col *ᵥ fun _ => t) → (v ∈ T.X.row a ↔ x ∣ p * t)

variable {T side} {x y : ι → 𝕋.base.C} (r : ∀ l, (T l).Row (x l) (y l) a) (R : Submodule 𝕋.base.Cᵐᵒᵖ (ι → 𝕋.base.C))

def quotientRowMaps := LinearMap.piMap fun l => Mx.lin (r l).down ∘ₗ (T l).val a ∘ₗ ((T l).Y.row a).subtype

def cols := LinearMap.piMap fun l => Mx.lin (r l).col ∘ₗ .pi fun _ => .id

def relation : Submodule 𝕋.base.Cᵐᵒᵖ ((total T).obj a) := (R.map (cols r)).comap (quotientRowMaps r)

variable {R}

theorem mem_relation {v} : v ∈ relation r R ↔ ∃ t ∈ R, ∀ l, (r l).down *ᵥ (T l).val a (v l).1 = (r l).col *ᵥ fun _ => t l :=
  exists_congr fun _ => and_congr_right' (eq_comm.trans funext_iff)

theorem liesOn_relation (g : Weak.ample H a) (few : S.Countable) (fg : R.FG) (k : Stays S R) : LiesOn (.range odd ∪ even '' S) ((relation r R).map (chart T a)) :=
  liesOn_chart T g few ((saturated_iff_fg.2 (fg.map _)).comap _) fun γ fix _ m _ e => let ⟨t, n, o⟩ := (mem_relation r).1 m; (mem_relation r).2 ⟨_, k γ fix t n, fun l => by
    rw [e, Inner.Folding.spare_mulVec (r l).odd.1, o, ← Inner.Folding.spare_mulVec (r l).odd.2]; rfl⟩

theorem rank_comap_map_le_of_pairs {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {f : V →ₗ[Kᵐᵒᵖ] W} {g : (ι → K) →ₗ[Kᵐᵒᵖ] W} {x y : ι → K} {w : J → ι → K} {R}
    (h : Relates side x y w R η) (j) (keeps : ∀ l, x l ∣ w j l * x l ∧ y l ∣ w j l * y l) (range : f.range = (ideals y).map g) {N : Bool → Submodule Kᵐᵒᵖ V}
    (ker : ∀ {k v t}, g t = f v → (v ∈ N k ↔ ∀ l, side l = k → x l ∣ w j l * t l)) (k) :
    Rk ⊤ ((R.map g).comap f ⊔ N k) ≤ .ofReal η ∧ ∀ i, Rk ((R.map g).comap f ⊓ N k) (N i) ≤ .ofReal η + .ofReal η := by
  have le (A B) : Rk ((Submodule.map g A).comap f) ((Submodule.map g B).comap f) ≤ Rk A B := (Rk.comap_le ..).trans (Rk.map_le ..)
  refine ⟨(Rk.mono (show ⊤ ≤ ((ideals y).map g).comap f from fun v _ => range.le ⟨v, rfl⟩) ?_).trans ((le ..).trans (h.total k)), fun i => ?_⟩
  · rintro v ⟨_, m, e⟩
    obtain ⟨s, p, t, q, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨u, eq⟩ := range.ge ⟨s, h.le.2 p, rfl⟩
    exact Submodule.mem_sup.2 ⟨u, ⟨s, p, eq.symm⟩, v - u, (ker (t := t) (by simp [← e, eq])).2 fun l o =>
      (keeps l).1.trans (mul_dvd_mul_left _ (by simpa [o, QuaternionForms.mem_img] using q l trivial)), by simp⟩
  let D := Mx.lin (diagonal (w j)); let M := ideals fun l => if side l = k then x l else y l
  refine (Rk.mono ?_ ?_).trans ((le (R ⊓ M.comap D) ((ideals x).comap D)).trans ((Rk.triangle _ ((R ⊓ M).comap D) _).trans (add_le_add ?_ ((Rk.comap_le ..).trans (h.single k)))))
  · rintro v ⟨⟨t, m, e⟩, n⟩
    refine ⟨t, ⟨m, fun l _ => QuaternionForms.mem_img.2 ?_⟩, e⟩
    simp only [D, Mx.lin_apply, mulVec_diagonal]; split
    exacts [(ker e).1 n l ‹_›, (keeps l).2.trans (mul_dvd_mul_left _ (QuaternionForms.mem_img.1 (h.le.2 m l trivial)))]
  · rintro v ⟨t, m, e⟩; exact (ker e).2 fun l _ => by simpa [D, mulVec_diagonal, QuaternionForms.mem_img] using m l trivial
  exact (Rk.anti_right (inf_le_inf_left (R.comap D) (inf_le_right (a := R) (b := M.comap D)))).trans (by
    rw [inf_comm (R.comap D), Rk.self_inf, ← Rk.map_left]; exact (Rk.mono_left (Submodule.map_mono inf_le_left)).trans (h.keeps j))

theorem relation_kernel_comparison {w : J → ι → _} (h : Relates side x y w R η) {j} (e : ∀ l, w j l = (r l).p) : IsNearIsoToQuotients ⊤ (relation r R) (fun j => ((toHalf T side j).app a).hom.ker) (.ofReal η + .ofReal η) := fun k => by
  simp only [gauge_eq, inf_top_eq]
  refine (rank_comap_map_le_of_pairs (f := quotientRowMaps r) (g := cols r) (N := fun j => ((toHalf T side j).app a).hom.ker) h j (fun l => e l ▸ (r l).keeps) (le_antisymm ?_ ?_)
    (fun eq => (mem_ker T side).trans (forall₂_congr fun l _ => e l ▸ (r l).bot (congrFun eq l).symm)) k).imp_left le_add_left
  · rintro _ ⟨v, rfl⟩
    choose t m eq using fun l => ((r l).top _).1 (v l).2
    exact ⟨t, fun l _ => QuaternionForms.mem_img.2 (m l), (funext eq).symm⟩
  rintro _ ⟨t, m, rfl⟩
  choose v eq using fun l => (r l).onto (t l)
  exact ⟨fun l => ⟨_, ((r l).top _).2 ⟨_, QuaternionForms.mem_img.1 (m l trivial), eq l⟩⟩, funext eq⟩

theorem leak_quotient_defect_le {w : ι → 𝕋.base.C} (r' : ∀ l, (T l).Row (x l) (y l) b) {n : ι → ℕ} (β : ∀ l, Matrix (Fin (n l)) (Fin (r l).n) 𝕋.base.C) (τ : ∀ l, Matrix (Fin (n l)) (Fin (r' l).n) 𝕋.base.C) :
    Rk ((R.map (cols r)).map (.piMap (Mx.lin <| β ·))) ((R.map (cols r')).map (.piMap (Mx.lin <| τ ·))) ≤
      ∑ l, .ofReal (Mx.rk (β l * (r l).col - τ l * (r' l).col * diagonal fun _ : Unit => w l)) + Rk (R.map (Mx.lin (diagonal w))) R := by
  refine (Rk.triangle _ (((R.map (Mx.lin (diagonal w))).map (cols r')).map (.piMap (Mx.lin <| τ ·))) _).trans (add_le_add ?_ ((Rk.map_le ..).trans (Rk.map_le ..)))
  simp only [← Mx.Rk_img]; rw [← Rk.pi, Submodule.pi_univ_bot]
  refine (Rk.mono_left ?_).trans ((Rk.sup_self ..).trans_le (Rk.anti_right bot_le))
  rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, fun l _ => ⟨fun _ => t l, ?_⟩, _, ⟨_, ⟨_, ⟨t, m, rfl⟩, rfl⟩, rfl⟩, sub_add_cancel ..⟩
  rw [Mx.lin_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show (diagonal (fun _ => w l) *ᵥ fun _ : Unit => t l) = fun _ => (diagonal w *ᵥ t) l by ext; simp [mulVec_diagonal]]; rfl

end FormsAsCovers.Summit.Prime.Pairs
