import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwistChart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Generic Matrix Tests.Filtration Robustness.Hodge
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Grand.Limit (Divisors)
open scoped ENNReal
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K P ι α β : Type} [OpField K₀] [OpField K] [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] {𝓡 : Subring K₀} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over}
  {H : (convex P).Convex} {n : Deg H → ℕ} {a b : Deg H} {S : Acts 𝓡 𝕐 n} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {u : ι → Deg H}

variable (S) in
structure Fresh where
  e : K₀ →+* K₀
  mem : ∀ x ∈ 𝓡, e x ∈ 𝓡
  central {a b : Deg H} {s : 𝕐.Ring} : Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → s ∈ Subring.center _ → ∀ i j, e (S a b s i j) = S a b s i j
  copy (s : 𝕐.Ring) {t : Set K₀} : t.Finite → ∃ (g : 𝔖) (f : K₀ →+* K₀), t.EqOn f e ∧
    ∀ {a b : Deg H}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → ∀ i j, f (S a b (g • s) i j) = S a b s i j

theorem Rep.fixed_congr (ρ : Rep K 𝓡) {k} {E F : Matrix (Fin k) (Fin k) 𝓡} (x : E * E = E) (y : F * F = F) (e : (Rep.generic 𝓡).fixed E = (Rep.generic 𝓡).fixed F) :
    ρ.fixed E = ρ.fixed F := by
  have le {E F : Matrix (Fin k) (Fin k) 𝓡} (x : E * E = E) (e : (Rep.generic 𝓡).fixed E = (Rep.generic 𝓡).fixed F) : ρ.fixed E ≤ ρ.fixed F := fun v m => by
    simpa using ρ.map_fixed (S := 1) (F := F) (Matrix.map_injective 𝓡.subtype_injective <| ext_iff_mulVec.2 fun v => funext fun i => by
      have := ((Rep.mem_fixed _).1 (e.le ((Rep.generic 𝓡).self_fixed (v := v) x fun _ _ => trivial))).2 i trivial
      rw [mulVec_mulVec, ← Matrix.map_mul] at this; rw [_root_.mul_one]; exact Eq.trans this (by simp)) m
  exact (le x e).antisymm (le y e.symm)

theorem Chart.IsFull.sum {J : Chart S 𝓡.subtype M} (h : J.IsFull) (cv : ∀ j, Cvx (u j).1) : (J.sum cv).IsFull := fun {a} p v => by
  obtain ⟨v, rfl⟩ : ∃ w, flatten (k := fun j => n (a + u j)) w = v := ⟨fun j r => v ((label _).symm ⟨j, r⟩), funext fun r => congrArg v ((label _).symm_apply_apply r)⟩
  choose w e using fun j => h (a := a + u j) (p.add (cv j)) (v j)
  rw [Acts.map_sum, mul_flatten]; exact ⟨w, congrArg flatten (funext e)⟩

namespace Fresh
variable (φ : Fresh S) (splits : Splits 𝓡) (J : Chart S 𝓡.subtype M) {X Y : Generic.Part M}

variable (S) in
def same : Fresh S := ⟨.id _, fun _ => id, fun _ _ _ _ _ _ => rfl, fun _ _ _ => ⟨1, .id _, fun _ _ => rfl, by simp⟩⟩

def sum (cv : ∀ j, Cvx (u j).1) : Fresh (S.sum u) :=
  have key {a b s t} {f : K₀ →+* K₀} (h : ∀ k i j, f (S (a + u k) (b + u k) s i j) = S _ _ t i j) (i j) : f (S.sum u a b s i j) = S.sum u a b t i j :=
    congrFun₂ ((Acts.map_sum (f.comp 𝓡.subtype) s).trans ((congrArg diagOf (funext fun k => Matrix.ext (h k))).trans (Acts.map_sum 𝓡.subtype t).symm)) i j
  ⟨φ.e, φ.mem, fun {a b _} p q m c => key fun k => φ.central (a := a + u k) (b := b + u k) (p.add (cv k)) (q.add (cv k)) (Model.Over.mem_shift m _) c, fun s _ fin =>
    let ⟨g, f, e, h⟩ := φ.copy s fin; ⟨g, f, e, fun {a b} p q m => key fun k => h (a := a + u k) (b := b + u k) (p.add (cv k)) (q.add (cv k)) (Model.Over.mem_shift m _)⟩⟩

def hom : 𝓡 →+* 𝓡 := φ.e.restrict 𝓡 𝓡 φ.mem

theorem map_zero {k l} {F : Matrix (Fin l) (Fin l) 𝓡} {T : Matrix (Fin l) (Fin k) 𝓡} {E : Matrix (Fin k) (Fin k) 𝓡} {R : Type} [Ring R] (f : 𝓡 →+* R) (e : (1 - F) * T * E = 0) :
    (1 - F.map f) * T.map f * E.map f = 0 := by simpa [Matrix.map_sub] using congrArg (Matrix.map · f) e

def part (X : Generic.Part M) : Generic.Part M where
  row a := ⨅ (b : Deg H) (q : Cvx b.1) (x ∈ 𝕐.all.deg H (b - a)), ((Rep.generic 𝓡).fixed ((J.proj splits X q).map φ.hom)).comap (J.ι q ∘ₗ (M.act a b x).hom)
  keeps a b x m v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at l ⊢
    exact fun c q y k => by have := l c q _ (mul_mem_sub m k); rwa [Generic.act_comp M m] at this

local notation "𝐨" => Fresh.part φ splits J

theorem idem (p : Cvx a.1) : (J.proj splits X p).map φ.hom * (J.proj splits X p).map φ.hom = (J.proj splits X p).map φ.hom := by rw [← Matrix.map_mul, (J.proj_spec splits X p).1]

theorem row_part (p : Cvx a.1) : (𝐨 X).row a = ((Rep.generic 𝓡).fixed ((J.proj splits X p).map φ.hom)).comap (J.ι p) := Submodule.ext fun v => by
  simp only [part, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.comp_apply]
  refine ⟨fun h => by simpa using h a p 1 (by rw [sub_self]; exact SetLike.one_mem_graded _), fun h b q x m => J.comm p q m v ▸ (Rep.generic 𝓡).map_fixed ?_ h⟩
  obtain ⟨g, f, e, k⟩ := φ.copy (𝕐.all.value x) ((Set.finite_range fun i : _ × _ => (J.proj splits X p i.1 i.2).1).union (Set.finite_range fun i : _ × _ => (J.proj splits X q i.1 i.2).1))
  have := map_zero (f.comp 𝓡.subtype) (J.keeps splits (X := X) p q fun v i => ⟨_, X.keeps (of_mem (b - a) (g • 𝕐.all.value x)) i, J.comm p q (of_mem ..) v⟩)
  rw [value_of (𝕐.hasSwaps.copy g (value_mem m))] at this
  refine Matrix.map_injective 𝓡.subtype_injective (.trans ?_ (this.trans (by simp)))
  beta_reduce; rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ rfl rfl]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg _ (Matrix.ext fun i j => (e (.inr ⟨(i, j), rfl⟩)).symm)) (Matrix.ext fun i j => (k p q (value_mem m) i j).symm))
    (Matrix.ext fun i j => (e (.inl ⟨(i, j), rfl⟩)).symm)

theorem mono (l : X ≤ Y) : 𝐨 X ≤ 𝐨 Y := fun _ => iInf₂_mono fun b q => iInf₂_mono fun _ _ => Submodule.comap_mono fun v m => by
  simpa using (Rep.generic 𝓡).map_fixed (map_zero φ.hom (J.keeps splits (T := 1) q q fun v i => ⟨v, l b i, by simp [-Subring.coe_subtype]⟩)) m

theorem fixes {s} (p : Cvx a.1) (q : Cvx b.1) (m : s ∈ 𝕐.all.sec ↑(b - a)) (c : s ∈ Subring.center _) : (S a b s).map φ.hom = S a b s :=
  Matrix.ext fun i j => Subtype.ext (φ.central p q m c i j)

theorem isSteady {κ : Robustness.Ranks.Kind (𝕐.all.deg H)} (pole : ∀ y ∈ κ.unit, IsPole S y ∧ 𝕐.all.value y.x ∈ Subring.center _) (x : X.IsSteady (𝕐.all.rich H) κ)
    (top : (⊤ : Generic.Part M).IsSteady (𝕐.all.rich H) κ) : (𝐨 X).IsSteady (𝕐.all.rich H) κ := fun y i a (p : Cvx a.1) => by
  have mem : y.x ∈ 𝕐.all.deg H (a + y.g - a) := by rw [add_sub_cancel_left]; exact y.mem
  have q : Cvx (a + y.g).1 := p.add (pole y i).1.1
  refine (Submodule.map_le_iff_le_comap.2 ((𝐨 X).keeps mem)).antisymm fun v k => ?_
  obtain ⟨⟨v, -, rfl⟩, W, e⟩ := And.intro ((top i p).ge (x := v) trivial) ((pole y i).1.2 p)
  have back {W : Matrix (Fin (n a)) (Fin (n (a + y.g))) 𝓡} (e : W * S a (a + y.g) (𝕐.all.value y.x) = S a a 1) (v) :
      J.ι p v = W.map 𝓡.subtype *ᵥ J.ι q ((M.act a _ y.x).hom v) := by
    rw [J.comm p q mem, mulVec_mulVec, ← Matrix.map_mul, e]; simpa using J.comm p p (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) v
  refine ⟨v, ?_, rfl⟩
  rw [φ.row_part splits J q] at k
  rw [φ.row_part splits J p, SetLike.mem_coe, Submodule.mem_comap, back (W := W.map φ.hom) (by
    rw [← φ.fixes p q (value_mem mem) (pole y i).2, ← Matrix.map_mul, e, φ.fixes p p (𝕐.all.one_mem_sub a) (one_mem _)])]
  exact (Rep.generic 𝓡).map_fixed (map_zero φ.hom (J.keeps splits q p (X := X) (Y := X) fun _ m => let ⟨w, m, k⟩ := (x i p).ge m; ⟨w, m, k ▸ back e w⟩)) k

variable {J} (full : J.IsFull)
include full

theorem fixed_eq (p : Cvx a.1) : (Rep.generic 𝓡).fixed ((J.proj splits X p).map φ.hom) = Rk.closure (((𝐨 X).row a).map (J.ι p)) := by
  have one := congrArg (Matrix.map · φ.hom) (J.one_proj splits X p)
  beta_reduce at one; rw [Matrix.map_mul, φ.fixes p p (𝕐.all.one_mem_sub a) (one_mem _)] at one
  rw [φ.row_part splits J p]
  generalize (J.proj splits X p).map φ.hom = E at one
  rw [show (Rep.generic 𝓡).fixed E = (Mx.lin ((1 - E).map 𝓡.subtype)).ker by simp [Rep.fixed, power], Submodule.map_comap_eq_self fun v m => ?_]
  · exact (Rk.le_closure _).antisymm (saturated_bot.comap _ (Rk.closure_self _))
  rw [show v = E.map 𝓡.subtype *ᵥ v by simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using m, one, Matrix.map_mul, ← mulVec_mulVec]; exact full p _

theorem row_special (ρ : Rep K 𝓡) {V} (I : Chart S ρ.ψ V) (p : Cvx a.1) : (J.special splits ρ I (𝐨 X)).row a = (ρ.fixed ((J.proj splits X p).map φ.hom)).comap (I.ι p) := by
  rw [J.row_special splits ρ I p, ρ.fixed_congr (J.proj_spec splits _ p).1 (φ.idem splits J p) ((J.fixed_eq splits _ p).trans (φ.fixed_eq splits full p).symm)]

theorem rank_eq (p : Cvx a.1) (q : Cvx b.1) {s : α → β → _} (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b - a)) (c : ∀ i j, 𝕐.all.value (s i j) ∈ Subring.center _) :
    Rk (Generic.matrix ((𝐨 Y).mod (𝐨 X)) (fun _ => a) (fun _ => b) s).range ⊥ = Rk (Generic.matrix (Y.mod X) (fun _ => a) (fun _ => b) s).range ⊥ ∧
      Rk (Generic.matrix (Y.mod X) (fun _ => a) (fun _ => b) s).range ⊥ ≠ ∞ := by
  have rank {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α 𝓡) : (Rep.generic 𝓡).rank T = .ofReal (Mx.rk (T.map 𝓡.subtype)) := by
    simp only [Rep.rank, power, Submodule.pi_top, Submodule.pi_univ_bot, Submodule.map_top]; exact Mx.Rk_img _
  rw [J.rank_eq (𝐨 Y) (𝐨 X) (fun _ => p) (fun _ => q) m (fun _ => φ.idem splits J p) (fun _ => φ.fixed_eq splits full p) fun _ => φ.fixed_eq splits full q,
    J.rank_eq Y X (fun _ => p) (fun _ => q) m (fun _ => (J.proj_spec splits Y p).1) (fun _ => J.fixed_eq splits Y p) fun _ => J.fixed_eq splits X q, rank, rank]
  refine ⟨congrArg _ (.trans (congrArg _ (Matrix.ext fun u v => ?_)) (Weak.Action.rk_map φ.e _)), ENNReal.ofReal_ne_top⟩
  refine congrArg Subtype.val (congrFun₂ (show (1 - (J.proj splits X q).map φ.hom) * S a b (𝕐.all.value (s v.1 u.1)) * (J.proj splits Y p).map φ.hom =
    ((1 - J.proj splits X q) * S a b (𝕐.all.value (s v.1 u.1)) * J.proj splits Y p).map φ.hom from ?_) u.2 v.2)
  simp [Matrix.map_sub, φ.fixes p q (value_mem (m _ _)) (c _ _)]

theorem top_eq (p : Cvx a.1) : Rk (⊤ : Submodule K₀ᵐᵒᵖ (α → ((𝐨 Y).mod (𝐨 X)).obj a)) ⊥ = Rk (⊤ : Submodule K₀ᵐᵒᵖ (α → (Y.mod X).obj a)) ⊥ := by
  classical
  simpa only [Fibre.range_one] using (φ.rank_eq (Y := Y) (X := X) splits full p p (s := fun i j : α => if i = j then 1 else 0) (fun _ _ => by
    rw [sub_self]; split; exacts [SetLike.one_mem_graded _, zero_mem _]) fun _ _ => by split <;> simp).1

theorem gap_eq (p : Cvx a.1) : ParametrisedFamilies.gauge K₀ᵐᵒᵖ ((𝐨 Y).row a) ((𝐨 X).row a) = ParametrisedFamilies.gauge K₀ᵐᵒᵖ (Y.row a) (X.row a) := by
  have eq (Y X : Generic.Part M) : Rk (⊤ : Submodule K₀ᵐᵒᵖ (Unit → (Y.mod X).obj a)) ⊥ = ParametrisedFamilies.gauge K₀ᵐᵒᵖ (Y.row a) (X.row a) :=
    (objectLength_congr (LinearEquiv.funUnique Unit K₀ᵐᵒᵖ ((Y.mod X).obj a)).toModuleIso).trans (Generic.Part.elen_mod_obj ..)
  rw [← eq, ← eq, φ.top_eq splits full p]

theorem koszul_eq {𝔹 : Axes (𝕐.all.deg H) d} (cen : ∀ i, ∃ z : Subring.center 𝕐.Ring, 𝕐.all.value (𝔹.x i) = z) (h : Cvx 𝔹.h.1) (x : Cvx (a - 𝔹.h).1) :
    koszul 𝔹 ((𝐨 Y).mod (𝐨 X)) a = koszul 𝔹 (Y.mod X) a := Finset.sum_congr rfl fun p _ => by
  replace x : Cvx (a + p • 𝔹.h - 𝔹.h).1 := add_sub_right_comm a .. ▸ x.add ((convex P).Convex.nsmul_mem h p)
  generalize a + p • 𝔹.h = b at x
  have y : Cvx b.1 := by simpa using x.add h
  have key {a b : Deg H} (x : Cvx a.1) (y : Cvx b.1) (e : b - a = 𝔹.h) (p q) := φ.rank_eq (Y := Y) (X := X) splits full x y
    (s := fun (T : Robustness.Hodge.Idx d p) (U : Robustness.Hodge.Idx d q) => (Koszul.coef 𝔹.cen U.1 T.1).1) (fun _ _ => e ▸ coef_mem ..) fun _ _ =>
      sum_mem (S := (Subring.center 𝕐.Ring).comap (𝕐.all.value.comp (Subring.center (𝕐.all.Alg H)).subtype)) fun i _ => by
        split; exacts [zsmul_mem (Set.mem_of_eq_of_mem (s := Subring.center 𝕐.Ring) (cen i).choose_spec (Subtype.prop _)) _, zero_mem _]
  obtain ⟨⟨i, u⟩, j, v⟩ := And.intro (key x y (sub_sub_cancel ..) (p - 1) p) (key (b := b + 𝔹.h) y (y.add h) (add_sub_cancel_left ..) p (p + 1))
  rw [Fibre.homol_eq _ u v, Fibre.homol_eq _ (i.trans_ne u) (j.trans_ne v), φ.top_eq splits full y]
  exact congrArg _ (congrArg₂ _ i j)

variable (J X) in
omit full in
def IsFixed : Prop := ∀ {a : Deg H} (p : Cvx a.1) {k : ℕ} (T : Matrix (Fin k) (Fin (n a)) K₀), (∀ v ∈ X.row a, T *ᵥ J.ι p v = 0) → ∀ v ∈ X.row a, T.map φ.e *ᵥ J.ι p v = 0

variable {φ}

theorem IsFixed.special (h : φ.IsFixed J X) (ρ : Rep K 𝓡) {V} (I : Chart S ρ.ψ V) : J.special splits ρ I (𝐨 X) = J.special splits ρ I X := by
  suffices ∀ (a : Deg H) (p : Cvx a.1), ρ.fixed (J.proj splits (𝐨 X) p) = ρ.fixed (J.proj splits X p) by simp only [Chart.special, this]
  intro a p
  have i := (J.proj_spec splits X p).1
  have one := (J.mul_proj splits (X := X) (T := (1 - J.proj splits X p).map φ.hom) p).2 (h p _ ((J.mul_proj splits p).1 (by rw [one_sub_mul, i, sub_self])))
  rw [ρ.fixed_congr (J.proj_spec splits _ p).1 (φ.idem splits J p) ((J.fixed_eq splits _ p).trans (φ.fixed_eq splits full p).symm)]
  generalize J.proj splits X p = E at i one
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ φ.hom.map_zero φ.hom.map_one] at one
  have two : (1 - E) * E.map φ.hom = 0 := Matrix.map_injective 𝓡.subtype_injective <| .trans (Mx.rk_eq_zero.1 <| (Mx.rk_nonneg _).antisymm' <| by
    have := FormsAsCovers.Summit.Model.rk_frobenius ((1 - E).map 𝓡.subtype) ((E.map φ.hom).map 𝓡.subtype) (E.map 𝓡.subtype)
    rw [one_sub_mul, sub_eq_zero] at one
    simp only [← Matrix.map_mul, mul_assoc, ← one, one_sub_mul E E, i, sub_self] at this
    linarith [show Mx.rk ((E.map φ.hom).map 𝓡.subtype) = _ from Weak.Action.rk_map φ.e (E.map 𝓡.subtype),
      Mx.rk_eq_zero.2 (Matrix.map_zero (m := Fin (n a)) (n := Fin (n a)) 𝓡.subtype rfl)]) (by simp)
  exact le_antisymm (fun v m => by simpa using ρ.map_fixed (S := 1) (F := E) (by rwa [_root_.mul_one]) m) fun v m => by
    simpa using ρ.map_fixed (S := 1) (F := E.map φ.hom) (by rwa [_root_.mul_one]) m

omit full in
theorem IsFixed.home (fix : φ.IsFixed J X) {h : Deg H} {j k} (cv : ∀ i, Cvx (slots h j k i).1) : (φ.sum cv).IsFixed (J.sum cv) (home h j k X) := by
  have key {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Deg H} (cv : ∀ j, Cvx (u j).1) {a : Deg H} (p : Cvx a.1) {l} (T : Matrix (Fin l) _ K₀) (o v) :
      T *ᵥ (J.sum cv).ι p (((Summit.Strong.Defect.single M u o).app a).hom v) =
        T.submatrix id (fun r => (label fun j => n (a + u j)).symm ⟨o, r⟩) *ᵥ J.ι (a := a + u o) (p.add (cv o)) v := funext fun i => by
    rw [mulVec, dotProduct, ← (label fun j => n (a + u j)).symm.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single o] <;>
      simp +contextual [-Equiv.symm_symm, Chart.sum, flatten_apply, Summit.Strong.Defect.single, mulVec, dotProduct]
  rintro a p l T zero _ ⟨v, m, rfl⟩
  exact (key cv p _ _ v).trans (fix _ _ (fun w i => (key cv p T _ w).symm.trans (zero _ ⟨w, i, rfl⟩)) v m)

end Fresh

def Fibre.IsOdd {K : ℕ → Type} [∀ m, OpField (K m)] {𝓣 l V r} (F : Fibre (K := K) 𝓣 S l V r) (e : 𝓡 →+* 𝓡) (Z : ∀ m, Generic.Part (V m)) : Prop :=
  ∀ {a : Deg H} (p : Cvx a.1), ∃ E : Matrix (Fin (n a)) (Fin (n a)) 𝓡, E * E = E ∧ ∀ m, (Z m).row a = ((F.ρ m).fixed (E.map e)).comap ((F.I m).ι p)

end FormsAsCovers.Summit.Prime.Strong
