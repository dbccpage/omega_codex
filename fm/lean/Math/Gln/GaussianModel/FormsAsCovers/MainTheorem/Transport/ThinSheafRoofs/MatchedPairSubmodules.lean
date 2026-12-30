import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Digits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset
open Tests.Filtration (of_add of_one of_mem exists_of value_of act_of)
open Grand.Limit (Divisors)
open Rate.Seed (dim dim_mono dim_nonneg dim_map_le dim_pi ofReal_dim)
open Model.Over (mul mul_mul map_mul_apply)
open Model (reach)
open scoped Pointwise

variable {K V V' : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V']

theorem corank_map_le [Module.Finite Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V'] (f : V →ₗ[Kᵐᵒᵖ] V') (U : Submodule Kᵐᵒᵖ V) :
    dim f.range ⊥ - dim (U.map f) ⊥ ≤ dim (⊤ : Submodule Kᵐᵒᵖ V) ⊥ - dim U ⊥ := by
  rw [← dim_eq_sub le_top, ← dim_eq_sub LinearMap.map_le_range, ← Submodule.map_top]; exact dim_map_le (Submodule.le_comap_map ..) _

theorem erank_eq_Rk {A B : ModuleCat.{0} Kᵐᵒᵖ} (f : A ⟶ B) : erank f = Rk f.hom.range ⊥ := Rk.top_bot_subtype _

open Polynomial in
abbrev roots (T : Finset ℕ) : ℤ[X] := ∏ t ∈ T, (X - (t : ℤ[X]))

theorem map_roots {A B : Type} [Semiring A] [Semiring B] [Algebra ℤ A] [Algebra ℤ B] (f : A →+* B) (x T) : (roots T).aeval (f x) = f ((roots T).aeval x) := by
  simp only [Polynomial.aeval_def, Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int ..

theorem injective_roots [Algebra ℚ K] {f : Module.End Kᵐᵒᵖ V} {T S} (h : (roots T).aeval f = 0) (d : Disjoint T S) : Function.Injective ((roots S).aeval f) := by
  refine prod_induction _ (fun p : Polynomial ℤ => Function.Injective (p.aeval f)) (fun _ _ a b => by rw [map_mul]; exact a.comp b) (fun _ _ => by simp)
    fun t m => (injective_iff_map_eq_zero _).2 fun v e => ?_
  obtain ⟨q, k⟩ := exists_eq_mul_left_of_dvd (Polynomial.X_sub_C_dvd_sub_C_eval (p := roots T) (a := (t : ℤ)))
  replace k := congrArg (fun p : Polynomial ℤ => p.aeval f v) k
  simp only [map_mul, Module.End.mul_apply, map_natCast, e] at k
  rw [map_sub, h] at k
  refine Rate.Seed.mem_of_zsmul (W := (⊥ : Submodule Kᵐᵒᵖ V)) (z := (roots T).eval (t : ℤ)) ?_ (by generalize (roots T).eval (t : ℤ) = z at k ⊢; simpa using k)
  simpa [Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero] using disjoint_right.1 d m

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b b' g : Deg H} {R J l : ℕ} {s t ξ : Y.Ring}
  {S S' : Set Y.Ring} {η : ℝ}

theorem sec_congr (m : s ∈ Y.all.sec a) (e : a = b := by abel) : s ∈ Y.all.sec b := e ▸ m

theorem sec_mul (m : s ∈ Y.all.sec a) (n : t ∈ Y.all.sec b) (e : a + b = g := by abel) : s * t ∈ Y.all.sec g := e ▸ Y.all.mul m n

variable (M a R) in
structure Pairs where
  Λ : Bool → (M ⟶ M)
  T : Bool → Finset ℕ
  disjoint : Disjoint (T true) (T false)
  subset (c) : T c ⊆ Icc 1 R
  root (c b) : (roots (T c)).aeval ((Λ c).app b).hom = 0
  V : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a)

namespace Pairs
variable (p : Pairs M a R)

def Fills (η : ℝ) : Prop := ∀ c, Model.dim M a ≤ dim (p.V.map (.proj c)) ⊥ + η

def move (b b' : Deg H) (s : Y.Ring) (l : ℕ) : (Bool → M.obj b) →ₗ[Y.Cᵐᵒᵖ] Bool → M.obj b' :=
  .pi fun c => (((p.Λ c).app b').hom ^ l) ∘ₗ (mul M b b' s).hom ∘ₗ .proj c

theorem move_apply (v c) : p.move b b' s l v c = (((p.Λ c).app b').hom ^ l) (mul M b b' s (v c)) := rfl

theorem act_pow (c x v) : M.act b b' x ((((p.Λ c).app b).hom ^ l) v) = (((p.Λ c).app b').hom ^ l) (M.act b b' x v) :=
  LinearMap.congr_fun (Module.End.commute_pow_left_of_commute (congrArg (·.hom) ((p.Λ c).comm b b' x)) l).symm v

theorem move_move (m : s ∈ Y.all.sec ↑(b - g)) (n : t ∈ Y.all.sec ↑(b' - b)) (k v) : p.move b b' t k (p.move g b s l v) = p.move g b' (t * s) (k + l) v :=
  funext fun c => by simp only [move_apply, mul, p.act_pow, pow_add, Module.End.mul_apply]; rw [← mul, ← mul, mul_mul m n]

def span (ξ : Y.Ring) (J : ℕ) (S : Set Y.Ring) (b : Deg H) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj b) :=
  .span _ {w | ∃ s ∈ S, ∃ l ≤ J, ∃ v ∈ p.V, p.move a b (s * ξ ^ l) l v = w}

variable {p}

theorem span_le {U} : p.span ξ J S b ≤ U ↔ ∀ s ∈ S, ∀ l ≤ J, ∀ v ∈ p.V, p.move a b (s * ξ ^ l) l v ∈ U :=
  Submodule.span_le.trans ⟨fun h s m l k v n => h ⟨s, m, l, k, v, n, rfl⟩, fun h _ ⟨s, m, l, k, v, n, e⟩ => e ▸ h s m l k v n⟩

theorem mem_span {v} (m : s ∈ S) (k : l ≤ J) (n : v ∈ p.V) : p.move a b (s * ξ ^ l) l v ∈ p.span ξ J S b := span_le.1 le_rfl s m l k v n

variable (pow : ∀ l ≤ J, ξ ^ l ∈ Y.all.sec g)
include pow

theorem span_closure (sub : S ⊆ Y.all.sec ↑(b - a - g)) (h : S' ⊆ AddSubgroup.closure S) : p.span ξ J S' b ≤ p.span ξ J S b := span_le.2 fun s m l k v n => by
  let f : Y.all.sec ↑(b - a - g) →+ Bool → M.obj b := .mk' (fun s => p.move a b (s * ξ ^ l) l v) fun s t => funext fun c => by
    simp [move_apply, mul, add_mul, of_add (sec_mul (g := b - a) s.2 (pow l k)) (sec_mul t.2 (pow l k))]
  obtain ⟨t, i, rfl⟩ := (AddSubgroup.closure_le (((p.span ξ J S b).toAddSubgroup.comap f).map (AddSubgroup.subtype _))).2
    (fun s m => ⟨⟨s, sub m⟩, mem_span m k n, rfl⟩) (h m)
  exact i

theorem span_le_comap (sub : S ⊆ Y.all.sec ↑(b - a - g)) (n : t ∈ Y.all.sec ↑(b' - b)) (h : ∀ s ∈ S, t * s ∈ S') :
    p.span ξ J S b ≤ (p.span ξ J S' b').comap (p.move b b' t 0) := span_le.2 fun s m l k v i => by
  rw [Submodule.mem_comap, p.move_move (sec_mul (sub m) (pow l k)) n, zero_add, ← mul_assoc]; exact mem_span (h s m) k i

variable (p) in
abbrev module : Y.Mod H := .mk' (fun b => .of _ (p.span ξ J (Y.all.sec ↑(b - a - g)) b))
  (fun b b' x m => ModuleCat.ofHom <| ((M.act b b' x).hom.compLeft Bool).restrict <| by
    obtain ⟨t, n, rfl⟩ := exists_of m
    exact span_le_comap pow le_rfl n fun s m => sec_mul n m)
  (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun _ _ _ x y m _ _ => by ext v c; exact congr($((M.act_comp m _ y).symm) (v.1 c))

omit pow
variable [∀ a, IsLat Y.C (M.obj a)]

theorem _root_.FormsAsCovers.Summit.Transport.Seeds.length_obj_ne_top_of_isLat (M : Y.Mod H) [∀ a, IsLat Y.C (M.obj a)] (a) : elen (M.obj a) ≠ ⊤ := Rate.Seed.ne_top (V := M.obj a) ⊤ ⊥

theorem _root_.FormsAsCovers.Summit.Transport.Seeds.le_reach (h : Model.Over.loss M a b s ≤ η) :
    Model.dim M a ≤ reach M a b s + η ∧ Model.dim M b ≤ reach M a b s + η ∧ |Model.dim M a - Model.dim M b| ≤ η := by
  rw [Model.Over.loss_eq (length_obj_ne_top_of_isLat M a) (length_obj_ne_top_of_isLat M b)] at h
  have := Model.reach_le_left (b := b) (s := s) (length_obj_ne_top_of_isLat M a)
  have := Model.reach_le_right (a := a) (s := s) (length_obj_ne_top_of_isLat M b)
  exact ⟨by linarith, by linarith, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩

theorem dim_le {U U'} (h : U ≤ Submodule.comap (p.move b b' t 0) U') : dim U ⊥ ≤ dim U' ⊥ + 2 * (Model.dim M b - reach M b b' t) := by
  have one := corank_map_le (p.move b b' t 0) U
  have two := dim_pi (fun _ : Bool => (mul M b b' t).hom.range) fun _ => ⊥
  have three := dim_pi (fun _ : Bool => (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj b))) fun _ => ⊥
  simp only [← LinearMap.range_compLeft, Submodule.pi_top, Submodule.pi_univ_bot, Fintype.sum_bool] at two three
  erw [two, three] at one
  change _ ≤ _ + 2 * (dim ⊤ ⊥ - dim _ ⊥)
  linarith [dim_mono (Submodule.map_le_iff_le_comap.2 h) (le_refl ⊥)]

theorem Fills.le (h : p.Fills η) (k : Model.Over.loss M a b s ≤ η) (c) : Model.dim M b ≤ dim ((p.V.map (.proj c)).map (mul M a b s).hom) ⊥ + 2 * η := by
  have : reach M a b s - _ ≤ Model.dim M a - _ := corank_map_le (mul M a b s).hom (p.V.map (.proj c))
  linarith [h c, (le_reach k).2.1]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem seed {p : Pairs M (a + -g) R} {ξ : Subring.center Y.Ring} (pow : ∀ l ≤ J, ξ.1 ^ l ∈ Y.all.sec g) (le : R ≤ J) (fills : p.Fills η)
    (graph : dim (p.span ξ J (Y.all.sec ↑(b - (a + -g) - g)) b) ⊥ ≤ Model.dim M b + η) (h₁ : Model.Over.loss M (a + -g) a 1 ≤ η)
    (h₂ : Model.Over.loss M (a + -g) (a + g) (ξ ^ J) ≤ η) (h₃ : Model.Over.loss M (b + -g) b 1 ≤ η) (h₄ : Model.Over.loss M b (b + g) 1 ≤ η) :
    Nonempty (Seed M a b g (8 * η)) := by
  have η0 := (Model.Over.loss_nonneg ..).trans h₁
  have pow₀ l (k : l ≤ 0) : ξ.1 ^ l ∈ Y.all.sec (0 : Deg H) := by simpa [Nat.le_zero.1 k] using Y.all.one le_rfl
  have pow' {l} (k : l ≤ J) (b : Deg H) : ξ.1 ^ l ∈ Y.all.sec ↑(b - (b + -g)) := sec_congr (pow l k)
  have com (l : ℕ) s : ξ.1 ^ l * s = s * ξ.1 ^ l := (Subring.mem_center_iff.1 (ξ ^ l).2 s).symm
  have into {l} (k : l ≤ J) b : p.span ξ 0 (Y.all.sec ↑(b + -g - (a + -g) - 0)) (b + -g) ≤ (p.span ξ J (Y.all.sec ↑(b - (a + -g) - g)) b).comap (p.move _ _ (ξ.1 ^ l) l) :=
    span_le.2 fun s m j z v n => by
      rw [Nat.le_zero.1 z, pow_zero, mul_one, Submodule.mem_comap, p.move_move (sec_congr m) (pow' k b), com]; exact mem_span (sec_congr m) k n
  let Z := (p.module pow₀).twist (-g)
  let c (l : Fin (J + 1)) : Z ⟶ p.module pow := GrMod.homMk (fun b => ModuleCat.ofHom ((p.move _ _ (ξ.1 ^ l.1) l).restrict (into l.is_le b))) fun b b' x m => by
    have m' : x ∈ Y.all.deg H (b' + -g - (b + -g)) := by rwa [add_sub_add_right_eq_sub]
    change (p.module pow₀).act _ _ x ≫ _ = _
    rw [GrMod.mk'_act m, GrMod.mk'_act m']
    obtain ⟨t, n, rfl⟩ := exists_of m
    ext v : 3
    have := p.move_move (l := 0) (sec_congr (b := b' + -g - (b + -g)) n) (pow' l.is_le b') l v.1
    rw [com, Nat.add_comm l.1 0, ← p.move_move (pow' l.is_le b) n] at this
    rwa [move.eq_1 p (b + -g) (b' + -g), mul, add_sub_add_right_eq_sub] at this
  let u c : p.module pow ⟶ M := GrMod.homMk (fun b => ModuleCat.ofHom (.proj c ∘ₗ Submodule.subtype _)) fun b b' x m => by rw [GrMod.mk'_act m]; rfl
  let out (i : Bool) : Z ⊞ Z ⟶ Z := cond i biprod.fst biprod.snd
  have lift (v : Bool → p.V) : ∃ x, ∀ i l k, ((out i ≫ c l) ≫ u k).app a x = p.move _ a (ξ.1 ^ l.1) l (v i).1 k := by
    let w i : Z.obj a := ⟨v i, by convert mem_span (ξ := ξ) (sec_congr (b := a + -g - (a + -g) - 0) (pow₀ 0 le_rfl)) (le_refl 0) (v i).2; ext; simp [move_apply, mul, of_one]⟩
    refine ⟨(biprod.inl : _ ⟶ Z ⊞ Z).app a (w true) + (biprod.inr : _ ⟶ Z ⊞ Z).app a (w false), fun i l k => ?_⟩
    refine congrArg ((c l ≫ u k).app a) (?_ : (out i).app a _ = w i)
    simp only [map_add, ← ModuleCat.comp_apply, ← GrMod.comp_app]; cases i <;> simp [out]
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Bool × Fin (J + 1))
  have real b : elen (M.obj b) = .ofReal (Model.dim M b) := (ENNReal.ofReal_toReal (length_obj_ne_top_of_isLat M b)).symm
  have twice (x : ℝ) : 2 * ENNReal.ofReal x = .ofReal (2 * x) := by simp [ENNReal.ofReal_mul]
  have fin {x y : ℝ} (l : x ≤ y + 8 * η) := (ENNReal.ofReal_le_ofReal l).trans ENNReal.ofReal_add_le
  refine ⟨Z ⊞ Z, p.module pow, k, fun n => out (e.symm n).1 ≫ c (e.symm n).2,
    fun n => (roots (p.T !(e.symm n).1)).coeff (e.symm n).2 • Y.all.cen g (ξ ^ (J - (e.symm n).2)), u, ?_, ?_, ⟨e (true, 0), ?_⟩, ?_⟩
  · rw [real]; exact ((Rk.top_bot_subtype _).trans (ofReal_dim ..).symm).trans_le (fin (by linarith))
  · have two : elen ((Z ⊞ Z).obj b) ≤ 2 * elen (Z.obj b) := ((elength_add _ ((ShortComplex.Splitting.ofHasBinaryBiproduct Z Z).map (GrMod.eval _ _ b)).shortExact).trans (two_mul _).symm).le
    have := dim_le (into J.zero_le b)
    rw [pow_zero] at this
    grw [two, show elen (Z.obj b) = _ from (Rk.top_bot_subtype _).trans (ofReal_dim ..).symm, real, twice, twice]
    exact fin (by linarith [(le_reach h₃).1, (abs_le.1 (le_reach h₄).2.2).2])
  · grw [real, erank_eq_Rk, fin ((fills.le h₁ true).trans (add_le_add le_rfl (by linarith))), ofReal_dim]
    refine add_le_add (Rk.mono_left ?_) le_rfl
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    exact (lift fun _ => ⟨v, m⟩).imp fun _ h => (h ..).trans (by simp [move_apply])
  let U c := ((p.V.map (.proj c)).map (mul M _ (a + g) (ξ ^ J)).hom).map ((roots (p.T !c)).aeval ((p.Λ c).app (a + g)).hom)
  have big c : Model.dim M (a + g) ≤ dim (U c) ⊥ + 2 * η := by
    rw [Rate.Seed.dim_map, Submodule.comap_bot, LinearMap.ker_eq_bot.2 (injective_roots (S := p.T !c) (p.root c _) (by cases c; exacts [p.disjoint.symm, p.disjoint]))]; exact fills.le h₂ c
  grw [real, twice, erank_eq_Rk, fin (y := ∑ c, dim (U c) ⊥) (by rw [Fintype.sum_bool]; linarith [big true, big false]), ← dim_pi, ofReal_dim,
    ← Rk.map_le (f := .pi fun c => (cond c biprod.fst biprod.snd : M.obj (a + g) ⊞ M.obj (a + g) ⟶ _).hom) (LinearMap.range _)]
  refine add_le_add (Rk.mono (fun w m => ?_) (by simp)) le_rfl
  have (c : Bool) : ∃ v : p.V, (roots (p.T !c)).aeval ((p.Λ c).app (a + g)).hom (mul M _ (a + g) (ξ ^ J) (v.1 c)) = w c := by
    obtain ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, h⟩ := m c trivial; exact ⟨⟨v, m⟩, h⟩
  choose v eq using this
  obtain ⟨x, h⟩ := lift v
  refine ⟨_, ⟨x, rfl⟩, funext fun j => Eq.trans (b := ∑ n, M.act a (a + g) ((roots (p.T !(e.symm n).1)).coeff (e.symm n).2 • Y.all.cen g (ξ ^ (J - (e.symm n).2))).1
    (((out (e.symm n).1 ≫ c (e.symm n).2) ≫ u j).app a x)) ?_ ?_⟩
  · rw [LinearMap.pi_apply, ← ModuleCat.comp_apply]
    cases j <;> simp only [cond, biprod.lift_fst, biprod.lift_snd, ModuleCat.hom_sum, LinearMap.sum_apply] <;> rfl
  have one (l : Fin (J + 1)) (z : ℤ) v : M.act a (a + g) (z • Y.all.cen g (ξ ^ (J - l))).1 (p.move (a + -g) a (ξ.1 ^ l.1) l v j) =
      (z • ((p.Λ j).app (a + g)).hom ^ l.1) (mul M _ (a + g) (ξ ^ J) (v j)) := by
    have := congrFun (p.move_move (l := l) (pow' l.is_le a) (sec_congr (b := a + g - a) (pow _ (J.sub_le l))) 0 v) j
    rw [pow_sub_mul_pow _ l.is_le, zero_add, move_apply, mul, add_sub_cancel_left] at this
    exact Eq.trans (by rw [AddSubgroupClass.coe_zsmul, map_zsmul]; rfl) (congrArg (z • ·) this)
  have few i : (roots (p.T i)).natDegree < J + 1 := Nat.lt_succ_of_le <|
    (Polynomial.natDegree_finsetProd_X_sub_C_eq_card (p.T i) fun t => (t : ℤ)).trans_le ((card_le_card (p.subset i)).trans (by simpa))
  rw [← e.sum_comp]
  simp only [h, one, e.symm_apply_apply, Fintype.sum_prod_type, ← LinearMap.sum_apply, ← eq]
  have sum i := (Polynomial.aeval_eq_sum_range' (few i) ((p.Λ j).app (a + g)).hom).trans (sum_range _)
  refine (sum_congr rfl fun i _ => LinearMap.congr_fun (sum !i).symm _).trans ?_
  exact Fintype.sum_eq_single j fun i n => by rw [Bool.not_eq_eq_eq_not.2 (Bool.eq_not_of_ne n), p.root]; rfl

end Pairs
end FormsAsCovers.Summit.Transport.Seeds
