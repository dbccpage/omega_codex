import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LatticeQuotients
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.RankFunctionImages
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.CurvesOnSites

noncomputable section

namespace SteinbergRankThree.Bundles.Tests.Lattices

open GaussianFoundations Maass RankTwoForms Curves CategoryTheory Filter Topology
open DeFinettiTheory (toMap Images)
open Curve (sites)

section

variable {N : ℕ → Lin} [∀ n, Ranked (N n)] {X Y Z W : ∀ n, (N n).Sub Unit}

def Within (X Y : ∀ n, (N n).Sub Unit) : Prop := Tendsto (fun n => exc (X n) (Y n)) atTop (𝓝 0)

theorem Within.of_le (l : X ≤ Y) : Within X Y := by simp [Within, excess_eq_zero₂.2 (l _)]

theorem Within.add {A B : ∀ n, (N n).Sub Unit} (h : Within X Y) (k : Within Z W) (l : ∀ n, exc (A n) (B n) ≤ exc (X n) (Y n) + exc (Z n) (W n)) :
    Within A B := squeeze_zero (by simp) l (by simpa using Tendsto.add h k)

theorem Within.trans (h : Within X Y) (k : Within Y Z) : Within X Z := h.add k fun _ => excess_triangle₄ ..

end

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {M : Weights} {V : Type} [AddCommGroup V] [Module (UnitBallSubring₆ K) V] {e : ℕ} {𝒯 : Tests K}
  {I : Finset (Curve 𝒯.B)} {S : Set Site} {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {ρ : State M (UnitBallSubring₆ K) e} {L : 𝒯.Lattices I S φ ρ} {a b : Bop K}
  {X Y T : L.Obj} {c d : ℕ}

theorem Obj.exists_maps (o : a.On S) (l : (Bop.val a).image X.P ≤ Y.P) : ∃ c, X.Maps Y (pow K c * a) :=
  (L.le X.of Y.of o l).imp fun c h => ⟨(on_pow c).mul o, fun d x m => h d ⟨x, m, by rw [L.κ_mul (on_pow c) o, κ_pow]⟩⟩

theorem Obj.exists_pow (l : X.P ≤ Y.P) : ∃ c, X.Maps Y (pow K c) := by simpa using Obj.exists_maps (a := 1) (X := X) (Y := Y) (by simp) (by simpa)

variable (T) in
structure Ambient where
  eq : T.P = I.inf 𝒯.V
  pos : 0 < 𝒯.ν I T.P
  E (n : ℕ) : Images ρ.toRank (T.layer (n + 1)).Q
    (.range (Sum.elim (fun X : L.Obj => (X.layer (n + 1)).Q) fun p : L.Obj × L.Obj => (p.1.layer (n + 1)).Q.prod (p.2.layer (n + 1)).Q))

namespace Ambient

variable (A : Ambient T)

def op (h : T.Maps T a) (n) : Laurent.Op (A.E n).N := (A.E n).op (h.hom _)

def im (h : X.Maps T a) (n) : (A.E n).N.Sub Unit := (A.E n).im (h.hom _)

theorem im_congr (h : X.Maps T a) (k : X.Maps T b) (e : a = b) : A.im h = A.im k := by subst e; rfl

theorem image_im (h : T.Maps T a) (k : X.Maps T b) (n) : (toMap (A.op h n)).image (A.im k n) = A.im (h.mul k) n := by
  rw [im, im, h.hom_mul k]; exact ((A.E n).im_comp _ _ ⟨.inl X, rfl⟩).symm

theorem im_le {r} (h : Y.Maps T a) (k : X.Maps Y b) (l : X.Maps T r) (q : a * b = r) : A.im l ≤ A.im h := fun n => by
  subst q; rw [im, h.hom_mul k]; exact (A.E n).comp_le _ _ ⟨.inl X, rfl⟩ ⟨.inl Y, rfl⟩

theorem rk_im (h : X.Maps T a) (n) : rk (A.im h n) = ρ.rk (h.hom (n + 1)) / ((n + 1 : ℕ) * 𝒯.ν I T.P) := by
  rw [im, (A.E n).rk_im (h.hom _) ⟨.inl X, rfl⟩, Obj.Layer.size]

theorem rk_pow (c) : Tendsto (fun n => rk (A.im (T.maps_pow c) n)) atTop (𝓝 1) := by
  simp only [rk_im]
  refine (tendsto_add_atTop_iff_nat (f := fun n => ρ.rk ((T.maps_pow c).hom n) / (n * 𝒯.ν I T.P)) 1).2 ((tendsto_add_atTop_iff_nat c).1 ?_)
  simpa only [Obj.rk_pow, mul_div_mul_right _ _ A.pos.ne', Nat.cast_add] using tendsto_natCast_div_add_atTop (c : ℝ)

theorem rk_ker (c) : Tendsto (fun n => rk (toMap (A.op (T.maps_pow c) n)).ker) atTop (𝓝 0) := by
  refine squeeze_zero (by simp) (fun n => ?_) (by simpa using (A.rk_pow c).const_sub 1)
  have := rk_mono ((A.image_im (T.maps_pow c) (Obj.maps_one le_rfl) n).ge.trans (Lin.Map.image_mono _ le_top))
  rw [A.im_congr _ (T.maps_pow c) (mul_one _)] at this
  linarith [(toMap (A.op (T.maps_pow c) n)).rk_ker_add_range.trans (show _ = 1 by simp)]

theorem within_pow (h : X.Maps T a) (c) : Within (A.im h) (A.im ((T.maps_pow c).mul h)) := by
  refine squeeze_zero (by simp) (fun n => ?_) (A.rk_ker c)
  rw [excess_of_ge₂ (A.im_le h (X.maps_pow c) _ (pow_comm c a).symm n), ← A.image_im (T.maps_pow c) h, sub_le_iff_le_add,
    ← (toMap (A.op (T.maps_pow c) n)).rk_exact (A.im h n)]
  grw [inf_le_right]

theorem within (x : X.Maps T (pow K c)) (y : Y.Maps T (pow K d)) (h : T.Maps T a) (l : (Bop.val a).image X.P ≤ Y.P) :
    Within (A.im (h.mul x)) (A.im y) := by
  obtain ⟨k, m⟩ := Obj.exists_maps h.1 l
  exact (A.within_pow _ (d + k)).trans (.of_le (A.im_le y (m.mul (X.maps_pow c)) _ (by simp only [pow, pow_add, mul_assoc])))

theorem mono (x : X.Maps T (pow K c)) (y : Y.Maps T (pow K d)) (l : X.P ≤ Y.P) : Within (A.im x) (A.im y) :=
  A.im_congr _ x (one_mul _) ▸ A.within x y (Obj.maps_one le_rfl) (by simpa)

theorem mono' (x : X.Maps T (pow K c * 1)) (y : Y.Maps T (pow K d)) (l : X.P ≤ Y.P) : Within (A.im x) (A.im y) := by
  rw [A.im_congr x (mul_one (pow K c) ▸ x) (mul_one _)]; exact A.mono _ y l

theorem tendsto_rk (m : 𝒯.Mem I X.P) (o : On (sites I ∪ S) X.P) (x : X.Maps T (pow K c)) :
    Tendsto (fun n => rk (A.im x n)) atTop (𝓝 (𝒯.ν I X.P / 𝒯.ν I T.P)) := by
  obtain ⟨P, -, -, -, Q, p, -, -, -, q, -, -, le, sat⟩ := L.pair m o o
  let Y : L.Obj := ⟨_, P, p⟩; let U : L.Obj := ⟨_, Q, q⟩
  have y : Y.Maps U 1 := Obj.maps_one le
  obtain ⟨d, u⟩ := Obj.exists_pow (X := U) (Y := T) A.eq.ge
  obtain ⟨k, t⟩ := Obj.exists_pow (X := T) (Y := U) A.eq.le
  have w : Within (A.im (u.mul y)) (A.im x) := A.mono' _ x le_rfl
  have pos := A.pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (((((A.rk_pow (d + k)).const_add (𝒯.ν I X.P / 𝒯.ν I T.P)).sub_const 1).sub w).trans_eq (by simp))
    tendsto_const_nhds (fun n => ?_) fun n => ?_
  · grw [sub_le_iff_le_add, ← rk_le_rk_add_excess, A.im_le u t _ (pow_add ..).symm n]
    rw [rk_im, rk_im, u.hom_mul y]
    have := ρ.nullity (Obj.Layer.good _) (Obj.Layer.good _) (Obj.Layer.good _) (y.hom (n + 1)) (u.hom _)
    rw [Obj.rk_saturated y fun d x h => L.κ_pow _ ▸ sat d x h _, Obj.Layer.size, show U.P = T.P from A.eq.symm] at this
    field_simp; linarith
  · beta_reduce
    grw [rk_im, ρ.le_source (Obj.Layer.good _) (Obj.Layer.good _), Obj.Layer.size, mul_div_mul_left _ _ (by positivity)]

theorem sup {W Z : L.Obj} (i : W.A.obj = X.A.obj ⊓ Y.A.obj) (s : Z.A.obj = X.A.obj ⊔ Y.A.obj) (x : X.Maps Z 1) (y : Y.Maps Z 1) (z : Z.Maps T a) :
    A.im z ≤ A.im (z.mul x) ⊔ A.im (z.mul y) := fun n => by
  have := (A.E n).add_le (NefGradedModule.fst .. ≫ (z.mul x).hom _) (NefGradedModule.snd .. ≫ (z.mul y).hom _) ⟨.inr (X, Y), rfl⟩
  refine le_trans ?_ (this.trans (sup_le_sup ((A.E n).comp_le _ _ ⟨.inr (X, Y), rfl⟩ ⟨.inl X, rfl⟩) ((A.E n).comp_le _ _ ⟨.inr (X, Y), rfl⟩ ⟨.inl Y, rfl⟩)))
  rw [z.hom_mul x, z.hom_mul y, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp]
  refine (eq_of_le_of_rk_le ((A.E n).comp_le (P := .prod ..) (Q := (Z.layer _).Q) _ _ ⟨.inr (X, Y), rfl⟩ ⟨.inl Z, rfl⟩) ?_).ge
  rw [(A.E n).rk_im (P := (Z.layer _).Q) _ ⟨.inl Z, rfl⟩, (A.E n).rk_im (P := .prod ..) _ ⟨.inr (X, Y), rfl⟩]
  refine div_le_div_of_nonneg_right (le_of_add_le_add_right (le_trans ?_ (ρ.nullity (.prod (Obj.Layer.good _) (Obj.Layer.good _))
    (Obj.Layer.good _) (Obj.Layer.good _) ..))) (ρ.size_nonneg (Obj.Layer.good _))
  rw [(Obj.rk_sup i s x y _).1, Obj.Layer.size, add_comm]

theorem pair {W Z : L.Obj} {j k} (x : X.Maps T (pow K c)) (y : Y.Maps T (pow K d)) (w : W.Maps T (pow K j)) (z : Z.Maps T (pow K k)) (h : 𝒯.Pair I X.P Y.P)
    (p : On (sites I ∪ S) X.P) (o : On (sites I ∪ S) Y.P) (i : W.P = X.P ⊓ Y.P) (s : Z.P = X.P ⊔ Y.P) :
    Within (A.im x ⊓ A.im y) (A.im w) ∧ Within (A.im z) (A.im x ⊔ A.im y) := by
  obtain ⟨X', Y', W', Z', a, b, f, g, m, n⟩ : ∃ X' Y' W' Z' : L.Obj, X'.P = X.P ∧ Y'.P = Y.P ∧ W.P = W'.P ∧ Z.P = Z'.P ∧
      W'.A.obj = X'.A.obj ⊓ Y'.A.obj ∧ Z'.A.obj = X'.A.obj ⊔ Y'.A.obj := by
    obtain ⟨_, _, _, _, -, a, b, w, z, -, m, n, -⟩ := L.pair h p o
    exact ⟨⟨_, _, a⟩, ⟨_, _, b⟩, ⟨_, _, w⟩, ⟨_, _, z⟩, rfl, rfl, i, s, m, n⟩
  have u : X'.Maps Z' 1 := Obj.maps_one (le_sup_left.trans n.ge)
  have v : Y'.Maps Z' 1 := Obj.maps_one (le_sup_right.trans n.ge)
  obtain ⟨_, t⟩ := Obj.exists_pow (X := Z') (Y := T) (by rw [← g, s, A.eq]; exact 𝒯.le h.sup)
  have sup : Within (A.im z) (A.im x ⊔ A.im y) := ((A.mono z t g.le).trans (.of_le (A.sup m n u v t))).trans
    ((A.mono' (t.mul u) x a.le).add (A.mono' (t.mul v) y b.le) fun _ => by rw [Pi.sup_apply, Pi.sup_apply]; exact excess_sup_sup ..)
  have inf : Within (A.im w) (A.im x ⊓ A.im y) :=
    (A.mono w x (i.trans_le inf_le_left)).add (A.mono w y (i.trans_le inf_le_right)) fun _ => by rw [Pi.inf_apply]; exact excess_inf_le₂ ..
  have ν := (Obj.rk_sup m n u v 1).2
  rw [a, b, ← f, ← g] at ν
  have := (((((A.tendsto_rk h.left p x).add (A.tendsto_rk h.right o y)).sub (A.tendsto_rk (i ▸ h.inf) (i ▸ (On _).inf p o) w)).sub
    (A.tendsto_rk (s ▸ h.sup) (s ▸ (On _).sup p o) z)).add sup).add inf
  refine ⟨squeeze_zero (by simp) (fun n => ?_) (this.trans_eq (congrArg _ (by linear_combination ν / 𝒯.ν I T.P))), sup⟩
  simp only [Pi.sup_apply, Pi.inf_apply]
  linarith [excess_swap₂ (A.im w n) (A.im x n ⊓ A.im y n), rk_sup_add_inf (A.im x n) (A.im y n), rk_le_rk_add_excess (A.im z n) (A.im x n ⊔ A.im y n)]

end Ambient

open Classical in
theorem model (L : 𝒯.Lattices I S φ ρ) (apart : Curve.Apart I) : Nonempty (𝒯.Model I S) := by
  obtain ⟨T, t, inv⟩ := L.exists_of (𝒯.frames apart) (On.inl (𝒯.on_V I)) le_rfl
  let T : L.Obj := ⟨_, T, t⟩
  have int {a : Bop K} (h : a.IntOn S) : T.Maps T a := ⟨h.2, fun d x m => inv a h d ⟨x, m, rfl⟩⟩
  have A : Ambient T := ⟨rfl, 𝒯.pos apart, fun n => Nonempty.some <| DeFinettiTheory.exists_images ρ.toRank
    (by rintro (_ | _); exacts [Obj.Layer.good _, .prod (Obj.Layer.good _) (Obj.Layer.good _)]) (Obj.Layer.good _)
    (by rw [Obj.Layer.size]; exact mul_pos (by positivity) (𝒯.pos apart))⟩
  choose B of _ using fun {P} m (o : On (sites I ∪ S) P) => L.exists_of (U := ∅) m (by simpa using o) (by simp)
  choose c x using fun P m o => Obj.exists_pow (X := ⟨P, _, of m o⟩) (Y := T) (𝒯.le m)
  obtain ⟨κ, k⟩ : ∃ κ : Bop K → _, ∀ {a} h, κ a = A.op (@int a h) := ⟨fun a => if h : _ then A.op (@int a h) else 0, fun h => dite_eq_left h⟩
  have kill {X : L.Obj} {a} (h : X.Maps T a) (z : (Bop.val a).image X.P = ⊥) (n) : A.im h n = ⊥ := by
    rw [← rk_eq_zero, A.rk_im, show h.hom (n + 1) = 0 from Obj.hom_ext fun d x => ?_, ρ.rk_zero (Obj.Layer.good _) (Obj.Layer.good _), zero_div]
    rw [h.hom_apply]; exact (Obj.Layer.ker ..).2 ⟨0, zero_mem _, (map_zero _).trans (Eq.symm ((L.kill X.of h.1 z d).le ⟨x, x.2, rfl⟩))⟩
  obtain ⟨Ψ, bot, q⟩ : ∃ Ψ : K.Sub Unit → _, Ψ ⊥ = ⊥ ∧ ∀ {P} m o, Ψ P = A.im (x P m o) :=
    ⟨fun P => if h : _ ∧ _ then A.im (x P h.1 h.2) else ⊥, dite_eq_right_iff.2 fun _ => funext (kill _ (by simp)), fun m o => dite_eq_left (And.intro m o)⟩
  have z (j) : (pow K j).IntOn S := (Picard.uniformiser K S ^ j).2
  have r {P} (m o) : Tendsto (fun n => rk (Ψ P n)) atTop (𝓝 (𝒯.ν I P / 𝒯.ν I T.P)) := q m o ▸ A.tendsto_rk m o (x P m o)
  have mul {a b} (h : a.IntOn S) (i : b.IntOn S) : κ (a * b) = κ a * κ b := by
    rw [k h, k i, k (mul_mem (s := Picard.integers K S) h i)]
    exact funext fun n => (congrArg _ ((int h).hom_mul (int i))).trans ((A.E n).op.map_mul ..)
  refine ⟨_, κ, ?_, fun {a b} h i => ?_, mul, fun n => ⟨n + 1, ?_⟩, ?_, Ψ, congrFun bot, r, fun {P Q} h p o => ?_, fun {P Q a} m m' p o h l => ?_,
    fun {P U} m o u => ?_⟩
  · rw [k (Picard.integers K S).one_mem]; exact funext fun n => (congrArg _ (Obj.hom_ext (v := 𝟙 _) (Obj.hom_one _))).trans (A.E n).op.map_one
  · rw [k h, k i, k (add_mem (s := Picard.integers K S) h i)]
    refine funext fun n => .trans (congrArg _ (Obj.hom_ext (v := (int h).hom _ + (int i).hom _) fun _ _ => ?_)) ((A.E n).op.map_add ..)
    simp only [NefGradedModule.add_app, LinearMap.add_apply, Obj.Maps.hom_apply, ← map_add, L.κ_add h.2 i.2]; rfl
  · have (j : ℕ) : κ (Bop.power K 1) ^ (j + 1) = κ (pow K (j + 1)) := by
      induction j with
      | zero => simp [pow]
      | succ j h => rw [pow_succ, h, ← mul (b := Bop.power K 1) (z _) (Picard.uniformiser K S).2, ← pow_succ]
    rw [← Pi.pow_apply, this, k (z _)]
    exact (congrArg _ (Obj.hom_ext (v := 0) fun d x => (Obj.Maps.hom_apply ..).trans ((Obj.Layer.ker ..).2 ⟨x, x.2, rfl⟩))).trans (A.E n).op.map_zero
  · rw [← pow_one (Bop.power K 1).1, k (z 1)]; convert A.rk_ker 1 using 3; ext; simp [Laurent.unit_fun_eq]
  · rw [q h.sup ((On _).sup p o), q h.inf ((On _).inf p o), q h.left p, q h.right o]
    exact A.pair (x P h.left p) (x Q h.right o) (x _ h.inf _) (x _ h.sup _) h p o rfl rfl
  · simp only [k h, q m p, A.image_im]
    obtain rfl | m' := m'
    · refine Within.of_le fun n => (kill _ ?_ n).trans_le bot_le
      rw [← pow_comm, map_mul, Lin.Map.mul_eq_comp, Lin.Map.image_comp, le_bot_iff.1 l, Lin.Map.image_bot]
    · rw [q m' o]; exact A.within (x P m p) (x Q m' o) (int h) l
  · have p := On.mono o (Set.union_subset_union_right _ Set.sdiff_subset)
    obtain ⟨Y, of, st⟩ := L.exists_of m o u
    obtain ⟨d, y⟩ := Obj.exists_pow (X := ⟨P, Y, of⟩) (Y := T) (𝒯.le m)
    refine ⟨A.im y, by simpa [dist_eq_excess_add_excess, q m p] using Tendsto.add (A.mono y (x P m p) le_rfl) (A.mono (x P m p) y le_rfl), fun n a h => ?_⟩
    rw [DeFinettiTheory.stable_iff, k ⟨h.1, h.2.mono u⟩, A.image_im]
    exact A.im_le (b := a) y ⟨h.2.mono u, fun d x i => st a h d ⟨x, i, rfl⟩⟩ _ (pow_comm ..) n

end SteinbergRankThree.Bundles.Tests.Lattices
