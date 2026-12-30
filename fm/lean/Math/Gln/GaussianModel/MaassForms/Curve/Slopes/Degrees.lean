import Gln.GaussianModel.MaassForms.Curve.Slopes.Divisors
import Gln.GaussianModel.MaassForms.Curve.Slopes.Additivity
import Gln.GaussianModel.MaassForms.Curve.Slopes.Twist
import Gln.GaussianModel.Foundations.Slopes.Degree

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {E : ι → Divisor G P} {A : Divisor G P} {X : Ω.Sub ι}

theorem exists_volume (D : ι → (divisors v.toGround).group) : ∃ f : Ω.Sub ι → ℝ, Continuous f ∧ ∀ (A) (E : ι → _), v.Div A → (∀ i, v.Div (E i)) →
    (∀ i, D i = toDiv _ A - toDiv _ (E i)) → ∀ X, v.Subbundle₃ X → f X = A.mass * rk X - v.htm (twist E) X + v.ht X := by
  obtain ⟨B, F, b, d, rfl⟩ := exists_common D
  obtain ⟨f, c, e⟩ := exists_continuous d
  refine ⟨fun X => B.mass * rk X - f X, by fun_prop, fun A E a d' h X x => ?_⟩
  have := markedHeight_twist_add d' b x
  rw [funext fun i => toDiv_inj (b.add (d' i)) (a.add (d i)) (by rw [map_add, map_add]; exact sub_eq_sub_iff_add_eq_add.1 (h i))] at this
  linarith [markedHeight_twist_add d a x, e X x]

def volume (D : ι → (divisors v.toGround).group) : Ω.Sub ι → ℝ := (exists_volume v D).choose

@[fun_prop] theorem continuous_volume (D : ι → (divisors v.toGround).group) : Continuous (volume v D) := (exists_volume v D).choose_spec.1

variable {v}

theorem volume_eq {D : ι → (divisors v.toGround).group} (a : v.Div A) (d : ∀ i, v.Div (E i)) (h : ∀ i, D i = toDiv _ A - toDiv _ (E i)) (x : v.Subbundle₃ X) :
    volume v D X = A.mass * rk X - v.htm (twist E) X + v.ht X := (exists_volume v D).choose_spec.2 A E a d h X x

theorem isProd_twist (E : ι → Divisor G P) (F : κ → Divisor G P) : IsProd (Ω := Ω) (twist E) (twist F) (twist fun p => E p.1 + F p.2) := by
  classical
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ⟨_, .inr ⟨i, rfl⟩, _, .inr ⟨j, rfl⟩, Prod.ext rfl (le_antisymm (fun x h => ?_) (sup_le (fun x h => ?_) fun x h => ?_))⟩
  · refine mem_sup.2 ⟨fun p => if p.1 = i then 0 else x p, by simp [funext_iff], fun p => if p.1 = i then x p else 0, ?_, ?_⟩
    · simpa [funext_iff] using h
    · ext p; by_cases e : p.1 = i <;> simp [e]
  · simpa using mem_left.1 h j
  · simpa using mem_right.1 h i

variable (top : v.field = ⊤)
include top

theorem dense_bundle : Dense {X : Ω.Sub ι | v.Subbundle₃ X} := fun _ => Metric.mem_closure_iff.2 fun _ => v.exists_subbundle_dist_lt₃ (top ▸ trivial)

theorem eq_of_eq_on_bundle {f g : Ω.Sub ι → ℝ} (h : ∀ X, v.Subbundle₃ X → f X = g X) (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) :
    ∀ X, f X = g X := congrFun (c.ext_on (dense_bundle top) c' h)

@[instance_reducible] def degrees : Degrees Ω where
  divisors := divisors v.toGround
  Bdl := v.Subbundle₃
  ht := v.ht
  vol := volume v
  dense := dense_bundle top
  closed := v.isClosed_ht_le
  ht_nonneg := v.ht_nonneg
  ht_top := (v.const_iff.1 v.const.top).2
  ht_prod := v.ht_prod
  continuous_vol := continuous_volume v
  vol_zero := eq_of_eq_on_bundle top fun X x => by rw [volume_eq v.div_zero (fun _ => v.div_zero) (fun _ => (sub_self _).symm) x, markedHeight_twist_zero x]; simp
  vol_bot D := by
    obtain ⟨A, E, a, d, rfl⟩ := exists_common D
    rw [volume_eq a d (fun _ => rfl) v.Subbundle₃.bot, markedHeight_bot (marking_twist d), (v.const_iff.1 v.const.bot).2, rk_bot]; ring
  vol_add D F := eq_of_eq_on_bundle top fun X x => by
    obtain ⟨A, E, a, d, rfl⟩ := exists_common D
    obtain ⟨B, F, b, f, rfl⟩ := exists_toDiv F
    rw [volume_eq a d (fun _ => rfl) x, volume_eq (a.add b) (fun i => f.add (d i)) (fun _ => by simp only [map_add]; abel) x, markedHeight_twist_add d f x, map_sub,
      degree_toDiv b, degree_toDiv f, Divisor.mass_add]; ring
  vol_prod D D' X Y := by
    obtain ⟨A, E, a, d, e⟩ := exists_common (Sum.elim D D')
    revert X; refine eq_of_eq_on_bundle top fun X x => ?_
    revert Y; refine eq_of_eq_on_bundle top fun Y y => ?_
    have := markedHeight_twist_prod (E := E ∘ .inl) (E' := E ∘ .inr) (fun _ => d _) (fun _ => d _) x y
    rw [Sum.elim_comp_inl_inr] at this
    rw [volume_eq a d (congrFun e) (v.Subbundle₃.prod x y), volume_eq (D := D) (E := E ∘ .inl) a (fun _ => d _) (fun i => congrFun e (.inl i)) x,
      volume_eq (D := D') (E := E ∘ .inr) a (fun _ => d _) (fun i => congrFun e (.inr i)) y, this, v.ht_prod x y, rk_prod]; ring
  vol_diagonal D D' := by
    obtain ⟨A, E, a, d, e⟩ := exists_common (Sum.elim (fun _ : Unit => D) fun _ : Unit => D')
    have r := rk_diagonal_inf (Ω := Ω) ⊤
    rw [inf_top_eq, Lin.Sub.comap_top, rk_top, Nat.card_unique, Nat.cast_one] at r
    rw [volume_eq a d (congrFun e) (by in_class), markedHeight_twist_diagonal d, (v.const_iff.1 (by in_class)).2, r, show D = _ from congrFun e (.inl ()),
      show D' = _ from congrFun e (.inr ()), sub_inf_sub, map_sub, degree_toDiv a, degree_toDiv (isDiv_sup (d _) (d _))]; ring
  exact {ι κ _ _ f D D' X} i x := by
    classical
    obtain ⟨A, E, a, d, e⟩ := exists_common (Sum.elim D D')
    have l (i) : D i = _ := congrFun e (.inl i)
    have r (i) : D' i = _ := congrFun e (.inr i)
    rw [volume_eq a (fun _ => d _) l x, volume_eq a (fun _ => d _) l (by in_class), volume_eq a (fun _ => d _) r (by in_class), ← rk_exact f X]
    have := markedHeight_twist_ker_add_map_le (f := f) (fun i => d (.inl i)) (fun i => d (.inr i)) x fun k j m => le_of_sub_le (A := A) (d _) (d _) <| by
      rw [← l, ← r]; by_contra n
      exact Finsupp.mem_support_iff.1 m (by simpa [Mat.app] using i k (Pi.single j 1) fun j' h => Pi.single_eq_of_ne (by rintro rfl; exact n h) _)
    linarith

theorem height_twist_top [Fintype ι] (d : ∀ i, v.Div (E i)) : v.htm (twist E) ⊤ = ∑ i, (E i).mass := by
  have : volume v _ ⊤ = ∑ i, (divisors v.toGround).degree (toDiv _ 0 - toDiv _ (E i)) := let _ := degrees top; vol_top (L := Ω) _
  rw [volume_eq v.div_zero d (fun _ => rfl) v.Subbundle₃.top, (v.const_iff.1 v.const.top).2] at this
  simpa [degree_toDiv (d _)] using this

variable [IsRich Ω]

theorem exists_product (D : ι → (divisors v.toGround).group) (D' : κ → (divisors v.toGround).group) (S : Set Site) :
    ∃ (a b : ℝ) (M N L : _) (k : v.IsMarking M) (n : v.IsMarking N) (l : v.IsMarking L),
      (∀ X, v.Subbundle₃ X → volume v D X - v.ht X = a * rk X - v.htm M X) ∧ (∀ Y, v.Subbundle₃ Y → volume v D' Y - v.ht Y = b * rk Y - v.htm N Y) ∧
      (∀ Z, v.Subbundle₃ Z → volume v (fun p : ι × κ => D p.1 + D' p.2) Z - v.ht Z = (a + b) * rk Z - v.htm L Z) ∧
      HarderNarasimhanLattice.Product (marked k) (marked n) (marked l) (fun X => v.Subbundle₃ X ∧ On S X) (fun Y => v.Subbundle₃ Y ∧ On Sᶜ Y) fun X Y => X.tens Y := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨A, E, a, d, rfl⟩ := exists_common D
  obtain ⟨B, F, b, f, rfl⟩ := exists_common D'
  have s (p : ι × κ) := (d p.1).add (f p.2)
  refine ⟨_, _, _, _, _, marking_twist d, marking_twist f, marking_twist s, fun _ x => sub_eq_of_eq_add (volume_eq a d (fun _ => rfl) x),
    fun _ y => sub_eq_of_eq_add (volume_eq b f (fun _ => rfl) y), fun _ z => ?_, product _ _ _ (isProd_twist E F) on_twist on_twist ?_⟩
  · rw [volume_eq (a.add b) s (fun _ => by simp only [map_add]; abel) z]; simp
  · simp [height_twist_top top d, height_twist_top top f, height_twist_top top s, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]

@[instance_reducible] def world : World Ω where
  toTensor := ‹_›
  toComplete := ‹_›
  toDegrees := degrees top
  bdl_perm g _ := (v.subbundle_perm g).2
  ht_perm g X _ := v.ht_perm g X
  vol_perm g D := show ∀ X, volume v D (perm g X) = volume v D X from eq_of_eq_on_bundle top (c := (continuous_volume v D).comp (perm g).continuous)
      (c' := continuous_volume v D) fun X x => by
    obtain ⟨A, E, a, d, e⟩ := exists_common (F := v.toGround) D
    exact (volume_eq a d (congrFun e) ((v.subbundle_perm g).2 x)).trans <|
      .trans (by simp [markedHeight_perm (S := ∅) on_twist]) (volume_eq a d (congrFun e) x).symm
  exists_packing ι _ _ := (v.rich.packings ι).imp fun _ h => ⟨h.1, v.const_iff.1 h.2⟩
  deg_tens D D' S X Y o o' x y := by
    obtain ⟨a, b, M, N, L, k, n, l, e₁, e₂, e₃, p⟩ := exists_product top D D' S
    obtain ⟨z, r, e⟩ := p.apply ⟨x, o⟩ ⟨y, o'⟩
    refine (e₃ _ z).trans (.trans ?_ congr(rk Y * $(e₁ X x) + rk X * $(e₂ Y y)).symm)
    rw [r]; linarith
  slopes_tens {ι κ _ _} D D' S X' X Y' Y oX' oX oY' oY x' x y' y lX lY := by
    let _ := degrees top
    obtain ⟨a, b, M, N, L, k, n, l, e₁, e₂, e₃, p⟩ := exists_product top D D' S
    replace e₁ (X) (x : v.Subbundle₃ X) : deg (L := Ω) D X = _ := e₁ X x
    replace e₂ (X) (x : v.Subbundle₃ X) : deg (L := Ω) D' X = _ := e₂ X x
    replace e₃ (X) (x : v.Subbundle₃ X) : deg (L := Ω) (fun p : ι × κ => D p.1 + D' p.2) X = _ := e₃ X x
    have h : HarderNarasimhanLattice.Pair (fun X => v.Subbundle₃ X ∧ On S X) X' X := ⟨⟨x', oX'⟩, ⟨x, oX⟩, lX⟩
    have h' : HarderNarasimhanLattice.Pair (fun Y => v.Subbundle₃ Y ∧ On Sᶜ Y) Y' Y := ⟨⟨y', oY'⟩, ⟨y, oY⟩, lY⟩
    have q := e₃ _ (p.pair h h').1
    refine ⟨?_, fun s t hs ht Z z lo hi => ?_⟩
    · have r := rk_sup_add_inf (X'.tens Y) (X.tens Y')
      rw [tens_inf_tens, inf_eq_left.2 lX, inf_eq_right.2 lY] at r
      linear_combination q - e₃ _ (v.Subbundle₃.tens x' y) - e₃ _ (v.Subbundle₃.tens x y') + e₃ _ (v.Subbundle₃.tens x' y') + p.degree h h' + (a + b) * r
    have := p.le (s - a) (t - b) h h' (fun V w lo hi => by linarith [hs V w lo hi, e₁ V w, e₁ X' x'])
      (fun V w lo hi => by linarith [ht V w lo hi, e₂ V w, e₂ Y' y']) Z z lo hi
    linarith [e₃ Z z]

end Maass.Slopes
