import Gln.GaussianModel.SteinbergForms.Lifting.Sections.GluingFunctionals

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Sector Obj Real Finset Preadditive
open SteinbergRankThree.Bundles.Curves (Rank)

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {J : Type} {S : Sector D r} {A : Levels J r} {s t θ : ℝ} {E F K P Q : S.Obj A}

theorem mass_le_proj [IsTriangulated D] {σ : Stability D} {X : D} (h : σ.Between s t X) (l : θ - 1 ≤ s := by angles) (l' : t ≤ θ + 1 := by angles) :
    σ.mass X ≤ 2 * σ.proj θ X := by
  linarith [cos_pi_div_three ▸ σ.mass_mul_cos_le' (θ := θ) (w := π / 3) h.mono (by positivity) (by angles)]

theorem Sector.Obj.exists_sum (e : E.Within s t) (f : F.Within s t) (l : t ≤ s + 3 := by angles) : ∃ b : BinaryBicone E F, IsShort b.inl b.snd := by
  let G : S.Obj A :=
    { obj γ := E.obj γ ⊞ F.obj γ
      narrow := .of (fun γ => (e.2 γ).biprod (f.2 γ)) fun γ => (e.1 γ).biprod (f.1 γ)
      act α β a := biprod.map (E.act α β a) (F.act α β a)
      up α β a := biprod.desc (E.up α β a ≫ S.τ.map biprod.inl) (F.up α β a ≫ S.τ.map biprod.inr)
      up_x _ _ := by ext <;> simp [Obj.up_x, ← S.comp_x]
      act_x i m := by ext <;> simp [← Obj.act_x _ i m, ← S.comp_x]
      rel a b c d e := by ext <;> simp [comp_sum, ← Functor.map_comp] <;> simp [reassoc_of% Obj.rel _ a b c d e, Preadditive.sum_comp] }
  exact ⟨{ pt := G, fst := ⟨fun _ => biprod.fst, by simp [G], fun _ => by dsimp [G]; ext <;> simp [← Functor.map_comp]⟩
           snd := ⟨fun _ => biprod.snd, by simp [G], fun _ => by dsimp [G]; ext <;> simp [← Functor.map_comp]⟩
           inl := ⟨fun _ => biprod.inl, by simp [G], by simp [G]⟩, inr := ⟨fun _ => biprod.inr, by simp [G], by simp [G]⟩ }, fun _ => .biprod ..⟩

variable [IsTriangulated D]

namespace Inner

variable (ϖ : A.scalars) (ν : S.Obj A → ℝ)

structure Good (E : S.Obj A) : Prop where
  within : E.Within (-(1 / 10)) (1 / 10)
  torsion : Torsion ϖ E

def innerRankBoundsCost (u : E ⟶ F) : Set ℝ := ν '' {X | Good ϖ X ∧ ∃ (f : E ⟶ X) (g : X ⟶ F), f ≫ g = u}

def rk (u : E ⟶ F) : ℝ := sInf (innerRankBoundsCost ϖ ν u)

structure Positive : Prop where
  adds : Adds ν (Torsion ϖ) (-(1 / 10)) (1 / 10)
  nonneg {E : S.Obj A} : Good ϖ E → 0 ≤ ν E

variable {ϖ ν} {x y : ℝ}

theorem nonempty (e : Good ϖ E) (u : E ⟶ F) : (innerRankBoundsCost ϖ ν u).Nonempty := ⟨_, E, ⟨e, 𝟙 _, u, by simp⟩, rfl⟩

theorem le_rk {u : E ⟶ F} (n : (innerRankBoundsCost ϖ ν u).Nonempty) (h : ∀ X (f : E ⟶ X) g, Good ϖ X → f ≫ g = u → x ≤ ν X) : x ≤ rk ϖ ν u :=
  le_csInf n (Set.forall_mem_image.2 fun X ⟨k, f, g, e⟩ => h X f g k e)

namespace Positive

variable (h : Positive ϖ ν)
include h

theorem bdd (u : E ⟶ F) : BddBelow (innerRankBoundsCost ϖ ν u) := ⟨0, Set.forall_mem_image.2 fun _ k => h.nonneg k.1⟩

theorem rk_le {u : E ⟶ F} (k : Good ϖ P) (f : E ⟶ P) (g) (e : f ≫ g = u := by simp) : rk ϖ ν u ≤ ν P := csInf_le (h.bdd u) ⟨P, ⟨k, f, g, e⟩, rfl⟩

theorem add_mem {u v : E ⟶ F} : x ∈ innerRankBoundsCost ϖ ν u → y ∈ innerRankBoundsCost ϖ ν v → x + y ∈ innerRankBoundsCost ϖ ν (u + v) := by
  rintro ⟨X, ⟨⟨x, m, a⟩, f, g, rfl⟩, rfl⟩ ⟨Y, ⟨⟨y, n, b⟩, f', g', rfl⟩, rfl⟩
  obtain ⟨B, c⟩ := exists_sum x y
  have : Torsion ϖ B.pt := ⟨m + n, by
    obtain ⟨w, e⟩ := c.lift ((c.within x y).fits y) _ ((c.scalar_right (x.fits y)).1 b)
    rw [pow_add, scalar_mul, ← e, Category.assoc, ← scalar_comp, a]; simp⟩
  exact ⟨B.pt, ⟨⟨c.within x y, this⟩, f ≫ B.inl + f' ≫ B.inr, B.fst ≫ g + B.snd ≫ g', by simp⟩, h.adds c x y this⟩

theorem cut (p : Good ϖ P) (e : Good ϖ E) (q : Good ϖ Q) (u : P ⟶ E) (v : E ⟶ Q) (z : u ≫ v = 0) :
    ∃ (K C : S.Obj A) (j : K ⟶ E) (p : E ⟶ C) (u' : _) (v' : _), Good ϖ K ∧ Good ϖ C ∧ u' ≫ j = u ∧ p ≫ v' = v ∧ j ≫ p = 0 ∧ ν E = ν K + ν C := by
  obtain ⟨X⟩ := nonempty_coker u p.1 e.1
  obtain ⟨u', a, -⟩ := X.exists_onto p.1
  obtain ⟨v', b⟩ := X.short.desc (X.left.fits q.1) v (X.kills v q.1 z)
  have t := X.short.torsion (X.left.fits X.right) e.2
  exact ⟨_, _, _, _, u', v', ⟨X.left, t.1⟩, ⟨X.right, t.2⟩, a, b, X.short.zero, h.adds X.short X.left X.right e.2⟩

abbrev rank : Rank (Good (S := S) ϖ) where
  rk := rk ϖ ν
  rk_zero {P Q} p _ := (le_rk (nonempty p _) fun _ _ _ k _ => h.nonneg k).antisymm' <| by
    obtain ⟨Z, _, c, z⟩ := exists_cone (s := -(1 / 10)) (𝟙 P) p.1 fun _ _ _ c => .zero (c.isIso_left.1 (IsIso.id _))
    linarith [h.adds c p.1 z p.2, h.rk_le (u := (0 : P ⟶ Q)) ⟨z, (c.torsion (p.1.fits z) p.2).2⟩ 0 0]
  comp_le_left p _ _ u v := le_rk (nonempty p u) fun _ f g k e => h.rk_le k f (g ≫ v) (by simp [← e])
  comp_le_right _ q _ u v := le_rk (nonempty q v) fun _ f g k e => h.rk_le k (u ≫ f) g (by simp [← e])
  add_le p _ u v := (csInf_le_csInf (h.bdd _) ((nonempty p u).add (nonempty p v)) (Set.add_subset_iff.2 fun _ a _ => h.add_mem a)).trans
    (csInf_add (nonempty p u) (h.bdd u) (nonempty p v) (h.bdd v)).le
  triangular {P P' _ _ b c} p p' _ q' sum _ u z := by
    refine le_rk ⟨_, (by simpa [-Category.id_comp] using (sum =≫ u).trans (Category.id_comp u) : _ = u) ▸
      h.add_mem ⟨P, ⟨p, b.fst, b.inl ≫ u, rfl⟩, rfl⟩ ⟨P', ⟨p', b.snd, b.inr ≫ u, rfl⟩, rfl⟩⟩ ?_
    rintro X f g x rfl
    obtain ⟨K, C, j, o, u', v', k, k', e, e', -, n⟩ := h.cut p x q' (b.inl ≫ f) (g ≫ c.snd) (by simpa using z)
    exact n ▸ add_le_add (h.rk_le k u' (j ≫ g ≫ c.fst) (by simp [reassoc_of% e])) (h.rk_le k' (b.inr ≫ f ≫ o) v' (by simp [e']))

theorem rk_comp {j : K ⟶ E} {v : E ⟶ Q} (c : IsShort j v) (p : Good ϖ P) (q : Good ϖ Q) (u : P ⟶ K) : rk ϖ ν u ≤ rk ϖ ν (u ≫ j) := by
  refine le_rk (nonempty p _) fun X f g x e => ?_
  obtain ⟨K', C, i, _, u', v', k, k', rfl, e', z, n⟩ := h.cut p x q f (g ≫ v) (by simp [reassoc_of% e, c.zero])
  obtain ⟨w, ew⟩ := c.lift (k.1.fits q.1) (i ≫ g) (by simp [← e', reassoc_of% z])
  linarith [h.nonneg k', h.rk_le (u := u) k u' w (c.left (p.1.fits q.1) (by simpa [ew] using e))]

end Positive
end Inner

namespace Levels.Sides
open Lifting.Inner

variable {Y : A.Sides} {G : Finset J} {M : ℝ} {a b : S.Obj A → ℝ}

def _root_.SteinbergForms.Lifting.Sector.Obj.proj (E : S.Obj A) (G : Finset J) (θ : ℝ) : ℝ := ∑ γ ∈ G, S.σ.proj θ (E.obj γ)

omit [IsTriangulated D] in
theorem _root_.SteinbergForms.Lifting.Sector.Obj.IsShort.proj {j : K ⟶ E} {p : E ⟶ Q} (c : IsShort j p) (G θ) : E.proj G θ = K.proj G θ + Q.proj G θ :=
  (sum_congr rfl fun γ _ => S.σ.proj_additive θ (c γ).isExt).trans sum_add_distrib

variable (pos : 0 ≤ M) (bound : ∀ E, |b E| ≤ M / 2 * ∑ γ ∈ G, S.σ.mass (E.obj γ))
include pos bound

theorem Glues.abs_le (h : Y.Glues b a (s - 1 / 5) (t + 1 / 100)) (θ) (w : E.Within s t) (tor : Torsion Y.ϖ E) (l : s + 1 / 100 ≤ t := by angles)
    (l₁ : θ - 4 / 5 ≤ s := by angles) (l₂ : t ≤ θ + 99 / 100 := by angles) : |a E| ≤ M * E.proj G θ := by
  have (u : ℝ) (one : |u| = 1) : 0 ≤ M * E.proj G θ - u * a E := by
    refine Y.nonneg (a := fun E => M * E.proj G θ - u * a E) l (by linarith) (fun _ _ _ _ _ c k q tor => ?_) (fun E p w tor on => ?_) w tor
    · simp only [c.proj, h.adds c k q tor]; ring
    · have : |a E| ≤ |b E| := by rw [h.eq w tor on]; split <;> simp
      grw [le_abs_self (u * a E), abs_mul, one, this, bound, sum_le_sum fun γ _ => mass_le_proj (θ := θ) ⟨w.1 γ, w.2 γ⟩, ← mul_sum, Obj.proj]
      linarith
  exact _root_.abs_le.2 ⟨by linarith [this (-1) (by simp)], by linarith [this 1 (by simp)]⟩

omit pos bound in
variable (Y G M b) in
structure Ranks (ρ : Rank (Good (S := S) Y.ϖ)) : Prop where
  size_le {E : S.Obj A} : Good Y.ϖ E → ρ.size E ≤ 2 * M * E.proj G (7 / 10)
  side {E : S.Obj A} {p} : Good Y.ϖ E → Y.On p E → ρ.size E = (if p then b E else 0) + M * E.proj G (7 / 10)
  exact {P K E Q : S.Obj A} (u : P ⟶ K) {j : K ⟶ E} {v : E ⟶ Q} {δ : J → ℝ} : IsShort j v → Good Y.ϖ P → Good Y.ϖ K → Good Y.ϖ E → Good Y.ϖ Q →
    (∀ γ ∈ G, ConeLE S.σ.mass (u.app γ) (δ γ)) → ρ.size P + ρ.size E + ρ.size Q - 2 * (ρ.rk (u ≫ j) + ρ.rk v) ≤ 18 * M * ∑ γ ∈ G, δ γ

theorem Null.exists_ranks (h : Y.Null b) : ∃ ρ, Y.Ranks G M b ρ := by
  obtain ⟨a, up⟩ := h.exists_glues (s := -(1 / 10) - 1 / 5) (t := 5 / 3 + 1 / 100) (by norm_num) (by norm_num)
  obtain ⟨a', down⟩ := h.exists_glues (s := -(3 / 2) - 1 / 5) (t := 1 / 10 + 1 / 100) (by norm_num) (by norm_num)
  have same {E} (e : Good Y.ϖ E) : a E = a' E := by
    have (u : ℝ) : 0 ≤ u * (a E - a' E) := Y.nonneg (a := fun E => u * (a E - a' E)) (by norm_num) (by norm_num)
      (fun _ _ _ _ _ c k q tor => by simp only [up.adds c k.mono q.mono tor, down.adds c k.mono q.mono tor]; ring)
      (fun E p w tor on => by simp [up.eq w.mono tor on, down.eq w.mono tor on]) e.1 e.2
    linarith [this 1, this (-1)]
  obtain ⟨ν, eq⟩ : ∃ ν : S.Obj A → ℝ, ∀ E, ν E = a E + M * E.proj G (7 / 10) := ⟨_, fun _ => rfl⟩
  have P : Positive Y.ϖ ν := ⟨fun _ _ _ _ _ c k q tor => by simp only [eq, c.proj, up.adds c k.mono q.mono tor]; ring,
    fun {E} e => by linarith [eq E, (abs_le.1 (up.abs_le pos bound (7 / 10) e.1.mono e.2)).1]⟩
  have image {E X F} (f : E ⟶ X) (g : X ⟶ F) (e : Good Y.ϖ E) (x : Good Y.ϖ X) (k : Good Y.ϖ F) {δ : J → ℝ}
      (small : ∀ γ ∈ G, ∃ (C : D) (q : _ ⟶ C), IsTri ((f ≫ g).app γ) q ∧ S.σ.rk (-(4 / 5)) C ≤ δ γ) :
      ν F ≤ ν X + 4 * (M * ∑ γ ∈ G, δ γ) ∧ ν X ≤ ν F + 8 * (M * ∑ γ ∈ G, δ γ) + 2 * (M * (X.proj G (7 / 10) - F.proj G (7 / 10))) := by
    obtain ⟨I⟩ := nonempty_coker (s := -(3 / 2)) g x.1 k.1.mono
    obtain ⟨w, ew, onto⟩ := I.exists_onto x.1
    have tor := I.short.torsion (I.left.fits I.right) k.2
    have i : Good Y.ϖ I.K := ⟨⟨fun γ => (I.short γ).isExt.above₁ (k.1.1 γ) (I.right.1 γ), I.left.2⟩, tor.1⟩
    obtain ⟨K, _, c, hk⟩ := exists_fibre (t := 5 / 3) w i.1 fun γ _ _ c =>
      ⟨c.isExt.above₁ (x.1.1 γ) (i.1.1 γ), ((onto γ).fibre c (x.1.2 γ).mono).mono⟩
    have mass θ : |M * I.Q.proj G θ| ≤ 2 * (M * ∑ γ ∈ G, δ γ) := by
      grw [abs_mul, abs_of_nonneg pos, mul_left_comm, Obj.proj, abs_sum_le_sum_abs, mul_sum _ _ 2]
      gcongr with γ m
      obtain ⟨C, _, d, l⟩ := small γ m
      obtain ⟨C', _, d'⟩ := IsTri.cone ((f ≫ w).app γ)
      obtain ⟨_, _, o, -⟩ := d'.exists_octahedron (I.short γ) (by simpa [← congr(($ew).app γ)] using d)
      have b : S.σ.Between _ _ _ := ⟨I.right.1 γ, I.right.2 γ⟩
      grw [S.σ.abs_proj_le, S.σ.norm_Z_le, mass_le_proj (θ := -(4 / 5)) b, ← S.σ.rk_eq_proj b.mono, S.σ.rk_le₃ o.isExt, l,
        S.σ.rk_of_below (d'.isExt.below₃ (e.1.2 γ) (i.1.2 γ)), zero_add]
    have := abs_le.1 (down.abs_le pos bound (-(4 / 5)) I.right tor.2)
    have := abs_le.1 (up.abs_le pos bound (7 / 10) hk (c.torsion (hk.fits i.1) x.2).1)
    have := abs_le.1 (mass (7 / 10)); have := abs_le.1 (mass (-(4 / 5)))
    have := down.adds I.short I.left.mono I.right.mono k.2; have := up.adds c hk.mono i.1.mono x.2
    simp only [eq, c.proj, I.short.proj]
    constructor <;> linarith [same i, same k]
  have onto {K E Q : S.Obj A} {j : K ⟶ E} {v : E ⟶ Q} (c : ∀ γ, IsTri (j.app γ) (v.app γ)) (k : ∀ γ, S.σ.below (1 / 10) (K.obj γ)) (e : Good Y.ϖ E)
      (q : Good Y.ϖ Q) : ν Q ≤ rk Y.ϖ ν v := le_rk (nonempty e v) fun X f g x w => by
    simpa using (image f g e x q (δ := 0) fun γ _ => (c γ).rot.elim fun _ c => ⟨_, _, w ▸ c, (S.σ.rk_of_below ((k γ).shift (θ := -3) 1)).le⟩).1
  have size {E} (e : Good Y.ϖ E) : P.rank.size E = ν E := (P.rk_le e (𝟙 _) (𝟙 _)).antisymm <|
    have ⟨_, _, c, k⟩ := exists_fibre (t := 1 / 10) (𝟙 E) e.1 fun _ _ _ c => .zero (c.isIso_right.1 (IsIso.id _)); onto c k.2 e e
  refine ⟨P.rank, fun {E} e => ?_, fun e on => by rw [size e, eq, up.eq e.1.mono e.2 on], fun {X K _ _} u _ _ δ c x k e q small => ?_⟩
  · linarith [size e, eq E, (abs_le.1 (up.abs_le pos bound (7 / 10) e.1.mono e.2)).2]
  have cones γ m : ∃ (C : D) (q : _ ⟶ C), IsTri (u.app γ) q ∧ S.σ.rk (-(4 / 5)) C ≤ δ γ :=
    have ⟨C, q, c, l⟩ := small γ m; ⟨C, q, c, (S.σ.rk_le_mass ..).trans l⟩
  have : ν K - 4 * (M * ∑ γ ∈ G, δ γ) ≤ rk Y.ϖ ν u := le_rk (nonempty x u) fun _ f g y w => by linarith [(image f g x y k (w ▸ cones)).1]
  have : M * (X.proj G (7 / 10) - K.proj G (7 / 10)) ≤ M * ∑ γ ∈ G, δ γ := by
    rw [Obj.proj, Obj.proj, ← sum_sub_distrib]; gcongr with γ m
    obtain ⟨C, _, c, l⟩ := small γ m
    linarith [S.σ.proj_additive (7 / 10) c.isExt, (abs_le.1 (S.σ.abs_proj_le (7 / 10) C)).1, S.σ.norm_Z_le C]
  rw [size x, size e, size q]; dsimp only
  linarith [(image (𝟙 _) u x x k (by simpa using cones)).2, onto c k.1.2 e q, P.rk_comp c x q u, P.adds c k.1 q.1 e.2]

end Levels.Sides
end SteinbergForms.Lifting
