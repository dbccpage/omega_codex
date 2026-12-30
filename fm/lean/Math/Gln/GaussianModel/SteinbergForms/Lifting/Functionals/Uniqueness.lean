import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.RoundingFormula
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.BoundedFamilies
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.RegularPieces

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees Topology
open Filter (Tendsto)

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

open Polynomial in
theorem exists_inverse {w} {c : ℕ → ℝ} (h : ∑ j ∈ range w, c j = 1) (r s : ℕ) : ∃ (T U : Finset ℕ) (v u : ℕ → ℝ), ∀ f : ℕ → ℝ,
    f 0 = ∑ t ∈ T, v t * ∑ j ∈ range w, c j * f (s + t + j) + ∑ l ∈ U, u l * ∑ j ∈ range (r + 1), (-1) ^ j * (r.choose j * f (l + j)) := by
  obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (a := 1) (p := ∑ j ∈ range w, monomial j (c j))
  have : IsCoprime (∑ j ∈ range w, monomial j (c j)) (1 - X) := ⟨1, q, by simp [eval_finsetSum, h] at e; linear_combination e⟩
  obtain ⟨v, u, e⟩ := ((IsCoprime.pow_left (m := s) (x := X) ⟨1, 1, by ring⟩).mul_left this).pow_right (n := r)
  refine ⟨v.support, u.support, v.coeff, u.coeff, fun f => ?_⟩
  obtain ⟨L, l⟩ : ∃ L : ℝ[X] →ₗ[ℝ] ℝ, ∀ j a, L (monomial j a) = a * f j := ⟨lsum fun j => .mulRight ℝ (f j), by simp⟩
  have z : (1 - X : ℝ[X]) ^ r = ∑ j ∈ range (r + 1), monomial j ((-1) ^ j * r.choose j : ℝ) := by
    rw [sub_eq_neg_add, add_pow]; exact sum_congr rfl fun j _ => by rw [neg_pow]; simp [← C_mul_X_pow_eq_monomial]; ring
  rw [z, v.as_sum_support, u.as_sum_support, sum_mul, sum_mul, ← monomial_zero_one, X_pow_eq_monomial] at e
  simpa only [map_add, mul_sum, map_sum, monomial_mul_monomial, l, one_mul, mul_assoc, add_assoc, add_left_comm s] using congr(L $e).symm

section
variable {A : Nets κ n} {C : Type*} [Category* C] [Abelian C] (H : ℕ) (N : A.Mod C) (l : ℕ)

abbrev moduleFromLevel : A.Mod C := N.comap _ (.id _) (A.grid.level H · l) (A.grid.hom_le _ ·)

omit [Fintype κ] in
theorem inherits_successor : Inherits (moduleFromLevel H N l) N := fun d _ _ z a => by have := z (A.grid.level H a l); rwa [Grid.level, add_right_comm] at this

theorem inherits_trunc : Inherits ((trunc l).obj N) N := fun _ _ _ z a => by simp [z a]

variable [NeZero n]

variable {N} in
theorem tors_rays {S : ι → A.Parts} (t : Tors S N) : Tors S (A.grid.rays H N) :=
  fun j => (t j).imp fun k z a => Mod.hom_ext fun l => (A.grid.rays_act H _ ((S j).pow_hom k a) l).trans (z _)

def layerIso : layer (A.grid.rays H N) l ≅ moduleFromLevel H N l := Mod.isoMk (fun _ => .refl _) fun h => by simp [h]

def raysIso : A.grid.rays H (moduleFromLevel H N l) ≅ (A.grid.rays H N).map (poly.move (l + ·) fun _ _ => (add_assoc ..).symm) :=
  have e (a k) : A.grid.level H (A.grid.level H a k) l = A.grid.level H a (l + k) := by ext; simp [Grid.level]; ring
  have z {a b a' b'} (p : a = a') (q : b = b') (s) : N.act a b s ≫ eqToHom (congrArg N.obj q) = eqToHom (congrArg N.obj p) ≫ N.act a' b' s := by subst p q; simp
  Mod.isoMk (fun a => Mod.isoMk (fun k => eqToIso (congrArg N.obj (e a k))) fun _ => z (e ..) (e ..) _) fun h => Mod.hom_ext fun k =>
    (A.grid.rays_act H (moduleFromLevel H N l) h k =≫ _).trans ((z (e ..) (e ..) _).trans (_ ≫= A.grid.rays_act H N h (l + k)).symm)

end

variable (ι κ n) [NeZero n] (W : ℕ)

theorem exists_formula : ∃ a, ∀ b ≥ a, ∀ H w K c V, ∑ j ∈ range w, c j = 1 → ∃ (s : ℕ) (T : Finset ℕ) (v : ℕ → ℝ) (U : ℕ),
    ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {C : Type} [SmallCategory C] [Abelian C] [Linear ℚ C] [SemiLength C] {D : ℕ → Type}
      [∀ t, SmallCategory (D t)] [∀ t, Abelian (D t)] [∀ t, SemiLength (D t)] {N : A.Mod C} {R k} {M P : ∀ t, ℕ → A.Mod (D t)}, Tors S N →
        (∀ t, Cuts R H w K c b V k (moduleFromLevel H N (s + t)) (M t) (P t)) → |F N.ranks - ∑ t ∈ T, v t * ∑ j ∈ range k, F (P t j).ranks| ≤ U * A.defect U N := by
  obtain ⟨a, near⟩ := Adds.nearIso.{0, 0} ι κ n W
  refine ⟨W + a + n, fun b lb H w K c V o => ?_⟩
  let r := Grid.count κ n H
  refine ⟨r + r, ?_⟩
  obtain ⟨T, U, v, u, inv⟩ := exists_inverse o r (r + r)
  refine ⟨T, v, ?_⟩
  by_contra! h
  choose A S ν F C _ _ _ _ D _ _ _ N R k M P tor cut l using h
  obtain ⟨reg, no⟩ := regular_of_lt l
  generalize hE : (fun i => |F i (N i).ranks - ∑ t ∈ T, v t * ∑ j ∈ range (k i), F i (P i t j).ranks|) = e at reg
  apply no; nth_rw 1 [hE]; clear no hE l
  let X (i) := (A i).grid.rays H (N i)
  have tX (i) : Tors (S i) (X i) := tors_rays H (tor i)
  have p (a w) : Tiny e fun i => poly.defect w ((X i).obj a) := (Grid.defect_ray.{0, 0} κ n H w).elim fun V h =>
    ((reg.grid V a).mul V).of_le (fun _ => poly.defect_nonneg ..) fun i => h (A i).grid (N i) a
  have ρ (i l) := (Mod.ranks_congr (layerIso H (N i) l)).trans (one_smul ℝ _).symm
  have rl (l) : Regular e fun i => moduleFromLevel H (N i) l := fun a k => (reg (a + fun _ => H * l) k).congr fun i =>
    congrArg ((N i).homology · ((A i).x k)) (funext fun j => add_right_comm a (Pi.single k j) fun _ => H * l)
  have q (l) : Regular e fun i => layer (X i) l := regular_iff.2 fun V => (((rl l).defect V).mul 1).congr fun i => defect_of_ranks (ρ i l) V
  suffices ∀ t, Tiny e fun i => ∑ j ∈ range w, c j * F i (layer (X i) (r + r + t + j)).ranks - ∑ j ∈ range (k i), F i (P i t j).ranks by
    refine (((Tiny.sum (S := T) fun t _ => (this t).mul (v t)).add (.sum (S := U) fun l _ => (tiny_alt F tX p q l).mul (u l))).congr fun i => ?_).abs
    rw [← show (layer (X i) 0).ranks = (N i).ranks from Mod.ranks_congr (layerIso H (N i) 0), inv fun l => F i (layer (X i) l).ranks]
    simp only [mul_sub, sum_sub_distrib]; ring
  intro t
  choose G _ g Y f f' y _ l using fun i => (cut i t).rounds
  obtain ⟨x, d⟩ := tiny_round (e := e) (X := fun i => (X i).map (poly.shift r)) F g r (m := 0) (by omega) (r + t + ·) (fun _ _ => (add_assoc ..).symm) (by simp)
    (fun i => (tX i).map _) (fun a => poly.isLinear_shift (p a) le_rfl) fun _ => q _
  have σ (i) : (((A i).grid.rays H (moduleFromLevel H (N i) (r + r + t))).map (G i)).ranks =
      (((X i).map (poly.shift r)).map (poly.move (r + t + ·) (fun _ _ => (add_assoc ..).symm) ⋙ G i)).ranks := by
    have (f h) (z : f = (r + r + t + ·)) : (((A i).grid.rays H (moduleFromLevel H (N i) (r + r + t))).map (G i)).ranks = (((X i).map (poly.move f h)).map (G i)).ranks := by
      subst z; exact Mod.ranks_congr ((Mod.mapFunctor _ (G i)).mapIso (raysIso H (N i) _))
    exact this (fun a => r + (r + t + a)) (by omega) (by simp only [add_assoc])
  have tN (i) := (inherits_successor H (N i) (r + r + t)).tors (tor i)
  have z (i) := (cut i t).adds ((F i).valid.1.mono (W.le_add_right a)) lb (tN i) _ le_rfl
  have sm {f : ℕ → (κ → ℕ) → ℝ} (p : ∀ i d, 0 ≤ f i d) (l : ∀ i, ∀ d ∈ window κ b, f i d ≤ V * (A i).defect V (moduleFromLevel H (N i) (r + r + t))) :
      Tiny e fun i => ∑ d ∈ window κ a, f i d := .sum fun d m => (((rl _).defect V).mul V).of_le (p · d)
    (l · d (mem_window.2 fun k => (mem_window.1 m k).trans (by omega)))
  let Z (i) := ((A i).grid.rays H (moduleFromLevel H (N i) (r + r + t))).map (G i)
  have tZ (i) : Tors (S i) (Z i) := (tors_rays H (tN i)).map _
  have dZ (V) : Tiny e fun i => (A i).defect V (Z i) := ((x.defect V).mul 1).congr fun i => defect_of_ranks ((σ i).trans (one_smul ℝ _).symm) V
  have dT : Tiny e fun i => (A i).defect a ((trunc (b + n)).obj (Z i)) :=
    (dZ b).of_le (fun _ => defect_nonneg ..) fun i => ((A i).defect_mono _ (by omega)).trans (defect_trunc b (Z i)).le
  have a₀ := ((dT.add (.sum fun d m => Tiny.zero.congr fun i => @isoError_of_isIso _ _ _ _ _ _ _ (isIso_toTrunc (W := b + n) (Z i)
    (mem_window.2 fun k => ((mem_window (W := a)).1 m k).trans (by omega))))).mul a).of_abs_le fun i => (le_add_of_nonneg_right (defect_nonneg ..)).trans
      (near (F i).valid.1 (toTrunc (b + n) (Z i)) (tZ i) ((inherits_trunc _ _).tors (tZ i)))
  have a₁ := ((dT.add (sm (by simp) fun i d m => (le_add_of_nonneg_right (by simp)).trans (l i d m))).mul a).of_abs_le
    fun i => (le_add_of_nonneg_right (defect_nonneg ..)).trans (near (F i).valid.1 (f i) ((y i).tors (tN i)) ((inherits_trunc _ _).tors (tZ i)))
  have a₂ := (((Tiny.zero.of_le (fun _ => defect_nonneg ..) fun i => ((A i).defect_mono _ (a.le_add_left W)).trans (z i).1.le).add
    (sm (by simp) fun i d m => (le_add_of_nonneg_left (by simp)).trans (l i d m))).mul a).of_abs_le fun i => (le_add_of_nonneg_right (defect_nonneg ..)).trans
      (near (F i).valid.1 (f' i) ((y i).tors (tN i)) ((cut i t).inherits.tors (tN i)))
  have (a b c d e : ℝ) : a - b = c - b - (c - e) + (d - e) - (d - a) := by ring
  exact (((a₂.sub a₁).add a₀).sub d).congr fun i => by rw [σ i, (z i).2]; simp only [add_assoc]; exact this ..

theorem exists_side : ∃ V U : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {C : Type} [SmallCategory C] [Abelian C] [SemiLength C]
    {N : A.Mod C} {p : ι → Bool}, Tors S N → (∀ i, N.Kills ((S i).ideal (p i))) →
      |F N.ranks - ∑ a ∈ window κ V, len (N.obj a) * ν p (Pi.single a 1)| ≤ U * A.defect U N := by
  obtain ⟨V, near⟩ := Adds.nearIso.{0, 0} ι κ n W
  refine ⟨V + W + n, V + W, fun {A S ν} F C _ _ _ N p t k => ?_⟩
  have z := inherits_trunc N (V + W + n)
  have a := (le_add_of_nonneg_right (defect_nonneg ..)).trans (near F.valid.1 (toTrunc _ N) t (z.tors t))
  have b := F.valid.side (z.tors t) fun i => z.kills (k i)
  rw [sum_eq_zero fun _ m => @isoError_of_isIso _ _ _ _ _ _ _ (isIso_toTrunc N (mem_window.2 fun k => (mem_window.1 m k).trans (by omega)))] at a
  rw [show (fun a => len (((trunc (V + W + n)).obj N).obj a)) = ∑ a ∈ window κ (V + W + n), len (N.obj a) • Pi.single a 1 by
    ext; rw [len_trunc]; simp [Pi.single_apply]] at b
  grw [show A.defect V _ ≤ A.defect (V + W) _ from A.defect_mono _ (V.le_add_right W)] at a
  grw [show A.defect W _ ≤ A.defect (V + W) _ from A.defect_mono _ (W.le_add_left V)] at b
  rw [defect_trunc] at a b
  simp only [map_sum, map_smul] at b
  exact (abs_sub_le ..).trans ((add_le_add a b).trans (by simp [add_mul]))

theorem exists_limit (s : Finset ι) : ∃ U : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F G : Functional S ν W) {Λ : Type} {𝒰 : Ultrafilter Λ}
    {C : Λ → LenCat ℚ} {N : A.Mod (BddFamily 𝒰 (C ·))} (p : ι → Bool), Tors S N → (∀ i ∉ s, N.Kills ((S i).ideal (p i))) →
      |Filter.limUnder 𝒰 (fun i => F (N.term i).ranks) - G N.ranks| ≤ U * A.defect U N := by
  classical
  have two {A : Nets κ n} {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {N : A.Mod C} {U : ℕ} {x y z : ℝ} (p : |x - z| ≤ U * A.defect U N)
      (q : |y - z| ≤ U * A.defect U N) : |x - y| ≤ (U + U : ℕ) * A.defect (U + U) N := by
    grw [← show A.defect U N ≤ A.defect (U + U) N from A.defect_mono N (U.le_add_left U), abs_sub_le x z y, p, abs_sub_comm, q]; simp [add_mul]
  induction s using Finset.induction with
  | empty =>
    obtain ⟨V, U, h⟩ := exists_side ι κ n W
    exact ⟨U + U, fun {A S ν} F G Λ 𝒰 C N p t k => two (le_of_tendsto_of_tendsto' ((F.tendsto t).sub (tendsto_finsetSum _ fun a _ =>
      (N.obj a).tendsto_len.mul_const _)).abs ((A.tendsto_defect U N).const_mul _) fun i => h F (t.map _) fun j => kills_map (k j (by simp)) _)
        (h G t fun j => k j (by simp))⟩
  | insert j s _ ih =>
    obtain ⟨b, ih⟩ := ih
    obtain ⟨a, h⟩ := exists_formula ι κ n W
    obtain ⟨H, w, K, c, V, o, cut⟩ := exists_cuts κ n (a + b)
    obtain ⟨r, T, v, U, h⟩ := h (a + b) (by omega) H w K c V o
    refine ⟨U + U, fun {A S ν} F G Λ 𝒰 C N p tor kill => ?_⟩
    obtain ⟨k, z⟩ := tor j
    choose D M P cut using fun t i => cut (S j) ((moduleFromLevel H N (r + t)).term i) k fun a => congr(($(z _)).hom i)
    choose M' P' lim e using fun t => Cuts.family (cut t)
    have tP (t) {l} (m : l < 2 * k) := ((lim t).piece m).tors ((inherits_successor H N _).tors tor)
    refine two (le_of_tendsto_of_tendsto' ((F.tendsto tor).sub (tendsto_finsetSum _ fun t _ => .const_mul _ (tendsto_finsetSum _ fun l m => ?_))).abs
      ((A.tendsto_defect U N).const_mul _) fun i => h F (D := (D · i)) (tor.map _) (cut · i)) (h G (D := fun t => BddFamily 𝒰 (D t ·)) tor lim)
    rw [mem_range] at m
    have := ih F G (Function.update p j l.bodd) (tP t m) fun i n => by
      obtain rfl | z := eq_or_ne i j; · simpa using (lim t).side l m
      simpa [z] using ((lim t).piece m).kills ((inherits_successor H N _).kills (kill i (by simp [z, n])))
    grw [defect_le (b.le_add_left a), (lim t).regular l m, mul_zero] at this
    rw [← eq_of_abs_sub_nonpos this]
    exact (F.tendsto (tP t m)).congr fun i => by rw [e t l m]

end SteinbergForms.Lifting.Nets
