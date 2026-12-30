import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Components

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

namespace Grp
variable {R : Subring (Adele k)} {x y : Matrix (Fin n) (Fin n) (Adele k)}

theorem one_entry_mem (R : Subring (Adele k)) (i j) : (1 : Matrix (Fin n) (Fin n) (Adele k)) i j ∈ R := by
  rw [Matrix.one_apply]; split_ifs; exacts [R.one_mem, R.zero_mem]

theorem mul_entry_mem {l l' l'' : Type} [Fintype l'] {x : Matrix l l' (Adele k)} {y : Matrix l' l'' (Adele k)}
    (hx : ∀ i j, x i j ∈ R) (hy : ∀ i j, y i j ∈ R) (i j) : (x * y) i j ∈ R :=
  R.sum_mem fun _ _ => R.mul_mem (hx _ _) (hy _ _)

theorem det_mem (h : ∀ i j, x i j ∈ R) : x.det ∈ R := by
  let b : Matrix (Fin n) (Fin n) R := .of fun i j => ⟨x i j, h i j⟩
  rw [← show R.subtype.mapMatrix b = x from rfl, ← RingHom.map_det]
  exact b.det.2

theorem det_inv_mul (a : G k n) : a⁻¹.1.det * a.1.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]

theorem coe_inv (a : G k n) : a⁻¹.1 = a⁻¹.1.det • a.1.adjugate :=
  Units.inv_eq_of_mul_eq_one_right (by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, det_inv_mul, one_smul])

theorem inv_entry_mem (h : ∀ i j, a i j ∈ R) (hd : a⁻¹.1.det ∈ R) (i j) : a⁻¹ i j ∈ R := by
  let b : Matrix (Fin n) (Fin n) R := .of fun i j => ⟨a i j, h i j⟩
  rw [coe_inv, ← show R.subtype.mapMatrix b = a.1 from rfl, ← RingHom.map_adjugate]
  exact R.mul_mem hd (b.adjugate i j).2

theorem divides_zero {x : Adele k} : Divides v 0 x ↔ Valued.v (x.2 v) ≤ 1 := by simp [Divides]

def intAt (v : Place k) : Subring (Adele k) :=
  ((Valued.v (R := v.adicCompletion k)).integer.comap (compAt v)).copy {x | Divides v 0 x} (Set.ext fun _ => divides_zero)

theorem val_mul_le {c d} (hx : ∀ i j, Valued.v ((x i j).2 v) ≤ c) (hy : ∀ i j, Valued.v ((y i j).2 v) ≤ d) (i j) :
    Valued.v (((x * y) i j).2 v) ≤ c * d := by
  rw [Matrix.mul_apply, Prod.snd_sum, fin_sum_apply]
  exact Valuation.map_sum_le _ fun l _ => by simpa using mul_le_mul' (hx i l) (hy l j)

theorem val_mul_le_left {c} (hx : ∀ i j, Divides v 0 (x i j)) (hy : ∀ i j, Valued.v ((y i j).2 v) ≤ c) (i j) :
    Valued.v (((x * y) i j).2 v) ≤ c := (val_mul_le hx hy i j).trans_eq (by simp)

theorem val_mul_le_right {c} (hx : ∀ i j, Valued.v ((x i j).2 v) ≤ c) (hy : ∀ i j, Divides v 0 (y i j)) (i j) :
    Valued.v (((x * y) i j).2 v) ≤ c := (val_mul_le hx hy i j).trans_eq (by simp)

theorem val_det_inv_mul (a : G k n) (v : Place k) : Valued.v (a⁻¹.1.det.2 v) * Valued.v (a.1.det.2 v) = 1 := by
  rw [← map_mul, ← fin_mul_apply, ← Prod.snd_mul, det_inv_mul]
  simp

end Grp
open Grp

theorem hasOrder_one (v : Place k) : HasOrder (1 : G k n) v 0 := ⟨one_entry_mem (intAt v), by simp⟩

theorem _root_.AutomorphicGLn.Statement.Adelic.HasOrder.mul {i j} (ha : HasOrder a v i) (hb : HasOrder b v j) : HasOrder (a * b) v (i + j) :=
  ⟨val_mul_le_left ha.1 hb.1, by
    rw [Units.val_mul, Matrix.det_mul, Prod.snd_mul, fin_mul_apply, map_mul, ha.2, hb.2, Nat.cast_add, neg_add, WithZero.exp_add]⟩

theorem _root_.AutomorphicGLn.Statement.Adelic.HasOrder.inv (ha : HasOrder a v 0) : HasOrder a⁻¹ v 0 := by
  have hd : Valued.v (a⁻¹.1.det.2 v) = WithZero.exp (-(0 : ℕ) : ℤ) := by
    have := val_det_inv_mul a v
    rw [ha.2] at this
    simpa only [Nat.cast_zero, neg_zero, WithZero.exp_zero, mul_one] using this
  exact ⟨inv_entry_mem (R := intAt v) ha.1 hd.le, hd⟩

theorem _root_.AutomorphicGLn.Statement.Adelic.HasOrder.of_agree {j} (ha : HasOrder a v j) (h : Agree b a (some v)) : HasOrder b v j := by
  refine ⟨fun i j => by rw [Divides, h i j]; exact ha.1 i j, ?_⟩
  rw [← ha.2, ← compAt_apply, ← compAt_apply, RingHom.map_det, RingHom.map_det]
  exact congrArg (fun x : Matrix _ _ _ => Valued.v x.det) (Matrix.ext h)

theorem hasOrder_zero_iff : HasOrder g v 0 ↔ (∀ i j, Divides v 0 (g i j)) ∧ ∀ i j, Divides v 0 (g⁻¹ i j) := by
  refine ⟨fun h => ⟨h.1, h.inv.1⟩, fun h => ⟨h.1, le_antisymm (det_mem (R := intAt v) h.1) ?_⟩⟩
  rw [Nat.cast_zero, neg_zero, WithZero.exp_zero, ← val_det_inv_mul g v]
  exact mul_le_of_le_one_left' (divides_zero.1 (det_mem (R := intAt v) h.2))

theorem forall_hasOrder_iff : (∀ v, HasOrder g v 0) ↔ (∀ i j, IsInt (g i j)) ∧ ∀ i j, IsInt (g⁻¹ i j) := by
  simp only [hasOrder_zero_iff, isInt_iff_divides]
  exact ⟨fun h => ⟨fun i j v => (h v).1 i j, fun i j v => (h v).2 i j⟩, fun h v => ⟨(h.1 · · v), (h.2 · · v)⟩⟩

theorem isInt_of_mem_maximalCompact (h : κ ∈ Kmax k n) (i j) : IsInt (κ i j) := (forall_hasOrder_iff.1 h.2).1 i j
theorem norm_le_of_mem_maximalCompact (h : κ ∈ Kmax k n) (i j) : ‖(κ i j).1‖ ≤ 1 := entry_norm_bound_of_unitary h.1 i j

theorem norm_det_of_mem_maximalCompact (h : κ ∈ Kmax k n) : ‖κ.1.det.1‖ = 1 ∧ ‖κ.1.det.2‖ = 1 := by
  refine ⟨?_, finNorm_eq_one fun v => by simpa using (h.2 v).2⟩
  rw [show κ.1.det.1 = (infPart κ).1.det from (RingHom.fst _ _).map_det κ.1]
  exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary h.1)

theorem atInfinity_mem_maximalCompact_iff {a : GL (Fin n) ℂ} : atInfinity a ∈ Kmax k n ↔ a.1 ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨And.left, fun h => ⟨h, fun v => (hasOrder_one v).of_agree (atInfinity_mem_At a _ (by simp))⟩⟩

namespace Grp

variable (n) in
def near (v : Place k) (c : WithZero (Multiplicative ℤ)) : Subgroup (G k n) where
  carrier := {g | HasOrder g v 0 ∧ ∀ i j, Valued.v (((g.1 - 1) i j).2 v) ≤ c}
  one_mem' := ⟨hasOrder_one v, by simp⟩
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, fun i j => by
    rw [show (a * b).1 - 1 = a.1 * (b.1 - 1) + (a.1 - 1) by rw [Units.val_mul]; noncomm_ring]
    exact Valued.v.map_add_le (val_mul_le_left ha.1.1 hb.2 i j) (ha.2 i j)⟩
  inv_mem' {a} ha := ⟨ha.1.inv, fun i j => by
    rw [show a⁻¹.1 - 1 = -(a⁻¹.1 * (a.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
    exact (Valued.v.map_neg _).trans_le (val_mul_le_left ha.1.inv.1 ha.2 i j)⟩

theorem near_of_agree {c} (ha : a ∈ near n v c) (h : Agree b a (some v)) : b ∈ near n v c :=
  ⟨ha.1.of_agree h, fun i j => by simpa [h i j] using ha.2 i j⟩

theorem conj_mem_near {c} (hκ : HasOrder κ v 0) (h : g ∈ near n v c) : κ * g * κ⁻¹ ∈ near n v c := by
  refine ⟨(hκ.mul h.1).mul hκ.inv, ?_⟩
  rw [show (κ * g * κ⁻¹).1 - 1 = κ.1 * (g.1 - 1) * κ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
  exact val_mul_le_right (val_mul_le_left hκ.1 h.2) hκ.inv.1

theorem near_mono {c d} (h : c ≤ d) : near n v c ≤ near n v d := fun _ hg => ⟨hg.1, fun i j => (hg.2 i j).trans h⟩

theorem mem_near_one (h : HasOrder g v 0) : g ∈ near n v 1 :=
  ⟨h, fun i j => divides_zero.1 ((intAt v).sub_mem (h.1 i j) (one_entry_mem _ i j))⟩

theorem mem_principalCongruenceAdelic {q : ℕ} : g ∈ PrincipalCongruenceAdelic k n q ↔ infPart g = 1 ∧ ∀ v, g ∈ near n v (Valued.v ((q : Adele k).2 v)) :=
  ⟨fun h => ⟨h.1, fun v => ⟨h.2.1 v, (h.2.2 · · v)⟩⟩, fun h => ⟨h.1, fun v => (h.2 v).1, fun i j v => (h.2 v).2 i j⟩⟩

end Grp

variable (k n) in
def Cong (S : Set (Place k)) (e : Place k → ℕ) : Subgroup (G k n) where
  carrier := congruence n S e
  one_mem' := ⟨(SubgroupAtPlaces k n _).one_mem, fun v => (near n v _).one_mem⟩
  mul_mem' ha hb := ⟨(SubgroupAtPlaces k n _).mul_mem ha.1 hb.1, fun v => (near n v _).mul_mem (ha.2 v) (hb.2 v)⟩
  inv_mem' ha := ⟨(SubgroupAtPlaces k n _).inv_mem ha.1, fun v => (near n v _).inv_mem (ha.2 v)⟩

theorem Grp.mem_Cong {S e} :
    g ∈ Cong k n S e ↔ g ∈ SubgroupAtPlaces k n (some '' S) ∧ ∀ v ∈ S, g ∈ near n v (WithZero.exp (-e v : ℤ)) := by
  refine ⟨fun h => ⟨h.1, fun v _ => h.2 v⟩, fun h => ⟨h.1, fun v => ?_⟩⟩
  by_cases hv : v ∈ S
  · exact h.2 v hv
  · exact near_of_agree (one_mem _) (h.1 _ (by simpa using hv))

theorem coe_Cong (S e) : (Cong k n S e : Set (G k n)) = congruence n S e := rfl

theorem Cong_mono {S S' e e'} (h : S ⊆ S') (he : ∀ v ∈ S, e' v ≤ e v) : Cong k n S e ≤ Cong k n S' e' := by
  refine fun g hg => ⟨At_mono (Set.image_mono h) hg.1, fun v => ?_⟩
  by_cases hv : v ∈ S
  · exact near_mono (WithZero.exp_le_exp.2 (by simpa using he v hv)) (hg.2 v)
  · exact near_of_agree (one_mem _) (hg.1 _ (by simpa using hv))

theorem infPart_of_mem_Cong {S e} (h : g ∈ Cong k n S e) : infPart g = 1 :=
  (agree_none_iff.1 (h.1 none (by simp))).trans (map_one _)

theorem mem_Cong_zero {S} : g ∈ Cong k n S 0 ↔ g ∈ SubgroupAtPlaces k n (some '' S) ∧ ∀ v ∈ S, HasOrder g v 0 :=
  Grp.mem_Cong.trans (and_congr_right' (forall₂_congr fun _ _ => ⟨And.left, fun h => near_mono (by simp) (mem_near_one h)⟩))

theorem mem_Cong_single : g ∈ Cong k n {v} 0 ↔ g ∈ SubgroupAtPlaces k n {some v} ∧ HasOrder g v 0 := by simp [mem_Cong_zero]
theorem principalCongruence_le_maximalCompact (q) : PrincipalCongruenceAdelic k n q ≤ Kmax k n := fun g h => ⟨by simp [h.1], h.2.1⟩

theorem principalCongruenceAdelic_mono {q q'} (h : q ∣ q') : PrincipalCongruenceAdelic k n q' ≤ PrincipalCongruenceAdelic k n q := fun _ hg =>
  ⟨hg.1, hg.2.1, fun i j => (hg.2.2 i j).of_dvd h⟩

theorem conj_mem_principalCongruenceAdelic {q} (hκ : ∀ v, HasOrder κ v 0) (h : g ∈ PrincipalCongruenceAdelic k n q) : κ * g * κ⁻¹ ∈ PrincipalCongruenceAdelic k n q :=
  Grp.mem_principalCongruenceAdelic.2 ⟨by simp [h.1], fun v => conj_mem_near (hκ v) ((Grp.mem_principalCongruenceAdelic.1 h).2 v)⟩

theorem Grp.mem_At_some : g ∈ SubgroupAtPlaces k n (some '' .univ) ↔ infPart g = 1 := by
  rw [← mem_At_finite_iff, show some '' (.univ : Set (Place k)) = {none}ᶜ by ext (_ | _) <;> simp]

theorem principalCongruenceAdelic_eq_Cong {q : ℕ} {e : Place k → ℕ} (h : ∀ v, Valued.v ((q : Adele k).2 v) = WithZero.exp (-e v : ℤ)) :
    PrincipalCongruenceAdelic k n q = Cong k n .univ e := by
  ext g
  simp only [Grp.mem_principalCongruenceAdelic, Grp.mem_Cong, mem_At_some, h, Set.mem_univ, true_imp_iff]

theorem Cong_le_principalCongruenceAdelic {S e} {q : ℕ} (h : ∀ v ∈ S, ¬below v ∣ q) : Cong k n S e ≤ PrincipalCongruenceAdelic k n q := by
  refine fun g hg => Grp.mem_principalCongruenceAdelic.2 ⟨infPart_of_mem_Cong hg, fun v => ?_⟩
  by_cases hv : v ∈ S
  · rw [val_natCast_eq_one_iff.2 (h v hv)]
    exact mem_near_one (hg.2 v).1
  · exact near_of_agree (one_mem _) (hg.1 _ (by simpa using hv))

theorem exists_principalCongruenceAdelic_le_Cong (e : Place k →₀ ℕ) : ∃ q ≠ 0, PrincipalCongruenceAdelic k n q ≤ Cong k n .univ e := by
  obtain ⟨q, hq, h⟩ := exists_divides_natCast e
  exact ⟨q, hq, fun g hg => ⟨mem_At_some.2 hg.1, fun v => near_mono (h v) ((Grp.mem_principalCongruenceAdelic.1 hg).2 v)⟩⟩

theorem exists_hasLevel_iff {φ : G k n → ℂ} : (∃ e, HasLevel e φ) ↔ ∃ q ≠ 0, Fixed (PrincipalCongruenceAdelic k n q) φ := by
  refine ⟨fun ⟨e, h⟩ => ?_, fun ⟨q, hq, h⟩ => ?_⟩
  · obtain ⟨q, hq, l⟩ := exists_principalCongruenceAdelic_le_Cong (n := n) e
    exact ⟨q, hq, fun a ha => h a (l ha)⟩
  · refine ⟨.ofSupportFinite (fun v => (-WithZero.log (Valued.v ((q : Adele k).2 v))).toNat)
      ((finite_below_dvd k hq).subset fun v hv => ?_), fun a ha => h a (Grp.mem_principalCongruenceAdelic.2 ⟨infPart_of_mem_Cong ha, fun v => ?_⟩)⟩
    · by_contra l
      exact hv (by simp only [val_natCast_eq_one_iff.2 l]; simp)
    · refine near_mono ?_ (ha.2 v)
      rw [Finsupp.ofSupportFinite_coe, ← WithZero.le_log_iff_exp_le (val_natCast_ne_zero hq v)]
      omega

theorem Grp.exists_den (x : Matrix (Fin n) (Fin n) (Adele k)) : ∃ d : ℕ, d ≠ 0 ∧ ∀ i j, IsInt ((d : Adele k) * x i j) := by
  obtain ⟨d, _, hd, h⟩ := exists_box_superset (Set.finite_range fun p : Fin n × Fin n => x p.1 p.2).isCompact
  exact ⟨d, hd, fun i j => (h _ ⟨(i, j), rfl⟩).1⟩

theorem Grp.mem_principalCongruenceAdelic_of {q} (h0 : infPart g = 1) (h : ∀ i j, IsMul q ((g.1 - 1) i j))
    (h' : ∀ i j, IsMul q ((g⁻¹.1 - 1) i j)) : g ∈ PrincipalCongruenceAdelic k n q := by
  have key {x : Matrix (Fin n) (Fin n) (Adele k)} (h : ∀ i j, IsMul q ((x - 1) i j)) (i j) : IsInt (x i j) := by
    simpa using (h i j).isInt.add (one_entry_mem (intAdeles k) i j)
  exact ⟨h0, forall_hasOrder_iff.2 ⟨key h, key h'⟩, h⟩

theorem exists_conj_principalCongruenceAdelic (a : G k n) {q} (hq : q ≠ 0) : ∃ q' ≠ 0, ∀ g ∈ PrincipalCongruenceAdelic k n q', a⁻¹ * g * a ∈ PrincipalCongruenceAdelic k n q := by
  obtain ⟨d, hd, h⟩ := exists_den a.1
  obtain ⟨d', hd', h'⟩ := exists_den a⁻¹.1
  have ne := mul_ne_zero (mul_ne_zero hq hd) hd'
  have key (g) (hg : g ∈ PrincipalCongruenceAdelic k n (q * d * d')) (i j) : IsMul q (((a⁻¹ * g * a).1 - 1) i j) := by
    rw [show (a⁻¹ * g * a).1 - 1 = a⁻¹.1 * (g.1 - 1) * a.1 by rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine .sum fun l _ => .sum fun l' _ => ?_
    obtain ⟨y, hy, e⟩ := (isMul_iff_exists ne).1 (hg.2.2 l' l)
    exact (isMul_iff_exists hq).2 ⟨_, ((h' i l').mul hy).mul (h l j), by rw [e, Nat.cast_mul, Nat.cast_mul]; ring⟩
  refine ⟨_, ne, fun g hg => mem_principalCongruenceAdelic_of (by simp [hg.1]) (key g hg) ?_⟩
  rw [show (a⁻¹ * g * a)⁻¹ = a⁻¹ * g⁻¹ * a by group]
  exact key _ (inv_mem hg)

end AutomorphicGLn.Family
