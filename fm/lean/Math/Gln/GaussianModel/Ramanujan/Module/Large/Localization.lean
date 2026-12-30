import Gln.GaussianModel.Ramanujan.Module.Large.ElementCriteria
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function Pairing

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {M N : GrMod 𝒜 (ModuleCat.{0} R)}

variable (𝒜) in
structure Form where
  g : G
  x : B
  mem : x ∈ 𝒜 g
  central (y : B) : Commute x y

abbrev form {r : ℕ} (𝔸 : Axes 𝒜 r) (i : Fin (r + 1)) : Form 𝒜 := ⟨𝔸.h, 𝔸.x i, 𝔸.mem i, 𝔸.central i⟩

namespace Form
variable (y : Form 𝒜)

abbrev cen : Subring.center B := ⟨y.x, Subring.mem_center_iff.2 fun z => (y.central z).symm⟩

theorem pow_mem (n : ℕ) {g : G} (e : n • y.g = g) : y.x ^ n ∈ 𝒜 g := e ▸ SetLike.pow_mem_graded n y.mem

theorem smul_comm (n : ℕ) (z : B) (t : Tot M) : y.x ^ n • z • t = z • y.x ^ n • t := by rw [← mul_smul, (y.central z).pow_left n, mul_smul]

structure Away (R : Type) [Ring R] (y : Form 𝒜) where
  L : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)
  η : 𝟭 _ ⟶ L
  inverts (M : GrMod 𝒜 _) : Inverts y.g y.x (L.obj M)
  surj {M : GrMod 𝒜 _} (t : Tot (L.obj M)) : ∃ (n : ℕ) (m : Tot M), y.x ^ n • t = Tot.map (M := M) (η.app M) m
  ker {M : GrMod 𝒜 _} {m : Tot M} : Tot.map (M := M) (η.app M) m = 0 → ∃ n : ℕ, y.x ^ n • m = 0

namespace Away

variable (M) in
abbrev tower : ℕ ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj n := M.twist (n • y.g)
  map {n m} _ := (twistMultiplication 𝒜 _ (y.cen ^ (m - n)) _ _).app M
  map_id n := GrMod.hom_ext fun a => show M.act _ _ (y.x ^ (n - n)) = 𝟙 _ by simp
  map_comp {n m k} f g := GrMod.hom_ext fun a => by
    obtain ⟨m, rfl⟩ := exists_add_of_le f.le
    obtain ⟨k, rfl⟩ := exists_add_of_le g.le
    change M.act _ _ (y.x ^ _) = M.act _ _ (y.x ^ _) ≫ M.act _ _ (y.x ^ _)
    rw [M.act_comp (y.pow_mem _ (by simp [add_smul])), ← pow_add]
    congr 2; omega

variable (R) in
abbrev towerF : GrMod 𝒜 (ModuleCat.{0} R) ⥤ ℕ ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj M := tower M y
  map f := ⟨fun _ => (GrMod.twistF 𝒜 _ _).map f, fun _ _ _ => ((twistMultiplication ..).naturality f).symm⟩

section
variable (c : Cocone (tower M y))

def ι (n : ℕ) (a : G) : M.obj (a + n • y.g) ⟶ c.pt.obj a := (c.ι.app n).app a

def unit : M ⟶ c.pt := (toTwistF 𝒜 _ 1 _).app M ≫ c.ι.app 0

theorem act_ι (n k : ℕ) (a) : M.act _ _ (y.x ^ k) ≫ ι y c (k + n) a = ι y c n a := by
  have : M.act _ _ (y.x ^ (k + n - n)) ≫ ι y c (k + n) a = ι y c n a := GrMod.congr_app (c.w (homOfLE (n.le_add_left k))) a
  rwa [Nat.add_sub_cancel] at this

theorem ι_act (n : ℕ) (a b z) : ι y c n a ≫ c.pt.act a b z = M.act _ _ z ≫ ι y c n b := ((c.ι.app n).comm a b z).symm

theorem unit_app (a) : (unit y c).app a = M.act _ _ 1 ≫ ι y c 0 a := rfl

theorem smul_ι (n : ℕ) (a m) : y.x ^ n • Tot.of c.pt a (ι y c n a m) = Tot.map (unit y c) (Tot.of M _ m) := by
  rw [Tot.map_of, Tot.smul_of _ (y.pow_mem n rfl) (add_comm ..), ← ConcreteCategory.comp_apply, ι_act, unit_app, ← act_ι y c 0 n,
    one_comp_act_assoc _ (by simp)]
  rfl

variable {y c} (h : IsColimit c)
include h

theorem exists_ι {a} (t : c.pt.obj a) : ∃ n m, ι y c n a m = t := Concrete.isColimit_exists_rep _ (isColimitOfPreserves (GrMod.eval 𝒜 _ a) h) t

theorem ker_of {a m} (e : (unit y c).app a m = 0) : ∃ n : ℕ, y.x ^ n • Tot.of M a m = 0 := by
  obtain ⟨n, f, g, w⟩ := Concrete.isColimit_exists_of_rep_eq _ (isColimitOfPreserves (GrMod.eval 𝒜 _ a) h) (i := 0) (j := 0)
    (M.act a (a + 0 • y.g) 1 m) 0 (e.trans (map_zero (ι y c 0 a).hom).symm)
  refine ⟨n, ?_⟩
  rw [Tot.smul_of _ (y.pow_mem n rfl) (add_comm ..), Tot.of_eq_zero, ← one_comp_act M (b := a + 0 • y.g) (by simp)]
  exact w.trans (map_zero _)

theorem ker_unit {m : Tot M} (e : Tot.map (unit y c) m = 0) : m ∈ tors R (Tot M) y.x := by
  classical
  rw [← show ∑ a ∈ DFinsupp.support (β := fun a => M.obj a) m, Tot.of M a (totPart M a m) = m from
    DirectSum.sum_support_of (β := fun a => M.obj a) m]
  exact sum_mem fun a _ => ker_of h (by rw [← totPart_map, e, map_zero])

theorem surj_unit (t : Tot c.pt) : ∃ (n : ℕ) (m : Tot M), y.x ^ n • t = Tot.map (unit y c) m := by
  induction t using Tot.induction with
  | of a t => obtain ⟨n, m, rfl⟩ := exists_ι h t; exact ⟨n, _, smul_ι ..⟩
  | add s t hs ht =>
    obtain ⟨⟨n, u, hs⟩, k, v, ht⟩ := And.intro hs ht
    exact ⟨n + k, y.x ^ k • u + y.x ^ n • v, by simp [← hs, ← ht, pow_add, mul_smul, y.smul_comm k]⟩

theorem inverts_pt : Inverts y.g y.x c.pt := fun a b e =>
  (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun t z => by
    obtain ⟨n, m, rfl⟩ := exists_ι h t
    obtain ⟨k, w⟩ := ker_unit h (m := y.x • Tot.of M _ m) (by rw [Tot.map_smul, ← smul_ι, ← y.smul_comm, Tot.smul_of _ y.mem e, z]; simp)
    rw [← mul_smul, ← pow_succ, smul_of_eq_zero] at w
    rw [← act_ι y c n (k + 1), ConcreteCategory.comp_apply, w, map_zero], fun t => by
    obtain ⟨n, m, rfl⟩ := exists_ι h t
    refine ⟨(M.act _ _ 1 ≫ ι y c (1 + n) a) m, ?_⟩
    rw [← ConcreteCategory.comp_apply, Category.assoc, ι_act, one_comp_act_assoc _ (by rw [← e]; module), ← act_ι y c n 1, pow_one]⟩
end

instance instNonempty : Nonempty (Away R y) :=
  ⟨towerF R y ⋙ colim, ⟨fun _ => unit y (colimit.cocone _), fun M _ f => ((toTwistF 𝒜 _ 1 _).naturality_assoc f _).trans <|
    (congrArg _ (ι_colimMap ((towerF R y).map f) 0).symm).trans (Category.assoc ((toTwistF 𝒜 _ 1 _).app M) ..).symm⟩,
    fun _ => inverts_pt (colimit.isColimit _), surj_unit (colimit.isColimit _), ker_unit (colimit.isColimit _)⟩

end Away

variable (R) in
def away : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) := (Classical.arbitrary (Away R y)).L

variable (M) in
def toAway : M ⟶ (y.away R).obj M := (Classical.arbitrary (Away R y)).η.app M

@[reassoc (attr := simp)] theorem toAway_map (f : M ⟶ N) : y.toAway M ≫ (y.away R).map f = f ≫ y.toAway N := ((Away.η _).naturality f).symm

variable (R) in
@[simps] def awayNat : 𝟭 _ ⟶ y.away R := ⟨fun M => y.toAway M, fun _ _ f => (y.toAway_map f).symm⟩

theorem inverts_away (M : GrMod 𝒜 (ModuleCat.{0} R)) : Inverts y.g y.x ((y.away R).obj M) := Away.inverts _ M

theorem away_surj (t : Tot ((y.away R).obj M)) : ∃ (n : ℕ) (m : Tot M), y.x ^ n • t = Tot.map (y.toAway M) m := Away.surj _ t

theorem away_bij (M : GrMod 𝒜 (ModuleCat.{0} R)) (n : ℕ) : Bijective fun t : Tot ((y.away R).obj M) => y.x ^ n • t :=
  (y.inverts_away M).bijective y.mem n

theorem away_cancel (n : ℕ) {s t : Tot ((y.away R).obj M)} (e : y.x ^ n • s = y.x ^ n • t) : s = t := (y.away_bij M n).1 e

theorem toAway_eq_zero {m : Tot M} : Tot.map (y.toAway M) m = 0 ↔ ∃ n : ℕ, y.x ^ n • m = 0 :=
  ⟨Away.ker _, fun ⟨n, e⟩ => y.away_cancel n (by rw [← Tot.map_smul, e]; simp)⟩

attribute [irreducible] away toAway

@[simp] theorem map_toAway (f : M ⟶ N) (m) : Tot.map ((y.away R).map f) (Tot.map (y.toAway M) m) = Tot.map (y.toAway N) (Tot.map f m) := by
  simpa [-toAway_map] using congr(Tot.map $(y.toAway_map f) m)

theorem away_hom_ext (i : Inverts y.g y.x N) {f g : (y.away R).obj M ⟶ N} (e : y.toAway M ≫ f = y.toAway M ≫ g) : f = g := by
  ext a t
  obtain ⟨n, m, w⟩ := y.away_surj (Tot.of _ a t)
  refine Tot.of_injective N a ((i.bijective y.mem n).1 ?_)
  simpa [← w] using congr(Tot.map $e m)

instance : (y.away R).Additive := ⟨y.away_hom_ext (y.inverts_away _) (by simp)⟩

instance : (y.away R).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S h => (exact_iff_tot _).2
  fun (t : Tot ((y.away R).obj S.X₂)) (z : Tot.map ((y.away R).map S.g) t = 0) => by
    obtain ⟨n, m, e⟩ := y.away_surj t
    obtain ⟨k, w⟩ := (y.toAway_eq_zero (m := Tot.map S.g m)).1 (by rw [← map_toAway, ← e, Tot.map_smul, z, smul_zero])
    obtain ⟨s, w⟩ := (exact_iff_tot S).1 h (y.x ^ k • m) (by simpa)
    obtain ⟨u, hu⟩ := (y.away_bij _ (k + n)).2 (Tot.map (y.toAway _) s)
    refine ⟨u, y.away_cancel (k + n) (s := Tot.map ((y.away R).map S.f) u) ?_⟩
    rw [← Tot.map_smul, show _ • u = _ from hu, map_toAway, w, Tot.map_smul, ← e, pow_add, mul_smul]

instance : PreservesFiniteLimits (y.away R) := Functor.preservesFiniteLimits_of_preservesHomology _
instance : PreservesFiniteColimits (y.away R) := Functor.preservesFiniteColimits_of_preservesHomology _

theorem isIso_toAway (h : Inverts y.g y.x M) : IsIso (y.toAway M) :=
  isIso_of_tot _ (fun _ z => (y.toAway_eq_zero.1 z).elim fun n => h.eq_zero y.mem n) fun t => by
    obtain ⟨n, m, e⟩ := y.away_surj t
    obtain ⟨m, rfl⟩ := (h.bijective y.mem n).2 m
    exact ⟨m, y.away_cancel n (by simp [e])⟩

theorem nilp_away {z : B} (h : nilp R z M) : nilp R z ((y.away R).obj M) := nilp_iff.2 fun t =>
  have ⟨n, m, e⟩ := y.away_surj t
  (nilp_iff.1 h m).imp fun k w => y.away_cancel n (by rw [y.smul_comm, e, ← Tot.map_smul, w]; simp)

theorem isZero_away : IsZero ((y.away R).obj M) ↔ nilp R y.x M :=
  isZero_iff_tot.trans ⟨fun h => nilp_iff.2 fun _ => y.toAway_eq_zero.1 (h _),
    fun h t => (nilp_iff.1 (y.nilp_away h) t).elim fun n => (y.inverts_away M).eq_zero y.mem n⟩

end Form
end RamanujanBound.Axes
