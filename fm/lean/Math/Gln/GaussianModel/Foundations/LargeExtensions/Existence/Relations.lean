import Gln.GaussianModel.Foundations.LargeExtensions.Chains
import Gln.GaussianModel.Foundations.Classes.Metric
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.ExistentiallyClosed
import Gln.GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem eq_reindex {e : ι ≃ κ} {X : L.Sub ι} {Y} : Y = X.reindex e ↔ Y.reindex e.symm = X := by
  constructor <;> rintro rfl <;> ext <;> simp

variable [World L]

theorem bound_reindex (e : ι ≃ κ) {D w a c} {R' R : L.Sub ι} :
    Limit.Bound D w a (R'.reindex e) (R.reindex e) c ↔ Limit.Bound (fun i => D (e i)) w a R' R c := by
  refine ⟨fun h X x => by simpa [deg_reindex e D x, excess_reindex] using h _ (Bdl.reindex (e := e) x), fun h X x => ?_⟩
  replace x := Bdl.reindex (e := e.symm) x
  rw [eq_reindex.2 (rfl : X.reindex e.symm = _)]
  simpa only [deg_reindex e D x, excess_reindex, rk_reindex] using h _ x

def Same (D E : L.Div) : Prop := ddeg |D - E| = 0

namespace Same
variable {D D' E E' F F' : L.Div}

@[simp] theorem refl (D : L.Div) : Same D D := by simp [Same]

theorem of_le (h : Same D D') (k : Same E E') (l : ∀ p, |F.1 p - F'.1 p| ≤ |D.1 p - D'.1 p| + |E.1 p - E'.1 p|) : Same F F' :=
  le_antisymm ((divisor_degree_mono (V := |D - D'| + |E - E'|) l).trans (by rw [map_add, h, k, add_zero])) (divisor_degree_nonneg (abs_nonneg _))

theorem symm (h : Same D E) : Same E D := by rwa [Same, abs_sub_comm]
theorem trans (h : Same D E) (k : Same E F) : Same D F := h.of_le k fun _ => abs_sub_le ..
theorem add (h : Same D D') (k : Same E E') : Same (D + E) (D' + E') := h.of_le k fun _ => by simp; grind
theorem sup (h : Same D D') (k : Same E E') : Same (D ⊔ E) (D' ⊔ E') := h.of_le k fun _ => by simp; grind

theorem smul (h : Same D E) (r : ℝ) : Same (r • D) (r • E) := by
  rw [Same, show |r • D - r • E| = |r| • |D - E| by ext; simp [← mul_sub], map_smul, h, smul_zero]

theorem vol_eq {D E : ι → L.Div} (h : ∀ i, Same (D i) (E i)) (X : L.Sub ι) : vol D X = vol E X := by
  have := Fintype.ofFinite ι
  exact sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_vol_sub_vol_le_sum E D X).trans (Finset.sum_eq_zero fun i _ => h i).le))

theorem bound_iff {D E : ι → L.Div} (h : ∀ i, Same (D i) (E i)) {w a c R' R} : Limit.Bound D w a R' R c ↔ Limit.Bound E w a R' R c := by
  simp only [Limit.Bound, deg, vol_eq h]

@[simp] theorem div_iff {N : Lin} [World N] (φ : Ext L N) : Same (φ.div D) (φ.div E) ↔ Same D E := by
  rw [Same, Same, ← φ.divisorDegree_div, abs, abs, φ.div_sup, map_neg, map_sub]

end Same

structure El (m : Extension L) where
  sub (n : ℕ) : m.N.Sub (Fin n)
  div : m.N.Div

variable {m m' : Extension L}

namespace El

instance instNonempty : Nonempty (El m) := ⟨⊥, 0⟩

def get (a : El m) (ι : Type) [Finite ι] : m.N.Sub ι := (a.sub _).reindex (Finite.equivFin ι).symm

def of (X : m.N.Sub ι) : El m := ⟨Function.update ⊥ _ (X.reindex (Finite.equivFin ι)), 0⟩

@[simp] theorem get_of (X : m.N.Sub ι) : (of X).get ι = X := by ext; simp [get, of]

end El

inductive Symbol (L : Lin) [World L] : ℕ → Type
  | inf (n : ℕ) : Symbol L 3
  | map {n k} (f : Mat (Fin n) (Fin k)) : Symbol L 2
  | comap {n k} (f : Mat (Fin n) (Fin k)) : Symbol L 2
  | perm (n : ℕ) (g : Equiv.Perm Site) : Symbol L 2
  | base {n} (X : L.Sub (Fin n)) : Symbol L 1
  | rk (n : ℕ) (r : ℝ) : Symbol L 1
  | dist (n : ℕ) (r : ℝ) : Symbol L 2
  | ht (n : ℕ) (r : ℝ) : Symbol L 1
  | vol (n : ℕ) (r : ℝ) : Symbol L (n + 1)
  | bound (n : ℕ) (w a c : ℝ) (p : 0 ≤ a) : Symbol L (n + 2)
  | size (r : ℝ) : Symbol L 1
  | div (D : L.Div) : Symbol L 1
  | add (r : ℝ) : Symbol L 3
  | sup : Symbol L 3

def Symbol.Holds {n} (s : Symbol L n) : (Fin n → El m) → Prop := by
  induction s with
  | inf n => exact fun x => (x 0).sub n ⊓ (x 1).sub n = (x 2).sub n
  | map f => exact fun x => ((x 0).sub _).map f = (x 1).sub _
  | comap f => exact fun x => ((x 0).sub _).comap f = (x 1).sub _
  | perm n g => exact fun x => Sited.perm g ((x 0).sub n) = (x 1).sub n
  | base X => exact fun x => (x 0).sub _ = m.base X
  | rk n r => exact fun x => RankLattice.rk ((x 0).sub n) = r
  | dist n r => exact fun x => Dist.dist ((x 0).sub n) ((x 1).sub n) = r
  | ht n r => exact fun x => Bdl ((x 0).sub n) ∧ Degrees.ht ((x 0).sub n) ≤ r
  | vol n r => exact fun x => Degrees.vol (fun i => (x i.succ).div) ((x 0).sub n) = r
  | bound n w a c => exact fun x => Limit.Bound (fun i => (x i.succ.succ).div) w a ((x 0).sub n) ((x 1).sub n) c
  | size r => exact fun x => ddeg |(x 0).div| ≤ r
  | div D => exact fun x => Same (x 0).div (m.base.div D)
  | add r => exact fun x => Same (x 2).div (r • (x 0).div + (x 1).div)
  | sup => exact fun x => Same (x 2).div ((x 0).div ⊔ (x 1).div)

instance : Str (Symbol L) (El m) := ⟨Symbol.Holds⟩

namespace Keeps
variable {t : Set (El m)} {g : El m → El m'} (k : Keeps t g) {a b c : El m} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
include k ha

theorem one (r : Symbol L 1) (h : r.Holds fun _ => a) : r.Holds fun _ => g a := k r _ (fun _ => ha) h

theorem rk_eq (ι : Type) [Finite ι] : rk ((g a).get ι) = rk (a.get ι) := by
  simp only [El.get, rk_reindex]; exact k.one ha (.rk _ _) rfl

theorem base {X : L.Sub ι} (h : a.get ι = m.base X) : (g a).get ι = m'.base X := by
  rw [eq_comm, El.get, eq_reindex, ← Lax.map_reindex, eq_comm] at h ⊢; exact k.one ha (.base _) h

theorem ht_le (h : Bdl (a.get ι)) : Bdl ((g a).get ι) ∧ ht ((g a).get ι) ≤ ht (a.get ι) := by
  have b : Bdl (a.sub (Nat.card ι)) := eq_reindex.1 (rfl : a.get ι = _) ▸ Bdl.reindex h
  obtain ⟨b', l⟩ := k.one ha (.ht _ _) ⟨b, le_rfl⟩
  exact ⟨Bdl.reindex b', by rwa [El.get, El.get, ht_reindex _ b, ht_reindex _ b']⟩

theorem vol_eq {d : ι → El m} (h : ∀ i, d i ∈ t) : vol (fun i => (g (d i)).div) ((g a).get ι) = vol (fun i => (d i).div) (a.get ι) := by
  simp only [El.get, vol_reindex]
  exact k (Symbol.vol _ _) (Fin.cons a fun i => d ((Finite.equivFin ι).symm i)) (Fin.cases ha fun _ => h _) rfl

include hb

theorem two (r : Symbol L 2) (h : r.Holds ![a, b]) : r.Holds fun i => g (![a, b] i) := k r _ (by simp [ha, hb]) h

theorem dist_eq (ι : Type) [Finite ι] : dist ((g a).get ι) ((g b).get ι) = dist (a.get ι) (b.get ι) := by
  have e {m : Extension L} (a b : El m) : dist (a.get ι) (b.get ι) = dist (a.sub (Nat.card ι)) (b.sub _) :=
    le_antisymm (dist_comap_le _ (a.sub _) (b.sub _)) <| by
      rw [← eq_reindex.1 (El.get.eq_1 a ι), ← eq_reindex.1 (El.get.eq_1 b ι)]; exact dist_comap_le _ (a.get ι) (b.get ι)
  rw [e, e]; exact k.two ha hb (.dist _ _) rfl

theorem map {f : Mat ι κ} (h : (a.get ι).map f = b.get κ) : ((g a).get ι).map f = (g b).get κ := by
  simp only [El.get, eq_reindex] at h ⊢; simp only [reindex_eq_map, map_map] at h ⊢; exact k.two ha hb (.map _) h

theorem comap {f : Mat ι κ} (h : (a.get κ).comap f = b.get ι) : ((g a).get κ).comap f = (g b).get ι := by
  simp only [El.get, eq_reindex] at h ⊢; simp only [reindex, comap_comap] at h ⊢; exact k.two ha hb (.comap _) h

theorem perm_eq {p} (h : perm p (a.get ι) = b.get ι) : perm p ((g a).get ι) = (g b).get ι := by
  have e {m : Extension L} (a b : El m) : perm p (a.get ι) = b.get ι ↔ perm p (a.sub (Nat.card ι)) = b.sub _ := by
    rw [El.get.eq_1 b, eq_reindex, ← Lax.map_reindex, eq_reindex.1 (rfl : a.get ι = _)]
  exact (e ..).2 (k.two ha hb (.perm _ p) ((e ..).1 h))

theorem bound {d : ι → El m} (h : ∀ i, d i ∈ t) {w p r : ℝ} (l : 0 ≤ p) :
    Limit.Bound (fun i => (d i).div) w p (a.get ι) (b.get ι) r → Limit.Bound (fun i => (g (d i)).div) w p ((g a).get ι) ((g b).get ι) r := by
  simp only [El.get, bound_reindex]
  exact k (Symbol.bound _ w p r l) (Fin.cons a (Fin.cons b fun i => d ((Finite.equivFin ι).symm i))) (Fin.cases ha (Fin.cases hb fun _ => h _))

include hc

theorem three (r : Symbol L 3) (h : r.Holds ![a, b, c]) : r.Holds fun i => g (![a, b, c] i) := k r _ (by simp [Fin.forall_fin_succ, ha, hb, hc]) h

theorem inf (h : a.get ι ⊓ b.get ι = c.get ι) : (g a).get ι ⊓ (g b).get ι = (g c).get ι := by
  have e {m : Extension L} (a b c : El m) : a.get ι ⊓ b.get ι = c.get ι ↔ a.sub (Nat.card ι) ⊓ b.sub _ = c.sub _ := by
    rw [El.get.eq_1 c, eq_reindex]; congr! 1; ext; simp [El.get]
  exact (e ..).2 (k.three ha hb hc (.inf _) ((e ..).1 h))

omit ha hb hc in
theorem exists_emb (C : Class m.N) (named : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : m.N.Sub ι⦄, C X → ∃ a ∈ t, a.get ι = X) :
    ∃ c : PartialRankEmbedding C m'.N, ∀ (ι : Type) [Finite ι], ∀ a ∈ t, c (a.get ι) = (g a).get ι := by
  have (ι : Type) [Finite ι] (X : m.N.Sub ι) : ∃ Y, ∀ a ∈ t, a.get ι = X → Y = (g a).get ι := by
    by_cases h : ∃ a ∈ t, a.get ι = X
    · obtain ⟨b, hb, rfl⟩ := h
      exact ⟨(g b).get ι, fun a ha e => by simpa [e] using k.dist_eq hb ha ι⟩
    · exact ⟨⊥, fun a ha e => (h ⟨a, ha, e⟩).elim⟩
  choose F e using this
  refine ⟨⟨⟨F _, fun x y => ?_, fun f _ x => ?_, fun f _ x => ?_⟩, fun x => ?_⟩, fun ι _ a h => e ι _ a h rfl⟩ <;> obtain ⟨a, ha, rfl⟩ := named x
  · obtain ⟨b, hb, rfl⟩ := named y
    obtain ⟨c, hc, q⟩ := named (C.inf x y)
    rw [e _ _ a ha rfl, e _ _ b hb rfl, e _ _ c hc q, k.inf ha hb hc q.symm]
  · obtain ⟨c, hc, q⟩ := named (C.map (f := f) x)
    rw [e _ _ a ha rfl, e _ _ c hc q, k.map ha hc q.symm]
  · obtain ⟨c, hc, q⟩ := named (C.comap (f := f) x)
    rw [e _ _ a ha rfl, e _ _ c hc q, k.comap ha hc q.symm]
  · simpa only [e _ _ a ha rfl] using k.rk_eq ha _

end Keeps
end GaussianFoundations.Large
