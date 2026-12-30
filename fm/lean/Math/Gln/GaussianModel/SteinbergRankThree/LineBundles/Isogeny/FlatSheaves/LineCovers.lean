import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SurfaceSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.DirectImage
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Filter Topology
open scoped UpperHalfPlane

theorem apart_fibre {τ : ℍ} {α : Type*} {y : α → ℂ} {n : ℕ} (ap : Apart τ y) :
    Apart τ fun p : α × Fin n × Fin n => (y p.1 + smallPeriod τ p.2) / n := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h ⟨r, e⟩
  have z : (n : ℂ) ≠ 0 := mod_cast p.1.pos.ne'
  replace e : period τ ((n : ℤ) • r - ((p.1.1 : ℤ), (p.2.1 : ℤ)) + ((q.1.1 : ℤ), (q.2.1 : ℤ))) = y i - y j := by
    rw [map_add, map_sub, map_zsmul, e]; simp [smallPeriod]; field
  obtain rfl : i = j := by_contra fun h => ap h ⟨_, e⟩
  rw [sub_self, map_eq_zero_iff _ (period_injective τ), Prod.ext_iff] at e
  have k {a b : Fin n} {r : ℤ} (e : n * r - a.1 + b.1 = 0) : a = b :=
    Fin.ext ((Nat.modEq_of_dvd ⟨-r, by linarith⟩).eq_of_lt_of_lt a.2 b.2)
  exact h (congrArg _ (Prod.ext (k e.1) (k e.2)))

variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι] {d n : ℕ} {c : ℂ}
  {φ : ℂ → M} {Φ : ℂ → ℂ → M} {B : Submodule S (ℂ → M)} {f : Bool} {s : ι → ℤ}

namespace IsFlat
variable [HasDim S] {τ : ℍ} {Γ : Line S M} (h : IsFlat τ Γ) (B) [FinDim B]
include h
omit [Algebra ℂ S] [IsScalarTower ℂ S M]

theorem finDim_plane (d : ℤ) (c : ℂ) : FinDim (plane (Γ d c) B) := by
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin d.toNat) Set.countable_empty
  have : FinDim ((plane (Γ d c) B).map (.funLeft S _ y)) := .of_le (B := .pi .univ fun _ => B) (by rintro _ ⟨Φ, m, rfl⟩ i -; exact m.2 _)
  exact .of_map (.funLeft S _ y) fun _ m z => h.plane_eq_zero m ap (by simp) (congrFun z)

theorem realDim_plane_twist_eq (d : ℤ) (c c' : ℂ) : realDim (plane (Γ d c) B) = realDim (plane (Γ d c') B) := by
  suffices ∀ c c', realDim (plane (Γ d c) B) ≤ realDim (plane (Γ d c') B) from (this ..).antisymm (this ..)
  intro c c'
  have := h.finDim_plane B
  refine realDim_le_of_injOn (.funLeft S _ (· + (c' - c) / d)) (fun Φ m => ?_) fun Φ _ e => funext fun y => by simpa using congrFun e (y - (c' - c) / d)
  obtain rfl | z := eq_or_ne d 0
  · simp [h.plane_eq_zero m (y := Empty.elim) Subsingleton.pairwise le_rfl nofun]
  · have := h.plane_shift m ((c' - c) / d)
    rwa [mul_div_cancel₀ _ (mod_cast z), add_sub_cancel] at this

end IsFlat

namespace Sheaf
variable {τ : Bool → ℍ} (F : Sheaf S M ι τ) (z : s ≠ 0) (p : 0 < n)
include z p

theorem join_mem {ψ : Fin n × Fin n → ℂ → M} (m : ∀ q, ψ q ∈ F.Γ f s d (c - smallPeriod (τ f) q / n)) :
    joinPieces (τ f) ψ ∈ F.Γ f ((n : ℤ) • s) (n ^ 2 * d) (n * c) := by
  have k : (n : ℤ) ≠ 0 := by omega
  convert sum_mem fun q (_ : q ∈ Finset.univ) => Line.cast (c' := n * c) ((F.flat f (smul_ne_zero k z)).mul
    (expUnit_mem (a := smallPeriod (τ f) q) (period_mem _)) (F.scale z k (m q))) (add_zero _) (by simp [mul_sub, mul_div_cancel₀, p.ne'])
  ext; simp [joinPieces]

theorem split_mem (m : φ ∈ F.Γ f ((n : ℤ) • s) (n ^ 2 * d) (n * c)) (q : Fin n × Fin n) :
    splitPiece (τ f) d c φ q ∈ F.Γ f s d (c - smallPeriod (τ f) q / n) := by
  have h := F.flat f z; have h' := F.flat f (smul_ne_zero (by omega : (n : ℤ) ≠ 0) z)
  obtain ⟨y, ap, -⟩ := exists_apart (τ f) (Fin d) Set.countable_empty
  choose ψ k e using fun q : Fin n × Fin n => h.exists_eval ap (d := d) (by simp) (c - smallPeriod (τ f) q / n) fun i => splitPiece (τ f) d c φ q (y i)
  suffices φ = joinPieces (τ f) ψ by rw [this, split_join fun q => h.automorphic (k q)]; exact k q
  refine h'.ext m (F.join_mem z p k) (apart_fibre (n := n) ap) (by simp; linarith) fun i => ?_
  rw [← join_split (τ := τ f) (d := d) (c := c) p φ]
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  rw [mul_div_cancel₀ _ (mod_cast p.ne'), smallPeriod, h.automorphic (k q), (h'.automorphic m).splitPiece q, e]

theorem plane_split (m : Φ ∈ plane (F.Γ f ((n : ℤ) • s) (n ^ 2 * d) (n * c)) B) (q : Fin n × Fin n) :
    splitPiece (τ f) d c Φ q ∈ plane (F.Γ f s d (c - smallPeriod (τ f) q / n)) B :=
  ⟨fun x => by convert F.split_mem z p (m.1 x) q; simp [splitPiece, fibreMean],
    fun _ => sum_mem fun _ _ => B.smul_of_tower_mem _ (B.smul_of_tower_mem _ (m.2 _))⟩

variable [HasDim S] (B) [FinDim B]

theorem realDim_plane_cover (f : Bool) (d : ℕ) (c c' : ℂ) : realDim (plane (F.Γ f ((n : ℤ) • s) (n ^ 2 * d) c') B) = n ^ 2 * realDim (plane (F.Γ f s d c) B) := by
  have h := F.flat f z; have := h.finDim_plane B
  let A := Submodule.pi .univ fun q : Fin n × Fin n => plane (F.Γ f s d (c - smallPeriod (τ f) q / n)) B
  let j : (Fin n × Fin n → ℂ → ℂ → M) →ₗ[S] ℂ → ℂ → M :=
    ⟨⟨joinPieces (τ f), fun _ _ => by ext1; simp [joinPieces, Finset.sum_add_distrib]⟩, fun r _ => by ext1; simp [joinPieces, Finset.smul_sum, smul_comm r]⟩
  have e : plane (F.Γ f ((n : ℤ) • s) (n ^ 2 * d) (n * c)) B = A.map j := by
    refine le_antisymm (fun Φ m => ⟨_, fun q _ => F.plane_split z p m q, join_split p Φ⟩) ?_
    rintro _ ⟨Ψ, m, rfl⟩
    refine ⟨fun x => ?_, fun y => sum_mem fun q _ => B.smul_of_tower_mem _ ((m q trivial).2 _)⟩
    convert F.join_mem z p fun q => (m q trivial).1 x; simp [j, joinPieces]
  rw [(F.flat f (smul_ne_zero (by omega) z)).realDim_plane_twist_eq B _ c' (n * c), e, realDim_map_eq, realDim_pi]
  · simp [h.realDim_plane_twist_eq B d (_ - _) c, sq]
  · intro Ψ m (e : joinPieces _ _ = _)
    rw [← split_join (τ := τ f) (d := d) (c := c) (ψ := Ψ) fun q a y => funext fun x => h.automorphic ((m q trivial).1 x) a y, e]
    ext; simp [splitPiece, fibreMean]

theorem spread (f : Bool) (d : ℕ) (k : ℤ) (a c : ℂ) :
    (n ^ 2 * d - k - 3) * realDim ((plane (F.Γ f ((n : ℤ) • s) k a) B).map (.proj 0)) ≤ n ^ 2 * realDim (plane (F.Γ f s d c) B) := by
  obtain l | l := le_total (n ^ 2 * d - k - 3) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mod_cast l) (realDim_nonneg _)).trans (mul_nonneg (sq_nonneg _) (realDim_nonneg _))
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le l
  have h := F.flat f (smul_ne_zero (by omega : (n : ℤ) ≠ 0) z); have := h.finDim_plane B
  obtain ⟨y, ap, -⟩ := exists_apart (τ f) (Fin m) Set.countable_empty
  rw [← F.realDim_plane_cover B z p f d c 0, show (n ^ 2 * d - k - 3 : ℝ) = m from mod_cast e]
  refine le_trans (by simp [realDim_pi]) ((realDim_mono (A := .pi .univ fun _ => (plane (F.Γ f ((n : ℤ) • s) k a) B).map (.proj 0)) ?_).trans
    (realDim_map_le (.funLeft S _ y) _))
  rw [← Submodule.iSup_map_single, iSup_le_iff]
  rintro i _ ⟨_, ⟨Φ, u, rfl⟩, rfl⟩
  obtain ⟨Ψ, u, v⟩ := h.plane_pad u le_rfl 0 (y i)
  obtain ⟨g, q, w⟩ := Sec.exists_eval ap (d := m + 1) (by simp) 0 (Pi.single i 1)
  refine ⟨_, by simpa only [show k + 2 + (m + 1) = n ^ 2 * d by omega, add_zero, SetLike.mem_coe] using h.plane_mul q u, funext fun j => ?_⟩
  obtain rfl | b := eq_or_ne j i <;> simp [*]

omit p

theorem le_realDim_plane {ρ r C : ℝ} (l : 0 ≤ r)
    (h : ∃ᶠ n : ℕ in atTop, ∃ (k : ℤ) (a : ℂ), k ≤ ρ * n ^ 2 + C ∧ r ≤ realDim ((plane (F.Γ f ((n : ℤ) • s) k a) B).map (.proj 0))) (d : ℕ) (c : ℂ) :
    (d - ρ) * r ≤ realDim (plane (F.Γ f s d c) B) := by
  have t := ((tendsto_const_div_pow (C + 3) 2 two_ne_zero).const_sub (d - ρ)).mul_const r
  rw [sub_zero] at t
  refine le_of_tendsto_of_frequently t ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨⟨k, a, u, v⟩, p⟩
  obtain w | w := le_total (d - ρ - (C + 3) / n ^ 2) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg w l).trans (realDim_nonneg _)
  have q : (0 : ℝ) < n ^ 2 := by positivity
  grw [v, ← mul_le_mul_iff_right₀ q, ← F.spread B z p f d k a c, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [mul_sub, mul_div_cancel₀ _ q.ne']; linarith) (realDim_nonneg _)

end Sheaf
