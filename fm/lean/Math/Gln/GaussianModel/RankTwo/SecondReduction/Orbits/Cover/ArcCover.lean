import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Chart
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Defs

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Topology Finset RankTwoForms.Integers.Orbits
open Polynomial (X C)
open scoped Polynomial
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {a : F.I → Qbar} {s s' : Set Angle} {ε : ℝ}
  {ι κ β 𝔸 : Type} [Finite κ] [Finite ι] {T : F.scale → Qbar[X] → Qbar[X]}

theorem corank_inf_sup_eq_add {L : Lin} [Ranked L] {V V' Y : L.Sub ι} (E : L.Map ι ι) (h : ∀ x, x - E x ∈ V) (h' : ∀ x, E x ∈ V') (k : ∀ x ∈ Y, E x ∈ Y) :
    exc ⊤ (V ⊓ V' ⊔ Y) = exc ⊤ (V ⊔ Y) + exc ⊤ (V' ⊔ Y) := by
  have a : V ⊔ Y ⊔ (V' ⊔ Y) = ⊤ := top_unique <| le_trans (b := V ⊔ V') (fun x _ => Lin.Sub.mem_sup.2 ⟨_, h x, _, h' x, by simp⟩) (by gcongr <;> simp)
  have b : (V ⊔ Y) ⊓ (V' ⊔ Y) = V ⊓ V' ⊔ Y := le_antisymm (fun x m => by
    obtain ⟨⟨v, a, y, b, rfl⟩, v', a', y', b', e⟩ := And.intro (Lin.Sub.mem_sup.1 m.1) (Lin.Sub.mem_sup.1 m.2)
    refine Lin.Sub.mem_sup.2 ⟨v' + E (y' - y), Lin.Sub.mem_inf.2 ⟨?_, add_mem a' (h' _)⟩, _, sub_mem b' (k _ (sub_mem b' b)), by rw [← e]; abel⟩
    convert sub_mem a (h (y' - y)) using 1; rw [eq_sub_of_add_eq e]; abel) (le_inf (by gcongr; simp) (by gcongr; simp))
  have := rk_sup_add_inf (V ⊔ Y) (V' ⊔ Y)
  simp only [excess_of_ge₂ le_top, a, b] at *; linarith

variable (F) in
inductive Turn : (F.scale → Qbar[X] → Qbar[X]) → Prop
  | mul {f} : IsPoly F.Integral f → Turn fun i p => f i * p
  | rotate (φ) : Turn (F.subst 1 (F.angle φ))

theorem Turn.isOper : F.Turn T → IsOper F.Integral T
  | .mul p => .mul p
  | .rotate φ => isOper_subst (one_mem _) (angle_mem φ)

theorem Polys.exists_idempotent (P : F.Polys) (h : a ∈ F.integralSequences) (l : Jordan s) (l' : Jordan s') (o : Disjoint s s') (z : 0 ≤ ε) :
    ∃ e, IsPoly F.Integral e ∧ ∀ y, y - P.high.res.smul e y ∈ P.zeros a s ε ∧ P.high.res.smul e y ∈ P.zeros a s' ε := by
  have p := (isMonic_arc h l' z).poly
  obtain ⟨u, v, x, y, e⟩ := P.high.res.exists_split (comaximal_arcs h l l' o z z) (isMonic_arc h l z).poly p
  refine ⟨_, y.mul p, fun w => ?_⟩
  rw [← Acts.smul_smul _ y p, sub_eq_of_eq_add (e w).symm]
  exact ⟨P.closed_zeros h l z x ⟨w, rfl⟩, P.closed_zeros h l' z y ⟨w, rfl⟩⟩

theorem disjoint_tile {d r r' : ℕ} (n : r ≠ r') : Disjoint (tile d r) (tile d r') := (Set.disjoint_singleton.2 n).preimage _

theorem disjoint_index_lt {d r : ℕ} : Disjoint {θ | Angle.index d θ < r} (tile d r) := Set.disjoint_left.2 fun _ h => Nat.ne_of_lt h

theorem sum_tiles (d : ℕ) (a : ℕ → ℝ) : ∑ r ∈ range d, a r * volume.real (tile d r) = ∑ r ∈ range d, a r / d :=
  sum_congr rfl fun _ m => by rw [volume_tile (mem_range.1 m), mul_one_div]

theorem comaximal_steps (h : a ∈ F.integralSequences) {d r r' : ℕ} {ε'} (n : r ≠ r') (z : 0 ≤ ε) (z' : 0 ≤ ε') :
    Comaximal F.Integral (F.modulus a (F.arc 0 (tile d r)) ε) (F.modulus a (F.arc 0 (tile d r')) ε') := comaximal_arcs h jordan_tile jordan_tile (disjoint_tile n) z z'

namespace Chart
variable (P : F.Chart)

variable (κ) in
def ring : Set (F.K.Res.Map κ κ) := P.conj κ κ '' {T | F.Turn T}

section
variable {Y : F.K.Res.Sub (κ × ι)} (h : Pure (P.ring κ) Y) (z : 0 ≤ ε)
include h z

theorem corank_arc_union (k : ε ≤ Nat.card κ) (l : Jordan s) (l' : Jordan s') (o : Disjoint s s') :
    exc ⊤ ((P.arc 0 (s ∪ s') ε κ).left ι ⊔ Y) = exc ⊤ ((P.arc 0 s ε κ).left ι ⊔ Y) + exc ⊤ ((P.arc 0 s' ε κ).left ι ⊔ Y) := by
  obtain ⟨e, p, m⟩ := P.exists_idempotent (zero_mem _) l l' o z
  rw [← corank_inf_sup_eq_add _ (fun x => Lin.Sub.mem_left.2 fun j => ?_) (fun x => Lin.Sub.mem_left.2 fun j => ?_) (h _ ⟨_, .mul p, rfl⟩)]
  · congr 2; ext
    simp only [Lin.Sub.mem_inf, Lin.Sub.mem_left, P.mem_arc (zero_mem _) l z, P.mem_arc (zero_mem _) l' z, P.mem_arc (zero_mem _) (l.union l') z,
      P.mem_zeros_iff (zero_mem _) l l' o z, forall_and]
  · simpa [P.conj_apply (.mul p)] using! (P.toU_mem_arc l z k).2 (m (P.toZ κ fun i => x (i, j))).1
  · simpa [P.conj_apply (.mul p)] using! (P.toU_mem_arc l' z k).2 (m (P.toZ κ fun i => x (i, j))).2

theorem corank_arc_le_of_mapsTo (l : Jordan s) (l' : Jordan s') {ψ} (o : s.MapsTo (· + ψ) s') : exc ⊤ ((P.arc 0 s ε κ).left ι ⊔ Y) ≤ exc ⊤ ((P.arc 0 s' ε κ).left ι ⊔ Y) := by
  obtain ⟨φ, t⟩ := F.exists_hasAngle ψ
  have i : Function.Injective (P.conj κ κ (F.subst 1 (F.angle φ))) := P.injective_subst (κ := κ) one_ne_zero (angle_mem φ)
  rw [excess_of_ge₂ le_top, excess_of_ge₂ le_top, ← ((P.conj κ κ (F.subst 1 (F.angle φ))).left ι).rk_image_eq ((P.arc 0 s' ε κ).left ι ⊔ Y)
    fun x y e => funext fun p => congrFun (@i (fun k => x (k, p.2)) (fun k => y (k, p.2)) (funext fun k => by simpa using congrFun e (k, p.2))) p.1, Lin.Map.image_sup]
  gcongr <;> refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_
  · simp only [Lin.Sub.mem_left, Lin.Map.left_apply, P.mem_arc (zero_mem _) l z, P.mem_arc (zero_mem _) l' z] at m ⊢
    exact fun j => P.toZ_conj (κ := κ) (Turn.rotate φ).isOper degree_subst _ ▸ P.rotate_mem (zero_mem _) t l l' o z (m j)
  · exact h _ ⟨_, .rotate φ, rfl⟩ x m

theorem excess_top_arc_left_sup_eq_div (k : ε ≤ Nat.card κ) {d r : ℕ} (l : r < d) :
    exc ⊤ ((P.arc 0 (tile d r) ε κ).left ι ⊔ Y) = exc ⊤ (Y ⊔ (P.low.res.deep κ ε).left ι) / d := by
  have p : (0 : ℝ) < d := by norm_cast; omega
  have a {r n : ℕ} (l : r < d) (k : n < d) := P.corank_arc_le_of_mapsTo h z (@jordan_tile d r) (@jordan_tile d n) (ψ := Angle.spot d n - Angle.spot d r) fun θ m => by
    rw [Angle.tile_eq l] at m; rw [Angle.tile_eq k]; exact Set.mem_preimage.2 (Set.mem_of_eq_of_mem (by beta_reduce; abel) (Set.mem_preimage.1 m))
  have b (n : ℕ) (o : 1 ≤ n) (u : n ≤ d) : exc ⊤ ((P.arc 0 {θ | Angle.index d θ < n} ε κ).left ι ⊔ Y) = n * exc ⊤ ((P.arc 0 (tile d r) ε κ).left ι ⊔ Y) := by
    induction n, o using Nat.le_induction with
    | base => simpa using! (a u l).antisymm (a l u)
    | succ n _ e => rw [Angle.index_lt_succ, P.corank_arc_union h z k Angle.jordan_index_lt jordan_tile disjoint_index_lt, e (by omega), (a u l).antisymm (a l u), Nat.cast_succ, add_one_mul]
  have := b d (by omega) le_rfl
  rw [Set.eq_univ_of_forall (s := {θ | Angle.index d θ < d}) (Angle.index_lt (by omega))] at this
  rw [← P.arc_eq_deep z k, sup_comm Y, this, mul_div_cancel_left₀ _ p.ne']

end

theorem hermite (S : Finset β) {a : β → F.I → Qbar} {s : β → Set Angle} {m : β → ℝ} (h : ∀ x, a x ∈ F.integralSequences) (l : ∀ x, Jordan (s x)) (z : 0 ≤ m)
    (c : (S : Set β).Pairwise fun x y => Comaximal F.Integral (F.modulus (a x) (F.arc 0 (s x)) (m x)) (F.modulus (a y) (F.arc 0 (s y)) (m y)))
    (k : ∑ x ∈ S, m x * volume.real (s x) ≤ Nat.card κ) : exc ⊤ (S.inf fun x => P.arc (a x) (s x) (m x) κ) = ∑ x ∈ S, m x * volume.real (s x) ∧
      P.high.res.polys κ (∑ x ∈ S, m x * volume.real (s x)) ⊔ (S.inf fun x => P.arc (a x) (s x) (m x) κ) = ⊤ := by
  have o x (_ : x ∈ S) := isMonic_arc (h x) (l x) (z x)
  have q := IsMonic.prod o
  have e y : y ∈ (S.inf fun x => P.arc (a x) (s x) (m x) κ) ↔ P.toZ κ y ∈ P.high.res.ideal _ :=
    (Lin.Sub.mem_finsetInf.trans (forall₂_congr fun x _ => P.mem_arc (h x) (l x) (z x))).trans (Acts.mem_ideal_prod _ (fun x n => (o x n).poly) c).symm
  constructor
  · rw [Lin.Sub.ext fun y => (e y).trans ((P.toZ_eq y ▸ Acts.emb_mem_ideal _ q).trans Lin.Map.mem_preimage.symm), excess_of_ge₂ le_top, rk_preimage_Φ, Acts.rk_ker_rem' _ q k]; simp
  · refine top_unique fun y _ => Lin.Sub.mem_sup.2 ⟨_, Acts.oper_mem_of_le _ P.isOper_Ψ P.degree_Ψ q.nonneg (P.high.res.rem_mem_polys q (P.high.res.oper κ κ P.Φ y)), _,
      (e _).2 ?_, add_sub_cancel ..⟩
    rw [map_sub, toZ_Ψ, Acts.rem, Acts.emb_oper_of_le _ q.rem fun _ _ => Polynomial.degree_modByMonic_le_left, toZ_eq]; exact Acts.sub_rem_mem _ q _

structure Agrees (𝒜 : Leaf.Polys τ F.K.Res) : Prop where
  sites : 𝒜.sites = P.low.sites
  kernel (v : ℕ) (α m) : 𝒜.kernel (Fin v) v α m = P.low.res.kernel (Fin v) v α m
  quo (v : ℕ) (α) {m} : 0 ≤ m → 𝒜.quo (Fin v) ((Width.N τ).root α m) = P.low.res.quo (Fin v) (F.low.root α m)

structure _root_.RankTwoForms.Points.Far.Origins (F : Far W) [F.Principal] [Zero 𝔸] (o : 𝔸 → F.I → Qbar) : Prop where
  zero : o 0 = 0
  int (a : 𝔸) : o a ∈ F.integralSequences
  apart : Pairwise fun a b => F.Apart (o a) (o b)

variable {𝒜 : Leaf.Polys τ F.K.Res} (e : P.Agrees 𝒜)

@[simps] def cover [Zero 𝔸] {o : 𝔸 → F.I → Qbar} (h : F.Origins o) : Cover 𝒜 𝔸 where
  arc v a d r m := P.arc (o a) (tile d r) (max m 0) (Fin v)
  on_arc _ a _ _ _ := e.sites ▸ P.on_arc (h.int a) jordan_tile (le_max_right ..)
  arc_le _ _ l _ m := (P.mem_arc (h.int _) jordan_tile (le_max_right ..)).2 <|
    P.zeros_le (h.int _) jordan_tile jordan_tile subset_rfl (le_max_right ..) (by gcongr) ((P.mem_arc (h.int _) jordan_tile (le_max_right ..)).1 m)
  excessInfHermite {v d} s m l z k := by
    have sum : ∑ x ∈ s, m x.1 * volume.real (tile d x.2) = ∑ x ∈ s, m x.1 / d := sum_congr rfl fun x m => by rw [volume_tile (l x m), mul_one_div]
    have := (P.hermite (κ := Fin v) s (fun x => h.int x.1) (fun x => @jordan_tile d x.2) (fun x => z x.1) (fun x _ y _ n => by
      by_cases e : x.1 = y.1
      · dsimp only; rw [e]; exact comaximal_steps (h.int _) (fun k => n (Prod.ext e k)) (z _) (z _)
      · exact (h.apart e).comaximal (h.int _) (h.int _) jordan_tile jordan_tile (z _) (z _)) (by simpa only [sum, Nat.card_fin])).1
    simpa only [sum, max_eq_left (show 0 ≤ m _ from z _)] using this
  ring v := P.ring (Fin v)
  on_ring := fun ⟨_, t, k⟩ => e.sites ▸ k ▸ P.on_conj (Turn.isOper t)
  split p l z k := by
    rw [h.zero, max_eq_left z, P.excess_top_arc_left_sup_eq_div p z (by simpa) l, e.kernel, Acts.kernel, Acts.polys_eq_top _ (by simp), top_inf_eq]; rfl

def origin (α : Qbar) (i : F.I) : Qbar := -(P.c i * F.origin α i)

theorem over_origin (α) : P.Over (P.origin α) fun _ => α := ⟨F.const_mem α, by
  convert (Solves.int (-P.c)).mul (F.solves_origin α) <;> simp [origin, funext_iff]⟩

theorem standard (h : F.Origins P.origin) : (P.cover e h).Standard where
  zeros_le {v d r m} α _ z _ := by
    rw [e.kernel, Acts.kernel_eq _ (fun _ => F.integral_pow (F.const_mem α)) z, cover_arc, max_eq_left z]
    exact inf_le_right.trans ((P.over_origin α).ker_le jordan_tile z)
  affine v k φ β n := by
    obtain ⟨j, t⟩ := F.exists_hasAngle φ
    have b := add_mem (h.int β) (angle_mem j)
    have o := isOper_subst (F.const_mem (intEmb k)) b
    refine ⟨_, e.sites ▸ P.on_conj o, P.injective_subst ((map_ne_zero_iff _ intEmb_injective).2 n) b, fun α d r e n m _ _ z _ x => Lin.Map.image_le_iff.2 fun w i => ?_⟩
    rw [Lin.Map.mem_preimage, cover_arc, P.mem_arc (h.int _) jordan_tile (le_max_right ..), P.toZ_conj o degree_subst]
    refine P.subst_mem (h.int _) (h.int _) k t (fun i => ?_) jordan_tile jordan_tile x (le_max_right ..) ((P.mem_arc (h.int _) jordan_tile (le_max_right ..)).1 i)
    simp only [origin, map_add, Pi.add_apply, show F.origin (intEmb k * α) i = intEmb k * _ from F.origin_mul k α i]; ring

end Chart
end RankTwoForms.Points.Far
