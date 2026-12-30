import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.LimitModule
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.KoszulSupport

namespace SteinbergRankThree.Picard
open Finset Filter Local Pieces

theorem Local.exists_ring {M : Type} [AddCommGroup M] (s : Set (AddMonoid.End M)) (h : ∀ f ∈ s, ∀ g ∈ s, f * g = g * f) :
    ∃ (A : Type) (_ : CommRing A) (_ : Module A M), FaithfulSMul A M ∧ (∀ f, ∃ a, f ∈ s → Module.toAddMonoidEnd A M a = f) ∧
      ∀ n (x y : Fin n → A), Acyclic M x → (∀ c c', x c * y c' = x c' * y c) → ∃ φ, ∀ c, x c * φ = y c := by
  let A := Subring.centralizer s.centralizer
  let _ : CommRing A :=
    { A.toRing with mul_comm a b := Subtype.ext (Set.centralizer_centralizer_comm_of_comm (fun f m g n _ => h f m g n) _ a.2 _ b.2) }
  refine ⟨A, inferInstance, inferInstance, ⟨fun e => Subtype.ext (DFunLike.ext _ _ e)⟩,
    fun f => (em (f ∈ s)).elim (fun m => ⟨⟨f, Set.subset_centralizer_centralizer m⟩, fun _ => rfl⟩) fun m => ⟨0, m.elim⟩, fun n x y a e => ?_⟩
  choose φ k using fun v : M => a.exists_eq (w := (y · • v)) fun c c' => by rw [smul_smul, smul_smul, e]
  have inj {v w : M} (e : ∀ c, x c • v = x c • w) : v = w := sub_eq_zero.1 (a.eq_zero fun c => by rw [smul_sub, e, sub_self])
  refine ⟨⟨.mk' φ fun v w => inj fun c => by rw [smul_add, k, k, k, smul_add], fun g m => DFunLike.ext _ _ fun v => inj fun c => ?_⟩,
    fun c => Subtype.ext (DFunLike.ext _ _ fun v => k v c)⟩
  have t (a : A) v : g (a • v) = a • g v := DFunLike.congr_fun (a.2 g m) v
  change x c • g (φ v) = x c • φ (g v); rw [← t, k, k, t]

namespace Cox

variable {Λ S Ω : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S}

theorem exists_operators (U : Filter Ω) (Y : Ω → C.Slice) (o : Ω → C.Net → ℤ) (mem : ∀ j, ∀ᶠ ω in U, j ∈ (Y ω).F)
    (deep : ∀ a : C.Net →₀ ℤ, ∀ᶠ ω in U, (Y ω).Inside (o ω + a)) : ∃ (A : Type) (_ : CommRing A), Nonempty <|
      C.Operators (fun d s => ∀ᶠ ω in U, (Y ω).Kills d s)
        (fun {n} d => ∀ᶠ ω in U, ∑ I : Finset (Fin n), (-1) ^ #I * (Y ω).rank (o ω + ⇑(∑ i ∈ I, d i)) = 0) A := by
  let Z : Slices Ω C := ⟨U, Y, o, mem, deep⟩
  obtain ⟨A, _, _, _, lift, div⟩ := exists_ring {f | ∃ d, ∃ s ∈ C.sec (C.line d), Z.op d s = f} <| by
    rintro _ ⟨d, s, h, rfl⟩ _ ⟨e, t, k, rfl⟩; rw [← Z.op_mul h k, ← Z.op_mul k h, add_comm, mul_comm]
  choose l hl using lift
  set i := Module.toAddMonoidEnd A Z.pieces.All
  have inj : Function.Injective i := fun _ _ e => eq_of_smul_eq_smul (α := Z.pieces.All) (DFunLike.congr_fun e)
  have e {d s} (h : s ∈ C.sec (C.line d)) := hl _ ⟨d, s, h, rfl⟩
  have hd {d s} (h : s ∈ C.sec (C.line d)) : HasDeg (i (l (Z.op d s))) (toInt d) := by rw [e h]; exact (Z.induces h).hasDeg
  have ac (j : C.Net) : Acyclic Z.pieces.All fun c => l (Z.op (.single j 1) (j.x c)) := fun v => by
    have h := Z.exact j (v := v); rwa [← funext fun c => e (j.x_mem_line c)] at h
  refine ⟨A, inferInstance, ⟨⟨fun d => {a | HasDeg (i a) d}, fun d s => l (Z.op d s), hd, fun h k => inj ?_, fun h k => inj ?_, fun h k => inj ?_,
    fun j φ h => inj (DFunLike.ext _ _ fun v => ?_), fun j d y h k => ?_, fun {n d φ} h k => ?_⟩⟩⟩
  · rw [map_add, e h, e k, e (add_mem h k), Z.op_add h k]
  · rw [map_mul, e h, e k, e (by rw [map_add]; exact C.mul_mem h k), Z.op_mul h k]
  · rw [map_zero, e h, Z.op_zero h k]
  · rw [map_zero]; exact (ac j).eq_zero (v := φ • v) fun c => by rw [smul_smul, h, zero_smul]
  · obtain ⟨φ, k⟩ := div _ _ y (ac j) k
    refine ⟨φ, HasDeg.of_mul (fun c => by simpa using hd (j.x_mem_line c)) h (s := fun c => i (l (Z.op (.single j 1) (j.x c))))
      (fun _ => (ac j).eq_zero) fun c v => ?_, k⟩
    rw [← k, map_mul]; rfl
  · have a : Acyclic Z.pieces.All φ := by_contra fun a =>
      let ⟨𝔭, p, m, q⟩ := exists_prime a; let ⟨j, k⟩ := k 𝔭 p m; let ⟨c, q⟩ := q _ _ (ac j); q (k c)
    obtain ⟨r, s⟩ := exists_size Z.U fun ω => (Z.Y ω).E.L
    have t := euler (φ := fun c => i (φ c)) h r fun v => ⟨a v, fun ⟨w, e⟩ => e ▸ Support.diff_diff (f := φ) w⟩
    simp only [Slices.pieces, s, ← Germ.coe_coeAddHom, ← map_sub, ← map_zsmul, ← map_sum] at t
    refine (Germ.coe_eq.1 t).mono fun ω t => ?_
    simp only [Finset.sum_apply, Pi.smul_apply] at t; simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using! t

end Cox

end SteinbergRankThree.Picard
