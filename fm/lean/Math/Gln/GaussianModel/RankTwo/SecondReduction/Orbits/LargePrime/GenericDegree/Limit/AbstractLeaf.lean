import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.ProportionAndDegree

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Integers.Orbits Finset Points Points.Far
open scoped Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {𝔸 : Type} [Zero 𝔸] {M c σ d η : ℝ} {v : ℕ}

theorem Integers.Orbits.Cover.Bezout.of_cofinite {K : Lin} [Tensor K] {𝒜 : Leaf.Polys τ K} {Z : Integers.Orbits.Cover 𝒜 𝔸} {A A' : Adele → 𝔸 → K.Sub Unit} {J : Adele → K.Sub (Fin v)}
    (h : Z.Bezout A' J M c) (e : ∀ θ, ∀ᶠ a in cofinite, A' θ a = A θ a) : Z.Bezout A J M c := fun t η p => (h t _ (half_pos p)).mono fun d h => by
  obtain rfl | v0 := v.eq_zero_or_pos
  · exact h.mono fun _ h s n m => le_trans (excess_mono₃ le_rfl fun x _ => Subsingleton.elim 0 x ▸ zero_mem _) ((h s n m).trans (by linarith))
  obtain ⟨b, k⟩ := (eventually_cofinite.1 ((eventually_all_finset (range d)).2 fun (r : ℕ) _ => (e (Angle.node d r)).and (e (Angle.node d r + t)))).exists_finset
  filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (((by fun_prop : Continuous fun ε : ℝ => ∑ _x ∈ b ×ˢ range d, ε / d).tendsto' 0 0 (by simp)).eventually_le_const
    (by positivity : 0 < min (v : ℝ) (η / 2)))] with ε h (z : 0 < ε) (l : _ ≤ _) s n m
  rw [le_min_iff] at l
  have := (excess_inf_le₂ ..).trans (add_le_add (h s n m) ((Z.excessInfHermite (v := v) (b ×ˢ range d) (fun _ => ε) (by simp) (fun _ => z.le) l.1).trans_le l.2))
  refine le_trans (excess_mono₃ le_rfl (Finset.le_inf fun r i => le_trans (inf_le_inf_right _ (Finset.inf_le i)) (le_inf (inf_le_left.trans inf_le_left)
    (Finset.le_inf fun a j => ?_)))) (this.trans (by linarith))
  by_cases u : a ∈ b
  · exact inf_le_right.trans (Finset.inf_le_of_le (mk_mem_product u i) le_sup_left)
  · obtain ⟨x, y⟩ := not_not.1 ((k a).not.1 u) r i
    exact inf_le_left.trans (inf_le_right.trans (Finset.inf_le_of_le j (by rw [x, y])))

namespace Points.Far.Polys.Sharp
variable {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {P : F.Chart} {A : F.Pt → F.K.Sub Unit} {B : Bounds} {𝒜 : Leaf.Polys τ F.K.Res}
  {x : Row ℕ P.low} (h : P.Sharp A σ d) (a : P.System A B) (t : Tendsto (rank A) Leaf.long (𝓝 σ)) (pt : ∀ k i, x.pt k i = k * intEmb (F.p i.1).gen / P.c i.1)
include h a t pt

theorem bezout (e : P.Agrees 𝒜) {o : 𝔸 → F.I → Qbar} (O : F.Origins o) (M m : ℝ) (p : 0 < η) : ∃ ε > 0, ∀ᶠ g in Leaf.long, ∀ D, Thin ε D → mass D ≤ m →
    (P.cover e O).Bezout (fun θ a => ValuedField.red (onLeaf A g o θ a)) (v := v) (fun _ => ⊤) M
      (rank A g * v + (d + η) - ∫ θ in Adele.cell 1, x.torsion (fun k => A (F.fixed (g * slide θ) k)) D (rank A g)) := by
  obtain ⟨N, z, N₁, N₂⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (m + 2 * M)).and (eventually_ge_atTop (v + m)))).exists
  obtain ⟨γ, q, small⟩ := exists_pos_mul_lt p (2 * N + 1)
  obtain ⟨ε, pos, A', off, u, k⟩ := h N z γ q
  let A₁ (z) := if exc (A' z) (A z) ≤ γ then A z else ⊤
  have o₁ (z) : On P.low.sitesᶜ (A₁ z) := by unfold A₁; split; exacts [a.off z, Class.top _]
  replace u : F.Usually fun z => A₁ z = A z := u.mono fun _ h => ite_eq_left h
  refine ⟨ε, pos, (k.and (t.eventually_const_le (sub_lt_self σ q))).mono fun g ⟨k, l⟩ D thin n => ?_⟩
  have eq (θ) : onLeaf A₁ g (fun (k : ℕ) i => k * intEmb (F.p i).gen) θ = fun k => A (F.fixed (g * slide θ) k) := funext (u.fixed _)
  refine Cover.Bezout.of_cofinite (A' := fun θ a => ValuedField.red (onLeaf A₁ g o θ a)) ?_ fun θ => (u.orbits (g * slide θ) O.int O.apart).mono fun _ => congrArg (ValuedField.red ·)
  refine Chart.bezout_of_windows e O (x := x) (w := fun (k : ℕ) i => k * intEmb (F.p i).gen) (M' := N) o₁ (fun θ => eq θ ▸ Chart.collision_fixed a pt thin.nonneg _) pos thin (by linarith)
    (fun V w => ?_) (fun _ _ _ => by simp) ((Chart.circle a pt g).continuous_torsion thin.nonneg) fun θ _ _ l => ?_
  · have V0 := v.cast_nonneg.trans w.1
    exact ((k V ⟨V0, by linarith [w.2]⟩).rankLe_of_excess_le o₁ off q.le fun z => by unfold A₁; split; exacts [‹_›, (excess_eq_zero₂.2 le_top).trans_le q.le]).mono le_rfl le_rfl
      (by nlinarith [w.2]) le_rfl
  · simpa only [eq, excess_eq_zero₂.2 le_top, add_zero] using! (Chart.collision_fixed a pt thin.nonneg (g * slide θ)).exists_count (Chart.rank_nonneg a g) l

theorem nearly {o : Qbar → F.I → Qbar} {e : P.Agrees 𝒜} {O : F.Origins o} {J b S} (u : (P.cover e O).IsSurface (fun g a => ValuedField.red (A (F.dir g (o a)))) J (rank A) b S)
    (s) {N} (w : (P.cover e O).Moves N) (v0 : 0 < v) (M m : ℝ) (p : 0 < η) : ∃ ε > 0, ∀ᶠ g in Leaf.long, ∀ D, Thin ε D → mass D ≤ m → ∀ n,
      d + η ≤ rank A g * n + ∫ θ in Adele.cell 1, x.torsion (fun k => A (F.fixed (g * slide θ) k)) D (rank A g) → (Cover.Standard.leaf s w).Nearly ((u.marked s w).fn g) n v M := by
  obtain ⟨ξ, q, small⟩ := exists_pos_mul_lt (half_pos p) M
  obtain ⟨ε, pos, k⟩ := h.bezout a t pt e O (v := v) (v / ξ) m (half_pos p)
  exact ⟨ε, pos, k.mono fun g k D thin l n i => u.nearly s w v0 q (k D thin l) (by linarith)⟩

end Points.Far.Polys.Sharp
end RankTwoForms
