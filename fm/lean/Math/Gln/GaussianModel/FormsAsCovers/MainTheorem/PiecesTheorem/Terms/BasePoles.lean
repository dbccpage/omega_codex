import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TupleOverCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.PoleSpans

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along

variable {P R Ω : Type} [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h u v : Deg H} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {B : Ground} {A : B.Tame tripleUltrafilter}

theorem isPolar_mul {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H} {R : Inner Y H A} {G : R.Folding deg} {x y s t} (h : G.IsPolar u x s) (k : G.IsPolar v y t)
    (p : Limit.IsConvex u.1 ∧ 0 ≤ u.1) (q : Limit.IsConvex v.1 ∧ 0 ≤ v.1) : G.IsPolar (u + v) (x * y) (s * t) := fun i l => by
  have c : Limit.IsConvex (deg i + (u + v)).1 := (G.isConvex i).add (p.1.add q.1)
  have j (r) : Joins (deg r + v) (deg i + (u + v)) (s i r) := ⟨(k r l).1.2, c, by rw [← add_assoc, add_sub_add_right_eq_sub]; exact (h i r).1.mem⟩
  have up : Joins (Y := Y) (deg i + u) (deg i + (u + v)) 1 := ⟨(h i l).1.2, c, fun _ => Y.all.one (by rw [← add_assoc, add_sub_cancel_left]; exact q.2)⟩
  rw [G.tile_mul, Matrix.mul_sum, Finset.sum_congr rfl fun r _ => show _ = R.act (deg l) (deg i + (u + v)) (s i r * t r l) by
    rw [← mul_one (1 : ℕ × ℕ × ℕ → Y.Ring), ← R.mul (G.joins_pole p.1 p.2 i) up, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (G.tile i r x), (h i r).2, R.mul (h i r).1 up,
      ← R.mul (k r l).1 (j r), ← (k r l).2, ← Matrix.mul_assoc, R.mul (G.joins_pole q.1 q.2 r) (j r), mul_one, one_mul]]
  exact R.act_sums (h i l).1.1 c fun r => (j r).mul (k r l).1

variable [OpField R] [OpField Ω] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {N : Sites T A} {φ : R →ₒ Ω} {W : Yoneda.Plane Ξ φ T.reserved}

theorem hasPole {V : Piece N Z ω o h n} {p : V.inner.Poles N.splits} (one : ∀ {u y}, p.Mem u y → y = 1 ∧ 0 ≤ u.1) {x} (m : x ∈ (V.plain p).ops) : V.HasPole p x :=
  (Piece.exists_polar one m).imp fun _ => .imp fun _ => .imp_left fun m => ⟨m, (one m).2⟩

set_option maxHeartbeats 800000 in
theorem Piece.hasAdmissiblePoles_basePoles (V : Piece N Z ω o h n) (c : B.Cell tripleUltrafilter) (spans : Sites.IsSpanning N W V.Q o) (unit : (Sites.poles c V.R).Mem (T.deg 1) 1) (cv : Limit.IsConvex h.1)
    (thin : ∀ v {U : P → ℝ}, Limit.IsConvex U → ∃ p, (T.deg v).1 p < U p + h.1 p) : V.HasAdmissiblePoles (Sites.basePoles (R := V.R) c) := by
  set p := Sites.basePoles (R := V.R) c
  have one {u y} (m : p.Mem u y) : y = 1 ∧ 0 ≤ u.1 := ⟨m.1.2, m.1.1.2⟩
  replace unit : p.Mem (T.deg 1) 1 := ⟨unit, 0, 1, .zero, (zero_add _).le⟩
  refine ⟨fun {x} m => ⟨1, 1, by simp, rfl, by simpa only [mul_one] using ⟨hasPole one (.inl ⟨1, V.G.fold.map_one⟩), hasPole one m, hasPole one (.inl ⟨1, V.G.fold.map_one⟩)⟩⟩, unit,
    .closure (V.plain p).ops, fun _ _ _ _ k a m l => k a ⟨Submonoid.subset_closure m, l⟩, le_rfl, fun g f => Submonoid.closure_le (S := (Submonoid.closure _).comap (MulDistribMulAction.toMonoidHom _ g)) |>.2
    fun _ m => Submonoid.subset_closure ((V.plain p).copy f m), fun S count apart X X' on _ all x ⟨mem, off⟩ => ?_⟩
  obtain ⟨u, s, m, polar⟩ : ∃ u s, p.Mem u 1 ∧ V.G.IsPolar u x s := by
    refine Submonoid.closure_induction (fun _ => Piece.exists_polar one) (Piece.exists_polar one (.inl ⟨1, V.G.fold.map_one⟩)) ?_ mem
    rintro _ _ - - ⟨u, _, a, i⟩ ⟨v, _, b, j⟩
    exact ⟨u + v, _, mul_one (1 : Subring.center Y.Ring) ▸ p.mul a b, isPolar_mul i j ⟨p.isConvex a, (one a).2⟩ ⟨p.isConvex b, (one b).2⟩⟩
  have rows : B.rows ⊆ Sᶜ := Set.subset_union_left.trans apart.subset_compl_right
  obtain ⟨C, out, few, there⟩ := off.exists_countable
  obtain ⟨w, -, rfl, lies⟩ := exists_idem_off (S := C \ (B.rows ∪ S)) (few.mono Set.sdiff_subset) (On.mono on fun _ m k => k.2 m)
  obtain ⟨D, far, more, lies⟩ := lies.exists_countable
  have back : N.site '' (N.site ⁻¹' (S ∪ D)) = (S ∪ D) ∩ B.rowsᶜ := by rw [Set.image_preimage_eq_inter_range, N.range_site]
  obtain ⟨e, rfl⟩ : ∃ e : Op A.L, e.ker = X' := by
    obtain ⟨q, i, rfl⟩ := exists_idem X'
    exact ⟨1 - q, by rw [← Op.range_one_sub (IsIdempotentElem.one_sub i), sub_sub_cancel]⟩
  have iff (x) : img x w.range ≤ e.ker ↔ e * x * w = 0 := by
    rw [← norm_eq_zero, ← Op.rk_range, ← img_range, img_mul, Stable.rk_img, ← excess_eq_rank_sub_rank_inf₂, excess_eq_zero₂]
  refine (iff x).2 (spans.mul_eq_zero V.R V.G ((count.union more).preimage N.site.injective) (lies.mono (by rw [back]; clear * -; grind))
    (fun x s k off => ?_) (one m).2 m.2 (fun i l => ?_) polar (there.mono (by rw [back]; clear * - out far; grind)))
  · replace off : Lies Sᶜ x := off.mono (by rw [back]; clear * - rows; grind)
    rw [show x = ∑ i, ∑ l, (V.G.row i * V.G.tile i l x * V.G.col l) () () from (V.G.sum_tile x).symm.trans (by
      simp only [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_mul]; exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => (iff _).1 (all _ ⟨⟨.inr ⟨i, l, _, ⟨?_, V.G.one_tile .., _, _, _, unit, k i l⟩, rfl⟩,
      _, Piece.isPolar_entry unit (one unit).2 (V.G.one_tile ..) (k i l).1 (k i l).2⟩, ?_⟩)
    · obtain ⟨W, mem, e, -⟩ := p.inv unit (V.G.isConvex i)
      rw [show V.G.tile i l x = W * V.inner.act _ _ (s i l) by rw [← (k i l).2, ← Matrix.mul_assoc]; exact ((congrArg (· * _) e).trans (V.G.one_tile ..)).symm]
      exact Inner.mul_mem mem (Inner.act_mem (k i l).1)
    have u (q) : V.G.U () q ∈ lying _ Sᶜ := (((lies_prod.1 V.G.lies).1.apply _).apply _).mono rows
    have v (q) : V.G.V q () ∈ lying _ Sᶜ := (((lies_prod.1 V.G.lies).2.apply _).apply _).mono rows
    exact (lying _ Sᶜ).sum_mem fun _ _ => mul_mem (Subring.sum_mem _ fun _ _ => mul_mem (u _) (mul_mem (mul_mem (v _) off) (u _))) (v _)
  rw [ω.deg_eq]
  obtain ⟨W, v, c, le⟩ := m.2
  exact (le_or_gt (ω.level d l) (ω.level d i)).imp (fun le => by beta_reduce; rw [sub_eq_add_neg, ← sub_nsmul _ le]; exact nsmul_mem (S := (convex P).Convex) cv _) fun lt s j =>
    Ends.seq_null cv (fun k => (thin v (k.add c)).imp fun p l => by have := le p; simp only [Pi.add_apply] at this l; linarith only [this, l]) lt j.mem

end FormsAsCovers.Summit.Prime.Term
