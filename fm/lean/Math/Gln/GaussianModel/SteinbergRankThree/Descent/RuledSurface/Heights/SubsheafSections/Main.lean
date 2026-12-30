import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Flow
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.LargeScale

namespace SteinbergRankThree.Descent.Base.Flow
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety
variable {G : HaarGroup} {B : Base G} {Φ : B.Flow} {N : B.SurfaceClass} {Z A S : B.Ω.Sub Unit} {s y ε Λ : ℝ}

theorem dot_poles_of_eq (h : Φ.cl s N = Real.exp s • N) (z : B.V.Sheaf Z) : N ⬝ B.V.poles ((Φ.fn s).emb Z) = Real.exp s * (N ⬝ B.V.poles Z) := by
  have e : Φ.cl s N ⬝ Φ.cl s (B.V.poles Z) = Real.exp s ^ 2 * (N ⬝ B.V.poles Z) := by simp [cl]
  simpa [h, Φ.poles_fn s z, sq, mul_assoc] using e

theorem counts_of_fn (h : Φ.Scales N) (z : B.V.Sheaf Z) (a : B.v.field A) (k : B.V.const S)
    (c : Counts N ((Φ.fn s).emb Z) ((Φ.fn s).emb A) ((Φ.fn s).emb S) (Real.exp s * y) (Real.exp s * Λ) (Real.exp s * ε)) : Counts N Z A S y Λ ε := by
  have p := Real.exp_pos s
  have sheaf := (Φ.sheaf_fn s a).1 c.sheaf
  have rk_eq {X : B.Ω.Sub Unit} (x : B.v.field X) : rk ((Φ.fn s).emb X) = rk X := (Φ.fn s).emb.rk_eq x
  have exc_eq {X Y : B.Ω.Sub Unit} (x : B.v.field X) (y : B.v.field Y) : exc ((Φ.fn s).emb X) ((Φ.fn s).emb Y) = exc X Y := (Φ.fn s).emb.exc_apply_apply x y
  have sup {X} (x : B.v.field X) : (Φ.fn s).emb X ⊔ (Φ.fn s).emb A = (Φ.fn s).emb (X ⊔ A) := (PHom.map_sup _ x a).symm
  have on_iff {X : B.Ω.Sub Unit} {R} (x : B.v.field X) : On R ((Φ.fn s).emb X) ↔ On R X :=
    ⟨fun o => Φ.inv_fn s x ▸ (Φ.inv s).emb.on ((Φ.fn s).field x) o, (Φ.fn s).emb.on x⟩
  have ht {X} := dot_poles_of_eq (Z := X) (h s)
  refine ⟨sheaf, rk_eq a ▸ c.rk_lt, c.indep.imp fun R o => ?_, k, le_of_mul_le_mul_left ?_ p, fun Y X u v m hu hv f i t g l => ?_, le_of_mul_le_mul_left ?_ p⟩
  · rwa [on_iff z.field, on_iff a] at o
  · linarith [rk_eq a ▸ ht sheaf ▸ c.degree]
  · have mem {u} (h : u ∈ Set.Icc 0 Λ) : Real.exp s * u ∈ Set.Icc 0 (Real.exp s * Λ) := by simpa [p] using h
    have := c.raisesSlopes_quotient (m := Real.exp s * m) (mem hu) (mem hv) ((Φ.fn s).field f)
      (i.imp fun R o => by rwa [on_iff f, on_iff a]) (fun X x => by
        obtain ⟨X, k, rfl⟩ := Φ.field_le_range s x.field
        rw [Φ.sheaf_fn s k] at x
        rw [ht x, exc_eq k f, exc_eq f k]
        linear_combination Real.exp s * t X x) (sheaf_map _ g) (by rw [← sup_eq_left, sup g.field, sup_of_le_left l])
    rw [sup f, rk_eq a, rk_eq g.field, ht g, exc_eq g.field (Class.sup _ f a), exc_eq f g.field] at this
    exact le_of_mul_le_mul_left (by linarith) p
  · have := c.count
    rw [sup (B.V.le k), sup z.field, rk_eq a, rk_eq z.field, ht z, ht (.sup (.const k) sheaf), exc_eq (B.V.le k) (Class.sup _ z.field a)] at this
    linarith

theorem IsNull.hasPads (h : Φ.IsNull N) : HasPads N := fun Z y Λ ε z y0 _ e => by
  obtain ⟨m, p, large⟩ := h.exists_large (B.v.tower.nef_H.dot_nonneg (nef_cls (Maass.sys ⊤ Z))) y0 (le_max_left y Λ) (ε := ε / 15) (by positivity)
  obtain ⟨s, rfl⟩ : ∃ s, Real.exp s = m := ⟨_, Real.exp_log p⟩
  obtain ⟨A, S, c⟩ := large _ (sheaf_map (Φ.fn s) z) <| by
    rw [dot_poles_of_eq (by simp [cl]) z, (Φ.fn s).emb.rk_eq z.field]; simp [poles, chern, exc]; linarith
  obtain ⟨A, a, rfl⟩ := Φ.field_le_range s c.sheaf.field
  obtain ⟨S, k, rfl⟩ := (Φ.const_iff s S).1 c.const
  exact ⟨A, S, (counts_of_fn (s := s) h.scales z a k (by convert c using 1; ring)).weaken (le_max_right y Λ)⟩

end SteinbergRankThree.Descent.Base.Flow
