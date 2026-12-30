import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.FanTriangulation

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι κ : Type} [Finite ι] {f : Pt ι → ℝ} {x y z : Pt ι}

theorem exists_mesh (F : Finset (Pt ι → ℝ)) (h : ∀ f ∈ F, IsPiecewiseLinear f) : ∃ M : Mesh ι, ∀ f ∈ F, M.Linear f := by
  choose G n k using fun f : F => Mesh.exists_conical (h f f.2)
  obtain ⟨_, T, t, l⟩ := Fan.exists_tiles (Set.finite_iUnion n)
  exact ⟨t.mesh, fun f m z => let ⟨g, m, c, e⟩ := k ⟨f, m⟩ z; (t.finsum_lift (l g (Set.mem_iUnion_of_mem _ m) c) e).symm⟩

namespace Mesh

variable {M : Mesh ι} {F : Pt ι → Pt ι → ℝ} {v : κ → Corner ι}

omit [Finite ι]

theorem Linear.smul (h : M.Linear f) (γ : ι → Γ) : M.Linear fun z => f (γ • z) := fun z =>
  (h _).trans ((finsum_comp_equiv (MulAction.toPerm γ)).symm.trans (by simp [M.smul]))

theorem polarise (l : ∀ y, M.Linear (F · y)) (r : ∀ x, M.Linear (F x)) (e : ∀ z, (∀ j, (v j).Sees z) → F z z = 0) (s : ∀ j, (v j).Sees z)
    (a : M.hat x z ≠ 0) (b : M.hat y z ≠ 0) : F x y + F y x = 0 := by
  have c {x} (a : M.hat x z ≠ 0) u (n : M.hat u z = 0) : M.hat u x = 0 := by rw [M.hat_vertex a]; grind
  have q {x y w t} (h : ∀ f, M.Linear f → f w = (1 - t) * f x + t * f y) : F w w = (1 - t) ^ 2 * F x x + t * (1 - t) * (F x y + F y x) + t ^ 2 * F y y := by
    rw [h _ (r w), h _ (l x), h _ (l y)]; ring
  have d {x} (a : ∀ u, M.hat u z = 0 → M.hat u x = 0) : F x x = 0 := by
    choose w h using M.exists_mix a fun _ => id
    have k t m := (q (h t m)).symm.trans <| e _ fun j i => by
      rw [h t m _ (.coord i (v j i))]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (mod_cast (sub_pos.2 m.2).le) (Pos.nonneg ..)) (mul_pos (mod_cast m.1) (s j i))
    have a := k (1 / 2) (by norm_num); have b := k (1 / 3) (by norm_num)
    norm_num at a b; linarith [e z s]
  obtain ⟨w, h⟩ := M.exists_mix (c a) (c b) (1 / 2) (by norm_num)
  have := (q h).symm.trans (d fun u n => by simp [h _ (.hat u), c a u n, c b u n])
  norm_num [d (c a), d (c b)] at this; exact this

theorem antisymm (l : ∀ y, AffineOn (fun x => Together v ![x, y]) (F · y)) (r : ∀ x, M.Linear (F x)) (e : ∀ z, (∀ j, (v j).Sees z) → F z z = 0)
    (t : Together v ![x, y]) : F x y + F y x = 0 := by
  obtain ⟨o, s, a, b⟩ : ∃ o, (∀ j, (v j).Sees o) ∧ Face x o ∧ Face y o := by
    choose o h using fun i => isSimplex_iff_hat.1 (t i)
    exact ⟨pos ∘ o, fun j i => h i _ (.inl ⟨j, rfl⟩), fun i u n => (h i u (.inr ⟨0, n⟩)).ne', fun i u n => (h i u (.inr ⟨1, n⟩)).ne'⟩
  have t {x y} (a : Face x o) (b : Face y o) : Together v ![x, y] := fun i => (o i).isSimplex.mono <| by
    rintro u (⟨j, rfl⟩ | n)
    exacts [(s j i).ne', (Fin.exists_fin_two.1 n).elim (a i u) (b i u)]
  have k {x y} (a : Face x o) (b : Face y o) (e : ∀ t ∈ Set.Ioo 0 1, ∀ z, Between t x y z → Face z o → F z z = 0) : F x x = 0 ∧ F x y + F y x = 0 := by
    choose p k h using fun w => (r w).exists_broken x y
    rw [h x 0 (by simp) x (by simp [Between]), h y 0 (by simp) x (by simp [Between]), h x 1 (by simp) y (by simp [Between])]
    refine (k x).ends (k y) fun q m => ?_
    obtain ⟨z, w, c⟩ := exists_between a b m
    obtain ⟨f, n, g⟩ := l z
    simp only [← h _ _ (Set.Ioo_subset_Icc_self m) z w, ← e q m z w c, g _ (t a c), g _ (t b c), g _ (t c c), w.affine n]
  refine (k a b fun _ _ z _ c => (k c (.refl o) fun t m w h _ => e w fun j i => ?_).1).2
  exact h i _ ▸ add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 m.2).le (Pos.nonneg ..)) (mul_pos m.1 (s j i))

end Mesh

end SteinbergRankThree.Picard.Minors
