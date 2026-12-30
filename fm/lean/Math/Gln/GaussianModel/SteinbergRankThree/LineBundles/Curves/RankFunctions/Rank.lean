import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Length

namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Limits
variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {good : C → Prop} {P Q P' Q' T N : C}

class HasSums (good : C → Prop) : Prop where
  exists_sum {P Q : C} : good P → good Q → ∃ b : BinaryBicone P Q, IsSum b ∧ good b.pt

theorem IsSum.map {b : BinaryBicone P Q} (h : IsSum b) (F : C ⥤ D) [F.Additive] : IsSum (F.mapBinaryBicone b) := by
  have := congrArg F.map h
  rwa [F.map_add, F.map_comp, F.map_comp, F.map_id] at this

namespace Rank
variable (ρ : Rank good)

def comap {good' : D → Prop} (F : D ⥤ C) [F.Additive] (h : ∀ {P}, good' P → good (F.obj P)) : Rank good' where
  rk u := ρ.rk (F.map u)
  rk_zero p q := by simpa using ρ.rk_zero (h p) (h q)
  comp_le_left p q t u v := by simpa using ρ.comp_le_left (h p) (h q) (h t) _ _
  comp_le_right p q t u v := by simpa using ρ.comp_le_right (h p) (h q) (h t) _ _
  triangular p p' q q' b c u z := by
    simp only [F.map_comp]
    refine ρ.triangular (h p) (h p') (h q) (h q') (b.map F) (c.map F) (F.map u) ?_
    have := congrArg F.map z
    rwa [F.map_comp, F.map_comp, F.map_zero] at this
  add_le p q u v := by simpa using ρ.add_le (h p) (h q) _ _

theorem rk_nonneg (p : good P) (q : good Q) (u : P ⟶ Q) : 0 ≤ ρ.rk u := by simpa [ρ.rk_zero p q] using ρ.comp_le_left p q q u 0
theorem size_nonneg (p : good P) : 0 ≤ ρ.size P := ρ.rk_nonneg p p _
theorem le_source (p : good P) (q : good Q) (u : P ⟶ Q) : ρ.rk u ≤ ρ.size P := by simpa [size] using ρ.comp_le_left p p q (𝟙 _) u
theorem le_target (p : good P) (q : good Q) (u : P ⟶ Q) : ρ.rk u ≤ ρ.size Q := by simpa [size] using ρ.comp_le_right p q q u (𝟙 _)

theorem le_of_eq (p : good P) (q : good Q) (p' : good P') (q' : good Q') {u : P ⟶ Q} {v : P' ⟶ Q'} (f : P ⟶ P') (g : Q' ⟶ Q) (h : f ≫ v ≫ g = u) :
    ρ.rk u ≤ ρ.rk v := h ▸ (ρ.comp_le_right p p' q _ _).trans (ρ.comp_le_left p' q' q _ _)

theorem rk_neg (p : good P) (q : good Q) (u : P ⟶ Q) : ρ.rk (-u) = ρ.rk u := by
  apply le_antisymm <;> exact ρ.le_of_eq p q p q (𝟙 _) (-𝟙 _) (by simp)

theorem sub_le (p : good P) (q : good Q) (u v : P ⟶ Q) : ρ.rk (u - v) ≤ ρ.rk u + ρ.rk v := by
  simpa [ρ.rk_neg p q, sub_eq_add_neg] using ρ.add_le p q u (-v)

theorem abs_sub_le (p : good P) (q : good Q) (u v : P ⟶ Q) : |ρ.rk u - ρ.rk v| ≤ ρ.rk (u - v) := by
  have a := ρ.add_le p q (u - v) v
  have b := ρ.sub_le p q u (u - v)
  rw [sub_add_cancel] at a; rw [sub_sub_cancel] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sum_le (p : good P) (q : good Q) {ι : Type*} (s : Finset ι) (u : ι → (P ⟶ Q)) : ρ.rk (∑ i ∈ s, u i) ≤ ∑ i ∈ s, ρ.rk (u i) :=
  Finset.le_sum_of_subadditive ρ.rk (ρ.rk_zero p q).le (ρ.add_le p q) s u

theorem comp_iso (p : good P) (q : good Q) (t : good T) (u : P ⟶ Q) (v : Q ⟶ T) [IsSplitMono v] : ρ.rk (u ≫ v) = ρ.rk u :=
  (ρ.comp_le_left p q t u v).antisymm (ρ.le_of_eq p q p t (𝟙 _) (retraction v) (by simp))

theorem iso_comp (p : good P) (q : good Q) (t : good T) (u : P ⟶ Q) (v : Q ⟶ T) [IsSplitEpi u] : ρ.rk (u ≫ v) = ρ.rk v :=
  (ρ.comp_le_right p q t u v).antisymm (ρ.le_of_eq q t p t (section_ u) (𝟙 _) (by simp))

theorem rk_congr (p : good P) (q : good Q) (p' : good P') (q' : good Q') {u : P ⟶ Q} {v : P' ⟶ Q'} (f : P ≅ P') (g : Q ≅ Q')
    (h : u ≫ g.hom = f.hom ≫ v) : ρ.rk u = ρ.rk v := by rw [← ρ.comp_iso p q q' u g.hom, h, ρ.iso_comp p p' q']

theorem size_congr (p : good P) (q : good Q) (f : P ≅ Q) : ρ.size P = ρ.size Q := ρ.rk_congr p p q q f f (by simp)

theorem rk_diag {b : BinaryBicone P P'} {c : BinaryBicone Q Q'} (p : good P) (p' : good P') (q : good Q) (q' : good Q') (s : IsSum b) (t : IsSum c)
    (x : good b.pt) (y : good c.pt) (u : P ⟶ Q) (v : P' ⟶ Q') : ρ.rk (b.fst ≫ u ≫ c.inl + b.snd ≫ v ≫ c.inr) = ρ.rk u + ρ.rk v :=
  ((ρ.add_le x y _ _).trans (add_le_add (ρ.le_of_eq x y p q _ _ rfl) (ρ.le_of_eq x y p' q' _ _ rfl))).antisymm <| by
    simpa using ρ.triangular p p' q q' s t (b.fst ≫ u ≫ c.inl + b.snd ≫ v ≫ c.inr) (by simp)

theorem size_sum {b : BinaryBicone P Q} (p : good P) (q : good Q) (s : IsSum b) (x : good b.pt) : ρ.size b.pt = ρ.size P + ρ.size Q := by
  rw [size, ← s]; simpa [size] using ρ.rk_diag p q p q s s x x (𝟙 _) (𝟙 _)

variable [HasSums good]

theorem rk_add (p : good P) (q : good Q) {u v : P ⟶ Q} (f : P ⟶ P) (g : Q ⟶ Q) (a : f ≫ u = u) (b : u ≫ g = u) (c : f ≫ v = 0) (d : v ≫ g = 0) :
    ρ.rk (u + v) = ρ.rk u + ρ.rk v := by
  obtain ⟨x, s, x'⟩ := HasSums.exists_sum p p
  obtain ⟨y, t, y'⟩ := HasSums.exists_sum q q
  refine (ρ.add_le p q u v).antisymm ?_
  rw [← ρ.rk_diag p p q q s t x' y']
  exact ρ.le_of_eq x' y' p q (x.fst ≫ f + x.snd ≫ (𝟙 _ - f)) (g ≫ y.inl + (𝟙 _ - g) ≫ y.inr)
    (by simp [reassoc_of% a, reassoc_of% b, reassoc_of% c, reassoc_of% d])

theorem frobenius (p : good P) (q : good Q) (t : good T) (n : good N) (u : P ⟶ Q) (v : Q ⟶ T) (w : T ⟶ N) :
    ρ.rk (u ≫ v) + ρ.rk (v ≫ w) ≤ ρ.rk (u ≫ v ≫ w) + ρ.rk v := by
  obtain ⟨b, s, x⟩ := HasSums.exists_sum p q
  obtain ⟨c, s', y⟩ := HasSums.exists_sum t n
  have := (ρ.triangular p q t n s s' ((b.fst ≫ u + b.snd) ≫ v ≫ (c.inl + w ≫ c.inr) - b.fst ≫ (u ≫ v ≫ w) ≫ c.inr) (by simp)).trans <|
    (ρ.sub_le x y _ _).trans (add_le_add (ρ.le_of_eq x y q t _ _ rfl) (ρ.le_of_eq x y p n _ _ rfl))
  simpa [add_comm] using this

theorem nullity (p : good P) (q : good Q) (t : good T) (u : P ⟶ Q) (v : Q ⟶ T) : ρ.rk u + ρ.rk v ≤ ρ.rk (u ≫ v) + ρ.size Q := by
  simpa [size] using ρ.frobenius p q q t u (𝟙 _) v

theorem add_le_size (p : good P) (q : good Q) (t : good T) {u : P ⟶ Q} {v : Q ⟶ T} (h : u ≫ v = 0) : ρ.rk u + ρ.rk v ≤ ρ.size Q := by
  simpa [h, ρ.rk_zero p t] using ρ.nullity p q t u v

end Rank
end SteinbergRankThree.Bundles.Curves
