import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {S : Set Site} (c : S.Countable) {B E' E X : K.Sub Unit}
include c

theorem exists_choice {R : K.Sub (Unit ⊕ Unit)} (o : On Sᶜ R) : ∃ f : K.Map Unit Unit, (On Sᶜ).HasMap f ∧ ∀ x y, R.Rel x y → R.Rel x (f x) := by
  obtain ⟨C, -, i⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := R.comap .inr))
  obtain ⟨f, -, l, -⟩ := rich_top.exists_extension (R := R ⊓ C.comap .snd) trivial (by rw [← i.inf_eq_bot]; ext; simp)
  have k : R.map .fst ≤ (R ⊓ f.graph).map .fst := fun x m => by
    obtain ⟨y, r⟩ := mem_map_fst.1 m
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 (i.sup_eq_top.ge (mem_top (x := y)))
    have : R.Rel x b := by simpa using r.sub (show R.Rel 0 a by simpa [Lin.Sub.Rel] using ha)
    exact mem_map_fst.2 ⟨b, this, l (mem_inf.2 ⟨this, by simpa⟩)⟩
  obtain ⟨g, e, a⟩ := exists_perm_off c o f.graph
  replace k := (perm g).mono k
  simp only [Hom.map_map, Hom.map_inf, e, Hom.map_graph] at k a
  refine ⟨_, a, fun x y r => ?_⟩
  obtain ⟨z, r, s⟩ := mem_map_fst.1 (k (mem_map_fst.2 ⟨y, r⟩))
  rwa [Lin.Map.rel_graph.1 s]

theorem exists_lift {N : K.Map Unit Unit} (n : (On Sᶜ).HasMap N) (o : On Sᶜ B) :
    ∃ f : K.Map Unit Unit, (On Sᶜ).HasMap f ∧ ∀ x ∈ N.image B, f x ∈ B ∧ N (f x) = x := by
  obtain ⟨f, a, b⟩ := exists_choice c (R := B.comap .snd ⊓ N.graph.comap (.pair .snd .fst)) (Class.inf _ (Class.comap _ o) (Class.comap _ n))
  refine ⟨f, a, fun x m => ?_⟩
  obtain ⟨y, h⟩ := Lin.Map.mem_image.1 m
  simpa [Lin.Sub.Rel, Lin.Map.mem_graph] using b x y (by simpa [Lin.Sub.Rel, Lin.Map.mem_graph] using h)

theorem exists_onto (e' : On Sᶜ E') (e : On Sᶜ E) (x : On Sᶜ X) (l : rk X ≤ exc E E') :
    ∃ N : K.Map Unit Unit, (On Sᶜ).HasMap N ∧ (∀ v ∈ E', N v = 0) ∧ X = N.image E := by
  obtain ⟨C, -, i⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := E'))
  obtain ⟨f, -, a, b⟩ := rich_top.exists_general_map (Y := fun _ : Unit => (projAlong i.symm).image E) (F := X) (fun _ => auxiliaryOperator_top) trivial
  have im : (f.comp (projAlong i.symm)).image E = X := by
    rw [Lin.Map.image_comp]
    exact eq_of_le_of_rk_le ((f.image_mono le_top).trans a) (by rw [b (), Lin.Map.rk_image, ker_projAlong, min_eq_right l])
  have z : E' ≤ (f.comp (projAlong i.symm)).ker := fun v m => by simp [(projAlong_eq_zero i.symm).2 m]
  generalize f.comp (projAlong i.symm) = N at im z
  obtain ⟨g, h, o⟩ := exists_perm_off_family c (X := ![E', E, X]) (by simp [Fin.forall_fin_succ, e', e, x]) fun _ : Unit => N.graph
  obtain ⟨h₁, h₂, h₃⟩ : perm g E' = E' ∧ perm g E = E ∧ perm g X = X := ⟨h 0, h 1, h 2⟩
  refine ⟨(perm g).onMap N, by simpa [Class.HasMap] using o (), fun v m => ?_, by simpa [h₂, h₃] using congr(perm g $im.symm)⟩
  simpa using (perm g).mono z (h₁.ge m)

theorem exists_le_off (o : On Sᶜ B) {r : ℝ} (p : 0 ≤ r) (l : r ≤ rk B) : ∃ X ≤ B, On Sᶜ X ∧ rk X = r := by
  obtain ⟨X, -, -, a, b⟩ := rich_top.exists_between (N' := ⊥) (N := B) trivial trivial bot_le (by simpa) l
  obtain ⟨g, e, k⟩ := exists_perm_off c o X
  exact ⟨_, e ▸ (perm g).mono a, k, by simpa⟩

theorem exists_source (x : On Sᶜ X) (b : On Sᶜ B) : ∃ X' ≤ X, ∃ θ ψ : K.Map Unit Unit, On Sᶜ X' ∧ (On Sᶜ).HasMap θ ∧ (On Sᶜ).HasMap ψ ∧
    rk X' = min (rk X) (rk B) ∧ ψ.range = X' ∧ ∀ v ∈ X', θ v ∈ B ∧ ψ (θ v) = v := by
  obtain ⟨X', l, o, r⟩ := exists_le_off c x (le_min (rk_nonneg X) (rk_nonneg B)) (min_le_left ..)
  obtain ⟨N, n, -, e⟩ := exists_onto c (Class.bot _) b o (by simp [r])
  obtain ⟨θ, t, k⟩ := exists_lift c n b
  obtain ⟨C, -, a, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top c o
  have k : ∀ v ∈ X', θ v ∈ B ∧ (projAlong i).comp N (θ v) = v := fun v m => by simpa [k v (e ▸ m)]
  refine ⟨X', l, θ, _, o, t, (hasMap_projAlong i o a).comp n, r, le_antisymm (Lin.Map.image_le_iff.2 fun _ _ => by simp) fun v m => ?_, k⟩
  exact Lin.Map.mem_image.2 ⟨_, mem_top, (k v m).2⟩

end SteinbergRankThree.Separation
