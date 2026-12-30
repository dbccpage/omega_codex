import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.StellarSubdivision
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Segments

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Mesh

open Half Vertex Function Set

variable [Datum] {ι : Type} {f : Pt ι → ℝ} {x y z : Pt ι}

def weight (x : Pos) (u : Vertex) : ℚ := (x.exists_rat u).choose

@[simp] theorem cast_weight (x u) : weight x u = x u := (x.exists_rat u).choose_spec.symm

@[simp] theorem weight_eq_zero {x u} : weight x u = 0 ↔ x u = 0 := by rw [← cast_weight, Rat.cast_eq_zero]

def types (z : Pt ι) : Option (ι × ZMod 3) → ℚ
  | none => 1
  | some (i, t) => ∑ᶠ u, if type u = t then weight (z i) u else 0

@[simp] theorem types_none (z : Pt ι) : types z none = 1 := rfl

theorem types_nonneg (z : Pt ι) : 0 ≤ types z
  | none => zero_le_one
  | some (i, _) => finsum_nonneg fun u => ite_nonneg (Rat.cast_nonneg.1 (cast_weight .. ▸ (z i).nonneg u)) le_rfl

@[simp] theorem types_smul (γ : ι → Γ) (z : Pt ι) : types (γ • z) = types z := funext fun
  | none => rfl
  | some (i, _) => (finsum_comp_equiv (MulAction.toPerm (γ i))).symm.trans <| finsum_congr fun u =>
    if_congr (by simp) (Rat.cast_injective (α := ℝ) (by simp)) rfl

theorem types_eq_sum {i} {S : Set Vertex} (n : S.Finite) (h : support (z i) ⊆ S) (t) :
    types z (i, t) = ∑ u ∈ n.toFinset with type u = t, weight (z i) u :=
  (finsum_eq_sum_of_support_subset _ (by simpa using fun u _ => @h u)).trans (Finset.sum_filter ..).symm

theorem Face.refl (z : Pt ι) : Face z z := fun _ _ => id

theorem Face.trans (a : Face x y) (b : Face y z) : Face x z := fun i u n => b i u (a i u n)

@[simp] theorem face_smul (γ : ι → Γ) : Face (γ • x) (γ • z) ↔ Face x z := forall_congr' fun i => by rw [(MulAction.surjective (γ i)).forall]; simp

theorem Face.types_eq (h : Face x z) {i u} (n : z i u ≠ 0) : types x (i, type u) = weight (x i) u :=
  (finsum_eq_single _ u fun w k => ite_eq_right_iff.2 fun e => by_contra fun m => k ((z i).isSimplex.injOn_type (h i w (by simpa using m)) n e)).trans (by simp)

theorem Face.val_eq (h : Face x z) (i u) : x i u = ((if z i u = 0 then 0 else 1) * types x (i, type u) : ℚ) := by
  split_ifs with n
  · simpa using not_imp_not.1 (h i u) n
  · simp [h.types_eq n]

theorem injOn_types (z : Pt ι) : InjOn types {x | Face x z} := fun x a y b e => by ext; rw [a.out.val_eq, b.out.val_eq, e]

structure Folded (z : Pt ι) (p : Option (ι × ZMod 3) → ℚ) : Prop where
  nonneg : 0 ≤ p
  one : p none = 1
  sum (i) : ∑ t, p (some (i, t)) = 1
  zero (s) : types z s = 0 → p s = 0

theorem sum_types (z : Pt ι) (i) : ∑ t, types z (some (i, t)) = 1 := by
  simp only [types_eq_sum (z i).finite le_rfl, Finset.sum_fiberwise]
  exact Rat.cast_injective (α := ℝ) (by simpa using (finsum_eq_sum _ (z i).finite).symm.trans (z i).sum)

theorem convex_folded (z : Pt ι) : Convex ℚ {p | Folded z p} := fun p a q b s t i j e =>
  ⟨add_nonneg (smul_nonneg i a.1) (smul_nonneg j b.1), by simpa [a.2, b.2], by simp [Finset.sum_add_distrib, ← Finset.mul_sum, a.3, b.3, e], fun s n => by simp [a.4 s n, b.4 s n]⟩

theorem Folded.exists_face {p} (h : Folded z p) : ∃ x, Face x z ∧ types x = p := by
  have k {x : Pt ι} {i t} (n : t ∉ type '' support (x i)) : types x (i, t) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun u => by contrapose! n; exact ⟨u, by simpa [and_comm] using n⟩
  choose x e using fun i => Pos.exists_eq (c := fun u => if z i u = 0 then 0 else p (i, type u)) (fun u => ite_nonneg le_rfl (mod_cast h.1 _))
    (fun u => by split_ifs; exacts [⟨0, by simp⟩, ⟨_, rfl⟩]) ((z i).isSimplex.mono (by simp +contextual)) (by
      rw [finsum_eq_sum_of_support_subset _ (s := (z i).finite.toFinset) (by simp +contextual), ← Rat.cast_one, ← h.sum i, Rat.cast_sum]
      exact Finset.sum_of_injOn type (by simpa using (z i).isSimplex.injOn_type) (by simp) (fun t _ n => mod_cast h.4 _ (k (by simpa using n))) (by simp +contextual))
  have f : Face x z := by simp +contextual [Face, e]
  refine ⟨x, f, funext (Option.rec h.2.symm fun (i, t) => ?_)⟩
  by_cases n : t ∈ type '' support (z i)
  · obtain ⟨u, n, rfl⟩ := n
    exact (f.types_eq n).trans (Rat.cast_injective (α := ℝ) (by simp [e, mem_support.1 n]))
  · exact (k fun m => n (image_mono (f i) m)).trans (h.4 _ (k n)).symm

open Classical in
theorem finsum_face {R : Type} [AddCommMonoid R] {S : Finset _} (h : ∀ a ∈ S, Folded z a) (g : _ → R) (e : ∀ a ∉ S, g a = 0) :
    (∑ᶠ x, if Face x z then g (types x) else 0) = ∑ a ∈ S, g a := by
  rw [← finsum_mem_eq_sum_of_subset (s := types '' {x | Face x z}) g (fun a m => not_imp_comm.1 (e a) m.2) fun a m => (h a m).exists_face,
    finsum_mem_image (injOn_types z)]
  simp [finsum_eq_if]

theorem exists_conical (h : IsPiecewiseLinear f) : ∃ F : Set (_ → ℚ), F.Finite ∧ ∀ z, ∃ g ∈ F, Conical g ∧ ∀ x, Face x z → f x = g (types x) := by
  induction h with
  | one => exact ⟨_, finite_singleton _, fun z => ⟨_, rfl, .coord none, by simp⟩⟩
  | coord i u =>
    exact ⟨_, (toFinite {0, 1}).image fun c p => c * p (i, type u), fun z => ⟨_, mem_image_of_mem _ (by split_ifs <;> simp), .smul (if z i u = 0 then 0 else 1) (.coord _),
      fun x h => h.val_eq i u⟩⟩
  | smul c _ h =>
    obtain ⟨F, n, h⟩ := h
    exact ⟨_, n.image (c • ·), fun z => let ⟨g, m, k, e⟩ := h z; ⟨_, mem_image_of_mem _ m, k.smul c, by simp +contextual [e]⟩⟩
  | add _ _ h k =>
    obtain ⟨F, n, h⟩ := h; obtain ⟨G, m, k⟩ := k
    exact ⟨_, n.image2 (· + ·) m, fun z => let ⟨_, m, a, e⟩ := h z; let ⟨_, n, b, f⟩ := k z; ⟨_, mem_image2_of_mem m n, a.add b, by simp +contextual [e, f]⟩⟩
  | sup _ _ h k =>
    obtain ⟨F, n, h⟩ := h; obtain ⟨G, m, k⟩ := k
    exact ⟨_, n.image2 (· ⊔ ·) m, fun z => let ⟨_, m, a, e⟩ := h z; let ⟨_, n, b, f⟩ := k z; ⟨_, mem_image2_of_mem m n, a.sup b, by simp +contextual [e, f]⟩⟩

theorem exists_isPiecewiseLinear_of_conical {g} (h : Conical g) (v : Corner ι) : ∃ f, IsPiecewiseLinear f ∧ ∀ z, v.Sees z → f z = g (types z) := by
  induction h with
  | zero => exact ⟨_, .zero, by simp⟩
  | coord s =>
    obtain _ | ⟨i, t⟩ := s
    · exact ⟨_, .one, by simp⟩
    exact ⟨_, .sum (S := {u ∈ (finite_star (v i)).toFinset | type u = t}) fun u _ => .coord i u, fun z s => by
      simp [types_eq_sum (finite_star (v i)) fun _ => (z i).near (s i).ne']⟩
  | smul c _ h => obtain ⟨_, h, e⟩ := h; exact ⟨_, h.smul c, by simp +contextual [e]⟩
  | add _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, f⟩ := k; exact ⟨_, h.add k, by simp +contextual [e, f]⟩
  | sup _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, f⟩ := k; exact ⟨_, h.sup k, by simp +contextual [e, f]⟩

end SteinbergRankThree.Picard.Minors.Mesh
