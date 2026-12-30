import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AssociatedGroups
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity

theorem move_sq_le (P : Points) {Ω : Type} [Finite Ω] [Nonempty Ω] (σ : Equiv.Perm Ω) {p q p' q' : P.Point Ω}
    (e : p ∔ q = p' ∔ q') : P.move σ (p ∔ q) ^ 2 ≤ 2 * ((⟪p, q⟫ + ‖q‖ ^ 2 - ⟪q, p'⟫) + -⟪q, P.relabel σ q'⟫ +
      P.move σ p * ‖p ∔ q‖ + P.move σ p' * ‖q‖) := by
  have h1 := inner_add_inner_le (P.relabel σ (p ∔ q)) p q
  have h2 := inner_sub_inner_le (P.relabel σ (p ∔ q)) (P.relabel σ p) p
  have h3 := inner_add_inner_le p p q
  have h4 := inner_add_inner_le q (P.relabel σ p') (P.relabel σ q')
  have h5 := inner_sub_inner_le q p' (P.relabel σ p')
  rw [P.inner_relabel, P.norm_relabel, EuclideanCone.inner_comm _ p] at h2
  rw [EuclideanCone.inner_self] at h3
  rw [← P.relabel_coneAdd, ← e, EuclideanCone.inner_comm q (P.relabel σ (p ∔ q))] at h4
  rw [dist_comm] at h5
  simp only [Points.move]
  rw [EuclideanCone.dist_sq_eq, P.norm_relabel]
  linarith [norm_coneAdd_sq p q]

def shearEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) : A × B ≃+ A × B :=
  { shearBy f with map_add' _ _ := by simp [add_add_add_comm] }

variable {I : Type*} {S : Scale I} {P : I → Points} {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)] {a b : ∀ i, (P i).Point (A i)} {c : ∀ i, (P i).Point (B i)}
  {β : ∀ i, (P i).Pairing}

variable (S P) in
abbrev Generic := Elements S fun i => (P i).innerPairing

theorem sharp_sum (h : S.IsSharp a) (k : S.IsSharp c) : S.IsSharp fun i => (P i).sum (a i) (c i) :=
  ⟨h.1.sum k.1, (h.2.add k.2).mono fun i => by rw [Points.mass_sum, Points.norm_sum_sq]; linarith⟩

theorem sharp_relabel (h : S.IsSharp a) (e : ∀ i, A i ≃+ B i) : S.IsSharp fun i => (P i).relabel (e i).toEquiv (a i) :=
  ⟨h.1.relabel e, by simpa using h.2⟩

theorem sharp_subgroupPointNoise (N : ∀ i, AddSubgroup (A i)) : S.IsSharp fun i => (P i).subgroupPointNoise (N i) :=
  ⟨inferInstance, small_of_nonpos fun i => by simp [Points.norm_subgroupPointNoise_sq]⟩

theorem sharp_neg : S.IsSharp fun i => (P i).neg (A i) := by simpa using sharp_subgroupPointNoise (S := S) (P := P) (A := A) fun _ => ⊤

theorem sharp_zero : S.IsSharp fun i => (0 : (P i).Point (A i)) := by simpa using sharp_subgroupPointNoise (S := S) (P := P) (A := A) fun _ => ⊥

variable [S.Moderate A] [S.Moderate B]

theorem value_inner (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (E : Generic S P) :
    (E.value fun i => ⟪a i, b i⟫) = E.dim (E.group a ⊓ E.group b) := by simpa using (h.dim_inf E b).symm

theorem value_norm_sq (h : S.IsSharp a) (E : Generic S P) : (E.value fun i => ‖a i‖ ^ 2) = E.dim (E.group a) := by
  simpa only [EuclideanCone.inner_self, inf_idem] using value_inner h h.1 E

theorem short_of_group_eq (h : S.IsSharp a) (k : S.IsSharp b) (eq : ∀ E : Generic S P, E.group a = E.group b) :
    S.Short fun i => dist (a i) (b i) :=
  small_of_elements (fun i => (P i).innerPairing) fun E => by
    simp only [EuclideanCone.dist_sq_eq, Ruler.value_sub, Ruler.value_add, Ruler.value_const_mul, value_norm_sq h,
      value_norm_sq k, value_inner h k.1, eq E, inf_idem, map_ofNat]
    linarith

theorem arrow_of_mapsTo (h : S.IsSharp a) (k : S.IsSharp c) (f : ∀ i, A i →+ B i)
    (maps : ∀ E : Generic S P, ∀ x ∈ E.group a, E.map f x ∈ E.group c) : S.Arrow (fun i x => f i x) a c := by
  have := h.1; have := k.1
  refine ⟨short_of_group_eq (sharp_relabel (sharp_sum h k) fun i => shearEquiv (f i)) (sharp_sum h k) fun E => ?_⟩
  refine (E.group_relabel (h.1.sum k.1).self fun i => shearEquiv (f i)).trans ?_
  rw [E.group_sum,
    E.map_congr (f := fun i => (shearEquiv (f i) : A i × B i →+ A i × B i))
      (g := fun i => (AddMonoidHom.fst (A i) (B i)).prod (.snd _ _ + (f i).comp (.fst _ _))) fun _ _ => rfl]
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 <| E.forall_pair.2 fun x y m => ?_) (E.forall_pair.2 fun x y m => ?_)
  all_goals have ⟨mx, my⟩ : x ∈ E.group a ∧ y ∈ E.group c := (by simpa using m)
  · simpa [mx] using add_mem my (maps E x mx)
  · exact ⟨E.pair x (y - E.map f x), by simpa [mx] using sub_mem my (maps E x mx), by simp⟩

theorem arrow_of_le (h : S.IsSharp a) (k : S.IsSharp b) (le : ∀ E : Generic S P, E.group a ≤ E.group b) :
    S.Arrow (fun _ x => x) a b := arrow_of_mapsTo h k (fun _ => .id _) fun E _ m => by simpa using le E m

theorem acute (h : S.IsCrudeSubgroup₂ a) (k : S.IsCrudeSubgroup₂ b) : S.Small fun i => -⟪a i, b i⟫ := by
  simpa using k.zero.pair_mono_right (fun i => (P i).innerPairing) a

theorem acute_upper (h : S.IsCrudeSubgroup₂ a) (k : S.IsCrudeSubgroup₂ b) : S.Small fun i => -⟪a i ∔ (P i).whole _, b i ∔ (P i).whole _⟫ :=
  (h.neg.exchange (fun i => (P i).innerPairing) k.neg).mono fun i => by simp [Points.norm_neg_sq]; linarith

omit [S.Moderate A] in
theorem bounded_coneAdd (h : S.Bounded fun i => ‖a i‖ ^ 2) (k : S.Bounded fun i => ‖b i‖ ^ 2) :
    S.Bounded fun i => ‖a i ∔ b i‖ ^ 2 :=
  ((h.add k).const_mul 2).mono fun i => by
    linarith [norm_coneAdd_sq (a i) (b i), EuclideanCone.dist_sq_eq (a i) (b i), sq_nonneg (dist (a i) (b i))]

omit [S.Moderate A] in
theorem short_move {σ : ∀ i, Equiv.Perm (A i)} {p q p' : ∀ i, (P i).Point (A i)} (q' : ∀ i, (P i).Point (A i))
    (h : S.Short fun i => (P i).move (σ i) (p i)) (h' : S.Short fun i => (P i).move (σ i) (p' i))
    (bp : S.Bounded fun i => ‖p i‖ ^ 2) (bq : S.Bounded fun i => ‖q i‖ ^ 2) (e : ∀ i, p i ∔ q i = p' i ∔ q' i)
    (orth : S.Small fun i => ⟪p i, q i⟫ + ‖q i‖ ^ 2 - ⟪q i, p' i⟫) (ac : S.Small fun i => -⟪q i, (P i).relabel (σ i) (q' i)⟫) :
    S.Short fun i => (P i).move (σ i) (p i ∔ q i) :=
  ((((orth.add ac).add (h.mul (bounded_coneAdd bp bq))).add (h'.mul bq)).const_mul 2).mono fun i => move_sq_le _ _ (e i)

variable (S) in
structure IsJoin (a b s : ∀ i, (P i).Point (A i)) : Prop where
  sharp : S.IsSharp s
  left : S.Arrow (fun _ x => x) a s
  right : S.Arrow (fun _ x => x) b s
  mass : ∀ i, (P i).mass (s i) = (P i).mass (a i) + (P i).mass (b i)

variable (S) in
structure IsMeet (a b s : ∀ i, (P i).Point (A i)) : Prop where
  sharp : S.IsSharp s
  left : S.Arrow (fun _ x => x) s a
  right : S.Arrow (fun _ x => x) s b
  mass : ∀ i, (P i).mass (s i) = (P i).mass (a i) + (P i).mass (b i) + Real.log (Nat.card (A i))

theorem isJoin (h : S.IsSharp a) (k : S.IsSharp b) (miss : ∀ E : Generic S P, E.group a ⊓ E.group b = ⊥) :
    IsJoin S a b fun i => a i ∔ b i := by
  have orth : S.Small fun i => ⟪a i, b i⟫ := small_of_elements (fun i => (P i).innerPairing) fun E => by
    rw [value_inner h k.1, miss, E.dim_bot]
  have z := isCrudeSubgroup_zero (S := S) (P := P) (A := A)
  have neg := short_move (fun i => (P i).sum (a i) 0) h.1.neg.short k.1.neg.short (h.1.sum isCrudeSubgroup_neg).bounded_norm_sq
    (k.1.sum z).bounded_norm_sq (fun i => by simp only [Points.sum_coneAdd_sum, coneAdd_comm (a i)])
    (orth.mono fun i => by simp [EuclideanCone.inner_self]) (acute (k.1.sum z) ((h.1.sum z).relabel fun _ => shearEquiv (.id _)))
  exact ⟨⟨⟨by simpa using h.1.zero.coneAdd k.1.zero, h.1.self.coneAdd k.1.self,
      ⟨by simpa [Points.sum_coneAdd_sum, Points.shearDist] using neg⟩⟩,
    ((h.2.add k.2).add ((acute h.1 k.1).const_mul 2)).mono fun i => by rw [Points.mass_coneAdd, norm_coneAdd_sq]; linarith⟩,
    by simpa using h.1.self.coneAdd k.1.zero, by simpa using h.1.zero.coneAdd k.1.self, fun i => by simp⟩

theorem isMeet (h : S.IsSharp a) (k : S.IsSharp b) (span : ∀ E : Generic S P, E.group a ⊔ E.group b = ⊤) :
    IsMeet S a b fun i => a i ∔ b i ∔ (P i).whole _ := by
  have := h.1; have := k.1
  have orth : S.Small fun i => ⟪a i ∔ (P i).whole _, b i ∔ (P i).whole _⟫ := small_of_elements (fun i => (P i).innerPairing) fun E => by
    have := E.dim_sup_add_dim_inf (E.group a) (E.group b)
    simp only [span, E.dim_top, E.dim_group, Elements.entropy] at this
    simp [value_inner h k.1]; linarith
  have w : S.Arrow (fun _ x => x) (fun i => (P i).whole (A i)) fun i => (P i).whole (A i) := .of_eq_zero (by simp)
  have n := isCrudeSubgroup_neg (S := S) (P := P) (A := A)
  have up {x : ∀ i, (P i).Point (A i × A i)} (h : S.IsCrudeSubgroup₂ x) : S.Bounded fun i => ‖x i ∔ (P i).whole _‖ ^ 2 :=
    bounded_coneAdd h.bounded_norm_sq (by simpa only [Points.norm_whole_sq] using Moderate.bounded (S := S) (A := fun i => A i × A i))
  have lift i (x y : (P i).Point (A i)) : (P i).sum x y ∔ (P i).whole _ = (P i).sum (x ∔ (P i).whole _) (y ∔ (P i).whole _) := by
    rw [← Points.sum_whole, Points.sum_coneAdd_sum]
  have zero := short_move (q := fun i => (P i).sum 0 (b i ∔ (P i).whole _)) (fun i => (P i).sum 0 (a i ∔ (P i).whole _))
    (h.1.zero.coneAdd w).short (k.1.zero.coneAdd w).short (by simpa only [lift] using up (isCrudeSubgroup_zero.sum h.1))
    (by simpa only [lift, Points.neg_coneAdd_whole] using up (n.sum k.1))
    (fun i => by simp only [Points.sum_coneAdd_sum, coneAdd_comm (a i ∔ _)])
    (orth.mono fun i => by simp only [Points.inner_sum, Points.norm_zero_sum, EuclideanCone.inner_self]; simp)
    ((acute_upper (n.sum k.1) ((n.sum h.1).relabel fun _ => shearEquiv (.id _))).mono fun i => by
      rw [← Points.neg_coneAdd_whole, ← lift, ← lift, Points.relabel_coneAdd, Points.relabel_whole]; rfl)
  have left : S.Arrow (fun _ x => x) (fun i => a i ∔ b i ∔ (P i).whole _) a := by simpa using (h.1.self.coneAdd k.1.neg).coneAdd w
  refine ⟨⟨⟨⟨zero.mono (fun _ => dist_nonneg) fun i => ?_⟩, (h.1.self.coneAdd k.1.self).coneAdd w, left.trans h.1.neg⟩, ?_⟩, left, ?_, fun i => by simp⟩
  · rw [← Points.shearDist_coneAdd_whole, Points.sum_coneAdd_sum, coneAdd_zero, ← Points.coneAdd_whole_assoc _ (a i ∔ _),
      coneAdd_comm (a i ∔ (P i).whole _), ← Points.coneAdd_whole_assoc _ (b i), coneAdd_comm (b i)]; rfl
  · exact ((h.2.add k.2).add ((acute_upper h.1 k.1).const_mul 2)).mono fun i => by
      simp [norm_coneAdd_sq, Points.norm_whole_sq]; linarith
  · simpa [coneAdd_comm (b _) (a _)] using (k.1.self.coneAdd h.1.neg).coneAdd w

variable [∀ i, (β i).IsLocal] [S.IsCrudeSubgroup₂ a] [S.IsCrudeSubgroup₂ b] {s : ∀ i, (P i).Point (A i)} (E : Elements S β)

theorem IsJoin.dim_eq (h : IsJoin S a b s) : E.dim (E.group s) = E.dim (E.group a) + E.dim (E.group b) := by
  have := h.sharp.1
  simp only [E.dim_group, h.mass, Ruler.value_add]; ring

theorem IsMeet.dim_eq (h : IsMeet S a b s) : E.dim (E.group s) + E.entropy A = E.dim (E.group a) + E.dim (E.group b) := by
  have := h.sharp.1
  simp only [E.dim_group, h.mass, Ruler.value_add, Elements.entropy]; ring

theorem IsJoin.group_eq (h : IsJoin S a b s) (miss : E.group a ⊓ E.group b = ⊥) : E.group s = E.group a ⊔ E.group b := by
  have := h.sharp.1
  refine (E.eq_of_le_of_dim_le (sup_le (E.group_mono h.left) (E.group_mono h.right)) ?_).symm
  rw [h.dim_eq, ← E.dim_sup_add_dim_inf, miss, E.dim_bot, add_zero]

theorem IsMeet.group_eq (h : IsMeet S a b s) (span : E.group a ⊔ E.group b = ⊤) : E.group s = E.group a ⊓ E.group b := by
  have := h.sharp.1
  refine E.eq_of_le_of_dim_le (le_inf (E.group_mono h.left) (E.group_mono h.right)) ?_
  have := h.dim_eq E
  rw [← E.dim_sup_add_dim_inf, span, E.dim_top] at this
  linarith

end FontaineMazurTheory.Local.Infinity
