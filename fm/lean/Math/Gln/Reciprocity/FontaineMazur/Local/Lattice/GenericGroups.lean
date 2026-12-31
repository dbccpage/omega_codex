import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SharpApproximateSubgroup
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Sharp

variable {I J : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] {A B : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  {a a' b b' : ∀ i, (P i).Point (A i)} {c : ∀ i, (P i).Point (B i)}

theorem sum (h : S.IsSharp a) (k : S.IsSharp c) : S.IsSharp fun i => (P i).sum (a i) (c i) :=
  ⟨h.isCrudeSubgroup.sum k.isCrudeSubgroup, (h.small.add k.small).mono fun i => by rw [Points.mass_sum, Points.norm_sum_sq]; linarith⟩

theorem relabel (h : S.IsSharp a) (e : ∀ i, A i ≃+ B i) : S.IsSharp fun i => (P i).relabel (e i).toEquiv (a i) :=
  ⟨h.isCrudeSubgroup.relabel e, by simpa using h.small⟩

theorem pull {T : Scale J} (h : S.IsSharp a) (p : J → I) (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.IsSharp fun j => a (p j) := ⟨h.isCrudeSubgroup.pull p hp, hp h.small⟩

variable [S.Moderate A] [S.Moderate B]

theorem near (h : S.IsSharp a) (k : S.Short fun i => dist (a i) (b i)) : S.IsSharp b :=
  ⟨h.isCrudeSubgroup.near k, (h.small.add (k.small_mass.add (k.small_norm_sq (h.isCrudeSubgroup.near k).bounded_norm_sq))).mono fun i => by
    grw [← le_abs_self, ← le_abs_self]; linarith⟩

theorem group_le_iff (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (E : Elements S β) :
    E.group a ≤ E.group b ↔ (E.value fun i => -(P i).mass (a i) - (β i).pair (a i) (b i)) ≤ 0 := by
  have := h.isCrudeSubgroup
  rw [Ruler.value_sub, Ruler.value_neg, ← E.dim_group, ← h.dim_inf, sub_nonpos]
  exact ⟨fun le => by rw [inf_of_le_left le], fun le => inf_eq_left.1 (E.eq_of_le_of_dim_le inf_le_left le)⟩

theorem le_group_iff (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (E : Elements S β) :
    E.group b ≤ E.group a ↔ (E.value fun i => -(P i).mass (b i) - (β i).pair (a i) (b i)) ≤ 0 := by
  have := h.isCrudeSubgroup
  rw [Ruler.value_sub, Ruler.value_neg, ← E.dim_group, ← h.dim_inf, sub_nonpos]
  exact ⟨fun le => by rw [inf_of_le_right le], fun le => inf_eq_right.1 (E.eq_of_le_of_dim_le inf_le_right le)⟩

theorem small_of_group_le (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : ∀ E : Elements S β, E.group a ≤ E.group b) :
    S.Small fun i => -(P i).mass (a i) - (β i).pair (a i) (b i) := small_of_elements β fun E => (group_le_iff h k E).1 (le E)

theorem small_of_le_group (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : ∀ E : Elements S β, E.group b ≤ E.group a) :
    S.Small fun i => -(P i).mass (b i) - (β i).pair (a i) (b i) := small_of_elements β fun E => (le_group_iff h k E).1 (le E)

theorem group_le (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : S.Small fun i => -(P i).mass (a i) - ⟪a i, b i⟫) (E : Elements S β) :
    E.group a ≤ E.group b := (group_le_iff h k E).2 (E.value_nonpos (le.mono fun i => by grw [(β i).inner_le_pair]))

theorem le_group (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : S.Small fun i => -(P i).mass (b i) - ⟪a i, b i⟫) (E : Elements S β) :
    E.group b ≤ E.group a := (le_group_iff h k E).2 (E.value_nonpos (le.mono fun i => by grw [(β i).inner_le_pair]))

theorem short_disagreement_of_group_eq (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (eq : ∀ E : Elements S β, E.group a = E.group b) :
    S.Short fun i => (β i).dis (a i) (b i) :=
  (((small_of_group_le h k fun E => (eq E).le).add (small_of_le_group h k fun E => (eq E).ge)).add
    (h.isCrudeSubgroup.norm_sq_le_dim.add k.norm_sq_le_dim)).mono fun i => by rw [(β i).dis_sq_eq_norm_sq_add_sub_pair]; linarith

theorem short_dist (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (eq : ∀ E : Elements S fun i => (P i).innerPairing, E.group a = E.group b) :
    S.Short fun i => dist (a i) (b i) := by simpa using short_disagreement_of_group_eq h k eq

theorem arrow_of_map_mem (h : S.IsSharp a) (k : S.IsSharp c) (f : ∀ i, A i →+ B i)
    (mem : ∀ E : Elements S fun i => (P i).innerPairing, ∀ x ∈ E.group a, E.map f x ∈ E.group c) : S.Arrow (fun i x => f i x) a c := by
  have := h.isCrudeSubgroup
  have := k.isCrudeSubgroup
  let e i : A i × B i ≃+ A i × B i := ⟨shearBy fun x => f i x, fun _ _ => by simp [add_add_add_comm]⟩
  have small := small_of_group_le (β := fun i => (P i).innerPairing) (relabel (sum h k) e) (sum h k).isCrudeSubgroup fun E => by
    rw [E.group_relabel (sum h k).isCrudeSubgroup.self, E.group_sum]
    rintro _ ⟨x, hx, rfl⟩
    rw [E.map_eq_pair (k := fun i => (e i : A i × B i →+ A i × B i)) (fun _ => .fst _ _) (fun i => .snd _ _ + (f i).comp (.fst _ _)) fun _ _ => rfl]
    simpa using ⟨hx.1, add_mem hx.2 (mem E _ hx.1)⟩
  refine ⟨((small.add (sum h k).isCrudeSubgroup.norm_sq_le_dim).const_mul 2).mono fun i => ?_⟩
  dsimp only [e]
  rw [Points.shearDist_eq, ← Points.innerPairing_dis_eq_dist, Points.Pairing.dis_sq_eq_norm_sq_add_sub_pair, Points.mass_relabel, Points.norm_relabel]
  linarith

theorem arrow_of_le_inner (h : S.IsSharp a) (k : S.IsSharp b) (le : S.Small fun i => -(P i).mass (a i) - ⟪a i, b i⟫) :
    S.Arrow (fun _ x => x) a b :=
  arrow_of_map_mem h k (fun _ => .id _) fun E _ mem => by simpa using group_le h k.isCrudeSubgroup le E mem

theorem short_of_isCompl (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (compl : ∀ E : Elements S fun i => (P i).innerPairing, IsCompl (E.group a) (E.group b)) :
    S.Short fun i => dist (a i ∔ b i) ((P i).neg _) := by
  have ha := h.isCrudeSubgroup
  have : S.Small fun i => 2 * ⟪a i, b i⟫ + (P i).mass (a i) + (P i).mass (b i) - (P i).mass ((P i).neg (A i)) :=
    small_of_elements (fun i => (P i).innerPairing) fun E => by
      have d := E.dim_sup_add_dim_inf (E.group a) (E.group b)
      have z := h.dim_inf E b
      rw [(compl E).inf_eq_bot, E.dim_bot] at d z
      rw [(compl E).sup_eq_top, ← E.group_neg] at d
      simp only [E.dim_group, Points.innerPairing_pair] at d z
      simp only [Ruler.value_sub, Ruler.value_add, Ruler.value_const_mul, ← z]
      linarith
  refine (this.add (ha.norm_sq_le_dim.add k.norm_sq_le_dim)).mono fun i => ?_
  dsimp only
  rw [← Points.innerPairing_dis_eq_dist, Points.Pairing.dis_sq_eq_norm_sq_add_sub_pair, norm_coneAdd_sq, Points.innerPairing_pair, Points.inner_neg, Points.mass_coneAdd,
    Points.norm_neg_sq, Points.mass_neg]
  linarith

variable (ha : S.IsSharp a) (hb : S.IsSharp b) (compl : S.Short fun i => dist (a' i ∔ b' i) ((P i).neg _))

include ha hb compl

theorem coneAdd (h : S.Arrow (fun _ x => x) a a') (k : S.Arrow (fun _ x => x) b b') : S.IsSharp fun i => a i ∔ b i := by
  obtain ⟨ca, sa⟩ := ha
  obtain ⟨cb, sb⟩ := hb
  refine ⟨⟨by simpa using ca.zero.coneAdd cb.zero, ca.self.coneAdd cb.self, (h.coneAdd k).near_right compl⟩,
    ((sa.add sb).add ((ca.zero.pair_mono_left (fun i => (P i).innerPairing) b).const_mul 2)).mono fun i => ?_⟩
  simp only [norm_coneAdd_sq, Points.mass_coneAdd, Points.innerPairing_pair, EuclideanCone.inner_zero_left]
  linarith

theorem coneAdd_whole (h : S.Arrow (fun _ x => x) a' a) (k : S.Arrow (fun _ x => x) b' b) : S.IsSharp fun i => a i ∔ b i ∔ (P i).whole _ := by
  obtain ⟨ca, sa⟩ := ha
  obtain ⟨cb, sb⟩ := hb
  have w : S.Arrow (fun _ x => x) (fun i => (P i).whole (A i)) fun i => (P i).whole _ := .of_eq_zero (by simp)
  refine ⟨⟨by simpa using ((h.coneAdd k).near_left compl).coneAdd w, (ca.self.coneAdd cb.self).coneAdd w,
    by simpa using (ca.neg.coneAdd cb.neg).coneAdd w⟩,
    ((sa.add sb).add ((ca.neg.exchange (fun i => (P i).innerPairing) cb.neg).const_mul 2)).mono fun i => ?_⟩
  simp only [norm_coneAdd_sq, Points.mass_coneAdd, Points.innerPairing_pair, Points.inner_whole, Points.inner_neg, Points.neg_inner,
    Points.mass_neg, Points.mass_whole, Points.norm_whole_sq]
  linarith

omit compl

theorem group_coneAdd (h : S.IsCrudeSubgroup₂ fun i => a i ∔ b i) (E : Elements S β) :
    E.group a ⊔ E.group b ≤ E.group (fun i => a i ∔ b i) ∧
      ((E.value fun i => (β i).pair (a i) (b i) - ⟪a i, b i⟫) ≤ 0 → E.group a ⊔ E.group b = E.group fun i => a i ∔ b i) := by
  have ca := ha.isCrudeSubgroup
  have cb := hb.isCrudeSubgroup
  have le : E.group a ⊔ E.group b ≤ E.group fun i => a i ∔ b i :=
    sup_le (E.group_mono (by simpa using ca.self.coneAdd cb.zero)) (E.group_mono (by simpa using ca.zero.coneAdd cb.self))
  refine ⟨le, fun good => E.eq_of_le_of_dim_le le ?_⟩
  have d := E.dim_sup_add_dim_inf (E.group a) (E.group b)
  have s := E.value_nonpos (f := fun i => ⟪a i, b i⟫) (((h.norm_sq_le_dim.add (ha.small.add hb.small)).const_mul (1 / 2)).mono fun i => by
    rw [norm_coneAdd_sq, Points.mass_coneAdd]; linarith)
  simp only [E.dim_group, ha.dim_inf, Points.mass_coneAdd, Ruler.value_add, Ruler.value_sub] at d good ⊢
  linarith

theorem group_coneAdd_whole (h : S.IsCrudeSubgroup₂ fun i => a i ∔ b i ∔ (P i).whole _) (E : Elements S β) :
    E.group (fun i => a i ∔ b i ∔ (P i).whole _) ≤ E.group a ⊓ E.group b ∧
      ((E.value fun i => (β i).pair (a i) (b i) - ⟪a i, b i⟫) ≤ 0 → E.group (fun i => a i ∔ b i ∔ (P i).whole _) = E.group a ⊓ E.group b) := by
  have ca := ha.isCrudeSubgroup
  have cb := hb.isCrudeSubgroup
  have w : S.Arrow (fun _ x => x) (fun i => (P i).whole (A i)) fun i => (P i).whole _ := .of_eq_zero (by simp)
  have le : E.group (fun i => a i ∔ b i ∔ (P i).whole _) ≤ E.group a ⊓ E.group b :=
    le_inf (E.group_mono (by simpa using (ca.self.coneAdd cb.neg).coneAdd w))
      (E.group_mono (by simpa [coneAdd_comm ((P _).neg _)] using (ca.neg.coneAdd cb.self).coneAdd w))
  refine ⟨le, fun good => E.eq_of_le_of_dim_le le ?_⟩
  have s := E.value_nonpos (f := fun i => ⟪a i, b i⟫ + (P i).mass (a i ∔ b i ∔ (P i).whole _))
    (((h.norm_sq_le_dim.add (ha.small.add hb.small)).const_mul (1 / 2)).mono fun i => by
      simp only [norm_coneAdd_sq, Points.mass_coneAdd, Points.inner_whole, Points.mass_whole, Points.norm_whole_sq]; linarith)
  simp only [E.dim_group, ha.dim_inf, Ruler.value_add, Ruler.value_sub] at s good ⊢
  linarith

end FontaineMazurTheory.Local.Lattice.Sharp
