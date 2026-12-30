import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.ConditionFamily

noncomputable section

namespace FormsAsCovers.Shear.Lines
open CategoryTheory Limits Finset Real Filter Topology RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Slicing
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] (S : Stable (Val R))

variable (r) in
abbrev Whole := Part S (univ : Finset (Fin r))

def family : (Fin r → ℍ) → Stability (Whole r S) := (exists_family S univ).choose

theorem isFamily : IsFamily S univ (·.obj) (family (r := r) S) := (exists_family S univ).choose_spec

abbrev tw (a : Fin r → ℤ) : Whole r S ⥤ Whole r S := Part.twist S a (by simp)

theorem twists (j : Fin r) : Twists j (tw S (-Pi.single j 1)).obj (family S) := by
  obtain ⟨σ, h, t⟩ := exists_family_step (mem_univ j) (exists_family S _).choose_spec
  rwa [(isFamily S).unique h]

theorem family_twist (a : Fin r → ℤ) {v : ℝ} (z : Fin r → ℍ) (h : ∀ i, (z i).im = v) :
    (∀ θ E, (family S fun i => (a i : ℝ) +ᵥ z i).below θ E ↔ (family S z).below θ ((tw S a).obj E)) ∧
      (family S z).Turns (family S fun i => (a i : ℝ) +ᵥ z i) id ((∑ i, |(a i : ℝ)|) * (4 / v)) := by
  let P (a : Fin r → ℤ) (c : ℝ) := ∀ z : Fin r → ℍ, (∀ i, (z i).im = v) → ∀ z' : Fin r → ℍ, (∀ i, z' i = (a i : ℝ) +ᵥ z i) →
    (∀ θ E, (family S z').below θ E ↔ (family S z).below θ ((tw S a).obj E)) ∧ (family S z).Turns (family S z') id (c * (4 / v))
  have cancel {a b : Fin r → ℤ} (h : a + b = 0) (E) : (tw S b).obj ((tw S a).obj E) ≅ E := ObjectProperty.isoMk _ (twistCancel h E.obj)
  have zero : P 0 0 := fun z _ z' e => by
    obtain rfl : z' = z := funext (by simpa using e)
    exact ⟨fun θ E => below_congr (ObjectProperty.isoMk _ (((lines r).twistZero R).app E.obj).symm), (Turns.refl _).mono⟩
  have add {a b c d} (p : P a c) (q : P b d) : P (a + b) (c + d) := fun z h z' e =>
    have p := p z h _ fun _ => rfl
    have q := q (fun i => (a i : ℝ) +ᵥ z i) (by simpa) z' fun i => by simp [e, vadd_vadd, add_comm]
    ⟨fun θ E => (q.1 θ E).trans ((p.1 ..).trans (below_congr (ObjectProperty.isoMk _ (((lines r).twistAdd R b a _ (add_comm ..)).app E.obj)))),
      (p.2.comp q.2).mono⟩
  have neg {a c} (p : P a c) : P (-a) c := fun z h z' e =>
    have p := p z' (by simpa [e]) z (by simp [e])
    ⟨fun θ E => ((p.1 ..).trans (below_congr (cancel (neg_add_cancel a) E))).symm, p.2.symm⟩
  have one (j) : P (Pi.single j 1) 1 := fun z h z' e => by
    obtain rfl : z' = Function.update z j ((1 : ℝ) +ᵥ z j) := funext fun i => by by_cases h : i = j <;> simp [e, h]
    exact ⟨fun θ E => (((twists S j z).1 ..).trans (below_congr (cancel (add_neg_cancel _) E))).symm, by simpa [h] using (twists S j z).2⟩
  have nat (j) (n : ℕ) : P (Pi.single j n) n := by
    induction n with
    | zero => simpa using zero
    | succ n h => simpa [Pi.single_add] using add h (one j)
  have all (s : Finset (Fin r)) : P (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, |(a i : ℝ)|) := by
    refine sum_hom_rel (r := P) zero fun j _ _ => add ?_
    obtain ⟨n, e | e⟩ := (a j).eq_nat_or_neg <;> rw [e]
    · simpa using nat j n
    · simpa [Pi.single_neg] using neg (nat j n)
  have := all univ
  rw [univ_sum_single] at this
  exact this z h _ fun _ => rfl

def rowPerm (s : Equiv.Perm (Fin r)) (a) (X : (lines r).Large R) : rowAt a (((perm s).push R).obj X) ≅ rowAt (a ∘ s.symm) X :=
  rowPush (perm s) rfl X

theorem along_perm (s : Equiv.Perm (Fin r)) {X} (h : along S univ X) : along S univ (((perm s).push R).obj X) :=
  ⟨fun a => S.P.prop_of_iso (rowPerm s a X).symm (h.1 _), by simp⟩

abbrev permute (s : Equiv.Perm (Fin r)) : Whole r S ⥤ Whole r S := (along S univ).lift ((along S univ).ι ⋙ (perm s).push R) fun E => along_perm S s E.2

instance (s : Equiv.Perm (Fin r)) : (permute S s).IsEquivalence where
  essSurj := ⟨fun E => ⟨(permute S s.symm).obj E, ⟨ObjectProperty.isoMk _ ((permCancel R s.symm).app E.obj)⟩⟩⟩

theorem family_perm (s : Equiv.Perm (Fin r)) (F : Whole r S ⥤ Whole r S) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]
    (e : ∀ E a, rowAt a (F.obj E).obj ≅ rowAt (a ∘ s) E.obj) (z : Fin r → ℍ) : family S z = (family S (z ∘ s.symm)).comap F := by
  have h := isFamily (r := r) S
  let p : (Fin r → ℤ) ≃ (Fin r → ℤ) := s.symm.arrowCongr (.refl _)
  have m (a) : a ∈ RamanujanBound.Lines.box r 0 ↔ p a ∈ RamanujanBound.Lines.box r 0 := by simp only [mem_box]; exact s.surjective.forall
  have tot (E) : total S (F.obj E).obj = total S E.obj := sum_equiv p m fun a _ => S.mass_iso (e E a)
  refine congrFun (h.unique (σ' := fun z => (family S (z ∘ s.symm)).comap F) ⟨fun z E => (h.Z _ (F.obj E)).trans ?_, fun z E => ?_,
    @fun z θ E b => ?_, @fun z θ E b => ?_, @fun z θ E b => ?_, fun z ε p => ?_, fun e => by rw [funext fun i => e i (mem_univ i)]⟩) z
  · exact sum_equiv p m fun a _ => congrArg₂ _ (Fintype.prod_equiv s.symm _ _ fun i => by simp [p]) (S.Z_iso (e E a))
  · simpa [massBound, tot, s.symm.prod_comp fun i => factor (z i)] using h.mass (z ∘ s.symm) (F.obj E)
  · rw [← s.symm.sum_comp]; exact p.surjective.forall.2 fun a k => (h.of_below b a ((m a).2 k)).of_iso (e E a)
  · rw [← s.symm.sum_comp]; exact p.surjective.forall.2 fun a k => (h.of_above b a ((m a).2 k)).of_iso (e E a)
  · rw [← s.symm.sum_comp] at b; exact h.below fun a k => (b _ ((m a).1 k)).of_iso (e E a).symm
  · exact (((Pi.continuous_precomp s.symm).tendsto z).eventually (h.cont _ ε p)).mono fun _ t => ⟨fun _ _ b => t.1 b, fun _ _ b => t.2 b⟩

variable (r) in
def stable (z : ℍ) : Stable ((lines r).Large R) where
  P := along S univ
  σ := family S fun _ => z
  converges a b := by
    refine .of_le (C := massBound univ fun _ : Fin r => z) (C' := massBound univ fun _ : Fin r => z) ((converges_along S univ _ _).mono
      (fun _ h => ⟨h.1.fst, (isFamily S).of_above h.1.snd, (isFamily S).of_below h.2.snd⟩) fun _ h _ => h) (fun _ h => h.1.fst)
      (total_nonneg S) (by simp) fun X p => ?_
    rw [Cond.mass_eq _ p]; exact ((isFamily S).mass _ ⟨X, p⟩).symm

variable {S} {z : ℍ} {X : (lines r).Large R} {θ : ℝ}

theorem stable_mem : (stable r S z).P X ↔ ∀ a, S.P (rowAt a X) := and_iff_left (by simp)

theorem stable_Z (h : (stable r S z).P X) : (stable r S z).Z X = charge S univ (fun _ => z) X :=
  (Cond.Z_eq _ h).trans ((isFamily S).Z _ ⟨X, h⟩)

theorem stable_mass (h : (stable r S z).P X) : (stable r S z).mass X ≤ massBound univ (fun _ : Fin r => z) * total S X ∧
    total S X ≤ massBound univ (fun _ : Fin r => z) * (stable r S z).mass X := by
  rw [Cond.mass_eq _ h]; exact (isFamily S).mass _ ⟨X, h⟩

theorem below_twist (h : (stable r S z).below θ X) {a : Fin r → ℤ} {v : ℕ} (l : ∀ i, |a i| ≤ v) :
    (stable r S z).below (θ + r * v * (4 / z.im)) (((lines r).twist R a).obj X) := by
  have t := family_twist S a (fun _ => z) fun _ => rfl
  refine ⟨_, ((t.1 _ ⟨X, h.fst⟩).1 (t.2.1 h.snd)).mono ?_⟩
  have := z.im_pos
  gcongr
  simpa using sum_le_sum (s := univ) fun i _ => (mod_cast l i : |(a i : ℝ)| ≤ v)

theorem below_perm (h : (stable r S z).below θ X) (s : Equiv.Perm (Fin r)) : (stable r S z).below θ (((perm s).push R).obj X) := by
  have b : (family S fun _ => z).below θ ⟨X, h.fst⟩ := h.snd
  rw [family_perm S s.symm (permute S s) fun E a => rowPerm s a E.obj] at b
  exact ⟨_, b⟩

end FormsAsCovers.Shear.Lines
