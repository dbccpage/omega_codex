import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.ConditionFamily

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large Real Finset Filter Topology Slicing
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {σ τ : (Fin r → ℍ) → Stability ((lines r).Mod R)}

theorem exists_short (r : ℕ) : ∃ z : ℍ, r * (top z - low z) < π := by
  have c : ContinuousAt Complex.arg (1 / 2) := Complex.continuousAt_arg (.inl (by simp))
  have a := c.tendsto.comp ((by fun_prop : Continuous fun v : ℝ => 1 / 2 + v * Complex.I).tendsto' 0 _ (by simp))
  have b := c.tendsto.comp ((by fun_prop : Continuous fun v : ℝ => 1 - (1 / 2 + v * Complex.I)).tendsto' 0 _ (by norm_num))
  obtain ⟨v, p, h⟩ := (((a.sub b).const_mul (r : ℝ)).eventually_lt_const (u := π) (by simp [pi_pos])).exists_gt
  exact ⟨⟨1 / 2 + v * Complex.I, by simpa⟩, h⟩

theorem IsFamily.unique (h : IsFamily univ id σ) (k : IsFamily univ id τ) : σ = τ := by
  have eq (z) (t : (σ z).Turns (τ z) id π) : σ z = τ z := Stability.eq_of_turns t (funext fun E => (h.Z z E).trans (k.Z z E).symm)
  have loc : IsLocallyConstant fun z => σ z = τ z := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    filter_upwards [h.cont z _ pi_div_two_pos, k.cont z _ pi_div_two_pos] with z' a b
    exact propext ⟨fun e => eq _ (a.comp (e ▸ b.symm)).mono, fun e => eq _ (a.symm.comp (e ▸ b)).mono⟩
  obtain ⟨w, l⟩ := exists_short r
  have l : -(∑ _ : Fin r, low w) + ∑ _ : Fin r, top w ≤ π := by simp only [sum_const, card_fin, nsmul_eq_mul]; linarith
  refine funext fun z => (loc.apply_eq_of_preconnectedSpace (fun _ => w) z).mp (eq _ ⟨?_, raises_id_iff.1 ?_⟩)
  · exact ((h.raises _).comp (raises_id_iff.2 (k.lowers _))).mono l
  · exact ((k.raises _).comp (raises_id_iff.2 (h.lowers _))).mono l

theorem along_univ (E : (lines r).Mod R) : along R univ E := fun _ h => (h (mem_univ _)).elim

variable (r R) in
abbrev toPart : (lines r).Mod R ⥤ Part R (univ : Finset (Fin r)) := (along R univ).lift (𝟭 _) fun _ => along_univ _

instance : (toPart r R).IsEquivalence where
  essSurj := ⟨fun E => ⟨E.obj, ⟨.refl _⟩⟩⟩

variable (r R) in
def family (z : Fin r → ℍ) : Stability ((lines r).Mod R) := ((exists_family R univ).choose z).comap (toPart r R)

theorem isFamily : IsFamily univ id (family r R) := (exists_family R univ).choose_spec.comap (toPart r R)

theorem twists (j : Fin r) : Twists j (tw R (-Pi.single j 1)).obj (family r R) := by
  obtain ⟨σ, h, t⟩ := exists_family_step (mem_univ j) (exists_family R _).choose_spec
  rw [isFamily.unique (h.comap (toPart r R))]
  exact fun z => ⟨fun θ E => (t z).1 θ ((toPart r R).obj E), fun _ _ b => (t z).2.1 b, fun _ _ b => (t z).2.2 b⟩

theorem family_twist (a : Fin r → ℤ) {v : ℝ} (z : Fin r → ℍ) (h : ∀ i, (z i).im = v) :
    (∀ θ E, (family r R fun i => (a i : ℝ) +ᵥ z i).below θ E ↔ (family r R z).below θ ((tw R a).obj E)) ∧
      (family r R z).Turns (family r R fun i => (a i : ℝ) +ᵥ z i) id ((∑ i, |(a i : ℝ)|) * (4 / v)) := by
  let P (a : Fin r → ℤ) (c : ℝ) := ∀ z : Fin r → ℍ, (∀ i, (z i).im = v) → ∀ z' : Fin r → ℍ, (∀ i, z' i = (a i : ℝ) +ᵥ z i) →
    (∀ θ E, (family r R z').below θ E ↔ (family r R z).below θ ((tw R a).obj E)) ∧ (family r R z).Turns (family r R z') id (c * (4 / v))
  have zero : P 0 0 := fun z _ z' e => by
    obtain rfl : z' = z := funext (by simpa using e)
    exact ⟨fun θ E => below_congr (twZero E).symm, (Turns.refl _).mono⟩
  have add {a b c d} (p : P a c) (q : P b d) : P (a + b) (c + d) := fun z h z' e =>
    have p := p z h _ fun _ => rfl
    have q := q (fun i => (a i : ℝ) +ᵥ z i) (by simpa) z' fun i => by simp [e, vadd_vadd, add_comm]
    ⟨fun θ E => (q.1 θ E).trans ((p.1 ..).trans (below_congr (twAdd (add_comm ..) E))), (p.2.comp q.2).mono⟩
  have neg {a c} (p : P a c) : P (-a) c := fun z h z' e =>
    have p := p z' (by simpa [e]) z (by simp [e])
    ⟨fun θ E => ((p.1 ..).trans (below_congr (twCancel (neg_add_cancel a) E))).symm, p.2.symm⟩
  have one (j) : P (Pi.single j 1) 1 := fun z h z' e => by
    obtain rfl : z' = Function.update z j ((1 : ℝ) +ᵥ z j) := funext fun i => by by_cases h : i = j <;> simp [e, h]
    exact ⟨fun θ E => (((twists j z).1 ..).trans (below_congr (twCancel (add_neg_cancel _) E))).symm, by simpa [h] using (twists (R := R) j z).2⟩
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

section
variable (s : Equiv.Perm (Fin r)) (F : (lines r).Mod R ⥤ (lines r).Mod R) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]

theorem family_perm (e : ∀ E a n, (F.obj E).obj.hl a n = E.obj.hl (a ∘ s) n) (z : Fin r → ℍ) : family r R z = (family r R (z ∘ s.symm)).comap F := by
  have h := (isFamily (r := r) (R := R)).comap F
  let p : (Fin r → ℤ) ≃ (Fin r → ℤ) := s.symm.arrowCongr (.refl _)
  have m (a) : a ∈ box r 0 ↔ p a ∈ box r 0 := by simp only [mem_box]; exact s.surjective.forall
  have tot (E) : total (F.obj E) = total E := sum_equiv p m fun a _ => by simp only [sizeAt, e]; rfl
  have all {P : ℤ → Prop} {E} (h : ∀ a ∈ box r 0, ∀ n, P n → (F.obj E).obj.hl a n = 0) : ∀ a ∈ box r 0, ∀ n, P n → E.obj.hl a n = 0 :=
    p.surjective.forall.2 fun a b n l => (e ..).symm.trans (h a ((m a).2 b) n l)
  refine congrFun (isFamily.unique (τ := fun z => (family r R (z ∘ s.symm)).comap F) ⟨fun z E => (h.Z _ E).trans ?_, fun z E => ?_,
    fun z θ E b => ?_, fun z θ E b => ?_, fun z ε p => ?_, fun e => by rw [funext fun i => e i (mem_univ i)]⟩) z
  · refine sum_equiv p m fun a _ => congrArg₂ _ (Fintype.prod_equiv s.symm _ _ fun i => by simp [p]) ?_
    simp only [chi, id, e]; rfl
  · simpa [massBound, tot, s.symm.prod_comp fun i => factor (z i)] using h.mass (z ∘ s.symm) E
  · rw [← s.symm.sum_comp]; exact standard_below.2 (all (standard_below.1 (h.raises _ b)))
  · rw [← s.symm.sum_comp]; exact standard_above.2 (all (standard_above.1 (h.lowers _ b)))
  · exact ((Pi.continuous_precomp s.symm).tendsto z).eventually (h.cont _ ε p)

end
end RamanujanBound.Lines
