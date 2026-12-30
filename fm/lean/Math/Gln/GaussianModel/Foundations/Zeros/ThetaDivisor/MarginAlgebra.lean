import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.TestRing

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open MeasureTheory
variable {Z : Flow} {M M' : Z → ℝ} {a b a' b' t : ℝ} {f g : Test Z}

structure IsBoundedProfile (A : Z → ℝ) : Prop where
  bdd : IsBdd A
  nonneg : 0 ≤ A

theorem isBoundedProfile_of_nonneg (h : 0 ≤ f) : IsBoundedProfile f := ⟨f.bdd, h⟩
theorem IsBoundedProfile.sup (h : IsBoundedProfile M) (k : IsBoundedProfile M') : IsBoundedProfile (M ⊔ M') := ⟨h.1.sup k.1, le_sup_of_le_left h.2⟩
theorem IsBoundedProfile.inf (h : IsBoundedProfile M) (k : IsBoundedProfile M') : IsBoundedProfile (M ⊓ M') := ⟨h.1.inf k.1, le_inf h.2 k.2⟩

theorem IsBoundedProfile.mass_sup (h : IsBoundedProfile M) (k : IsBoundedProfile M') : mass (M ⊔ M') + mass (M ⊓ M') = mass M + mass M' := by
  rw [← mass_add (h.sup k).1 (h.inf k).1, add_comm, inf_add_sup, mass_add h.1 k.1]

theorem degrees_mono (h : DegreesLe M a b) (l : a ≤ a') (l' : b ≤ b') : DegreesLe M a' b' := ⟨h.1, h.2, h.3.trans l, h.4.trans l'⟩

theorem degrees_add (h : DegreesLe M a b) (k : DegreesLe M' a' b') : DegreesLe (M + M') (a + a') (b + b') := by
  refine ⟨h.1.add k.1, ?_, (integral_add h.1 k.1).trans_le (add_le_add h.3 k.3), ?_⟩ <;> simp only [comass, Pi.add_apply, mul_add]
  exacts [h.2.add k.2, (integral_add h.2 k.2).trans_le (add_le_add h.4 k.4)]

theorem degrees_smul (h : DegreesLe M a b) (p : 0 ≤ t) : DegreesLe (t • M) (t * a) (t * b) :=
  ⟨h.1.smul t, by simpa [mul_left_comm] using h.2.const_mul t, by rw [mass_smul]; gcongr; exact h.3, by rw [comass_smul]; gcongr; exact h.4⟩

theorem degrees_transpose (h : DegreesLe M a b) : DegreesLe (transpose M) b a :=
  ⟨by unfold transpose; simpa using h.2.comp_inv, by simpa [transpose, (Z.exp_pos _).ne'] using h.1.comp_inv, by simpa using h.4, by simpa using h.3⟩

theorem degrees_shift (h : DegreesLe M a b) (z) : DegreesLe (shift z M) a (Z.exp z * b) :=
  ⟨h.1.comp_mul_right _, ((h.2.comp_mul_right z⁻¹).const_mul (Z.exp z)).congr (.of_forall fun x => by
    have := Z.exp_pos z; simp [shift]; field_simp), by simpa using h.3, by simpa [Z.exp_pos] using h.4⟩

theorem le_degrees (h : DegreesLe M a b) (k : IsBdd M') (l : M' ≤ M) : mass M' ≤ a ∧ comass M' ≤ b :=
  ⟨(integral_mono k.integrable h.1 l).trans h.3,
    (integral_mono k.integrable_exp h.2 fun z => mul_le_mul_of_nonneg_left (l z) (Z.exp_pos z).le).trans h.4⟩

namespace Tr
variable (T : Tr Z)

def Fits (f : Test Z) (a b : ℝ) : Prop :=
  ∀ η > 0, ∃ (ι : Type) (_ : Finite ι), ∀ ε > 0, ∃ (u : ι → Test Z) (M m : Z → ℝ), DegreesLe M (a - μ f) (b - ν f) ∧ DegreesLe m η η ∧
    (∀ j, 0 ≤ u j ∧ ⇑(u j) ≤ M ∧ T.E (f + u j) ≤ ε) ∧ ∀ z, ∃ j, u j z ≤ m z

theorem exists_fits (h : μ f < a) : ∃ b, T.Fits f a b := by
  obtain ⟨b, h⟩ := T.margins f f.mem _ (sub_pos.2 h)
  refine ⟨b + ν f, fun η p => (h η p).imp fun ι ⟨i, h⟩ => ⟨i, fun ε p => ?_⟩⟩
  obtain ⟨u, M, m, hM, hm, hu, h⟩ := h ε p
  exact ⟨fun j => .mk _ (hu j).1, M, m, by simpa, hm, fun j => (hu j).2, h⟩

theorem fits_zero (p : 0 ≤ a) (q : 0 ≤ b) : T.Fits 0 a b := fun η h => ⟨Unit, inferInstance, fun ε e =>
  have z : DegreesLe (0 : Z → ℝ) 0 0 := by constructor <;> simp
  ⟨0, 0, 0, degrees_mono z (by simpa) (by simpa), degrees_mono z h.le h.le, by simpa [E] using e.le, by simp⟩⟩

namespace Fits
variable {T}

theorem mono (h : T.Fits f a b) (l : a ≤ a') (l' : b ≤ b') : T.Fits f a' b' := fun η p => (h η p).imp fun _ ⟨i, h⟩ => ⟨i, fun ε p =>
  (h ε p).imp fun _ ⟨M, m, hM, h⟩ => ⟨M, m, degrees_mono hM (by linarith) (by linarith), h⟩⟩

theorem add (h : T.Fits f a b) (k : T.Fits g a' b') : T.Fits (f + g) (a + a') (b + b') := fun η p => by
  obtain ⟨ι, _, h⟩ := h _ (half_pos p); obtain ⟨κ, _, k⟩ := k _ (half_pos p)
  refine ⟨ι × κ, inferInstance, fun ε p => ?_⟩
  obtain ⟨u, M, m, hM, hm, hu, h⟩ := h (ε / 6) (by linarith); obtain ⟨v, M', m', kM, km, kv, k⟩ := k (ε / 6) (by linarith)
  refine ⟨fun j => u j.1 + v j.2, M + M', m + m', degrees_mono (degrees_add hM kM) (by simp; linarith) (by simp; linarith),
    by simpa using degrees_add hm km, fun ⟨i, j⟩ => ⟨add_nonneg (hu i).1 (kv j).1, add_le_add (hu i).2.1 (kv j).2.1, ?_⟩,
    fun z => (h z).elim fun i h => (k z).elim fun j k => ⟨(i, j), add_le_add h k⟩⟩
  have x := (hu i).2.2; have y := (kv j).2.2
  rw [add_add_add_comm]; generalize f + u i = A at *; generalize g + v j = B at *
  have := le_of_abs_le (T.abs_lin_le A B); have := le_of_abs_le (T.abs_lin_le B A)
  simp only [E, star_add, add_mul, mul_add, map_add] at *
  linarith [T.comm A (star B), T.comm B (star A)]

theorem map (h : T.Fits f a b) (Φ : Test Z →+ Test Z) (c : Z → ℝ) (e : Z → Z) (hc : 0 ≤ c) (hΦ : ∀ A z, Φ A z = c z * A (e z))
    {C C' : ℝ} (p : 0 < C) (p' : 0 < C') (hE : ∀ A, T.E (Φ A) = C * T.E A)
    (hM : ∀ M, DegreesLe M (a - μ f) (b - ν f) → DegreesLe (fun z => c z * M (e z)) (a' - μ (Φ f)) (b' - ν (Φ f)))
    (hm : ∀ M, ∀ η > 0, DegreesLe M η η → DegreesLe (fun z => c z * M (e z)) (C' * η) (C' * η)) : T.Fits (Φ f) a' b' := by
  refine fun η q => (h _ (div_pos q p')).imp fun ι ⟨i, h⟩ => ⟨i, fun ε r => ?_⟩
  obtain ⟨u, M, m, kM, km, hu, h⟩ := h _ (div_pos r p)
  refine ⟨fun j => Φ (u j), _, _, hM M kM, mul_div_cancel₀ η p'.ne' ▸ hm m _ (div_pos q p') km, fun j => ⟨fun z => ?_, fun z => ?_, ?_⟩,
    fun z => (h (e z)).imp fun j h => (hΦ ..).trans_le (mul_le_mul_of_nonneg_left h (hc z))⟩
  · exact (mul_nonneg (hc z) ((hu j).1 _)).trans_eq (hΦ ..).symm
  · exact (hΦ ..).trans_le (mul_le_mul_of_nonneg_left ((hu j).2.1 _) (hc z))
  · rw [← map_add, hE, ← le_div_iff₀' p]; exact (hu j).2.2

theorem smul (h : T.Fits f a b) (p : 0 ≤ t) : T.Fits (t • f) (t * a) (t * b) := by
  obtain rfl | p := p.eq_or_lt
  · simpa using T.fits_zero le_rfl le_rfl
  exact h.map (smulAddHom ℝ _ t) (fun _ => t) id (fun _ => p.le) (fun _ _ => rfl) (mul_pos p p) p
    (fun A => by simp [E, smul_mul_assoc, mul_smul_comm, mul_assoc])
    (fun M h => degrees_mono (degrees_smul h p.le) (by simp [mul_sub]) (by simp [mul_sub])) fun M _ _ h => degrees_smul h p.le

theorem star (h : T.Fits f a b) : T.Fits (star f) b a :=
  h.map (a' := b) (b' := a) (starAddEquiv (R := Test Z)).toAddMonoidHom (fun z => (Z.exp z)⁻¹) (·⁻¹) (fun z => (inv_pos.2 (Z.exp_pos z)).le) (fun _ _ => rfl) one_pos one_pos
    (fun A => by simp [E, T.comm A]) (fun M h => degrees_mono (degrees_transpose h) (by simp) (by simp))
    fun M _ _ h => degrees_mono (degrees_transpose h) (by simp) (by simp)

theorem shift (h : T.Fits f a b) (z : Z) : T.Fits (sh z f) a (Z.exp z * b) := by
  have p := Z.exp_pos z
  refine h.map (sh z).toAddMonoidHom 1 (· * z⁻¹) zero_le_one (fun _ _ => (one_mul _).symm) p (add_pos p one_pos)
    (fun A => by simp [E, T.comm (Star.star _), sh_mul_star]) (fun M h => ?_) fun M _ _ h => ?_ <;> simp only [Pi.one_apply, one_mul]
  exacts [degrees_mono (degrees_shift h z) (by simp) (by simp [mul_sub]), degrees_mono (degrees_shift h z) (by nlinarith) (by nlinarith)]

theorem exists_ge (h : T.Fits f a b) {ε : ℝ} (p : 0 < ε) : ∃ g, f ≤ g ∧ μ g ≤ a ∧ ν g ≤ b ∧ T.E g ≤ ε := by
  obtain ⟨ι, _, h⟩ := h 1 one_pos; obtain ⟨u, M, m, hM, -, hu, h⟩ := h ε p; obtain ⟨j, -⟩ := h 1
  have := le_degrees hM (u j).bdd (hu j).2.1
  exact ⟨f + u j, le_add_of_nonneg_right (hu j).1, by simp at *; linarith, by simp at *; linarith, (hu j).2.2⟩

theorem le (h : T.Fits f a b) : μ f ≤ a ∧ ν f ≤ b :=
  have ⟨g, l, x, y, _⟩ := h.exists_ge one_pos
  ⟨(mass_mono f.bdd g.bdd l).trans x, (comass_mono f.bdd g.bdd l).trans y⟩

theorem span (h : T.Fits f a b) (n : 0 ≤ f) {w η : ℝ} (pw : 0 < w) (p : 0 < η) : ∃ η' > 0, ∀ ε > 0, ∀ G : (Z → ℝ) → ℝ,
    (∀ A B, IsBoundedProfile A → IsBoundedProfile B → mass (A ⊔ B) ≤ a → G (A ⊓ B) ≤ G A + G B) → (∀ A, IsBoundedProfile A → ⇑f ≤ A → w * (G f - G A) ≤ mass A - μ f) →
    (∀ g, f ≤ g → μ g ≤ a → ν g ≤ b → T.E g ≤ ε → G g ≤ η') → G f ≤ η := by
  obtain ⟨ι, _, h⟩ := h (w * η / 2) (by positivity)
  have := Fintype.ofFinite ι
  refine ⟨η / 2 / (Fintype.card ι + 1), by positivity, fun ε q G sub lip small => ?_⟩
  obtain ⟨u, M, m, hM, hm, hu, h⟩ := h ε q
  have ge (j) : f ≤ f + u j := le_add_of_nonneg_right (hu j).1
  have one (j) := have := le_degrees hM (u j).bdd (hu j).2.1
    small (f + u j) (ge j) (by simp at this ⊢; linarith) (by simp at this ⊢; linarith) (hu j).2.2
  have bound {A M : Z → ℝ} {x y} (k : IsBoundedProfile A) (hM : DegreesLe M x y) (l : A ≤ f + M) : mass A - μ f ≤ x :=
    (mass_sub k.1 f.bdd).symm.trans_le (le_degrees hM (k.1.sub f.bdd) (sub_le_iff_le_add'.2 l)).1
  have up (j) : ⇑(f + u j) ≤ f + M := add_le_add le_rfl (hu j).2.1
  have key (s : Finset ι) (ne : s.Nonempty) : ∃ A, IsBoundedProfile A ∧ ⇑f ≤ A ∧ (∀ j ∈ s, A ≤ ⇑(f + u j)) ∧ G A ≤ s.card * (η / 2 / (Fintype.card ι + 1)) := by
    induction ne using Finset.Nonempty.cons_induction with
    | singleton j => exact ⟨_, isBoundedProfile_of_nonneg (n.trans (ge j)), ge j, by simp, by simpa using one j⟩
    | cons j s _ ne ih =>
      obtain ⟨A, k, l, l', e⟩ := ih; obtain ⟨i, hi⟩ := ne
      have k' := isBoundedProfile_of_nonneg (n.trans (ge j))
      refine ⟨_, k.inf k', le_inf l (ge j), Finset.forall_mem_cons .. |>.2 ⟨inf_le_right, fun j h => inf_le_of_left_le (l' j h)⟩,
        (sub _ _ k k' ?_).trans ?_⟩
      · linarith [bound (k.sup k') hM (sup_le ((l' i hi).trans (up i)) (up j))]
      · rw [Finset.card_cons]; push_cast; linarith [one j]
  obtain ⟨A, k, l, l', e⟩ := key .univ ((h 1).imp fun _ _ => by simp)
  have x := bound k hm fun z => (h z).elim fun j h => (l' j (by simp) z).trans (add_le_add le_rfl h)
  have y : G A ≤ η / 2 := e.trans (by rw [Finset.card_univ, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
  nlinarith [lip A k l]

end Fits
end Tr
end GaussianFoundations.Zeros.ThetaDivisorTraces
