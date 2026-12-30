import Gln.GaussianModel.RankTwo.Congruence.Counting.SingleCut
import Gln.GaussianModel.RankTwo.Congruence.Rows.Witness

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) (M : K.Mod Unit) (A I : P → K.Sub Unit) (T : Set Site) (θ e : ℝ)

def Begun (l : ℕ) (s : ℝ) (Y : K.Mod Unit) (g : ℝ) : Prop := ∃ n ≤ l, ∃ (Z U : Fin n → K.Mod Unit) (σ : Fin n → Equiv.Perm Site),
  (∀ i, Z i ≤ twist (s - θ) M) ∧ (∀ i, M ⊔ twist (-θ) Y ⊔ twist e (Z i) ≤ U i) ∧ (∀ i j, j ≠ i → Z j ≤ U i) ∧
  (∀ i, Lies (σ i '' T)ᶜ (Z i) ∧ Lies (σ i '' T)ᶜ M ∧ ∀ z, On (σ i '' T)ᶜ (A z)) ∧
  g ≤ ∑ i, w.lenShare (fun z => U i ⊔ sub (A z ⊔ perm (σ i) (I z))) (Z i) / e

variable {w M A I T θ e} {l l' : ℕ} {s τ g : ℝ} {Y Y' : K.Mod Unit}

theorem Begun.zero : Begun w M A I T θ e l s Y 0 := ⟨0, l.zero_le, ![], ![], ![], by simp⟩

theorem Begun.mono (h : Begun w M A I T θ e l s Y g) (k : l ≤ l') (p : τ ≤ s) : Begun w M A I T θ e l' τ Y g := by
  obtain ⟨n, m, Z, U, σ, a, b⟩ := h
  exact ⟨n, m.trans k, Z, U, σ, fun i => (a i).trans (twist_le_twist (by linarith) le_rfl), b⟩

theorem Begun.cut (h : Begun w M A I T θ e l s Y g) (y : Y ≤ M) (y' : Y' ≤ Y) (τ0 : 0 ≤ τ) (p : τ ≤ s) (q : s ≤ θ) {u : Equiv.Perm Site}
    (o : Lies (u '' T)ᶜ Y) (om : Lies (u '' T)ᶜ M) (o' : ∀ z, On (u '' T)ᶜ (A z)) :
    Begun w M A I T θ e (l + 1) τ Y' (g + cutGain w (fun z => A z ⊔ perm u (I z)) s τ e M Y Y') := by
  obtain ⟨n, m, Z, U, σ, a, b, c, d, h⟩ := h
  refine ⟨n + 1, by omega, Fin.cons (twist (τ - θ) Y) Z, Fin.cons (twist (s - θ) M ⊔ twist (-θ) Y' ⊔ twist e (twist (τ - θ) Y)) U, Fin.cons u σ, ?_⟩
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
  refine ⟨⟨by gcongr, fun i => (a i).trans (twist_le_twist (by linarith) le_rfl)⟩, ⟨?_, fun i => by grw [y', b i]⟩,
    ⟨⟨by simp, fun i _ => le_sup_of_le_left (le_sup_of_le_left (a i))⟩, fun i => ⟨fun _ => ?_, by simpa using c i⟩⟩, ⟨⟨by simpa, om, o'⟩, d⟩, ?_⟩
  · gcongr ?_ ⊔ _ ⊔ _; exact le_twist _ (by linarith)
  · exact (le_sup_of_le_left (le_sup_of_le_right (twist_le_twist (by linarith) le_rfl))).trans (b i)
  · rw [add_comm, cutGain, ← w.lenShare_twist (τ - θ) _ Y]
    refine add_le_add (le_of_eq ?_) h
    simp only [Hom.map_sup, twist_twist, twist_sub]; ring_nf

theorem Begun.witnessed (h : Begun w M A I T θ e l s Y g) (p : 0 ≤ s) (e0 : 0 < e) (t : T.Countable) (o : ∀ z, On T (I z)) {j : ℝ} (k : l ≤ j) :
    Witnessed w M A I θ e j g := by
  obtain ⟨n, m, Z, U, σ, a, b, c, d, h⟩ := h
  choose d₁ d₂ d₃ using d
  let W : Witness M A I θ := by apply Witness.mk n Z (fun i => (a i).trans (twist_le_twist (by linarith) le_rfl)) T t o σ <;> assumption
  have v : W.lattice ≲ M := .sup .rfl (finsetSup_within_iff.2 fun i _ => by within [W.le i])
  refine ⟨W, le_trans (mod_cast m) k, h.trans ?_⟩
  simp only [Witness.gain, w.map_sum, w.div_const]
  refine sum_le_sum fun i _ => ?_
  have m : M ≤ W.without e i := le_sup_of_le_left le_sup_left
  have u : W.without e i ≤ U i := by
    have := b i
    simp only [sup_le_iff] at this
    exact sup_le (sup_le this.1.1 (Finset.sup_le fun j h => c i j (ne_of_mem_erase h))) this.2
  gcongr ?_ / _
  exact w.lenShare_mono (fun _ => sup_le_sup_right u _) (le_sup_of_le_right (le_sup (mem_univ i))) (WithinAll.const (v.trans_le m)).sup_left

end RankTwoForms.Congruence.Count
