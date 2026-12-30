import Gln.GaussianModel.RankTwo.Points.Line.JetConditions

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Planes Line Finset
open GaussianFoundations.Motives (Qbar)

theorem excess_le_of_map₂ {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map ι κ) {P K : L.Sub ι} {P' K' : L.Sub κ}
    (H : ∀ y ∈ P, f y ∈ P' ∧ (f y ∈ K' → y ∈ K)) : exc P K ≤ exc P' K' := by
  grw [← f.excess_preimage_le₄, ← excess_inf_right_le (f.preimage P') _ P]
  exact excess_mono₃ (fun y h => by simp [h, H]) fun y h => (H y h.2).2 (by simpa using (Lin.Sub.mem_inf.1 h).1)

theorem excess_inf_eq_add₃ {L : Lin} [Ranked L] {ι : Type} [Finite ι] (P K K' : L.Sub ι) : exc P (K ⊓ K') = exc P K + exc (P ⊓ K) K' := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L) {κ κ' : Type} [Finite κ] [Finite κ']
  {A : Qbar → L.Sub Unit} {S T U : Finset Qbar} {ε e e' v v' r : ℝ}

variable (R) in
structure Nodes (S : Finset Qbar) : Prop where
  integral : ∀ z ∈ S, Powers R z
  distinct : (S : Set Qbar).Pairwise (Distinct R)

theorem Nodes.mono (n : Nodes R S) (l : T ⊆ S) : Nodes R T := ⟨fun z m => n.integral z (l m), n.distinct.mono l⟩

variable (κ) in
def zeros (A : Qbar → L.Sub Unit) (S : Finset Qbar) (ε : ℝ) : L.Sub κ := conditions 𝒜 κ A S id fun _ => ε

theorem mem_zeros {x} : x ∈ zeros 𝒜 κ A S ε ↔ ∀ z ∈ S, 𝒜.jet κ z ε x ∈ (A z).pow κ := mem_conditions 𝒜

@[simp] theorem zeros_empty : zeros 𝒜 κ A ∅ ε = ⊤ := rfl

variable [Ranked L] [PolyClosed R] [Q.Linear] (s : ∀ z, 𝒜.Stable (A z))
include s

theorem exc_polys_zeros_le (n : Nodes R S) (o : 0 ≤ v) (l : v ≤ Nat.card κ') :
    exc (𝒜.polys κ v) (zeros 𝒜 κ A S ε) ≤ exc (𝒜.polys κ' v) (zeros 𝒜 κ' A S ε) := by
  refine excess_le_of_map₂ (𝒜.oper κ κ' fun _ p => p) fun x m => ⟨𝒜.oper_mem_of_le .id (fun _ _ => le_rfl) o m, ?_⟩
  simp only [mem_zeros]; intro h z k
  have j := IsOper.jet (n.integral z k) (Q.len ε)
  have r := Q.ratio_len o
  have h := 𝒜.oper_mem (κ' := κ) .id (s z) (h z k)
  rwa [Acts.jet, 𝒜.oper_oper_on j .id m r r (.of_forall fun _ _ => id) l, 𝒜.oper_oper_on .id j m r r
    (.of_forall fun _ _ h => Polynomial.degree_modByMonic_le_left.trans_lt (by rwa [Polynomial.degree_taylor])) l] at h

theorem excess_polys_zeros_le_mul_equation (a : Nodes R S) (b : Nodes R T) (c : Nodes R U) (d : ∀ z ∈ U, ∀ y ∈ T, Distinct R z y) (o : 0 ≤ v) (p : 0 ≤ e) (p' : 0 ≤ e')
    (l : v + #T * e ≤ v') (l' : v' ≤ Nat.card κ) :
    exc (𝒜.polys κ v ⊓ zeros 𝒜 κ A S ε) (zeros 𝒜 κ A U e') ≤ exc (𝒜.polys κ v' ⊓ zeros 𝒜 κ A S ε ⊓ zeros 𝒜 κ A T e) (zeros 𝒜 κ A U e') := by
  have q := IsMonic.equation (Q := Q) (c := id) (ε := fun _ => e) b.integral fun _ _ => p
  have l : v + ∑ _ ∈ T, e ≤ v' := by simpa using l
  have l' := l.trans l'
  refine excess_le_of_map₂ (𝒜.mul κ (Q.equation T id fun _ => e)) fun x => ?_
  simp only [Lin.Sub.mem_inf, mem_zeros]
  refine fun ⟨m, h⟩ => ⟨⟨⟨𝒜.polys_mono l (𝒜.mul_mem_polys q.poly q.degLe m o),
    fun z k => 𝒜.jet_mul_mem (a.integral z k) q.poly q.degLe m o l' (s z) (h z k)⟩, fun z k => ?_⟩,
    fun h z k => (𝒜.jet_mul_mem_iff (c.integral z k) p' q.poly q.degLe (.root_equation (c.integral z k) b.integral (d z k)) m o l' (s z)).1 (h z k)⟩
  exact (show 𝒜.jet κ z e _ = 0 from 𝒜.jet_mul_equation (c := id) b.integral (fun _ _ => p) k m o l') ▸ zero_mem _

theorem le_excess_zeros (n : Nodes R S) (p : 0 ≤ ε) (rank : ∀ z, ε * r ≤ exc (𝒜.polys κ ε) ((A z).pow κ)) (l : #S * ε ≤ v) (l' : v ≤ Nat.card κ) :
    #S * ε * r ≤ exc (𝒜.polys κ v) (zeros 𝒜 κ A S ε) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons z S k h =>
    have a := n.mono (subset_cons k)
    have i := n.integral z (by simp)
    rw [card_cons, Nat.cast_succ] at l ⊢
    have h := h a (by linarith)
    have b := excess_polys_zeros_le_mul_equation 𝒜 s (ε := ε) (v' := v) (a.mono (empty_subset _)) a (n.mono (T := {z}) (by simp))
      (by simpa using fun y m => n.distinct (by simp) (by simp [m]) (ne_of_mem_of_not_mem m k).symm) p p p (by linarith) l'
    have c : exc (𝒜.polys κ ε) ((A z).pow κ) ≤ exc (𝒜.polys κ ε) (zeros 𝒜 κ A {z} ε) := excess_le_of_map₂ 1 fun x m => ⟨m, fun h =>
      𝒜.mem_of_jets (s := {z}) (c := id) (ε := fun _ => ε) (by simpa) (by simpa) (by simp) (s z) (by simpa) fun y k =>
        mem_singleton.1 k ▸ (mem_zeros 𝒜).1 h y k⟩
    rw [show zeros 𝒜 κ A (cons z S k) ε = zeros 𝒜 κ A S ε ⊓ zeros 𝒜 κ A {z} ε by simp [zeros, conditions, inf_comm], excess_inf_eq_add₃]
    simp only [zeros_empty, inf_top_eq] at b
    linarith [rank z]

theorem three_sets (a : Nodes R S) (b : Nodes R T) (c : Nodes R U) (d : ∀ z ∈ T, ∀ y ∈ S, Distinct R z y) (d' : ∀ z ∈ U, ∀ y ∈ T, Distinct R z y)
    (o : 0 ≤ v) (p : 0 ≤ ε) (p' : 0 ≤ e) (rank : ∀ z, ε * r ≤ exc (𝒜.polys κ ε) ((A z).pow κ))
    (m : v + #S * ε ≤ v') (m' : v + #T * e ≤ v') (l : v' ≤ Nat.card κ) :
    #S * ε * r + exc (𝒜.polys κ v) (zeros 𝒜 κ A T e) + exc (𝒜.polys κ v) (zeros 𝒜 κ A U e) ≤
      exc (𝒜.polys κ v) (zeros 𝒜 κ A S ε) + exc (𝒜.polys κ v') (zeros 𝒜 κ A S ε ⊓ (zeros 𝒜 κ A T e ⊓ zeros 𝒜 κ A U e)) := by
  have h := le_excess_zeros 𝒜 s a p rank (by linarith) l
  have h' := excess_polys_zeros_le_mul_equation 𝒜 s (ε := ε) (a.mono (empty_subset _)) a b d o p p' m l
  have h'' := excess_polys_zeros_le_mul_equation 𝒜 s (ε := ε) a b c d' o p' p' m' l
  have k := excess_mono₃ (le_refl (𝒜.polys κ v)) (inf_le_right (a := zeros 𝒜 κ A S ε) (b := zeros 𝒜 κ A U e))
  simp only [zeros_empty, inf_top_eq, excess_inf_eq_add₃] at h' k ⊢
  linarith

end RankTwoForms.Points.Knives.Short
