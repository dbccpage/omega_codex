import Gln.GaussianModel.Foundations.Lines.Graph.Main

namespace GaussianFoundations.Lines.Special
variable {Λ L ι : Type} [CompleteLattice L] {S : Set Λ} {X Y Y' Z Z' C K C' K' V : L} {R u y : ℝ → L} {τ c d t w : ℝ}

def weighted (u y : ℝ → L) (τ c : ℝ) : L := ⨅ v, u (c - τ * v) ⊔ y v

theorem le_weighted : X ≤ weighted u y τ c ↔ ∀ v, X ≤ u (c - τ * v) ⊔ y v := le_iInf_iff

theorem step_le_weighted (hu : IsFlag u) (hy : IsFlag y) (hτ : 0 < τ) : u c ≤ weighted u y τ c := le_iInf fun v => by
  rcases le_total v 0 with h | h
  · simp [hy.top h]
  · exact le_sup_of_le_left (hu.anti (by nlinarith))

variable [Legs Λ L]
include Λ

theorem lies_weighted (hu : ∀ s, Lies S (u s)) (hy : ∀ s, Lies S (y s)) : Lies S (weighted u y τ c) :=
  lies_iInf fun _ => (hu _).sup (hy _)

macro_rules | `(tactic| lies_rule) => `(tactic| apply lies_weighted)

theorem excess_le_sum (s : Finset ι) (Y : ι → L) (h : ∀ Z ≤ X, (∀ n ∈ s, Z ≤ Y n) → Z ≤ C) (hX : FinRank S X := by legs)
    (hY : ∀ n, Lies S (Y n) := by legs) (hC : Lies S C := by legs) : exc S X C ≤ ∑ n ∈ s, exc S X (Y n) := by
  have l := h (X ⊓ ⨅ n ∈ s, Y n) inf_le_left (le_iInf₂_iff.1 inf_le_right)
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => realExcess_nonneg ..),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => realExcess_nonneg .., ofReal_realExcess S X C]
  simp only [fun n => ofReal_realExcess S X (Y n) hX (hY n)]
  exact ((excess_mono S (le_refl X) l).trans_eq (excess_self_inf S)).trans (excess_biInf_le S s X Y)

theorem le_of_layers (S : Set Λ) (f : IsFlag u) (d : ∀ t, IsCompl (R t) (u t)) (h : ∀ n : ℕ, n < t → X ≤ V ⊔ (R n ⊔ u (n + 1)))
    (hR : ∀ t, Lies S (R t) := by legs) (hu : ∀ t, Lies S (u t) := by legs) (hV : Lies Sᶜ V := by legs) : X ≤ V ⊔ u t := by
  have k (n : ℕ) (l : n ≤ ⌈t⌉₊) : X ≤ V ⊔ u n := by
    induction n with
    | zero => simp [f.top]
    | succ n ih =>
      refine (le_inf (h n (Nat.lt_ceil.1 l)) (ih (by omega))).trans ?_
      rw [← Exact.inf_sup' S, sup_comm (R n), sup_inf_assoc_of_le _ (f.anti (by simp)), (d n).inf_eq_bot]
      simp
  exact (k _ le_rfl).trans (sup_le_sup_left (f.anti (Nat.le_ceil t)) _)

theorem proj_le_summand (h : IsCompl Y Z) (d : Disjoint C K) (hC : C ≤ C ⊓ Y ⊔ C ⊓ Z) (hK : K ≤ K ⊓ Y ⊔ K ⊓ Z) : proj C K Y ≤ Y :=
  le_of_mem fun y m => by
    obtain ⟨a, x, b, c⟩ := mem_proj'.1 m
    rw [sup_comm, ← proj_le_self_iff h.symm, proj_le_iff_mem h.symm] at hC hK
    exact (proj_eq_zero₂ h.symm).1 (eq_zero_of_mem d (hC y a) (by simpa [(proj_eq_zero₂ h.symm).2 b] using hK _ c))

structure Pair (S : Set Λ) (C K C' K' : L) : Prop where
  left : IsCompl C K
  right : IsCompl C' K'
  hC : Lies S C := by legs
  hK : Lies S K := by legs
  hC' : Lies Sᶜ C' := by legs
  hK' : Lies Sᶜ K' := by legs

namespace Pair
variable (p : Pair S C K C' K')
include p

theorem isCompl : IsCompl (C ⊓ C') (K ⊔ K') := Exact.isCompl S p.left p.right p.hC p.hK p.hC' p.hK'

theorem le_left (l : X ≤ Y) (m : proj C K Y ≤ Z) (hY : Lies S Y := by legs) : proj (C ⊓ C') (K ⊔ K') X ≤ Z := by
  obtain ⟨h, h', _, _, _, _⟩ := p
  rw [← Exact.proj_proj S h h', Exact.proj_comm S h h']
  exact (Exact.proj_le Sᶜ (V := proj C K Y) h'.disjoint (proj_mono l)).trans m

theorem le_right (l : X ≤ Y) (m : proj C' K' Y ≤ Z) (hY : Lies Sᶜ Y := by legs) : proj (C ⊓ C') (K ⊔ K') X ≤ Z := by
  obtain ⟨h, h', _, _, _, _⟩ := p
  rw [← Exact.proj_proj S h h']
  exact (Exact.proj_le S (V := proj C' K' Y) h.disjoint (proj_mono l)).trans m

theorem le_sup (l : X ≤ Y ⊔ Y') (m : proj C K Y ≤ Z) (m' : proj C' K' Y' ≤ Z') (hY : Lies S Y := by legs)
    (hY' : Lies Sᶜ Y' := by legs) : proj (C ⊓ C') (K ⊔ K') X ≤ Z ⊔ Z' :=
  (proj_mono l).trans ((proj_sup p.isCompl).trans_le (sup_le_sup (p.le_left le_rfl m) (p.le_right le_rfl m')))
end Pair

theorem le_excess_weighted {i j : Λ} (A : Graded L i) (B : Graded L j) (h : i ≠ j) (hw : 0 ≤ w) (hτ : 0 < τ) (hd : c ≤ d) :
    A.unit * B.unit * (w * (c - τ * w / 2)) ≤ exc {i, j} (A.deg d ⊓ B.deg w) (weighted A.x B.x τ c) := by
  have hT : FinRank {i, j} (A.deg d ⊓ B.deg w) := by legs
  have hC : Lies {i, j} (weighted A.x B.x τ c) := by legs
  have l := le_weighted.1 (le_refl (weighted A.x B.x τ c))
  generalize weighted A.x B.x τ c = C at *
  have key := le_of_steps (f := fun v => A.unit * B.unit * (v * (c - τ * v / 2)) - exc {i, j} (A.deg d ⊓ B.deg w) (C ⊔ B.x v))
    (A.unit * B.unit * τ / 2) hw <| eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) s hs hw => by
      have m : C ⊔ B.x (s + δ) ≤ C ⊔ B.x s := sup_le_sup_left (B.flag_x.anti (by linarith)) _
      have a : A.deg (c - τ * (s + δ)) ⊓ (B.deg (s + δ) ⊓ B.x s) ≤ A.deg d ⊓ B.deg w ⊓ (C ⊔ B.x s) := by
        rw [inf_assoc]; exact inf_le_inf (A.mono (by nlinarith)) (inf_le_inf (B.mono hw) le_sup_right)
      have b := realExcess_mono {i, j} a (sup_le (l (s + δ)) le_sup_right)
      rw [excess_mul_of_disjoint {i} {j}, realExcess_eq_max_of_excess ((excess_of_disjoint {i} (A.isCompl _).disjoint).trans (A.rank_deg _)),
        realExcess_eq_max_of_excess ((excess_of_disjoint {j} ((B.isCompl _).disjoint.inf_left (B.x s))).trans (B.rank_piece _ hs)),
        realExcess_eq _ _ _, inf_assoc _ (C ⊔ _), inf_eq_right.2 m] at b
      have e := mul_le_mul (le_max_left (A.unit * (c - τ * (s + δ))) 0) (le_max_left (B.unit * (s + δ - s)) 0)
        (mul_nonneg B.unit_pos.le (by linarith)) (le_max_right _ _)
      rw [realExcess_eq _ _ _, realExcess_eq _ _ _]
      linarith
  linarith [realExcess_nonneg {i, j} (A.deg d ⊓ B.deg w) (C ⊔ B.x 0),
    realExcess_mono {i, j} (le_refl (A.deg d ⊓ B.deg w)) (le_sup_left : C ≤ C ⊔ B.x w)]

end GaussianFoundations.Lines.Special
