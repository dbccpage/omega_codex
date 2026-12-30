import Gln.Reciprocity.FontaineMazur.Extension.Metric.SampleDistance
import Gln.Reciprocity.FontaineMazur.Extension.Splitting
import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Bundle

noncomputable section

open MeasureTheory Set MetricLattice

namespace FontaineMazurTheory.Naming

open IndexRelabelling

variable {Λ : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} (D : Grading G.Sub μ) {f g f' g' w : ℕ ↪ ℕ}

theorem rename_between_eq (a : Apart f g) (A) (hf : ∀ n, w (f n) = f' n := by simp) (hg : ∀ n, w (g n) = g' n := by simp) :
    (G.rename w).sub (between D f g A) = between D f' g' A := by
  rw [rename_between D a, show f.trans w = f' from DFunLike.ext _ _ hf, show g.trans w = g' from DFunLike.ext _ _ hg]

abbrev probe (f : ℕ ↪ ℕ) : Grading G.Sub μ := between D even (f.trans odd)

theorem apart_even_trans_odd (f : ℕ ↪ ℕ) : Apart even (f.trans odd) := apart_even_odd.right f

theorem rename_sides_frameSplitting (w f A) : (G.rename (sides (.refl ℕ) w)).sub (probe D f A) = probe D (f.trans w) A :=
  rename_between_eq D (apart_even_trans_odd f) A

theorem rename_sides_odd (f g) (S : G.Sub) :
    (G.rename (sides f g)).sub ((G.rename odd).sub S) = (G.rename odd).sub ((G.rename g).sub S) := by
  simpa only [G.right_eq] using G.rename_sides_right f g S

theorem frameSplitting_trans_splits {V : G.Sub} (h : (probe D f).Splits ((G.rename odd).sub V)) (w) :
    (probe D (f.trans w)).Splits ((G.rename odd).sub ((G.rename w).sub V)) := fun A hA => by
  simpa only [map_sup, map_inf, rename_sides_frameSplitting, rename_sides_odd] using
    (G.rename (sides (.refl ℕ) w)).sub_le_sub.2 (h hA)

def widen (S : Set (ℕ ↪ ℕ)) : Set (ℕ ↪ ℕ) := insert even ((·.trans odd) '' S)

theorem mem_widen {S : Set (ℕ ↪ ℕ)} (h : f ∈ S) : f.trans odd ∈ widen S := .inr ⟨f, h, rfl⟩

theorem pairwise_widen {S : Set (ℕ ↪ ℕ)} (h : S.Pairwise Apart) : (widen S).Pairwise Apart := by
  rintro _ (rfl | ⟨f, hf, rfl⟩) _ (rfl | ⟨g, hg, rfl⟩) ne
  exacts [(ne rfl).elim, apart_even_trans_odd g, (apart_even_trans_odd f).symm, (h hf hg fun e => ne (e ▸ rfl)).map odd]

def double (S : Set (ℕ ↪ ℕ)) : Set (ℕ ↪ ℕ) := image2 Function.Embedding.trans S {even, odd}

theorem pairwise_double {S : Set (ℕ ↪ ℕ)} (h : S.Pairwise Apart) : (double S).Pairwise Apart := by
  rintro _ ⟨f, hf, _, rfl | rfl, rfl⟩ _ ⟨g, hg, _, rfl | rfl, rfl⟩ ne
  exacts [(h hf hg fun e => ne (e ▸ rfl)).map _, (apart_even_trans_odd g).left f, ((apart_even_trans_odd f).left g).symm,
    (h hf hg fun e => ne (e ▸ rfl)).map _]

variable {D} in
theorem frameSplitting_commute_of_apart (hD : G.IsDistance D) {S : Set (ℕ ↪ ℕ)} (h : S.Pairwise Apart) (hf : f ∈ S) (hg : g ∈ S) :
    (probe D f).Commute (probe D g) :=
  commute_of_pairwise hD (pairwise_widen h) (.inl rfl) (mem_widen hf) (.inl rfl) (mem_widen hg) (apart_even_trans_odd f)
    (apart_even_trans_odd g)

structure Pair {ι : Type} (close : Set (ι × ℝ)) (nets : Set (Finset ι × ℝ)) where
  p : ι → ℕ ↪ ℕ
  apart : Pairwise fun k l => Apart (p k) (p l)
  s : Splitting G.toBundle
  commutes : ∀ k, ∀ w ∈ ({even, odd} : Set (ℕ ↪ ℕ)), ∀ {A}, MeasurableSet A →
    (s.map (G.rename odd)).Splits (probe D ((p k).trans w) A)
  le_between : ∀ x ∈ close, s.fst ≤ between D ((p x.1).trans even) ((p x.1).trans odd) (Iic x.2)
  le_sup : ∀ x ∈ nets, (G.rename odd).sub s.fst ≤ x.1.sup fun k => probe D ((p k).trans even) (Iic x.2)

theorem Pair.pairwise {D : Grading G.Sub μ} {ι : Type} {close : Set (ι × ℝ)} {nets} (P : Pair D close nets) :
    (range P.p).Pairwise Apart := Pairwise.range_pairwise P.apart

theorem eq_of_near {L : Type*} [CompleteMetricLattice L] {ν : Measure ℝ} (γ : Grading L μ) (γ' : Grading L ν)
    (h : ∀ a b, a < b → γ (Iic a) ≤ γ' (Iic b) ∧ γ (Ioi b) ≤ γ' (Ioi a)) ⦃A⦄ (hA : MeasurableSet A) : γ A = γ' A := by
  refine γ.eq_of_Iic γ' (fun a => ?_) hA
  have e : Ioi a = ⋃ q : {q : ℚ // a < q}, Ioi (q.1 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun h => have ⟨q, h, k⟩ := exists_rat_btwn h; ⟨⟨q, h⟩, k⟩, fun ⟨q, h⟩ => q.2.trans h⟩
  have e' := congrArg compl e
  simp only [compl_iUnion, compl_Ioi] at e'
  have h₁ : γ (Iic a) ≤ γ' (Iic a) := by
    conv_rhs => rw [e', γ'.map_iInter fun _ => measurableSet_Iic]
    exact le_iInf fun q => (h _ _ q.2).1
  have h₂ : γ (Ioi a) ≤ γ' (Ioi a) := by
    conv_lhs => rw [e, γ.map_iUnion fun _ => measurableSet_Ioi]
    exact iSup_le fun q => (h _ _ q.2).2
  have v := γ.splits_top.val_add (measurableSet_Iic (a := a))
  have v' := γ'.splits_top.val_add (measurableSet_Iic (a := a))
  simp only [top_inf_eq, compl_Iic] at v v'
  exact ⟨eq_of_le_of_val_le h₁ (by linarith [val_mono h₂]), eq_of_le_of_val_le h₂ (by linarith [val_mono h₁])⟩

structure DenseFamilyDistances (ι : Type) where
  r : ι → Grading G.Sub μ
  degGE : ∀ k {A}, MeasurableSet A → (r k A).DegGE 0
  commute : ∀ k l, (r k).Commute (r l)
  upper : ∀ k a b, G.tensor.left (r k (Iic a)) ⊓ G.tensor.right (r k (Iic b)) ≤ D (Iic (a + b))
  lower : ∀ k a b, G.tensor.left (r k (Iic a)) ⊓ G.tensor.right (r k (Ioi (a + b))) ≤ D (Ioi b)
  net : ∀ ε > 0, ∃ N : Finset ι, N.sup (r · (Iic ε)) = ⊤

end FontaineMazurTheory.Naming
