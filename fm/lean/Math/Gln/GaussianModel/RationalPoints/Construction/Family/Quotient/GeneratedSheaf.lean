import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.Multiplication

noncomputable section
namespace GaussianFoundations.Points.Construction.Curve
open Filter Topology Lin.Sub Finset
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β : Type} [Finite ι] [Finite β] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L]
  {G : M k → L.Sub ι} {O : Set (M k)} {e : ℤ} {r r' : ℝ}

def Polar (O : Set (M k)) (G : M k → L.Sub ι) (w : β → M k → k) (N : L.Sub (β × ι)) (e : ℤ) (σ : M k) : Prop :=
  ∃ (S : Finset (M k)) (D : M k →₀ ℤ) (μ : M k → k), (∀ u, μ u ≠ 0) ∧ (∀ b, μ * w b ∈ Sec D) ∧ D.degree = e + #S ∧ divSum D = σ + ∑ u ∈ S, u ∧
    ↑S ⊆ O ∧ N ≤ cut w S G

def spanned (G : M k → L.Sub ι) (w : ℕ → β → M k → k) (N : ℕ → L.Sub (β × ι)) (m : ℕ) (u : M k) : L.Sub ι :=
  G u ⊔ (range m).sup fun i => (N i).scalarMap₂ (evalAt ι (w i) u)

theorem defect_spanned {w : ℕ → β → M k → k} {N : ℕ → L.Sub (β × ι)} {σ : ℕ → M k} {m : ℕ} (t : Tame O G) (fin : height G ≠ ⊤)
    (h : ∀ i, Polar O G (w i) (N i) e (σ i)) (inj : σ.Injective) (hr' : ∀ᶠ u in general _, rk (spanned G w N m u) = r')
    (hr : ∀ᶠ u in general _, rk (spanned G w N (m + 1) u) = r) (D₀ : M k →₀ ℤ) :
    defect (spanned G w N (m + 1)) D₀ ≤ (height G).toReal + e * (r - generalFibreRank G) + (r - r') - exc (N m) (sections (w m) G) := by
  classical
  choose S D μ nz mem deg sum sub low using h
  obtain ⟨T, inT, good⟩ : ∃ T : Finset (M k), (∀ i ≤ m, S i ⊆ T) ∧ ↑T ⊆ O :=
    ⟨(Iic m).biUnion S, fun i l => subset_biUnion_of_mem S (mem_Iic.2 l), by simp [sub]⟩
  have off := general_notMem T.countable_toSet
  obtain ⟨E, n, dis, goodE, rkE, card⟩ : ∃ (E : Finset (M k)) (n : ℕ), Disjoint T E ∧ ↑E ⊆ O ∧ (∀ u ∈ E, rk (spanned G w N (m + 1) u) = r) ∧
      D₀.degree + #E = e + n + 2 := by
    obtain ⟨E, l, c, -⟩ := exists_finset_sum (G := {u | _}) (off.and (t.general.and hr)) (e - D₀.degree).toNat 0
    exact ⟨E, (D₀.degree - e).toNat, disjoint_right.2 fun _ h => (l h).1, fun _ h => (l h).2.1, fun _ h => (l h).2.2, by omega⟩
  obtain ⟨A, gen, cardA, sumA⟩ := exists_finset_sum (G := {u | _}) (off.and (t.general.and (hr'.and hr))) n (divSum D₀ + ∑ u ∈ E, u - σ m)
  generalize hB : D₀ + divOf (T ∪ E) = B
  have degB : B.degree = D₀.degree + #T + #E := by simp [← hB, card_union_of_disjoint dis, add_assoc]
  have sumB : divSum B = divSum D₀ + ∑ u ∈ T, u + ∑ u ∈ E, u := by simp [← hB, sum_union dis, add_assoc]
  have apart (i) {A'} (l : A' ⊆ A) : Disjoint (T \ S i) A' := disjoint_right.2 fun _ h o => (gen (l h)).1 (mem_sdiff.1 o).1
  have degs {i A'} (o : i ≤ m) (l : A' ⊆ A) : (B - D i).degree + #A' = #(T \ S i ∪ A') + #A := by
    have := card_sdiff_add_card_eq_card (inT i o); rw [card_union_of_disjoint (apart i l), map_sub, degB, deg]; omega
  have sums {i} (o : i ≤ m) : divSum (B - D i) = ∑ u ∈ T \ S i ∪ A, u ↔ i = m := by
    rw [sum_union (apart i le_rfl), sum_sdiff_eq_sub (inT i o), map_sub, sumB, sum, sumA, ← inj.eq_iff]; grind
  set F := spanned G w N (m + 1)
  let W := secBasis B
  let P := sections W F ⊓ cut W E F ⊓ cut W T G
  have mult {i A' g} (o : i ≤ m) (s : g ∈ Sec (B - D i)) (z : ∀ u ∈ T \ S i ∪ A', g u = 0) :
      ∃ f, Multiplies f (g * μ i) (w i) W ∧ (N i).scalarMap₂ (kroneckerOneRight ι f) ≤ P ⊓ cut W A' G := by
    obtain ⟨f, h⟩ := exists_multiplies (g := g * μ i) (w := w i) (w' := W) fun b => by simpa [W, mul_assoc] using mul_mem_sec s (mem i b)
    have l (u) : (N i).scalarMap₂ (kroneckerOneRight ι f) ≤ (F u).scalarComap (evalAt ι W u) := h.scalarMap_kronecker_le_comap fun _ => scalarMap_le_iff_le_scalarComap.1 <|
      le_sup_of_le_right (le_sup (f := fun i => (N i).scalarMap₂ (evalAt ι (w i) u)) (mem_range_succ_iff.2 o))
    refine ⟨f, h, le_inf (le_inf (le_inf (le_sections.2 (.of_forall l)) (le_cut.2 fun u _ => l u)) ?_) ?_⟩
    exacts [le_cut.2 fun u c => h.scalarMap_kronecker_le_comap fun n => le_cut.1 (low i) u (by_contra fun d => n (by simp [z, c, d])),
      le_cut.2 fun u c => h.scalarMap_kronecker_le_comap (by simp [z, c])]
  have step {j A' u} (l : insert u A' ⊆ A) (new : u ∉ A') (o : j = m ∨ j = m + 1 ∧ #(insert u A') < #A) :
      rk (spanned G w N j u) - generalFibreRank G ≤ rk (P ⊓ cut W A' G) - rk (P ⊓ cut W (insert u A') G) := by
    have c := gen (l (mem_insert_self ..))
    rw [rk_cut_insert, t.rk_eq c.2.1]
    refine sub_le_sub_right (rk_mono (sup_le le_sup_right (Finset.sup_le fun i lt => le_sup_of_le_left ?_))) _
    rw [mem_range] at lt
    have im : i ≤ m := by omega
    have d := degs im l
    have := card_le_card l
    have : Interpolates (Sec (B - D i)) (T \ S i ∪ insert u A') := by
      by_cases s : #(insert u A') < #A
      · exact (isSystem_sec _).interpolates (by omega)
      · refine (interpolates_sec_iff (by omega) (by simp)).2 ?_
        rw [eq_of_subset_of_card_le l (not_lt.1 s), Ne, sums im]; omega
    obtain ⟨g, s, z⟩ := this (Pi.single u 1)
    obtain ⟨f, h, l⟩ := mult (A' := A') im s fun v o => (z v (by grind)).trans (Pi.single_eq_of_ne (by have : u ∉ T := c.1; grind) _)
    rw [← h.scalarMap_kronecker_evalAt_eq (by simp [z, nz])]; gcongr
  have most {A'} (l : A' ⊆ A) (lt : #A' < #A) : #A' * (r - generalFibreRank G) ≤ rk P - rk (P ⊓ cut W A' G) := by
    induction A' using Finset.induction with
    | empty => simp [cut]
    | insert u A' new ih =>
      have := step l new (.inr ⟨rfl, lt⟩)
      rw [card_insert_of_notMem new] at lt ⊢; push_cast
      linarith [ih ((subset_insert ..).trans l) (by omega), (gen (l (mem_insert_self ..))).2.2.2]
  have all : (n + 1) * (r - generalFibreRank G) + (r' - generalFibreRank G) ≤ rk P - rk (P ⊓ cut W A G) := by
    obtain ⟨u, A', new, rfl, c⟩ := card_eq_succ.1 cardA
    have := most (subset_insert ..) (by omega)
    rw [c, Nat.cast_succ] at this; linarith [step le_rfl new (.inl rfl), (gen (mem_insert_self u A')).2.2.1]
  have bottom : rk (sections W G) + exc (N m) (sections (w m) G) ≤ rk (P ⊓ cut W A G) := by
    have := mt (determined_sec_iff (by have := degs le_rfl (le_refl A); omega)).1 (not_not.2 ((sums le_rfl).2 rfl))
    simp only [Determined, not_forall] at this
    obtain ⟨g, s, z, n⟩ := this
    obtain ⟨f, h, l⟩ := mult le_rfl s z
    have := rk_mono (sup_le l (b := sections W G ⊓ cut W E F) (le_inf (le_inf (inf_le_inf_right _ (sections_mono (.of_forall fun _ => le_sup_left)))
      (inf_le_left.trans (t.sections_le_cut (inSystem_sec _) good))) (inf_le_left.trans (t.sections_le_cut (inSystem_sec _) fun _ h => (gen h).2.1))))
    rw [inf_eq_left.2 (le_cut.2 fun u c => (t.sections_le (inSystem_sec _) (goodE c)).trans (scalarComap_mono _ le_sup_left) : sections W G ≤ cut W E F)] at this
    rw [← h.kcomap_sections (((isSystem_sec _).eventually_ne_zero s n).mono fun u n => mul_ne_zero n (nz m u)), ← excess_scalarMap_eq_excess_scalarComap, exc]; linarith
  have top₁ := rk_le_of_cut (N := P) inf_le_right fun u c => t.rk_eq (good c)
  have top₂ := rk_le_of_cut (N := P ⊓ cut W T ⊥) (inf_le_left.trans (inf_le_left.trans inf_le_right)) rkE
  have top₃ : rk (P ⊓ cut W T ⊥ ⊓ cut W E ⊥) ≤ rk (sections (secBasis D₀) F) := by
    rw [eq_sub_of_add_eq hB]
    refine (rk_mono ?_).trans (rk_sections_vanishing B (T ∪ E))
    rw [inf_assoc]; exact inf_le_inf (inf_le_left.trans inf_le_left) (by simp [cut, W, inf_union])
  have roch := le_rk_sections (isBasis_sec B) fin
  rw [defect, genericRank_eq_of_eventually hr]
  generalize rk (sections W G) = x at roch bottom
  rify at card; rw [degB] at roch; push_cast at roch
  linear_combination all + bottom + top₁ + top₂ + top₃ + roch + (r - generalFibreRank G) * card

end GaussianFoundations.Points.Construction.Curve
