import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.Limit
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

theorem exists_rational_steps (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {η : ℝ} (pos : 0 < η) :
    ∃ γ > 0, ∀ ζ ≥ 0, ∃ c, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (_ : Emb k₀ k) (j : SitedFieldEmbedding k L),
      SeparablyClosed k → ∀ (M : Kron k ι) (P : L.Sub Unit), (∀ X, M.Rational X → -γ ≤ M.tilt j (j X)) → M.tilt j ⊤ ≤ γ →
      M.IsSub j P → M.tilt j P ≤ γ → M.HasSteps j (M.Twin c ζ) η γ ζ P := by
  by_contra! H
  have p (n : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
  choose ζ zp H using fun n => H _ (p n)
  obtain ⟨u, i, -⟩ := Site.exists_new (Prop × ℕ) Set.countable_empty
  obtain ⟨w, iw, new⟩ := Site.exists_new ℕ (Set.countable_range u)
  have d : Disjoint (Set.range fun n => u (True, n)) (.range fun n => u (False, n)) := by simp [Set.disjoint_left, i.eq_iff]
  have dW : Disjoint (Set.range (fun n => u (True, n)) ∪ .range fun n => u (False, n)) (.range w) :=
    Set.disjoint_right.2 (Set.forall_mem_range.2 fun n m => new n (m.elim (fun ⟨_, e⟩ => ⟨_, e⟩) fun ⟨_, e⟩ => ⟨_, e⟩))
  choose depth shadow using fun n => exists_twinShadow ι (Set.countable_range _) (Set.countable_range _) (Set.countable_range w)
    (Set.infinite_range_of_injective iw) d dW n (p n) (zp n)
  choose k L _ _ _ _ _ _ e j closed M P semi top sub tight bad using fun n => H n (depth n)
  have := RamanujanBound.IsHard.map (embLim e)
  choose g M' c a b using fun n => (M n).exists_standard_copy i
  choose Y s twin low using fun n => shadow n (j n) (M' n) _ (a n) (b n) ((c n).isSub (sub n))
  obtain ⟨l, t⟩ := exists_kroneckerSequence M'
  let N : KroneckerSequence k ι := ⟨M', _, _, Set.countable_range _, Set.countable_range _, d, a, b, l, t⟩
  obtain ⟨n, h⟩ := (N.eventually_hasSteps (j := j) (Q := fun n => (M' n).Twin (depth n) (ζ n)) closed tendsto_one_div_add_one_ultrafilter p
    (fun n X r => by simpa only [SitedFieldEmbedding.map_perm, (c n).symm.tilt] using semi n _ ((c n).symm.rational r))
    (fun n => by simpa using (c n).tilt.trans_le (top n)) (fun n => (c n).isSub (sub n)) (fun n => (c n).tilt.trans_le (tight n)) pos
    (N.shadows_of_near (Set.countable_range w) dW tendsto_one_div_add_one_ultrafilter s) (s · |>.keeps) twin low).exists
  have := (c n).symm.hasSteps (Q' := (M n).Twin (depth n) (ζ n)) h fun Y y => ⟨fun z => (c n).symm.rational (y.1 z), fun z =>
    let ⟨X, x, near⟩ := y.2 z; ⟨perm (g n)⁻¹ X, x.map (perm _).toHom fun _ => (c n).symm.ring.2, by simpa using near⟩⟩
  exact bad n (by simpa only [perm_inv_perm] using this)

end FormsAsCovers.Labels
