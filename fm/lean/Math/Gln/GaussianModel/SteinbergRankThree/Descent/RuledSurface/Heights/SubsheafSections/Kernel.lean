import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.SlopeShift

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Hulls RankTwoForms.Slopes
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {A A' C K M S X : Ω.Sub Unit} {P : Sys Ω} {θ δ e y w ε Λ : ℝ} {R : Set Site}

theorem exists_compl_indep {ι : Type} [Finite ι] {Y : Ω.Sub ι} (x : V.field X) (i : Indep X Y) : ∃ C, V.const C ∧ Indep C Y ∧ IsCompl X C := by
  obtain ⟨R, T, -, c, d, oX, oY⟩ := i.exists_countable
  exact (V.polarised_const_rich.exists_isCompl_off (V.old x) c (On.compl oX d.symm)).imp fun _ h => ⟨h.1, (On.indep_compl oY h.2.1).symm, h.2.2⟩

theorem chern_subsystem (x : V.Finite (sys M A)) (c : V.const C) (l : C ≤ M) : V.chern (sys C A) = V.poles (C ⊓ A) := by
  obtain z | p := (exc_nonneg C A).eq_or_lt'
  · simp [chern, z, excess_eq_zero₂.1 z, poles_const c]
  · exact chern_eq_poles_of_finite (x.sub c l p)

theorem RaisesSlopes.copy (h : RaisesSlopes ξ A y Λ ε) (g) : RaisesSlopes ξ (perm g A) y Λ ε := fun Y G u v m a b f i t s l => by
  have := h a b (V.field.perm_mem g⁻¹ f) (by simpa using i.perm g⁻¹) (t.copy g⁻¹) (s.perm g⁻¹) (by simpa using (perm g⁻¹).mono l)
  rw [← (perm g).excess_hom_eq _ (_ ⊔ A)] at this
  simpa using this

variable (V) in
structure Completes (ξ : V.Cl) (M A A' : Ω.Sub Unit) : Prop where
  sheaf : V.Sheaf A'
  inf : M ⊓ A' = M ⊓ A
  sup : M ⊔ A' = ⊤
  height : ξ ⬝ V.poles A' ≤ ξ ⬝ V.chern (sys M A)

theorem Completes.copy (h : V.Completes ξ M A A') (g) : V.Completes ξ (perm g M) (perm g A) (perm g A') :=
  ⟨h.sheaf.perm g, by simp only [← Hom.map_inf, h.inf], by simpa using congr(perm g $h.sup), by simpa using h.height⟩

theorem Completes.rank (h : V.Completes ξ M A A') : 1 - rk A' = exc M A := by
  rw [← excess_self_inf₃, ← h.inf, excess_self_inf₃]; simp [exc, h.sup]

theorem exists_inverse (n : Nef ξ) (x : V.Finite (sys M A)) (p : V.Finite P) (sK : V.Sheaf K) (oM : On R M) (oA : On R A) (oK : On Rᶜ K)
    (s : V.const S) (le : S ≤ M) (near : exc S (A ⊔ K) ≤ θ * exc M A) (spans : exc (M ⊓ K) (S ⊔ A) ≤ θ * exc M A)
    (low : ξ ⬝ V.poles (S ⊓ (A ⊔ K)) ≤ e * exc M A) :
    ∃ N B B' T T', sys N B = P * sys M A ∧ V.Completes ξ N B B' ∧ Indep K B' ∧ Inverse ξ B' K T T' (θ * (1 - rk B')) (e * (1 - rk B')) := by
  have iM := On.indep_compl oM oK; have iA := On.indep_compl oA oK
  have ker : S ⊓ (A ⊔ K) = S ⊓ (K ⊔ M ⊓ A) := by have := kernel_inf_sup oM oA (On _).top oK; order
  obtain ⟨N, B, T, -, o, oN, oB, rfl⟩ := P.exists_apart ![M, A, K, S]
  obtain ⟨tM, tA, tK, tS⟩ : On T M ∧ On T A ∧ On T K ∧ On T S := ⟨o 0, o 1, o 2, o 3⟩
  clear oM oA oK o
  have eq := sys_mul tM tA oN oB; have f := eq ▸ x.mul p
  obtain ⟨Q, q, iQ, leQ, supQ, r⟩ : ∃ Q, V.const Q ∧ Indep Q ((M.prod A).prod (K.prod S)) ∧ Q ≤ N ∧ N ⊓ B ⊔ Q = N ∧ rk Q = exc N B := by
    obtain ⟨Q, q, l, -, e, r⟩ := V.polarised_const_rich.exists_compl_in (V.old (Sys.over_sys.1 p.over).2.1) (Sys.over_sys.1 p.over).1
    obtain ⟨g, a, b, i⟩ := exists_away₂ (X := N) (X' := B) (Y := (M.prod A).prod (K.prod S)) (by indep) (by indep) Q
    exact ⟨_, V.const.perm_mem g q, i, a ▸ (perm g).mono l, by simpa [a, b, inf_comm] using congr(perm g $e), by simpa⟩
  obtain ⟨⟨qM, qA⟩, qK, qS⟩ : (Indep M Q ∧ Indep A Q) ∧ Indep K Q ∧ Indep S Q :=
    (class_prod_iff.1 iQ.symm.apart).imp class_prod_iff.1 class_prod_iff.1
  obtain ⟨C, c, iC, comp⟩ := exists_compl_indep (Y := K) (V.le (Sys.over_sys.1 f.over).1) (iM.inf_left (On.indep_compl tK oN).symm)
  have h : V.Completes ξ (M ⊓ N) (A ⊔ B) (C ⊔ M ⊓ N ⊓ (A ⊔ B)) := by
    refine ⟨.sup (.const c) (.of_finite f), ?_, by rw [← sup_assoc, comp.sup_eq_top, top_sup_eq], ?_⟩
    · rw [← inf_sup_assoc_of_le _ inf_le_left, comp.inf_eq_bot, bot_sup_eq]
    · rw [chern_eq_poles_of_finite f]; linarith [poles_inf_le n c (.of_finite f), poles_nonneg n (C ⊓ (M ⊓ N ⊓ (A ⊔ B)))]
  have iK : Indep K (C ⊔ M ⊓ N ⊓ (A ⊔ B)) := by indep
  have l₁ : M ⊓ A ⊓ Q ≤ C ⊔ M ⊓ N ⊓ (A ⊔ B) := le_sup_of_le_right (by clear * - leQ; order)
  have l₂ : M ⊓ (N ⊓ B) ≤ C ⊔ M ⊓ N ⊓ (A ⊔ B) := le_sup_of_le_right (by clear * -; order)
  generalize C ⊔ M ⊓ N ⊓ (A ⊔ B) = B' at *
  have top : M ⊓ Q ⊔ B' = ⊤ := top_unique <| h.sup ▸ by
    conv_lhs => rw [← supQ, Indep.inf_sup (by indep) qM]
    clear * - l₂; order
  have sS : V.Sheaf (S ⊓ (A ⊔ K)) := ker ▸ .inf (.const s) (sK.sup (.of_finite x))
  have q0 := rk_nonneg Q
  have inv : Inverse ξ B' K (S ⊓ Q) (S ⊓ (A ⊔ K) ⊓ Q) (θ * exc M A * rk Q) (rk Q * (e * exc M A)) := by
    refine ⟨sK, V.const.inf s q, sS.inf (.const q), by gcongr; simp, ?_, ?_, ?_, by grw [poles_inf_const sS q (by indep), dot_smul, low]⟩
    · grw [ker, inf_le_right (a := S), qK.sup_inf (by indep), l₁, inf_le_left]
    · rw [inf_comm (S ⊓ _), excess_inf_right_of_le₂ inf_le_right, excess_inf_indep qS (by indep), excess_self_inf₃]; gcongr
    calc _ = exc (K ⊓ (M ⊓ Q) ⊔ K ⊓ B') (S ⊓ Q ⊔ B') := by rw [← Indep.inf_sup (by indep) iK, top, inf_top_eq]
      _ ≤ exc (M ⊓ K ⊓ Q) ((M ⊓ A ⊔ S) ⊓ Q) := by
        rw [excess_sup_left_of_le (le_sup_of_le_right inf_le_right), Indep.sup_inf (by indep) qS]; clear * - l₁; apply excess_mono₃ <;> order
      _ ≤ _ := by
        rw [inf_comm (_ ⊔ S), excess_inf_right_of_le₂ inf_le_right, excess_inf_indep (by indep) (by indep), inf_sup_assoc_of_le _ le, excess_inf_right_of_le₂ inf_le_left, sup_comm]
        gcongr
  refine ⟨_, _, B', S ⊓ Q, S ⊓ (A ⊔ K) ⊓ Q, by rw [mul_comm, eq], h, iK, ?_⟩
  rw [h.rank, excess_inf_sup_of_on_compl₂ tM tA oN oB, ← r]
  convert inv using 1 <;> ring

end SteinbergRankThree.Hodge.Variety
