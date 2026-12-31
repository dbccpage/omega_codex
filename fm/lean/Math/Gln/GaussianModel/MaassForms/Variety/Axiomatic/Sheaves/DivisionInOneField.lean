import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Sections
import Gln.GaussianModel.MaassForms.Variety.Cut.Systems

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Growth
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {V X P : Sys Ω} {N A W D B : Ω.Sub Unit} {U : Set Site} {ε δ η θ C : ℝ} {j : ℕ}

def Mirrors (k : SubField Ω) (U : Set Site) (ε : ℝ) (N A W D : Ω.Sub Unit) (X : Sys Ω) : Prop :=
  ∃ K Y, sys (K ⊓ W) Y = X ∧ k K ∧ 0 < rk K ∧ On Uᶜ K ∧ ∀ Z, On U Z →
    |dist (K ⊓ W ⊓ Y) (K ⊓ W ⊓ Z) / rk K - dist (N ⊓ W ⊓ D) (N ⊓ W ⊓ (A ⊔ Z)) / exc N A| ≤ ε * rk W

theorem dist_inf_self (N A : Ω.Sub Unit) : dist (N ⊓ A) N = exc N A := by
  rw [dist_eq_two_mul_excess, excess_eq_zero₂.2 inf_le_left, excess_eq_rank_sub_rank_inf₂]; ring

theorem abs_dist_cut {G M J D' : Ω.Sub Unit} (l : G ≤ M) (q : A ≤ D) (q' : A ≤ D') (m : Indep M J) (a : Indep A J) (d : Indep D J) (d' : Indep D' J) :
    |dist (G ⊓ D) (G ⊓ D') - rk J * dist (M ⊓ D) (M ⊓ D')| ≤ 2 * (rk J * exc M A - exc G A) + 4 * exc G (A ⊔ J) := by
  have ⟨_, _⟩ := rk_mul_excess_le_quotient l q m a d
  have ⟨_, _⟩ := rk_mul_excess_le_quotient l q' m a d'
  have ⟨_, _⟩ := rk_mul_excess_le_quotient l (le_inf q q') m a (d.inf_left d')
  rw [Growth.dist_inf, Growth.dist_inf, abs_le]; constructor <;> linarith

variable [Complete Ω]

theorem exists_complement (r : k.Rich) (s : k.Swaps F) (f : F A) (v : k V.source) (u : U.Countable) (n : On Uᶜ N) (a : On Uᶜ A)
    (cut : Sys.IsCut k V j η X (sys N A)) (D : Ω.Sub Unit) : ∃ (J : Fin j → Ω.Sub Unit) (K : _), Knife k V J ∧ (∀ l, On Uᶜ (J l) ∧ Indep D (J l)) ∧
      Maass.IsCut k J (η * exc N A) K N A ∧ On Uᶜ K ∧ K ⊓ A = ⊥ ∧ rk K = X.rank := by
  obtain ⟨J, knife, -⟩ := exists_knife (Fin j) r v ![N]
  obtain ⟨S, J, ⟨sub, sn, sa, sd⟩, knife, off⟩ := knife.exists_apart _
    ((Site.eventually_subset u).and <| (eventually_on N).and <| (eventually_on A).and (eventually_on D))
  have o (l) : On Uᶜ (J l) := On.mono (off l) (Set.compl_subset_compl.2 sub)
  obtain ⟨C, c, rfl⟩ := cut.exists_on knife (fun l => On.indep_compl sn (off l)) fun l => On.indep_compl sa (off l)
  obtain ⟨K, m, l, z, -, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 s f) c.const
  obtain ⟨g, fix, new⟩ := exists_perm_off_family u (ι := fun _ => Unit) (X := Sum.elim J ![N, A]) (by simp [o, n, a]) fun _ : Unit => K
  have c := (c.sub m l).perm g
  obtain ⟨e₁, e₂, e₃⟩ : (∀ l, perm g (J l) = J l) ∧ perm g N = N ∧ perm g A = A := ⟨fun l => fix (.inl l), fix (.inr 0), fix (.inr 1)⟩
  simp only [e₁, e₂, e₃] at c
  exact ⟨J, _, knife, fun l => ⟨o l, On.indep_compl sd (off l)⟩, c, new (), by simpa [e₃, inf_comm] using congr(perm g $z), by simpa using e⟩

theorem exists_mirror (r : k.Rich) (s : k.Swaps F) (x : (sys N A).Over k F) (kw : k W) (v : k V.source) (u : U.Countable) (n : On Uᶜ N)
    (a : On Uᶜ A) (w : On U W) (le : A ≤ D) (cut : Sys.IsCut k V j η X (sys N A)) (η0 : 0 ≤ η) (pos : 0 < X.rank)
    (fail : |(1 - V.rank) ^ j * exc N A - X.rank| ≤ θ * X.rank) (small : η * exc N A ≤ θ * X.rank) (share : exc N A * rk W ≤ C * exc (N ⊓ W) D) :
    ∃ Y, Sys.IsCut k V j (η * C) Y (sys (N ⊓ W) D) ∧ (1 - 7 * θ * C) * (X.rank / exc N A) * exc (N ⊓ W) D ≤ Y.rank ∧ Mirrors k U (7 * θ) N A W D Y := by
  obtain ⟨kn, f, q⟩ := Sys.over_sys.1 x
  obtain ⟨J, K, knife, off, c, o, z, e⟩ := exists_complement r s f v u n a cut D
  rw [← e] at pos fail small ⊢
  have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans fail) pos
  have i {Z : Ω.Sub Unit} (z : On U Z) (l) := On.indep_compl z (off l).1
  have all {Y : Ω.Sub Unit} (h : ∀ l, Indep Y (J l)) : Indep Y (univ.inf J) := Cut.indep_inf fun l _ => h l
  have g := c.mul (B := ⊥) kn kw (by clear off; sites) (i w) (by simp)
  rw [sup_bot_eq, excess_bot₂] at g
  have key (Z : Ω.Sub Unit) (oz : On U Z) :
      |dist (K ⊓ W ⊓ D) (K ⊓ W ⊓ Z) / rk K - dist (N ⊓ W ⊓ D) (N ⊓ W ⊓ (A ⊔ Z)) / exc N A| ≤ 7 * θ * rk W := by
    have h := abs_dist_cut g.le le (le_sup_left (b := Z)) (all g.source) (all c.kernel) (all (off · |>.2)) ((all c.kernel).sup_left (all (i oz)))
    rw [← compl_compl U] at w oz
    rw [kernel_inf_sup o a w oz, z, bot_inf_eq, bot_sup_eq, ← inf_assoc, excess_inf_eq_mul_rk₂ n a w, excess_inf_eq_mul_rk₂ o a w, knife.rk_inf, excess_eq_rank_sub_rank_inf₂ K, z] at h
    have b : dist (N ⊓ W ⊓ D) (N ⊓ W ⊓ (A ⊔ Z)) ≤ exc N A * rk W := by
      rw [← excess_inf_eq_mul_rk₂ n a w, Growth.dist_inf]
      linarith [excess_mono₃ (le_refl (N ⊓ W)) (le_inf le (le_sup_left (b := Z))), Hulls.excess_inf_eq_add₂ (N ⊓ W) D (A ⊔ Z), excess_mono₃ (inf_le_left (a := N ⊓ W) (b := D)) (le_refl (A ⊔ Z))]
    obtain ⟨d, d0, e⟩ : ∃ d ≥ 0, dist (N ⊓ W ⊓ D) (N ⊓ W ⊓ (A ⊔ Z)) = exc N A * d := ⟨_, by positivity, (mul_div_cancel₀ _ q.ne').symm⟩
    rw [e] at h b ⊢
    have f := mul_le_mul fail (le_of_mul_le_mul_left b q) d0 (by positivity)
    rw [← abs_of_nonneg d0, ← abs_mul] at f
    rw [mul_div_cancel_left₀ _ q.ne', div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
    simp only [abs_le, card_univ, Fintype.card_fin, rk_bot] at h f ⊢
    constructor <;> linarith [g.excess_le_of_isCut, mul_le_mul_of_nonneg_right small (rk_nonneg W), h.1, h.2, f.1, f.2,
      mul_le_mul_of_nonneg_right (le_of_abs_le fail) (rk_nonneg W)]
  refine ⟨_, ((g.quot (k.inf kn kw) (inf_le_of_right_le le) (off · |>.2)).mono ?_).sys knife (by simp), ?_, K, D, rfl, c.const, pos, o, key⟩
  · linarith [mul_le_mul_of_nonneg_left share η0]
  have := (abs_le.1 (key ⊤ (Class.top _))).1
  simp only [sup_top_eq, inf_top_eq, dist_inf_self] at this
  rw [Sys.rank_sys]; field_simp at this ⊢
  linarith [mul_le_mul_of_nonneg_left share (mul_nonneg θ0 pos.le)]

theorem exists_mirror_mul (r : k.Rich) (s : k.Swaps F) (x : (sys N A).Over k F) (p : P.Over k F) (kw : k W) (v : k V.source) (u : U.Countable)
    (n : On Uᶜ N) (a : On Uᶜ A) (w : On U W) (le : A ≤ D) (cut : Sys.IsCut k V j η X (sys N A * P)) (η0 : 0 ≤ η) {σ : ℝ} (pos : 0 < σ)
    (e : X.rank / (sys N A * P).rank = σ) (fail : |(1 - V.rank) ^ j - σ| ≤ θ * σ) (small : η ≤ θ * σ) (share : exc N A * rk W ≤ C * exc (N ⊓ W) D) :
    ∃ Y, Sys.IsCut k V j (η * C) Y (sys (N ⊓ W) D * P) ∧ (1 - 7 * θ * C) * σ * (sys (N ⊓ W) D * P).rank ≤ Y.rank ∧ Mirrors k U (7 * θ) N A W D Y := by
  obtain ⟨S, M, E, ⟨sub, sn, sa, sd⟩, m, f, rfl⟩ := Cut.exists_apart P _
    ((Site.eventually_subset u).and <| (eventually_on N).and <| (eventually_on A).and (eventually_on D))
  have nw : On S (N ⊓ W) := by sites
  have y := x.mul p
  rw [sys_mul sn sa m f] at cut e y
  have q := (Sys.over_sys.1 y).2.2
  rw [Sys.rank_sys] at e
  have e' := (div_eq_iff q.ne').1 e
  obtain ⟨Y, c, l, K, B, rfl, kk, k0, o, h⟩ := exists_mirror (θ := θ) (C := C) r s y kw v u (by sites) (by sites) w (sup_le_sup_right le E) cut η0
    (by rw [e']; positivity) (by rw [e', ← sub_mul, abs_mul, abs_of_pos q, ← mul_assoc]; gcongr) (by rw [e', ← mul_assoc]; gcongr)
    (by rw [inf_right_comm, excess_inf_sup_of_on_compl₂ sn sa m f, excess_inf_sup_of_on_compl₂ nw sd m f]; linarith [mul_le_mul_of_nonneg_right share (exc_nonneg M E)])
  rw [inf_right_comm N M] at c l h
  rw [sys_mul nw sd m f]
  refine ⟨_, c, by rwa [Sys.rank_sys, ← e], K, B, rfl, kk, k0, o, fun Z z => ?_⟩
  have := h Z z
  rwa [sup_right_comm, dist_kernel_inf_sup nw sd (by sites) m f, excess_inf_sup_of_on_compl₂ sn sa m f, mul_div_mul_right _ _ (Sys.over_sys.1 p).2.2.ne'] at this

end
end Maass.Varieties.Printed.Sheaves
