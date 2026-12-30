import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace Maass.Varieties.Growth
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {P Z K K' T R V X : Sys Ω} {e δ Λ η η' θ : ℝ}

def triv (Z : Sys Ω) : Sys Ω := sys Z.source ⊥

theorem triv_sys (W B : Ω.Sub Unit) : triv (sys W B) = sys W ⊥ := by
  obtain ⟨g, n, -⟩ := Sys.exists_perm W B
  rw [triv, n, ← sys_perm g W ⊥]; simp

@[simp] theorem rank_triv (Z : Sys Ω) : (triv Z).rank = Z.size := by rw [triv, Sys.rank_sys, excess_bot₂, Sys.size]
@[simp] theorem size_triv (Z : Sys Ω) : (triv Z).size = Z.size := by rw [triv, Sys.size_sys, Sys.size]
theorem size_pos (z : Z.Over k F) : 0 < Z.size := z.pos.trans_le Z.rank_le_size
theorem over_triv (z : Z.Over k F) : (triv Z).Over k F := Sys.over_sys.2 ⟨z.source, Class.bot _, by rw [excess_bot₂]; exact size_pos z⟩

def Split (N A W B : Ω.Sub Unit) : Prop := ∃ S, On S N ∧ On S A ∧ On Sᶜ W ∧ On Sᶜ B

def Sections (k : SubField Ω) (e : ℝ) (P Z K : Sys Ω) : Prop := ∃ N A W B C : Ω.Sub Unit, Split N A W B ∧ k C ∧ C ≤ N ⊓ W ∧
  exc C (A ⊔ B) ≤ e * (exc N A * rk W) ∧ sys N A = P ∧ sys W B = Z ∧ sys C A = K

def Near (δ : ℝ) (P Z R : Sys Ω) : Prop := ∃ N A W B D : Ω.Sub Unit, Split N A W B ∧ A ≤ D ∧
  dist (N ⊓ W ⊓ (A ⊔ B)) (N ⊓ W ⊓ D) ≤ δ * (exc N A * exc W B) ∧ sys N A = P ∧ sys W B = Z ∧ sys (N ⊓ W) D = R

theorem sys_mul_triv {N A W B : Ω.Sub Unit} {S : Set Site} (n : On S N) (a : On S A) (w : On Sᶜ W) :
    sys N A * triv (sys W B) = sys (N ⊓ W) A := by
  rw [triv_sys, sys_mul n a w (Class.bot _), sup_bot_eq]

theorem exists_apart (T : Sys Ω) (N A W B C : Ω.Sub Unit) : ∃ (M E : _) (S : Set Site),
    (On S N ∧ On S A ∧ On S W ∧ On S B ∧ On S C) ∧ On Sᶜ M ∧ On Sᶜ E ∧ sys M E = T := by
  obtain ⟨S, s, o⟩ := Site.exists_large ((eventually_on N).and <| (eventually_on A).and <| (eventually_on W).and <|
    (eventually_on B).and (eventually_on C))
  obtain ⟨M, E, U, -, d, m, e, h⟩ := T.exists_off s
  exact ⟨M, E, S, o, On.compl m d, On.compl e d, h⟩

namespace Sections

theorem isSub (h : Sections k e P Z K) : K.IsSub k (P * triv Z) := by
  obtain ⟨N, A, W, B, C, ⟨U, i₁, i₂, i₃, i₄⟩, c, l, -, rfl, rfl, rfl⟩ := h
  exact ⟨C, _, A, c, l, rfl, (sys_mul_triv i₁ i₂ i₃).symm⟩

theorem mono (h : Sections k e P Z K) (l : e ≤ δ) : Sections k δ P Z K := by
  obtain ⟨N, A, W, B, C, i, c, s, x, r⟩ := h
  exact ⟨N, A, W, B, C, i, c, s, x.trans (mul_le_mul_of_nonneg_right l (mul_nonneg (by simp) (by simp))), r⟩

theorem sub (h : Sections k e P Z K) (s : K'.IsSub k K) : Sections k e P Z K' := by
  obtain ⟨N, A, W, B, C, ⟨U, i₁, i₂, i₃, i₄⟩, c, l, x, rfl, rfl, rfl⟩ := h
  obtain ⟨C', N', A', c', l', rfl, q⟩ := s
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 q
  have : perm g C' ≤ perm g N' := by simpa
  exact ⟨N, _, W, B, perm g C', ⟨U, i₁, i₂, i₃, i₄⟩, k.perm_mem g c', this.trans l, (excess_mono₃ this le_rfl).trans x, rfl, rfl, sys_perm ..⟩

theorem mul (h : Sections k e P Z K) (t : T.Over k F) : Sections k e (T * P) Z (T * K) := by
  obtain ⟨N, A, W, B, C, ⟨U, i₁, i₂, i₃, i₄⟩, c, l, x, rfl, rfl, rfl⟩ := h
  obtain ⟨M, E, S, ⟨n, a, w, b, o⟩, m, f, rfl⟩ := exists_apart T N A W B C
  refine ⟨N ⊓ M, A ⊔ E, W, B, C ⊓ M, ⟨U ∪ Sᶜ, by sites, by sites, by sites, by sites⟩,
    k.inf c (Sys.over_sys.1 t).1, inf_right_comm N W M ▸ inf_le_inf_right _ l, ?_,
    by rw [mul_comm, sys_mul n a m f], rfl, by rw [mul_comm, sys_mul o a m f]⟩
  rw [sup_right_comm, excess_inf_sup_of_on_compl₂ o (by sites) m f, excess_inf_sup_of_on_compl₂ n a m f]
  linarith [mul_le_mul_of_nonneg_right x (exc_nonneg M E)]

theorem rank_le (h : Sections k e P Z K) : K.rank + P.rank * Z.rank ≤ (1 + e) * (P.rank * Z.size) := by
  obtain ⟨N, A, W, B, C, ⟨U, i₁, i₂, i₃, i₄⟩, c, l, x, rfl, rfl, rfl⟩ := h
  have := excess_mono₃ (inf_le_inf_right (A ⊔ B) l) (le_refl A)
  rw [Cut.excess_inf_left_of_le le_sup_left, Cut.excess_inf_left_of_le le_sup_left, excess_inf_sup_of_on_compl₂ i₁ i₂ i₃ i₄, Cut.excess_inf_of_indep (by sites) (by sites)] at this
  simp only [Sys.rank_sys, Sys.size_sys]; linarith

theorem near (h : Sections k e P Z K) : ∃ N A C : Ω.Sub Unit, k C ∧ C ≤ N ∧ sys C A = K ∧ sys N A = P * triv Z ∧
    ∀ δ, (1 + 2 * e) * (P.rank * Z.size) ≤ K.rank + (1 + δ) * (P.rank * Z.rank) → Near δ P Z (sys N (A ⊔ C)) := by
  obtain ⟨N, A, W, B, C, ⟨U, i₁, i₂, i₃, i₄⟩, c, l, x, rfl, rfl, rfl⟩ := h
  refine ⟨_, A, C, c, l, rfl, (sys_mul_triv i₁ i₂ i₃).symm, fun δ d => ⟨N, A, W, B, _, ⟨U, i₁, i₂, i₃, i₄⟩, le_sup_left, ?_, rfl, rfl, rfl⟩⟩
  have p := (excess_mono₃ (inf_le_right (a := N ⊓ W) (b := A ⊔ C)) (le_refl (A ⊔ B))).trans (excess_sup_le₂ ..)
  have q := Hulls.exc_sup_eq_sub_of_le l A
  have r := excess_inf_sup_of_on_compl₂ i₁ i₂ i₃ i₄
  rw [excess_eq_zero₂.2 (le_sup_left (a := A))] at p
  rw [Cut.excess_inf_of_indep (A := A) (by sites) (by sites), excess_eq_rank_sub_rank_inf₂] at q
  rw [excess_eq_rank_sub_rank_inf₂] at r
  rw [dist_comm, dist_eq_two_mul_excess, Hulls.excess_inf_right_of_le₂ inf_le_left]
  simp only [Sys.rank_sys, Sys.size_sys] at d; linarith

end Sections

theorem exists_sections [Complete Ω] (p : P.Over k F) (z : Z.Over k F) (l : 0 ≤ Λ) : ∃ K e, e ∈ Set.Icc 0 1 ∧ Sections k e P Z K ∧
    P.size * Z.size - K.size + Λ * e * (P.rank * Z.size) = (P * Z).hull k Λ * (P.rank * Z.rank) := by
  have u := mul_pos p.pos (size_pos z)
  have v := mul_pos p.pos z.pos
  obtain ⟨N, A, W, B, S, -, n, a, w, b, rfl, rfl⟩ := Sys.exists_pair P Z
  simp only [Sys.rank_sys, Sys.size_sys, Sys.over_sys] at *
  have m := isMinimiser (k.inf p.1 z.1) l (A ⊔ B)
  generalize minimiser k Λ (N ⊓ W) (A ⊔ B) = C at m
  refine ⟨sys C A, exc C (A ⊔ B) / (exc N A * rk W), ⟨div_nonneg (by simp) u.le, ?_⟩,
    ⟨N, A, W, B, C, ⟨S, n, a, w, b⟩, m.mem, m.le, (div_mul_cancel₀ _ u.ne').ge, rfl, rfl, rfl⟩, ?_⟩
  · rw [div_le_one u, ← excess_inf_eq_mul_rk₂ n a w]; exact excess_mono₃ m.le le_sup_left
  · rw [sys_mul n a w b, Sys.hull_sys, excess_inf_sup_of_on_compl₂ n a w b, mul_assoc, div_mul_cancel₀ _ u.ne', div_mul_cancel₀ _ v.ne', m.eq, excess_of_ge₂ m.le,
      (On.indep_compl n w).rk_inf, Sys.size_sys]

theorem Near.mul (h : Near δ P Z R) (T : Sys Ω) : Near δ (P * T) Z (R * T) := by
  obtain ⟨N, A, W, B, D, ⟨U, i₁, i₂, i₃, i₄⟩, l, x, rfl, rfl, rfl⟩ := h
  obtain ⟨M, E, S, ⟨n, a, w, b, o⟩, m, f, rfl⟩ := exists_apart T N A W B D
  refine ⟨N ⊓ M, A ⊔ E, W, B, D ⊔ E, ⟨U ∪ Sᶜ, by sites, by sites, by sites, by sites⟩,
    sup_le_sup_right l _, ?_, (sys_mul n a m f).symm, rfl, by rw [sys_mul (by sites) o m f, inf_right_comm]⟩
  rw [sup_right_comm, inf_right_comm N M, dist_kernel_inf_sup (by sites) (by sites) o m f, excess_inf_sup_of_on_compl₂ n a m f]
  linarith [mul_le_mul_of_nonneg_right x (exc_nonneg M E)]

theorem dist_inf (G D D' : Ω.Sub Unit) : dist (G ⊓ D) (G ⊓ D') = 2 * exc G (D ⊓ D') - exc G D - exc G D' := by
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left]; ring

theorem excess_le_of_indep {G M A J : Ω.Sub Unit} (l : G ≤ M) (m : Indep M J) (a : Indep A J) : exc G A ≤ rk J * exc M A + exc G (A ⊔ J) := by
  have := excess_mono₃ (inf_le_inf_right (A ⊔ J) l) (le_refl A)
  rw [Cut.excess_inf_left_of_le le_sup_left, Cut.excess_inf_left_of_le le_sup_left, Cut.excess_sup_of_indep₃ m a] at this
  linarith

theorem rk_mul_excess_le_quotient {G M A D J : Ω.Sub Unit} (l : G ≤ M) (q : A ≤ D) (m : Indep M J) (a : Indep A J) (d : Indep D J) :
    exc G D ≤ rk J * exc M D + exc G (A ⊔ J) ∧ rk J * exc M D ≤ exc G D + (rk J * exc M A - exc G A) + exc G (A ⊔ J) := by
  have := excess_le_of_indep (inf_le_inf_right D l) (m.inf_left d) a
  rw [Cut.excess_inf_left_of_le q, Cut.excess_inf_left_of_le q] at this
  exact ⟨(excess_le_of_indep l m d).trans (by gcongr), by linarith [excess_mono₃ (inf_le_left (a := G) (b := D)) (le_refl (A ⊔ J))]⟩

theorem Near.cut [Complete Ω] {j : ℕ} {ρ : ℝ} (h : Near δ P Z R) (r : k.Rich) (p : P.Over k F) (z : Z.Over k F) (v : V.Over k F)
    (cut : Sys.IsCut k V j η X P) (time : (1 - V.rank) ^ j = ρ) (η0 : 0 ≤ η') (rel : η * Z.size ≤ η' * Z.rank) (small : η' ≤ θ * ρ)
    (share : (ρ * P.rank - X.rank) * Z.size ≤ θ * ρ * (P.rank * Z.rank)) (θ0 : 0 ≤ θ) (θδ : 6 * θ ≤ δ) (δ1 : δ ≤ 1 / 2) :
    ∃ Y, Sys.IsCut k V j (2 * η') Y R ∧ (1 - 4 * θ) * ρ * R.rank ≤ Y.rank ∧ Sys.Incl k (6 * δ) (X * Z) Y := by
  obtain ⟨N, A, W, B, D, ⟨U, i₁, i₂, i₃, i₄⟩, l, x, rfl, rfl, rfl⟩ := h
  obtain ⟨J, knife, off⟩ := exists_knife (Fin j) r v.source ![N, A, W, B, D]
  obtain ⟨n, a, w, b, d⟩ : (∀ l, Indep N (J l)) ∧ (∀ l, Indep A (J l)) ∧ (∀ l, Indep W (J l)) ∧ (∀ l, Indep B (J l)) ∧ ∀ l, Indep D (J l) :=
    ⟨off 0, off 1, off 2, off 3, off 4⟩
  obtain ⟨C, c, rfl, o⟩ := Sys.IsCut.exists_off (by simpa using cut) knife n a ![W, B] (Fin.forall_fin_two.2 (by constructor <;> dsimp <;> sites))
    (Fin.forall_fin_two.2 (by constructor <;> dsimp <;> sites)) fun l => Fin.forall_fin_two.2 ⟨(w l).symm, (b l).symm⟩
  obtain ⟨cw, cb⟩ : Indep C W ∧ Indep C B := ⟨o 0, o 1⟩
  clear o off
  simp only [Sys.rank_sys, Sys.size_sys, Sys.over_sys] at p z rel share ⊢
  have g := c.mul (B := ⊥) p.1 z.1 (by sites) w (by simp)
  rw [sup_bot_eq, excess_bot₂] at g
  have all {Y : Ω.Sub Unit} (h : ∀ l, Indep Y (J l)) : Indep Y (univ.inf J) := Finset.inf_induction (by simp) (fun _ h _ => h.inf_right) fun l _ => h l
  have rj : rk (univ.inf J) = ρ := by simpa [time] using knife.rk_inf univ
  have ρ0 : 0 ≤ ρ := rj ▸ rk_nonneg _
  have key {E} (q : A ≤ E) := rk_mul_excess_le_quotient g.le q ((all n).inf_left (all w)) (all a)
  have k₁ := (key l (all d)).2
  have k₂ := (key le_sup_left ((all a).sup_left (all b))).2
  have k₃ := (key (le_inf le_sup_left l) (((all a).sup_left (all b)).inf_left (all d))).1
  have k₀ := g.excess_le_of_isCut
  rw [rj] at k₁ k₂ k₃
  rw [Cut.excess_inf_of_indep (N := N) (A := A) (by sites) (by sites), Cut.excess_inf_of_indep (N := C) (A := A) (by sites) (by sites)] at k₁ k₂
  have U := mul_pos p.2.2 z.2.2
  have big : exc N A * exc W B ≤ 2 * exc (N ⊓ W) D := by
    have := (abs_le.1 ((abs_rk_sub_le ..).trans x)).1
    have e := excess_inf_sup_of_on_compl₂ i₁ i₂ i₃ i₄
    rw [excess_eq_rank_sub_rank_inf₂] at e; rw [excess_eq_rank_sub_rank_inf₂ _ D]; nlinarith
  have e₁ := mul_le_mul_of_nonneg_right rel p.2.2.le
  have e₂ := mul_le_mul_of_nonneg_right small U.le
  have e₃ := mul_le_mul_of_nonneg_left big (mul_nonneg θ0 ρ0)
  have e₄ := mul_le_mul_of_nonneg_right θδ (mul_nonneg ρ0 U.le)
  refine ⟨sys (C ⊓ W) D, ((g.quot (k.inf p.1 z.1) (inf_le_of_right_le l) d).mono ?_).sys knife (by simp), by rw [Sys.rank_sys]; linarith,
    ⊤, C ⊓ W, A ⊔ B, C ⊓ W, D, Class.top _, ?_, by rw [← Sys.one_def, mul_one, Cut.sys_mul (by sites)], rfl, le_rfl, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left big η0]
  · rw [Ne, ← rk_eq_zero]; simp [-rk_eq_zero]
  · have e₅ := mul_le_mul_of_nonneg_left x ρ0
    have : ρ * (exc N A * exc W B) ≤ 3 * exc (C ⊓ W) D := by
      linarith [mul_le_mul_of_nonneg_left big ρ0, mul_le_mul_of_nonneg_right δ1 (mul_nonneg ρ0 U.le)]
    rw [dist_inf] at e₅ ⊢
    rw [Sys.rank_sys]; linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ δ by linarith)]
  · rw [excess_eq_zero₂.2 le_sup_left]; exact mul_nonneg (by linarith) (Sys.rank_nonneg _)

end
end Maass.Varieties.Growth
