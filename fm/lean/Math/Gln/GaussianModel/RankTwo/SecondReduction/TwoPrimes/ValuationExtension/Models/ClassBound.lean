import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.Defs
import Gln.GaussianModel.RankTwo.Descent.CoefficientFields
import Gln.GaussianModel.RankTwo.Descent.Classes.Specialisation

noncomputable section
namespace RankTwoForms.Retraction
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Descent Surf
variable {R T : Set Site}

theorem exists_spectators_off {L : Lin} [Sited L] (r : R.Countable) (t : T.Countable) (d : Disjoint T R) (X : L.Sub Unit) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) ∧ On Rᶜ (perm g X) := by
  obtain ⟨U, u, o⟩ := exists_on X
  obtain ⟨g, f, e⟩ := exists_copy t (u.mono (Set.sdiff_subset (t := T))) r Set.disjoint_sdiff_right
  exact ⟨g, f, On.mono (On.copy (On.mono o (by simp : U ⊆ T ∪ U \ T)) f) (Set.union_subset d.subset_compl_right e.subset_compl_left)⟩

section
variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {e : SitedFieldEmbedding k' k} (s : Retraction e R)

theorem dot_proj_le_of_nef {S : Surf k} {X : ℕ → Sys (Fun k)} {d a η v} (t : Tendsto d (hyperfilter ℕ) (𝓝 a))
    (h : ∀ᶠ n in hyperfilter ℕ, S.Fixed (X n) ∧ (S.cls (X n)).1 ≤ d n) (n : Nef η) (l : ∀ᶠ n in hyperfilter ℕ, dot η (S.cls (X n)) ≤ v) :
    dot η (S.proj (S.V.family.cls X)) ≤ v := by
  suffices ∀ γ, Nef γ → dot γ (S.proj (S.V.family.cls X)) ≤ v + 4 * dist γ η * (a 0 + a 1 + 1) by simpa using this η n
  refine fun γ n => n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Z z => dot_proj_le_of_fixed t h z ?_
  have u := tendsto_pi_nhds.1 t
  filter_upwards [l, ((u 0).add (u 1)).eventually_le_const (lt_add_one _), h] with i l b h
  grw [dot_comm, dot_le_of_near (β := η) (nef_cls _) le_rfl, dot_comm, l, h.2 0, h.2 1, b]

abbrev onFun : Retraction (Fun.map e) R := s.upow _

theorem onFun_const {X : k.Sub Unit} (o : On Rᶜ X) : s.onFun (Fun.const k X) = Fun.const k' (s X) := by
  simpa using s.retractionUltrapower_ultralimit (hyperfilter ℕ) (Y := fun _ => X) fun _ => o

theorem rank_sys {N K : k.Sub Unit} (n : On Rᶜ N) (o : On Rᶜ K) (l : K ≤ N) : (sys (s N) (s K)).rank = (sys N K).rank := by
  rw [Sys.rank_sys, Sys.rank_sys, excess_of_ge₂ l, excess_of_ge₂ (s.mono o n l), s.rk_eq n, s.rk_eq o]

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A B : Coeff S} (e : B.Hom A) (s : Retraction e.emb R)

section
variable {N K : (Fun A.k).Sub Unit} (n : On Rᶜ N) (o : On Rᶜ K) (l : K ≤ N)
include n o l

theorem over_sys (h : (sys N K).Over A.surf.V.const A.surf.V.field) : (sys (s.onFun N) (s.onFun K)).Over B.surf.V.const B.surf.V.field := by
  obtain ⟨c, f, p⟩ := Sys.over_sys.1 h
  refine Sys.over_sys.2 ⟨?_, ?_, by rwa [← Sys.rank_sys, s.onFun.rank_sys n o l, Sys.rank_sys]⟩
  · rw [const_eq] at c ⊢
    obtain ⟨N, -, rfl⟩ := c
    exact ⟨s N, trivial, (s.onFun_const ((Fun.const _).on_iff.1 n)).symm⟩
  obtain ⟨K, _, y, rfl⟩ := exists_ultralimit_on o
  rw [(S.surf.isChange _).field_eq] at f ⊢
  rw [s.retractionUltrapower_ultralimit _ y]
  exact S.surf.fieldOver_spec s.toPSpec s.countable s.on (fun o => by rw [← e.comm]; exact s.fixes (B.f.on o)) y f

theorem fixed_falls [RetractionsFall] (x : A.surf.Fixed (sys N K)) : B.surf.Fixed (sys (s.onFun N) (s.onFun K)) ∧
    ∀ γ a, Nef γ → Nef ((a, 0) - γ) → dot γ (B.surf.cls (sys (s.onFun N) (s.onFun K))) ≤ dot (e.cl γ) (A.surf.cls (sys N K)) := by
  obtain ⟨c, f, p, y⟩ := fixed_sys.1 x
  obtain ⟨c', f', p'⟩ := Sys.over_sys.1 (s.over_sys e n o l (Sys.over_sys.2 ⟨c, f, p⟩))
  have a := poles_kernel c f; have b := poles_kernel c' f'; have r := s.onFun.rank_sys n o l
  have l' := inf_of_le_right (s.onFun.mono o n l)
  rw [inf_of_le_right l] at y a
  obtain ⟨y', h⟩ := RetractionsFall.out e.ground s o y
  refine ⟨fixed_sys.2 ⟨c', f', p', l'.symm ▸ y'⟩, fun γ _ m t => le_of_mul_le_mul_left ?_ p⟩
  rw [Sys.rank_sys, Sys.rank_sys] at r
  rw [l', r] at b
  rw [← dot_smul_right, ← dot_smul_right, ← a, ← b]
  exact h γ _ m t

end

theorem sequence_falls [RetractionsFall] {N K : ℕ → (Fun A.k).Sub Unit} (n : ∀ i, On Rᶜ (N i)) (o : ∀ i, On Rᶜ (K i)) (l : K ≤ N)
    (r : A.surf.V.family.Rational fun i => sys (N i) (K i)) :
    letI X := fun i => sys (N i) (K i)
    letI X' := fun i => sys (s.onFun (N i)) (s.onFun (K i))
    B.surf.V.family.Rational X' ∧ (∀ i, B.surf.V.family.deg X' i ≤ A.surf.V.family.deg X i) ∧
      ∀ α a, Nef ((a, 0) - α) → A.surf.proj (A.surf.V.family.cls X) ≼ e.cl α → B.surf.proj (B.surf.V.family.cls X') ≼ α := by
  obtain ⟨Z₀, le, t, c⟩ := Varieties.Rational.exists_converges r
  have (i : ℕ) : ∃ Z, On Rᶜ Z ∧ Z ≤ N i ∧ sys (N i) (Z₀ i) = sys (N i) Z ∧ dist (Z₀ i) (N i ⊓ K i) = dist Z (N i ⊓ K i) := by
    obtain ⟨T, t, a, b⟩ := Site.exists_large ((eventually_on (N i)).and (eventually_on (K i)))
    obtain ⟨g, f, z⟩ := exists_spectators_off s.countable (t.mono (Set.sdiff_subset (t := R))) Set.disjoint_sdiff_left (Z₀ i)
    have a := On.fixed (On.inter a (n i)) f; have b := On.fixed (On.inter b (o i)) f
    exact ⟨_, z, a ▸ (perm g).mono (le i), sys_eq_iff.2 ⟨g, a, rfl⟩, by rw [← (perm g).dist_eq, Hom.map_inf, a, b]⟩
  choose Z z le p q using this
  simp only [p, q] at t c
  have m : Moves _ _ := ⟨N, K, Z, le, rfl, rfl, t⟩
  have m' : Moves (fun i => sys (s.onFun (N i)) (s.onFun (K i))) fun i => sys (s.onFun (N i)) (s.onFun (Z i)) := by
    refine ⟨_, _, _, fun i => s.onFun.mono (z i) (n i) (le i), rfl, rfl, squeeze_zero (fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) (fun i => ?_) t⟩
    rw [← Sys.rank_sys, s.onFun.rank_sys (n i) (o i) (l i), Sys.rank_sys, inf_of_le_right (l i), inf_of_le_right (s.onFun.mono (o i) (n i) (l i))]
    exact div_le_div_of_nonneg_right (s.onFun.dist_le (z i) (o i)) (exc_nonneg ..)
  have h := c.term.mono fun i => s.fixed_falls e (n i) (z i) (le i)
  have d := h.mono fun i h => And.intro h.1 <| show (B.surf.cls (sys (s.onFun (N i)) (s.onFun (Z i)))).1 ≤ (A.surf.cls (sys (N i) (Z i))).1 from fun j => by
    have := h.2 _ (Pi.single (j + 1) 1) (B.surf.nef_rulings (a := Pi.single (j + 1) 1) (by simp)) (by rw [sub_self]; exact .zero)
    rw [show ∀ a, e.cl (a, 0) = (a, 0) by simp [Prod.ext_iff]] at this
    fin_cases j <;> simpa using this
  obtain ⟨y, deg, -⟩ := rational_of_fixed (tendsto_fst_proj c) d
  have v : B.surf.V.family.Over fun i => sys (s.onFun (N i)) (s.onFun (K i)) := Eventually.mono r.over fun i => s.over_sys e (n i) (o i) (l i)
  have r' := m'.rational v y
  refine ⟨r', fun i => ?_, fun α a op le => ?_⟩
  · rw [← Varieties.degree_cls r, ← Varieties.degree_cls r', m.cls_eq r.over c.rational, m'.cls_eq v y, Varieties.degree_cls y]
    exact deg i
  rw [m.cls_eq r.over c.rational] at le
  rw [m'.cls_eq v y]
  refine TrueClasses.le_of_true B.ground (nef_proj (.cls _)) op fun η b n t => le_of_forall_gt_imp_ge_of_dense fun v lt =>
    dot_proj_le_of_nef (tendsto_fst_proj c) d n ?_
  have := (le.dot (e.ground.change.nef n)).trans_eq (IsChange.dot_cl ..)
  filter_upwards [h, (tendsto_dot_proj c _).eventually_le_const (this.trans_lt lt)] with i h k using (h.2 _ _ n t).trans k

end RankTwoForms.Retraction
