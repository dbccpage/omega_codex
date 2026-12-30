import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.ConstantRelation
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.ReductionCriterion

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss
open scoped NNReal
noncomputable section

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k : SubField F} {U U' : Sys F} {S : Set Site}

variable (k) in
def Lifts (ξ : Galois.Point F Ω) (U : Sys F) (V : Sys Ω) : Prop := ∃ N A C, sys N A = U ∧ k N ∧ sys (ξ N) C = V ∧ ξ N ⊓ C = ξ (N ⊓ A)

namespace Lifts
variable {ξ : Galois.Point F Ω} {V V' : Sys Ω}

theorem exists_rep {M C} (h : Lifts k ξ U (sys M C)) : ∃ N A, sys N A = U ∧ k N ∧ ξ N = M ∧ M ⊓ C = ξ (N ⊓ A) := by
  obtain ⟨N, A, C, rfl, n, q, e⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 q
  exact ⟨_, _, sys_perm g N A, by simpa, by simp, by simp only [← Hom.map_inf, e, ξ.map_perm]⟩

theorem rank_eq (h : Lifts k ξ U V) : U.rank = V.rank := by
  obtain ⟨N, A, C, rfl, -, rfl, e⟩ := h
  simp only [Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, e, Spec.rk_eq]

theorem isOver (h : Lifts k ξ U V) (p : 0 < V.rank) : U.Over k ⊤ := by
  rw [← h.rank_eq] at p
  obtain ⟨N, A, -, rfl, n, -⟩ := h
  exact Sys.over_sys.2 ⟨n, trivial, by simpa using p⟩

theorem exists_off (h : Lifts k ξ U V) (c : S.Countable) : ∃ (N A C : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ On T C ∧
    sys N A = U ∧ k N ∧ sys (ξ N) C = V ∧ ξ N ⊓ C = ξ (N ⊓ A) := by
  obtain ⟨N, A, C, rfl, m, rfl, e⟩ := h
  obtain ⟨T, t, n, a, y⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on C)))
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, _, t.image g, d, On.image n g, On.image a g, On.image y g, sys_perm .., by simpa, by simp, by simp only [← Hom.map_inf, e, ξ.map_perm]⟩

theorem mul (h : Lifts k ξ U V) (h' : Lifts k ξ U' V') : Lifts k ξ (U * U') (V * V') := by
  obtain ⟨N, A, C, S, s, -, n, a, c, rfl, m, rfl, e⟩ := h.exists_off Set.countable_empty
  obtain ⟨N', A', C', T, -, d, _, _, _, rfl, m', rfl, e'⟩ := h'.exists_off s
  have n' : On Sᶜ N' := by sites
  have a' : On Sᶜ A' := by sites
  have c' : On Sᶜ C' := by sites
  have i : ξ (N ⊓ N') = _ := ξ.map_inf_of_indep (by sites)
  refine ⟨_, _, C ⊔ C', (sys_mul n a n' a').symm, k.inf m m', by rw [i, sys_mul (ξ.on n) c (ξ.on n') c'], ?_⟩
  refine .trans ?_ (value_kernel ξ.toSpec n a n' a' (excess_value_mul₂ ξ n a n' a').ge).symm
  rw [i, ← RankTwoForms.inf_inf_sup (ξ.on n) c (ξ.on n') c', e, e', ξ.map_sup_of_indep (by sites)]

end Lifts

theorem exists_relates {k : SubField Ω} {δ} {P X Y : Sys Ω} (h : EntersBy k δ P X Y) : ∃ κ > 0, P.Over k ⊤ ∧ (1 - δ) * κ ≤ P.hull k κ ∧
    (P * X).rank ∈ Set.Icc ((1 - δ) * Y.rank) Y.rank ∧ Relates k (δ * κ * Y.rank) (δ * Y.rank) (P * X) Y := by
  obtain ⟨κ, N, A, D, N', A', f, p, pos, w, e, e', d, l, dom, m, into, rank, inj⟩ := h
  refine ⟨κ, pos, p, w, by rwa [← e, Sys.rank_sys], N, A, N', A', D.comap .fst ⊓ f.graph, e, e', by in_class,
    le_inf (inf_le_left.trans (Lin.Sub.comap_mono _ l)) (map_le_iff.1 into), (excess_mono₃ le_rfl fun v m => ?_).trans dom,
    le_trans ((excess_mono₃ ?_ inf_le_right).trans (excess_le_dist₂ ..)) (dist_comm (D ⊓ A) _ ▸ inj)⟩
  · exact mem_map.2 ⟨Sum.elim v (f v), ⟨by simpa, f.mem_graph.2 rfl⟩, by simp⟩
  · intro v; simp; tauto

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {B : Fibre k} {old : SitedFieldEmbedding 𝓕.Fn F} {ζ : B.Pt} (ℒ : Link η old ζ) {ι : Type} [Finite ι] {X Y : η.Metric} {γ : ℝ}

namespace Link

def point : Galois.Point F η.Ω.Res := Galois.Point.comp red ℒ.emb.toPoint

theorem point_apply (A : F.Sub ι) : ℒ.point A = red (ℒ.emb A) := rfl

theorem const_mem (E : η.L.Sub ι) : k (ℒ.const E) := ℒ.const_eq.ge (ℒ.const.range_self E)

theorem exists_const {D : η.Ω.Res.Sub ι} (h : η.scales.res.range D) : ∃ C, k C ∧ ℒ.point C = D := by
  obtain ⟨E, -, rfl⟩ := h
  obtain ⟨E, rfl⟩ := red_surjective E
  exact ⟨_, ℒ.const_mem E, by rw [point_apply, ℒ.emb_const]; exact (η.scales.res_red E).symm⟩

theorem point_mem {C : F.Sub ι} (h : k C) : η.scales.res.range (ℒ.point C) := by
  obtain ⟨E, -, rfl⟩ := ℒ.const_eq.le h
  exact ⟨red E, trivial, (η.scales.res_red E).trans (congrArg (fun X => red X) (ℒ.emb_const E).symm)⟩

theorem excess_point₂ {C : F.Sub ι} (c : k C) (A) : exc (ℒ.point C) (ℒ.point A) = exc (ζ.j (B.c C)) (ζ.x A) := ζ.const c ▸ ℒ.exc_eq C A

theorem excess_const {C D : F.Sub ι} (c : k C) (d : k D) : exc (B.c C) (B.c D) = exc (ℒ.point C) (ℒ.point D) := by
  rw [ℒ.excess_point₂ c, ζ.const d, Emb.excess_hom_eq]

theorem le_iff {C D : F.Sub ι} (c : k C) (d : k D) : B.c C ≤ B.c D ↔ ℒ.point C ≤ ℒ.point D := by rw [← excess_eq_zero₂, ℒ.excess_const c d, excess_eq_zero₂]

include ℒ in
theorem exists_inf (C D : F.Sub Unit) (c : k C) (d : k D) : ∃ E, k E ∧ B.c E = B.c C ⊓ B.c D := by
  obtain ⟨E, m, e⟩ := ℒ.exists_const (Class.inf _ (ℒ.point_mem c) (ℒ.point_mem d))
  refine ⟨E, m, eq_of_le_of_rk_le (by simp [ℒ.le_iff, *]) ?_⟩
  have := ℒ.excess_const c d
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← e, B.c.rk_eq c, Spec.rk_eq, Spec.rk_eq] at this
  rw [B.c.rk_eq m]; linarith

theorem type_eq {N A D : F.Sub Unit} {C} (q : ℒ.point N ⊓ C = ℒ.point N ⊓ ℒ.point A) (d : k D) (l : ℒ.point D ≤ ℒ.point N) :
    ζ.type (A, B.c D) = exc (ℒ.point D) C := by rw [← excess_inf_of_le₇ l, q, excess_inf_of_le₇ l, ℒ.excess_point₂ d]; rfl

theorem wide {N A : F.Sub Unit} {C κ} (n : k N) (q : ℒ.point N ⊓ C = ℒ.point N ⊓ ℒ.point A) (r : 0 < ζ.type (A, B.c N)) (p : 0 < κ)
    (g : γ ∈ Set.Ioc 0 1) (w : (1 - γ) * κ ≤ (sys (ℒ.point N) C).hull η.scales.res.range κ) : Wide ζ (γ * κ) (5 * γ) (B.c N) A := by
  rw [Sys.hull_sys, ← ℒ.type_eq q n le_rfl, le_div_iff₀ r] at w
  refine wide_of_const ℒ.limit ℒ.exists_inf n r p g fun D d => (w.trans (rawHull_le p.le (Class.inf _ (ℒ.point_mem n) (ℒ.point_mem d)))).trans ?_
  rw [ℒ.excess_const n d, Fibre.Pt.type, ← ℒ.excess_point₂ d, excess_inf_of_le₇ le_rfl, ← excess_inf_of_le₇ inf_le_left C, q, excess_inf_of_le₇ inf_le_left]
  gcongr; exact inf_le_right

theorem carries {N A : F.Sub Unit} {C V' c e} (n : k N) (q : ℒ.point N ⊓ C = ℒ.point N ⊓ ℒ.point A) (h' : Lifts k ℒ.point U' V')
    (r : Relates η.scales.res.range c e (sys (ℒ.point N) C) V') : Carries ζ c e (B.c N) A U' := by
  obtain ⟨_, C', R, rfl, m, l, dom, inj⟩ := r.exists_rel
  obtain ⟨N', A', rfl, n', rfl, q'⟩ := h'.exists_rep
  obtain ⟨R, r, rfl⟩ := ℒ.exists_const m
  have l' : B.c R ≤ (B.c N).prod (B.c N') := by rwa [← B.c.map_prod n n', ℒ.le_iff r (k.prod n n'), Lax.map_prod]
  refine ⟨N', A', B.c R, rfl, map_le_iff.2 (l'.trans inf_le_right), ?_, ?_⟩
  · have := ℒ.excess_point₂ r ((⊥ : F.Sub Unit).comap .fst)
    rw [ζ.x.map_comap_fst, ℒ.point.map_comap_fst, excess_comap₆, excess_comap₆, Lax.map_bot, Lax.map_bot, excess_bot₂, excess_bot₂, ← Hom.map_map, ζ.j.rk_eq] at this
    rw [excess_of_ge₂ (map_le_iff.2 (l.trans inf_le_left)), this, Spec.rk_eq] at dom
    rwa [excess_of_ge₂ (map_le_iff.2 (l'.trans inf_le_left)), B.c.rk_eq n]
  · have a (C C') : (ℒ.point N).prod (ℒ.point N') ⊓ .prod C C' = (ℒ.point N ⊓ C).prod (ℒ.point N' ⊓ C') := by ext; simp; tauto
    have b : exc (ℒ.point R) (.prod ⊤ C') ≤ exc (ℒ.point R) ((ℒ.point N' ⊓ C').comap .snd) := excess_mono₃ le_rfl fun _ h => ⟨trivial, h.2⟩
    rw [← ℒ.excess_point₂ r, ← ℒ.excess_point₂ r, Lax.map_prod, ℒ.point.map_comap_snd, ← excess_inf_of_le₇ l (.prod _ _), a, ← q, ← q', inf_left_idem,
      ← a, excess_inf_of_le₇ l]
    rw [excess_relPreimage_eq_sub] at inj; linarith

def Reps (X : η.Metric) (U : Sys F) : Prop := ∃ V, X.IsRed V ∧ Lifts k ℒ.point U V

theorem lifts_basis {A : 𝓕.Fn.Sub Unit} {Λ : η.L.Mod Unit} {C} {E : η.L.Sub Unit} (b : Basis Λ E)
    (q : red (η.incl E) ⊓ C = red ((η.incl b.rel).relPreimage (η.emb A))) :
    Lifts k ℒ.point (sys (ℒ.const E) ((ℒ.const b.rel).relPreimage (old A))) (sys (red (η.incl E)) C) := by
  have l : (ℒ.const b.rel).relPreimage (old A) ≤ ℒ.const E := by
    rw [← congrArg (fun X => ℒ.const X) b.source, Hom.map_map]; exact Lin.Sub.map_mono _ (by simp)
  refine ⟨_, _, C, rfl, ℒ.const_mem E, by rw [point_apply, ℒ.emb_const], ?_⟩
  rw [inf_eq_right.2 l]; simpa only [point_apply, Hom.map_relPreimage, ℒ.emb_const, ℒ.emb_compatibility] using q

theorem exists_lifts {V} (r : X.IsRed V) : ∃ U, Lifts k ℒ.point U V := let ⟨_, _, _, _, _, b, _, e, q⟩ := r; ⟨_, e ▸ ℒ.lifts_basis b q⟩

theorem reps_basis {N A Λ} {E : η.L.Sub Unit} (h : X.IsRepresentedBy₃ N A Λ) (b : Basis Λ E) : ℒ.Reps X (sys (ℒ.const E) ((ℒ.const b.rel).relPreimage (old A))) :=
  have q := inf_eq_right.2 (red.mono ((η.scales.basis b).relPreimage_le (η.emb A)))
  ⟨_, ⟨N, A, Λ, _, E, b, h, rfl, q⟩, ℒ.lifts_basis b q⟩

theorem exists_reps (X : η.Metric) : ∃ U, ℒ.Reps X U := let ⟨_, _, Λ, h⟩ := X.exists_is; let ⟨_, _, ⟨b⟩⟩ := exists_basis Λ; ⟨_, ℒ.reps_basis h b⟩

theorem reps_plain (V : LocalActionSystems 𝒞 x) {g} (h : ∀ A : 𝓕.Fn.Sub Unit, red (η.embAt g A) = red (η.emb A)) : ℒ.Reps (g • η.plain V) (push old V.1) := by
  obtain ⟨N, A, e⟩ := V.good.exists_rep
  have r := Valuation.Metric.isRed_plain (η := η) (V := g • V) (by rw [LocalActionSystems.val_smul, e, push_sys, Prime.act_const])
  rw [← Prime.act_const, ← Hom.map_inf, ← η.embAt_apply, ← η.embAt_apply, h, h, η.plain_smul, ← ℒ.emb_compatibility, ← ℒ.emb_compatibility, old.map_inf] at r
  exact ⟨_, r, _, old A, _, by rw [e, push_sys], (ℒ.emb.eq_iff.1 (by rw [ℒ.emb_compatibility, ℒ.emb_const, η.emb_const]) :
    ℒ.const (η.old N) = old (𝓕.const N)) ▸ ℒ.const_mem _, rfl, inf_eq_right.2 (ℒ.point.mono inf_le_left)⟩

namespace Reps
variable {ℒ}

theorem isOver (h : ℒ.Reps X U) : U.Over k ⊤ := let ⟨_, r, l⟩ := h; l.isOver (r.rank_eq ▸ X.rank_pos)

theorem mul (h : ℒ.Reps X U) (h' : ℒ.Reps Y U') : ℒ.Reps (X * Y) (U * U') := let ⟨_, r, l⟩ := h; let ⟨_, r', l'⟩ := h'; ⟨_, r.mul r', l.mul l'⟩

theorem pow (h : ℒ.Reps X U) : ∀ n : ℕ, ℒ.Reps (X ^ n) (U ^ n)
  | 0 => ⟨1, .one, ⊤, ⊥, ⊥, rfl, k.top, by simp [Sys.one_def], by simp⟩
  | n + 1 => (h.pow n).mul h

theorem generatesAndVanishes_of_lift (u : ℒ.Reps X U) (v : ℒ.Reps Y U') (g : 0 < γ) (small : 5 * γ < 1) (e : X.Enters (γ ^ 2) Y) :
    ∃ O ∈ 𝓝 ζ.type, ∀ h s, 0 ≤ s → (∀ p ∈ h, p.1.type ∈ O ∧ p.1.centre.type ∈ O) → GeneratesAndVanishes ζ h U s (5 * γ) → GeneratesAndVanishes ζ h U' s (9 * (5 * γ)) := by
  have o := v.isOver
  obtain ⟨V, r, u⟩ := u
  obtain ⟨V', r', v⟩ := v
  obtain ⟨Q, _, _, t, ⟨D, M, C, d, l, rfl, rfl⟩, e⟩ := e _ _ r r'
  obtain ⟨κ, κ0, p, w, rank, rel⟩ := exists_relates e
  obtain ⟨N, A, C', S, s, n, a, c, m, same, q⟩ : ∃ (N A C' : _) (S : Set Site), S.Countable ∧ On S N ∧ On S A ∧ On S C' ∧ k N ∧
      sys D C = sys (ℒ.point N) C' ∧ ℒ.point N ⊓ C' = ℒ.point N ⊓ ℒ.point A := by
    obtain ⟨_, t⟩ := ℒ.exists_lifts t
    obtain ⟨N, A, -, -, -, q⟩ := t.exists_rep
    obtain ⟨D, m, rfl⟩ := ℒ.exists_const d
    obtain ⟨S, s, n, a, c⟩ := Site.exists_large ((eventually_on D).and ((eventually_on (N ⊓ A)).and (eventually_on C)))
    exact ⟨_, _, _, S, s, n, a, c, m, rfl, by rw [← q, ← inf_assoc, inf_eq_left.2 l]⟩
  rw [same] at p w rank rel
  have pos := p.pos
  simp only [Sys.rank_mul, Sys.rank_sys, ← ℒ.type_eq q m le_rfl, ← u.rank_eq, ← v.rank_eq] at pos rank rel
  obtain ⟨N', A', E, T, -, _, _, _, _, rfl, m', rfl, q'⟩ := u.exists_off s
  have n' : On Sᶜ N' := by sites
  have a' : On Sᶜ A' := by sites
  have c' : On Sᶜ E := by sites
  have b : On Sᶜ (N' ⊓ A') := by sites
  have sq : γ ^ 2 ≤ γ := by nlinarith
  have := o.pos
  rw [sys_mul (ℒ.point.on n) c (ℒ.point.on n') c'] at rel
  refine Carries.generatesAndVanishes_of_relation ?_ ℒ.packings ((ℒ.wide m q pos κ0 ⟨g, by linarith⟩ (le_trans (by gcongr) w)).spreads (by positivity) pos s (B.c.on m n) a n' a')
    (by positivity) ⟨by positivity, small⟩ o (Set.Icc_subset_Icc_left (by gcongr; linarith) (Sys.rank_sys N' A' ▸ rank))
  rw [← B.c.map_inf_of_indep m m' (by sites)]
  rw [← ℒ.point.map_inf_of_indep (Q := N) (Q' := N') (by sites)] at rel
  refine ℒ.carries (k.inf m m') ?_ v (rel.mono (mul_le_mul_of_nonneg_right (by nlinarith [mul_pos (mul_pos g g) κ0]) this.le) (by gcongr; linarith))
  rw [ℒ.point.map_inf_of_indep (by sites), ℒ.point.map_sup_of_indep (by sites), ← RankTwoForms.inf_inf_sup (ℒ.point.on n) c (ℒ.point.on n') c',
    ← RankTwoForms.inf_inf_sup (ℒ.point.on n) (ℒ.point.on a) (ℒ.point.on n') (ℒ.point.on b), q, ← q', inf_left_idem]

end Reps
end Link
end
end SteinbergRankThree.Frobenius.Radius
