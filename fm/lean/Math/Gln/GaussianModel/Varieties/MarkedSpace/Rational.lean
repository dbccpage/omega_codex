import Gln.GaussianModel.Varieties.MarkedSpace.CompleteTypes
import Gln.GaussianModel.Varieties.Germ.Basic

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent MulOpposite Marked
open GaussianFoundations (Site)
open RamanujanBound (IsHard copyAlong)

theorem Marked.eventually_forall_of_seq {I X : Type} [Nonempty X] {l : Filter I} {p : I → X → Prop} (h : ∀ v : I → X, ∀ᶠ i in l, p i (v i)) : ∀ᶠ i in l, ∀ v, p i v := by
  choose v e using fun i => show ∃ v, p i v → ∀ v, p i v by by_cases! k : ∀ v, p i v; exacts [⟨Classical.arbitrary _, fun _ => k⟩, k.imp fun _ n p => (n p).elim]
  exact (h v).mono e

namespace Marked
variable {Λ C C' F J J₀ V α : Type} [Ring Λ] [Ring C'] [OpField F] [AddCommGroup V] [Module Λ V] [Fintype α]

def derive (x : Marked Λ F J₀ V) (K : Option J → Conds J₀ C α) (c : C → F) : Marked Λ F J (α → V) :=
  have key (a j r) (m : r ∈ x.sol ((K j).map (evens <| c ·))) : (fun k => x.act (op (odds a)) (r k)) ∈ x.sol ((K j).map (evens <| c ·)) := by
    simp only [mem_sol, Conds.map, Set.forall_mem_image] at m ⊢
    refine ⟨fun _ => x.act_top _ (m.1 _), fun f h => ?_⟩
    convert x.act_cond (op (odds a)) (m.2 h) using 1
    rw [← form_mul]; simp [← (commute_halves ..).eq]
  ⟨((x.along odds).pi α).act, x.sol ((K none).map (evens <| c ·)), fun j => x.sol ((K j).map (evens <| c ·)), fun a => key a.unop _ _, fun a => key a.unop _ _⟩

variable [DecidableEq α] {K : Option J → Conds J₀ C α} {s : Finset J}

def combine (K : Option J → Conds J₀ C α) (s : Finset J) (v : Option J → C') (c : C → C') : Conds J₀ C' α :=
  (K none).map c ∪ ((.range fun a => (none, Pi.single a (v none))) ∪ ⋃ j ∈ s, (K j).map (v j * c ·))

theorem forall_combine {v : Option J → C'} {c} {p : _ → Prop} : (∀ f ∈ combine K s v c, p f) ↔
    (∀ f ∈ K none, p (f.1, (c <| f.2 ·))) ∧ (∀ a, p (none, Pi.single a (v none))) ∧ ∀ j ∈ s, ∀ f ∈ K j, p (f.1, fun a => v j * c (f.2 a)) := by
  change combine K s v c ⊆ {f | p f} ↔ _
  simp only [combine, Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff, Conds.map, Set.image_subset_iff]; rfl

theorem finite_combine (h : ∀ j, (K j).Finite) (v : Option J → C') (c) : (combine K s v c).Finite :=
  ((h _).image _).union ((Set.finite_range _).union (s.finite_toSet.biUnion fun _ _ => (h _).image _))

theorem map_combine (ρ : C' →+* Λ) (v c) : (combine K s v c).map ρ = combine K s (ρ <| v ·) (ρ <| c ·) := by
  simp [combine, Conds.map, Set.image_union, Set.image_iUnion, Set.image_image, ← Set.range_comp, Function.comp_def, Prod.map, Pi.apply_single (fun _ => ρ)]

theorem solve_derive (x : Marked Λ F J₀ V) (c v) : (x.derive K c).solve s v = x.sol (combine K s (odds <| v ·) (evens <| c ·)) := by
  ext r
  simp only [mem_solve, Option.forall, cond_some, derive, mem_sol, forall_combine, Conds.map, Set.forall_mem_image]
  by_cases h : ∀ a, r a ∈ x.top
  · simp [-Prod.forall, h, x.act_top, funext_iff, Pi.single_apply, apply_ite, DFunLike.ite_apply]
  · simp only [h, false_and]

instance [Norm Λ] [Neumann Λ] (x : Marked Λ F J₀ V) [FinDim Λ x.top] (c) : FinDim Λ (x.derive K c).top := finDim_inf

theorem exists_derived [Countable J] (h : ∀ j, (K j).Finite) (c : C → F) (f : Option J₀ → F) : ∃ g : Option J → F, ∀ {F' : Type} [OpField F'] (φ : F →ₒ F') s v,
    (ofTuple (φ <| f ·)).dim (combine K s (odds <| v ·) (evens <| φ <| c ·)) = Fintype.card α * pair s v (φ <| g ·) := by
  cases isEmpty_or_nonempty α
  · exact ⟨0, by simp [dim]⟩
  have (j : _) := (h j).fintype
  obtain ⟨g, P, Q, k⟩ := exists_folds (ι := α) (κ := fun j => α ⊕ K j) (fun j => .of fun a => Sum.elim (if a = · then evens (f none) else 0)
    fun p => odds (c (p.1.2 a)) * evens (p.1.1.elim 1 (f ·))) (by simp)
  refine ⟨g, fun {F'} _ φ s v => ?_⟩
  let H := Angles.Exact.halves
  let e : Site ↪ Site := H.symm.toEmbedding.trans (.trans (.sumMap (.trans .inr H.toEmbedding) (.refl _)) H.toEmbedding)
  have a (x : F') : copyAlong e (odds x) = odds (evens x) := by simp only [odds, evens, FormsAsCovers.Hall.Angles.Values.copy_copy]; congr 2; ext; simp [e, H]
  have b (x : F') : copyAlong e (evens x) = evens x := by simp only [evens, FormsAsCovers.Hall.Angles.Values.copy_copy]; congr 2; ext; simp [e, H]
  have l (x : F') : Lies (Set.range e)ᶜ (odds (odds x)) := by
    simp only [odds, FormsAsCovers.Hall.Angles.Values.copy_copy]
    refine (RamanujanBound.lies_copyAlong _ x).mono (Set.range_subset_iff.2 fun s ⟨t, k⟩ => ?_)
    obtain ⟨t | t, rfl⟩ := H.surjective t <;> simp [e, H] at k
  have le (x : F') : Lies (Set.range e)ᶜᶜ (copyAlong e x) := by simpa using RamanujanBound.lies_copyAlong e x
  have comm (x : F) (j) : Commute ((copyAlong e).comp φ.toRingHom x) (odds (odds (v j))) := Apart.commute ⟨_, RamanujanBound.lies_copyAlong e _, l _⟩
  have := solve_apart (s := s) (c := (copyAlong e).comp φ.toRingHom) (fun _ => le _) (l <| v ·) comm g
  conv_rhs at this => simp only [odds, FormsAsCovers.Hall.Angles.Values.copy_copy, RingHom.comp_apply, pair_copy, OpHom.coe_toRingHom]
  rw [pair_comm, ← this]
  refine k.realDim_eq_of_folds _ fun r => ?_
  have po (x) : φ (odds x) = odds (φ x) := map_copyAlong ..
  have pe (x) : φ (evens x) = evens (φ x) := map_copyAlong ..
  have mem (j r) : r ∈ (ofTuple (φ <| f ·)).cond j ↔ r * evens (φ (j.elim 1 (f ·))) = 0 := by cases j <;> simp
  have one (r x y : F') := (commute_halves x y).right_comm r
  have two (r x y : F') := ((commute_halves x y).map odds).right_comm r
  simp only [mem_sol, forall_combine, mem, Option.forall, Sum.forall, Subtype.forall]
  simp [-Prod.forall, po, pe, a, b, Pi.single_apply, apply_ite φ, apply_ite (odds (R := F')), apply_ite (copyAlong (R := F') e), Finset.sum_mul, ← mul_assoc, one, two]
  simp only [forall_and, imp_and]; constructor <;> simp +contextual [-Prod.forall]

end Marked

namespace Germs
variable {F R J J₀ C α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] (γ : Germs F R) {V V' : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)] {w : ℕ → ℝ} {x : ∀ i, Marked R R J (V i)} [∀ i, FinDim R (x i).top] {s t : Finset J} {c ε ε' : ℝ} {f : Option J → F}

abbrev stage (f : Option J → F) (i : ℕ) (j : Option J) : R := γ.lift (f j) i

theorem mk_lift' (x : F) : UltraPower.mk γ.filter (γ.lift x) = γ.emb x := γ.mk_lift x

theorem tendsto_pair (s) (v : ℕ → Option J → R) (f) :
    Tendsto (fun i => pair s (v i) (γ.stage f i)) γ.filter (𝓝 (pair s (fun j => UltraPower.mk _ (v · j)) (γ.emb <| f ·))) := by
  simpa only [γ.mk_lift'] using Marked.tendsto_pair γ.filter s v (γ.stage f)

theorem tendsto_pair_stage (s) (v f : Option J → F) : Tendsto (fun i => pair s (γ.stage v i) (γ.stage f i)) γ.filter (𝓝 (pair s v f)) := by
  simpa only [γ.mk_lift', ← γ.emb.coe_toOpHom, pair_emb] using γ.tendsto_pair s (γ.stage v) f

variable {γ}

theorem isNear_iff : γ.IsNear w x c f s ε ↔ ∀ᶠ i in γ.filter, ∀ v, |rdim R ((x i).solve s v) / w i - c * pair s v (γ.stage f i)| ≤ ε :=
  eventually_congr (.of_forall fun i => ⟨fun h v => by simpa [pair, rdim_solve_eq_dim] using h Unit _ (Conds.uses_ofTuple v fun _ => 1), fun h α _ W u => by
    obtain ⟨v, e⟩ := u.exists_tuple
    grw [e, e, mul_div_assoc, mul_left_comm, ← mul_sub, abs_mul, Nat.abs_cast, mul_comm, ← h v, pair]⟩)

omit [∀ i, FinDim R (x i).top] in
theorem IsNear.mono (h : γ.IsNear w x c f s ε) (l : t ⊆ s) (k : ε ≤ ε') : γ.IsNear w x c f t ε' := Eventually.mono h fun _ h α _ W u => by grw [h α W (u.mono l), k]

theorem isRational_of_near (h : ∀ s, ∀ ε > 0, ∃ (V' : ℕ → Type) (_ : ∀ i, AddCommGroup (V' i)) (_ : ∀ i, Module R (V' i)) (y : ∀ i, Marked R R J (V' i))
    (_ : ∀ i, FinDim R (y i).top), γ.IsRational w y ∧
    ∀ᶠ i in γ.filter, ∀ v, |rdim R ((x i).solve s v) / w i - rdim R ((y i).solve s v) / w i| ≤ ε) : γ.IsRational w x := fun s ε pos => by
  obtain ⟨_, _, _, y, _, r, a⟩ := h s _ (half_pos pos)
  obtain ⟨c, p, f, b⟩ := r s _ (half_pos pos)
  exact ⟨c, p, f, isNear_iff.2 ((a.and (isNear_iff.1 b)).mono fun i h v => (abs_sub_le ..).trans ((add_le_add (h.1 v) (h.2 v)).trans (add_halves ε).le))⟩

variable [Countable J]

theorem IsRational.derive [Fintype α] {x : ∀ i, Marked R R J₀ (V i)} [∀ i, FinDim R (x i).top] (h : γ.IsRational w x) {K : Option J → Conds J₀ C α}
    (fin : ∀ j, (K j).Finite) {l : C → ℕ → R} (rat : ∀ a, ∃ c, γ.emb c = UltraPower.mk _ (l a)) : γ.IsRational w fun i => (x i).derive K (l · i) := fun s ε pos => by
  classical
  cases isEmpty_or_nonempty α
  · exact ⟨ε, pos, 0, isNear_iff.2 (.of_forall fun i v => by simpa [abs_of_pos pos, abs_of_nonneg pair_nonneg, pos] using pair_le_one)⟩
  choose b rat using rat
  obtain ⟨t, u⟩ := Conds.exists_uses (finite_combine (s := s) fin 0 (0 : C → Unit))
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (Fintype.card α + 1)
  obtain ⟨c, cp, f, near⟩ := h t δ p
  obtain ⟨g, e⟩ := exists_derived fin b f
  refine ⟨c * Fintype.card α, by positivity, g, isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
  have a := Marked.tendsto_dim γ.filter (finite_combine (s := s) fin (fun j i => odds (v i j)) fun a i => evens (l a i)) (γ.stage f)
  have mo (x : ℕ → R) : UltraPower.mk γ.filter (odds <| x ·) = odds _ := mk_copyAlong ..
  have me (x : ℕ → R) : UltraPower.mk γ.filter (evens <| x ·) = evens _ := mk_copyAlong ..
  have ev (i v c) : (combine K s v c).map (fun x : ℕ → R => x i) = combine K s (v · i) (c · i) := map_combine (Pi.evalRingHom (fun _ => R) i) v c
  simp only [map_combine, ev, mo, me, ← rat, γ.mk_lift', ← γ.emb.coe_toOpHom, e] at a
  filter_upwards [near, ((a.sub ((γ.tendsto_pair s v g).const_mul (Fintype.card α : ℝ))).const_mul c).abs.eventually_le_const (u := δ) (by simpa)] with i near k
  specialize near α (combine K s (odds <| v i ·) (evens <| l · i)) ⟨finite_combine fin .., fun m =>
    u.2 ((map_combine (⟨⟨⟨fun _ => (), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ : R →+* Unit) ..).le ⟨_, m, rfl⟩)⟩
  rw [solve_derive, ← Marked.dim]; grind

variable [IsHard (lin F)]

theorem IsRational.eventually_isModel (h : γ.IsRational w x) : ∀ᶠ c in atTop, ∃ f, γ.IsModel w x c f := by
  obtain ⟨b, bp, f₀, bound⟩ := h ∅ 1 one_pos
  filter_upwards [eventually_ge_atTop (b + 3)] with c large
  have cp : 0 < c := by linarith
  have near (s) (ε) (pos : 0 < ε) : ∃ f, γ.IsNear w x c f s ε := by
    obtain ⟨a, ap, f, n⟩ := h s (min (ε / 2) 1) (by positivity)
    obtain ⟨g, e⟩ := exists_multiple f (r := a / c) (by positivity) <| by
      rw [div_mul_eq_mul_div, div_le_one cp, ← pair_zero (s := ∅)]
      refine le_of_tendsto ((γ.tendsto_pair_stage ∅ 0 f).const_mul a) ?_
      filter_upwards [isNear_iff.1 bound, isNear_iff.1 (n.mono s.empty_subset (min_le_right ..))] with i p q
      have := mul_le_of_le_one_right bp.le (pair_le_one (s := ∅) (w := γ.stage 0 i) (f := γ.stage f₀ i))
      linarith [(abs_le.1 (p (γ.stage 0 i))).2, (abs_le.1 (q (γ.stage 0 i))).1]
    refine ⟨g, isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
    have k (v) : pair s v (γ.emb <| g ·) = a / c * pair s v (γ.emb <| f ·) := by
      rw [pair_comm, pair_comm (w := v)]; exact e ((ofTuple v).along γ.emb.toRingHom) s
    filter_upwards [isNear_iff.1 n, (((γ.tendsto_pair s v f).const_mul a).sub ((γ.tendsto_pair s v g).const_mul c)).abs.eventually_le_const (u := ε / 2)
      (by simpa [k, ← mul_assoc, mul_div_cancel₀ _ cp.ne'])] with i p q
    have := p (v i); grind
  let θ (t) (v : Option J → F) := limUnder γ.filter (fun i => rdim R ((x i).solve t (γ.stage v i)) / w i) / c
  have close {s ε f} (n : γ.IsNear w x c f s (c * ε)) (v) : |pair s v f - θ s v| ≤ ε := by
    obtain ⟨d, m, l⟩ := (isCompact_closedBall (0 : ℝ) (c * ε)).ultrafilter_le_nhds'
      (γ.filter.map fun i => rdim R ((x i).solve s (γ.stage v i)) / w i - c * pair s (γ.stage v i) (γ.stage f i)) ((isNear_iff.1 n).mono fun i h => by simpa using h _)
    have := (Tendsto.add (x := γ.filter.1) (f := fun i => rdim R ((x i).solve s (γ.stage v i)) / w i - c * pair s (γ.stage v i) (γ.stage f i)) l
      ((γ.tendsto_pair_stage s v f).const_mul c)).limUnder_eq
    simp only [sub_add_cancel] at this
    simpa [θ, this, add_div, cp.ne', abs_div, abs_of_pos cp, div_le_iff₀' cp] using m
  obtain ⟨g, e⟩ := exists_type (θ := θ) fun s ε pos => (near s _ (mul_pos cp pos)).imp fun f n t l => close (n.mono l le_rfl)
  refine ⟨g, cp, fun s ε pos => isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt (half_pos pos) c
  obtain ⟨δ, dp, mod⟩ := exists_wild_modulus F s p
  obtain ⟨f, n⟩ := near s (min (ε / 2) (c * δ)) (by positivity)
  have k (v) : |pair s v (γ.emb <| f ·) - pair s v (γ.emb <| g ·)| ≤ η := by
    rw [pair_comm, pair_comm (w := v)]
    exact (mod f g (fun v => e s v ▸ close (n.mono le_rfl (min_le_right ..)) v) ((ofTuple v).along γ.emb.toRingHom)).trans (mul_le_of_le_one_right p.le (rdim_leftIdeal_le_one _))
  filter_upwards [isNear_iff.1 n, (((γ.tendsto_pair s v f).sub (γ.tendsto_pair s v g)).const_mul c).abs.eventually_le_const (u := ε / 2)
    (by grw [abs_mul, k, abs_of_pos cp]; exact lt)] with i p q
  have := p (v i); grind

end Germs
end GaussianVarieties
