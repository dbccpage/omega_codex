import Gln.GaussianModel.Varieties.Fibre.Composite.IntersectionNumbers
import Gln.GaussianModel.Varieties.CycleClasses.Symmetries

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology RamanujanBound Finset Contract Function GaussianCohomology GaussianFoundations.Laurent

variable {A F R α β κ J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  [Fintype α] [Fintype β] [Fintype κ] {S S' T U : Blocks} {Z : Variety A} [e : Embedded Z T] [Jets.Base Z] {tw : ℕ → ℤ} {c n d d' : ℕ} {l : Filter J}
  (X X' C : Variety Qbar) [Embedded X S] [Embedded X' S'] [e' : Embedded C T] (B : Chain Z 1 tw c) {ψ : Problem (S.prod T) F α} {φ : Problem (T.prod S') F β}

theorem Exhausts.comp {V V'} (h : Exhausts l V ψ) (k : Exhausts l V' φ) : Exhausts l (fun j => B.comp d d' (V j) (V' j)) (B.comp d d' ψ φ) :=
  (((h.image2 _).union (k.image2 _)).union (.const (Set.finite_range _))).bind fun _ => (finite_toSet _).image _

omit [Fintype α] in
theorem Exhausts.reindex {V} {W : Problem U F α} (h : Exhausts l V W) (σ : S.Iso U) : Exhausts l (fun j => Problem.reindex σ (V j)) (W.reindex σ) := h.image _

omit [Fintype α] [Fintype β] in
theorem Exhausts.relabel {V} {W : Problem U F α} (h : Exhausts l V W) (q : β ≃ α) : Exhausts l (fun j => Problem.relabel q (V j)) (W.relabel q) := h.image _

omit [Fintype α] in
theorem image_sliced {I : Type} (f : J → I) (θ : F →ₐ[Qbar] F) (W : Set ((J × (α → F)) × Set (κ → Qbar))) :
    Prod.map f (θ ∘ ·) '' sliced W = sliced ((fun c => ((f c.1.1, θ ∘ c.1.2), c.2)) '' W) := by
  simp only [sliced, Set.image_iUnion₂, Set.biUnion_image, Set.image_image, Prod.map, comp_def, map_smul]

theorem map_comp (θ : F →ₐ[Qbar] F) : (B.comp d d' ψ φ).map θ = B.comp d d' (ψ.map θ) (φ.map θ) := (image_sliced id θ _).trans <| congrArg sliced <| by
  simp only [Problem.map, Set.image_union, Set.image_image2, Set.image2_image_left, ← Set.range_comp, comp_def, apply_ite θ, map_zero, id]
  congr! 5; ext; simp [Pi.single_apply]

variable (S S' U) in
def assoc : (S.prod (S'.prod U)).Iso ((S.prod S').prod U) := ⟨(Equiv.sumAssoc ..).symm, by rintro (_ | _ | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩

variable (α β κ J) in
def shuffle : (α × β × κ) × J ≃ ((α × β) × J) × κ := ⟨fun p => (((p.1.1, p.1.2.1), p.2), p.1.2.2), fun p => ((p.1.1.1, p.1.1.2, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩

section
variable {X} {θ : F →ₗ[Qbar] R}

theorem comb_left (f : α → F) (b) {_ : ∀ p : α × β, Decidable (p.2 = b)} (s : Row R (α × β) S) : comb θ (fun p => if p.2 = b then f p.1 else 0) s = comb θ f (s ⟨·, b⟩) := by
  classical simp [comb, Fintype.sum_prod_type, apply_ite θ, TensorProduct.ite_tmul]

theorem comb_right (f : β → F) (a) {_ : ∀ p : α × β, Decidable (p.1 = a)} (s : Row R (α × β) S) : comb θ (fun p => if p.1 = a then f p.2 else 0) s = comb θ f (s ⟨a, ·⟩) := by
  classical simp [comb, Fintype.sum_prod_type, apply_ite θ, TensorProduct.ite_tmul]

theorem holds_outer {I} {W : Problem S' F α} {W' : Problem U F β} {s : Row R _ S} : HoldsIn (Y := X) θ I (W.outer W') s ↔
    (∀ b, HoldsIn θ (I <| .inl U ·) W (s ⟨·, b⟩)) ∧ ∀ a, HoldsIn θ (I <| .inr S' ·) W' (s ⟨a, ·⟩) := by
  simp only [HoldsIn, Problem.outer, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2, Set.mem_univ, true_imp_iff, comb_left, comb_right]
  apply and_congr <;> exact ⟨fun h b c m => h c m b, fun h c m b => h b c m⟩

theorem holds_reindex {I} {W : Problem U F α} {σ : S'.Iso U} {s : Row R _ S} : HoldsIn (Y := X) θ I (W.reindex σ) s ↔ HoldsIn θ (I <| σ.mark ·) W s := Set.forall_mem_image

theorem holds_relabel {I} {W : Problem U F α} {q : β ≃ α} {s : Row R _ S} : HoldsIn (Y := X) θ I (W.relabel q) s ↔ HoldsIn θ I W (s <| q.symm ·) :=
  Set.forall_mem_image.trans (by simp only [HoldsIn, comb, ← Equiv.sum_comp q, q.symm_apply_apply]; rfl)

theorem holds_comp {Y} [Embedded Y U] (one : θ 1 = 1) {I} {s : Row R _ U} : HoldsIn (Y := Y) θ I (B.comp d d' ψ φ) s ↔
    ((∀ c ∈ ψ, ∀ b l (k : B.Middle d d' → _), (∀ v q, (k ⟨v, ·, q⟩) ∈ annihilatingForms₃ Z (c.1 <| .inr ·) d) → ∑ r, k r • val Y l (comb θ c.2 fun a => s ((a, b), r)) ∈ I (.inl S' (c.1 <| .inl ·))) ∧
      ∀ c ∈ φ, ∀ a l (k : B.Middle d d' → _), (∀ v p, (k ⟨v, p, ·⟩) ∈ annihilatingForms₃ Z (c.1 <| .inl ·) d') → ∑ r, k r • val Y l (comb θ c.2 fun b => s ((a, b), r)) ∈ I (.inr S (c.1 <| .inr ·))) ∧
      ∀ p l, ∀ k ∈ B.equations d d', ∑ r, k r • val Y l (s (p, r)) ∈ I .zero := by
  have {_ : DecidableEq (α × β)} (a) (x : Row R (α × β) U) : comb θ (Pi.single a 1) x = x a := by
    simp [comb, Pi.single_apply, apply_ite θ, TensorProduct.ite_tmul, one, ← Algebra.TensorProduct.one_def]
  simp only [Chain.comp, holds_sliced, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2, Set.forall_mem_range, Set.mem_univ, true_imp_iff, comb_left, comb_right, this]; rfl

end

set_option maxHeartbeats 800000 in
variable (R d d') in
theorem through_outer (Y) [Embedded Y U] (ψ : Problem (S.prod T) F α) (φ : Problem (T.prod S') F β) (W : Problem U F κ) :
    Through R X (X'.prod Y) C B (ψ.outer ((φ.outer W).reindex (assoc ..))) ((((B.comp d d' ψ φ).outer W).reindex (assoc ..)).relabel (shuffle ..)) := fun θ one u s pos => by
  refine .trans ?_ (through_comp R d d' X (X'.prod Y) C B _ _ θ one u s pos)
  unfold Holds; generalize (fun m : (S.prod (S'.prod U)).Mark => (m.ideal u).map (Embedded.reduce (X := X.prod (X'.prod Y)))) = I
  rw [holds_relabel, holds_reindex, holds_outer]
  simp only [holds_comp B one, Problem.reindex, Set.forall_mem_image, Problem.outer, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2, Set.mem_univ, true_imp_iff,
    Prod.map_snd, id, comb_left, comb_right]
  have E {x m m'} (h : x ∈ I m) (k : m = m' := by funext i; rcases i with _ | _ | _ <;> rfl) : x ∈ I m' := k ▸ h
  refine ⟨fun ⟨⟨⟨x, y⟩, z⟩, w⟩ => ⟨⟨fun c m b l k o => E (x b.2 c m b.1 l k o), fun c m b a l k o => E (y b c m a l k o),
    fun c m b a l k _ => sum_mem fun r _ => Submodule.smul_of_tower_mem _ _ (E (w ((a, b), r) c m l))⟩, fun p l k o => E (z p.2.2 (p.1, p.2.1) l k o)⟩,
    fun ⟨⟨x, y, w⟩, z⟩ => ⟨⟨⟨fun t c m b l k o => E (x c m (b, t) l k o), fun t c m a l k o => E (y c m t a l k o)⟩, fun t p l k o => E (z (p.1, p.2, t) l k o)⟩, fun p c m l => ?_⟩⟩
  have := w c m p.1.2 p.1.1 l (Pi.single p.2 1) fun v q => (mem_killers (C := C) (m := .zero)).2
    ⟨∑ t, Pi.single (M := fun _ => Qbar) p.2 1 (v, q, t) • extendForm C (Jets.coord (basis Z 1 d') t), by simp [mark_zero C (u := 1)], by simp [Jets.coord_self]⟩
  rw [Fintype.sum_single_smul, one_smul] at this; exact E this

variable (γ : Germs F R) (fixed : ∀ k, T.moving k = false)
include fixed

variable (S S') in
theorem exists_isCycle_comp : ∃ N : ℝ, ∀ {α β : Type} [Fintype α] [Fintype β] {ψ : Problem (S.prod T) F α} {φ : Problem (T.prod S') F β} {a₀} {d d' : ℕ},
    (∀ a ≥ join T a₀ (d - N) (d' - N), γ.defect (ψ.outer φ) a = 0) → γ.IsCycle (B.comp d d' ψ φ) := by
  obtain ⟨N, h⟩ := exists_tendsto_flaw_of_join (S.var Qbar) (S'.var Qbar) (T.var Qbar) B γ fixed
  refine ⟨N, fun {α β _ _ ψ φ a₀ d d'} z => (eventually_ge_atTop (a₀ · + N)).mono fun a l => ?_⟩
  have x := exhausts ψ (tendsto_fst (g := atTop (α := Finset φ))); have y := exhausts φ (tendsto_snd (f := atTop (α := Finset ψ)))
  refine limit_flaw_one_eq_defect.symm.trans (tendsto_nhds_unique ((x.comp B y).tendsto (tame_flaw_of_pos (s := 1) (fun _ => one_pos) a))
    (h (s := 1) (fun _ => one_pos) (fun j => ⟨through_comp R d d' _ _ _ B _ _, (x.outer y).1 j, (x.comp B y).1 j⟩) fun b o => ?_))
  rw [show join T (1 : (S.prod S').ι → ℕ) 1 1 = 1 by ext ((_ | _) | _ | _) <;> rfl, ← z b fun k => le_trans ?_ (o k), ← limit_flaw_one_eq_defect]
  · exact (x.outer y).tendsto (tame_flaw_of_pos (fun _ => one_pos) b)
  rcases k with (k | k) | k | k <;> first | exact le_rfl | exact le_sub_iff_add_le.2 (l _)

theorem eventually_isCycle (h : γ.IsCycle (ψ.outer φ)) : ∀ᶠ d : ℕ × ℕ in atTop, γ.IsCycle (B.comp d.1 d.2 ψ φ) := by
  obtain ⟨⟨N, k⟩, a, h⟩ := And.intro (exists_isCycle_comp S S' B γ fixed) h.exists_nat
  have := tendsto_natCast_atTop_atTop.eventually_ge_atTop (a + N)
  refine prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ (this.prod_mk this).mono fun d l => k (a₀ := fun _ => a) fun b o => h b fun k => le_trans ?_ (o k)
  rcases k with (k | k) | k | k
  exacts [le_rfl, le_sub_iff_add_le.2 l.1, le_sub_iff_add_le.2 l.2, le_rfl]

variable [IsHard (lin R)] [AlgClosed R]

theorem chi_through {P : Subbundle (X.prod X') 1 n} {y b} (h : P.Has γ y) (lim : γ.LimCl (fun _ => chainClass R C B) b) [l.NeBot] {V V' W'} {W : Problem _ F (α × B.Middle d d')}
    (v : Exhausts l V' V) (w : Exhausts l W' W) (t : ∀ j, Through R X X' C B (V' j) (W' j)) (cyc : γ.IsCycle W) {a₀} {N : ℝ} (big : (((Four S S' T).width + 2) * (n + c + 2) : ℕ) ≤ N)
    (z : ∀ a ≥ join T a₀ (d - N) (d' - N), γ.defect V a = 0) : ∀ᶠ a in atTop, Λ.chi (Λ.line _ γ ((S.prod S').round a) * y * γ.cl _ W) =
      Λ.chi (Λ.pull (ends X X' C) (Λ.line _ γ ((S.prod S').round a) * y) * Λ.pull (mid X X' C) (Λ.line _ γ ((T.prod T).round (Sum.elim (fun _ => d) fun _ => d')) * b) * γ.cl _ V) := by
  obtain ⟨Q, has, eq⟩ := exists_subbundle X X' C B γ fixed h lim
  obtain ⟨a₁, reg⟩ := eventually_atTop.1 cyc
  filter_upwards [eventually_ge_atTop (a₀ · + N), eventually_ge_atTop (a₁ · + (((S.prod S').width + 2) * (n + 2) : ℕ))] with a p q
  have k {S : Blocks} (a : S.ι → ℝ) (r : ℕ) : above 1 (a · - r) r = a := funext fun _ => by simp [above]
  rw [← h.dim_above (fun _ => one_pos) cyc (fun d => limit_flaw_one_eq_defect.trans (reg _ fun k => le_add_of_le_of_nonneg (le_sub_iff_add_le.2 (q k)) d.cast_nonneg)) (k ..),
    show P.dim γ a W = Q.dim γ (join T a d d') V from tendsto_nhds_unique (w.tendsto ((P.exists_tame a).choose_spec _))
      ((v.tendsto ((Q.exists_tame _).choose_spec _)).congr fun j => (eq a (t j) (v.1 j) (w.1 j)).symm),
    has.dim_above (fun _ => one_pos) (eventually_atTop.2 ⟨_, z⟩) (fun d => limit_flaw_one_eq_defect.trans (z _ fun k => le_add_of_le_of_nonneg (le_trans ?_ (sub_le_sub_left big _)) d.cast_nonneg)) (k ..)]
  · rw [(γ.limCl_line (four X X' C) (join T a d d')).unique (((γ.limCl_line _ a).pull (ends X X' C)).mul
      ((γ.limCl_line _ (Sum.elim (fun _ => (d : ℝ)) fun _ => d')).pull (mid X X' C))) fun i => ?_, map_mul (Λ.pull _), map_mul (Λ.pull _), mul_mul_mul_comm]
    simp only [ClassSpace.pull_twist, ClassSpace.pull_one, ← ClassSpace.twist_eq_mul, ClassSpace.twist_twist]
    have (a : X.G) (b c : C.G) (d : X'.G) : ((a, b), c, d) = ((a, 0), 0) + (0, 0, d) + (((0, b), 0) + (0, c, 0)) := by simp
    exact congrArg (ClassSpace.twist · 1) (this ..)
  rcases k with (k | k) | k | k <;> first | exact le_rfl | exact le_sub_iff_add_le.2 (p _)

end GaussianVarieties.Fibre.Generic
