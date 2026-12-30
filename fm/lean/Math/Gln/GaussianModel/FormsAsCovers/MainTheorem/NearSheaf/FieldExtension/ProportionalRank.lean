import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.HallQuotient
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.UniformRanks

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory RamanujanBound GaussianFoundations.Laurent Function QuaternionForms
open GaussianFoundations (Site)
open Grand.Lift (Carrier Values Stable lies_range)
open FormsAsCovers.Near.Lift (Carry exists_card exists_joint exists_glue₂)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Cardinal

def used : Set Site := (Set.range (odd.trans odd))ᶜ

variable {K R S A : Type} [OpField K] [Ring R] [BigLength R] [Ring S] [BigLength S]

structure Corner (M M' : Carrier K R) (t : ℝ) where
  m : K →+* K
  lies (a) : Lies usedᶜ (m a)
  u : K
  norm : ‖u‖ = t
  i : M'.V →ₗ[R] M.V
  p : M.V →ₗ[R] M'.V
  p_i (v) : p (i v) = v
  i_p (v) : i (p v) = M.φ (m u) v
  comm {x} : Lies used x → ∀ v, i (M'.φ x v) = M.φ x (i v)

theorem exists_corner (M : Carrier K R) {t : ℝ} (p : 0 ≤ t) (l : t ≤ 1) : ∃ M' : Carrier K R, moduleLength R M'.V = .ofReal t * moduleLength R M.V ∧ Nonempty (Corner M M' t) := by
  classical
  obtain ⟨j, out⟩ : ∃ j : Site ↪ Site, ∀ t, j t ∉ used := ⟨odd.trans odd, fun t n => n ⟨t, rfl⟩⟩
  obtain ⟨w, e⟩ : ∃ w : Site ↪ Site, ∀ t, w t = if t ∈ used then t else j (even t) :=
    ⟨⟨fun t => if t ∈ used then t else j (even t), fun a b => by
      dsimp only; have := out (even a); have := out (even b); split_ifs <;> grind [Embedding.apply_eq_iff_eq]⟩, fun _ => rfl⟩
  obtain ⟨u, idem, rfl⟩ := exists_idempotent K p l
  let m : K →+* K := moveHom (odd.trans j)
  have comm x : Commute (M.φ (m u)) (M.φ (moveHom w x)) := ((lies_range ..).apart (lies_range ..) (Set.disjoint_range_iff.2 fun a b => by
    rw [e]; split_ifs with n
    exacts [fun e => out _ (e ▸ n), fun e => Grand.Lift.even_not_odd b ⟨a, j.injective e⟩])).commute.map M.φ
  let W : Carrier K R := ⟨M.V, M.φ.comp (moveHom w), M.fin⟩
  exact ⟨W.sub (X := (M.φ (m u)).range) (by rintro _ ⟨x, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, congr($(comm x) v)⟩),
    by simpa using! Grand.Lift.gauge_range (Grand.ParametrisedFamilies.gauge R) (by simpa using M.fin) (M.φ.comp m) u,
    ⟨m, fun _ => (lies_range ..).mono (Set.range_subset_iff.2 fun _ => out _), u, rfl, Submodule.subtype _, (M.φ (m u)).rangeRestrict,
      fun v => Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff ((IsIdempotentElem.map idem m).map M.φ)).1 v.2), fun _ => rfl,
      fun o v => congr(M.φ $(move_eq_self w o fun t n => (e t).trans (ite_eq_left n)) v.1)⟩⟩

variable {M M' : Carrier K R} {t : ℝ}

noncomputable def Corner.carry (C : Corner M M' t) (c : Carry R S) (k) {W : Carrier K S} (e : c.obj M'.V ≃ₗ[S] W.V) (h : ∀ x v, e (c.up (M'.φ x) v) = W.φ x (e v)) :
    Corner (c.carrier M k) W t :=
  ⟨C.m, C.lies, C.u, C.norm, c.up C.i ∘ₗ e.symm, e ∘ₗ c.up C.p, fun v => by simp [c.up_up, LinearMap.ext (f := C.p ∘ₗ C.i) (g := .id) C.p_i],
    fun v => by simp [c.up_up, LinearMap.ext (f := C.i ∘ₗ C.p) C.i_p]; rfl, fun {x} o => e.surjective.forall.2 fun v => by
      change c.up C.i (e.symm _) = c.up (M.φ x) (c.up C.i (e.symm _))
      simp [← h, c.up_up, LinearMap.ext (f := C.i ∘ₗ M'.φ x) (g := M.φ x ∘ₗ C.i) (C.comm o)]⟩

theorem Corner.ofEquiv (e : M'.V ≃ₗ[R] M.V) (h : ∀ x v, e (M'.φ x v) = M.φ x (e v)) : Nonempty (Corner M M' 1) :=
  ⟨moveHom (odd.trans odd), fun _ => (lies_range ..).mono (compl_compl _).ge, 1, norm_one, e, e.symm, by simp, by simp [-moveHom_apply], fun _ => h _⟩

abbrev carrier (W : Values) (ψ : K →+* W.End) : Carrier K W.R := ⟨W.V, ψ, W.fin⟩

theorem Grows.stable {W : Values} (g : Grows W) {ψ : K →+* W.End} {X} (h : Stable (.range ψ) X) : Stable (.range (g.op.comp ψ)) (g.sub X) :=
  Set.forall_mem_range.2 fun x => (OrderHomClass.mono g.sub (show X ≤ X.comap (ψ x) from h _ ⟨x, rfl⟩)).trans (g.comap ..).ge

variable (f : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Carrier K R → A → ℝ)

def Gives [Algebra ℚ R] (ρ : A → ℝ) (M : Carrier K R) : Prop := ∀ a, f R M a = (moduleLength R M.V).toReal * ρ a

def Occurs (ρ : A → ℝ) : Prop := ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (M : Carrier K R), 0 < (moduleLength R M.V).toReal ∧ Gives f ρ M

variable {f} [Algebra ℚ K] (h : ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {M M' : Carrier K R} {t}, Corner M M' t → ∀ a, f R M' a = t * f R M a)
include h

theorem exists_proportional [Algebra ℚ R] {I : Type} (M : I → Carrier K R) (κ : Cardinal.{0}) : ∃ ρ, Occurs f ρ ∧
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (c : Carry R S), (∀ (M : Type) [AddCommGroup M] [Module R M], #M ≤ κ → moduleLength R M ≠ ⊤ → c.Keeps M) ∧
      ∀ i, ∃ k, Gives f ρ (c.carrier (M i) k) := by
  obtain ⟨W, φ, -⟩ := Grand.Lift.exists_values K
  let M₀ := carrier W φ
  obtain ⟨l, hl, pos⟩ : ∃ l, (moduleLength W.R W.V).toReal = l ∧ 0 < l := ⟨_, rfl, W.pos⟩
  let n i := (moduleLength R (M i).V).toReal
  have n0 i : 0 ≤ n i := ENNReal.toReal_nonneg
  choose P p C using fun i => exists_corner (M i) (t := l / (l + n i)) (by have := n0 i; positivity) (div_le_one_of_le₀ (by simpa using n0 i) (by linarith [n0 i]))
  choose Q q C₀ using fun i => exists_corner M₀ (t := n i / (l + n i)) (by have := n0 i; positivity) (div_le_one_of_le₀ (by simpa using pos.le) (by linarith [n0 i]))
  obtain ⟨⟨μ, le⟩, μ', le'⟩ := And.intro (exists_card fun i => (M i).V) (exists_card fun i => (Q i).V)
  obtain ⟨S, _, _, _, c, d, k, k₀, glue⟩ := exists_glue₂ P Q (fun i => by
    rw [p, q, ← ENNReal.ofReal_toReal (M i).fin, ← ENNReal.ofReal_toReal M₀.fin, ← ENNReal.ofReal_mul' (n0 i), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact congrArg _ (by rw [hl]; ring)) (κ ⊔ (μ ⊔ (μ' ⊔ #W.V)))
  have w := k₀ M₀.V (by simp [M₀]) M₀.fin
  have keeps (i) := k _ ((le i).trans (by simp)) (M i).fin
  refine ⟨fun a => f S (d.carrier M₀ w) a / l, ⟨S, _, ‹_›, ‹_›, d.carrier M₀ w, ?_⟩, S, _, ‹_›, ‹_›, c, fun M _ _ l => k M (l.trans le_sup_left), fun i => ⟨keeps i, fun a => ?_⟩⟩
  · rw [Gives, show moduleLength S (d.carrier M₀ w).V = _ from w, hl]; exact ⟨pos, fun _ => (mul_div_cancel₀ _ pos.ne').symm⟩
  obtain ⟨e, comm⟩ := glue i
  let V := d.carrier (Q i) (k₀ _ ((le' i).trans (by simp)) (Q i).fin)
  have := (h ((C i).some.carry c (keeps i) (W := V) e comm) a).symm.trans (h ((C₀ i).some.carry d w (W := V) (.refl ..) fun _ _ => rfl) a)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj' (by linarith [n0 i])] at this
  rw [show moduleLength S _ = _ from keeps i, ← mul_div_assoc, ← this, mul_div_cancel_left₀ _ pos.ne']

theorem exists_gives : ∃ ρ, Occurs f ρ ∧ ∀ (W : Values) (ψ : K →+* W.End), ∃ g : Grows W, Gives f ρ (carrier g.next (g.op.comp ψ)) ∧ ∀ X (s : Stable (.range ψ) X),
    Gives f ρ ((carrier g.next (g.op.comp ψ)).sub (g.stable s)) ∧ Gives f ρ ((carrier g.next (g.op.comp ψ)).quot (g.stable s)) := by
  by_contra bad
  simp only [not_exists, not_and (a := Occurs f _), not_forall] at bad
  choose W ψ bad using fun ρ : Subtype _ => bad ρ.1 ρ.2
  let I (ρ) := Option (Subtype (Stable (.range (ψ ρ))) ⊕ Subtype (Stable (.range (ψ ρ))))
  let M (ρ) (i : I ρ) : Carrier K (W ρ).R :=
    i.elim (carrier _ (ψ ρ)) (Sum.elim ((carrier _ (ψ ρ)).sub ·.2) ((carrier _ (ψ ρ)).quot ·.2))
  obtain ⟨⟨κ, le⟩, κ', le'⟩ := And.intro (exists_card fun p : Sigma I => (M p.1 p.2).V) (exists_card fun p : Σ ρ, (W ρ).Sub => p.2)
  obtain ⟨T, _, _, _, joint⟩ := exists_joint (W · |>.R) (κ ⊔ κ')
  choose c keeps using joint
  have k ρ i := keeps ρ (M ρ i).V ((le ⟨ρ, i⟩).trans le_sup_left) (M ρ i).fin
  obtain ⟨μ, le⟩ := exists_card fun p : Σ ρ, (W ρ).Sub => (c p.1).obj p.2
  obtain ⟨ρ, good, S, _, _, _, d, keeps', rk⟩ := exists_proportional (f := f) h (fun p : Sigma I => (c p.1).carrier _ (k p.1 p.2)) μ
  obtain ⟨ρ, rfl⟩ : ∃ x : Subtype (Occurs f), x.1 = ρ := ⟨⟨ρ, good⟩, rfl⟩
  let e := (c ρ).comp d
  let B : Along (Part.obj (W := W ρ) Empty.elim) S := ⟨fun i => .of S (e.obj (Part.obj _ i)), fun _ _ => e.up, fun _ => LinearMap.ext e.up_id,
    fun _ _ _ f g => LinearMap.ext (e.up_up f g), fun _ _ _ _ _ x => (e.up_exact (LinearMap.exact_iff.2 x)).linearMap_ker_eq⟩
  let g := B.grows fun X =>
    have k := keeps ρ X ((le' ⟨ρ, X⟩).trans le_sup_right) ((W ρ).fin_sub X)
    (moduleLength_congr (LinearEquiv.ofInjective _ (e.injective X.injective_subtype))).symm.trans ((keeps' _ (le ⟨ρ, X⟩) (k.trans_ne ((W ρ).fin_sub X))).trans k)
  have same (i) {N : Carrier K S} (u : e.obj (M ρ i).V ≃ₗ[S] N.V) (comm : ∀ x v, u (e.up ((M ρ i).φ x) v) = N.φ x (u v)) : Gives f ρ N := fun a => by
    obtain ⟨k', x⟩ := rk ⟨ρ, i⟩
    rw [← moduleLength_congr u, ← one_mul (f S N a), ← h (Corner.ofEquiv (M' := d.carrier _ k') u comm).some]; exact x a
  refine bad ρ g ⟨same none (.refl ..) fun _ _ => rfl, fun X s => ⟨same (some (.inl ⟨X, s⟩))
    ((LinearEquiv.ofInjective _ (e.injective X.injective_subtype)).trans (.ofEq _ _ (B.range_sub X))) fun x v => Subtype.ext ?_, ?_⟩⟩
  · exact (e.up_up _ X.subtype v).trans (e.up_up X.subtype (ψ ρ x) v).symm
  have onto := e.surjective X.mkQ_surjective
  let u := (e.up X.mkQ).quotKerEquivOfSurjective onto
  refine same (some (.inr ⟨X, s⟩)) u.symm fun x => onto.forall.2 fun v => ?_
  have eq (v) : u.symm (e.up X.mkQ v) = Submodule.Quotient.mk v := u.symm_apply_eq.2 rfl
  exact (congrArg u.symm ((e.up_up X.mkQ _ v).trans (e.up_up (ψ ρ x) X.mkQ v).symm)).trans ((eq _).trans (congrArg (((carrier g.next (g.op.comp (ψ ρ))).quot (g.stable s)).φ x) (eq v)).symm)

end FormsAsCovers.Summit.Near.Copy
