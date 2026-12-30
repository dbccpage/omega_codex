import Gln.GaussianModel.RankTwo.Square.FunctionField.Sections

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {A B : Posn → L.Sub ι} {X : L.Sub ι} {φ : Posn → ℝ} {ε : ℝ}

macro "field_le" : tactic => `(tactic| with_reducible first
  | assumption | exact le_rfl | exact le_top | exact le_sup_left | exact le_sup_right | exact Above.le _)

theorem tendsto_add_cocompact (s : Posn) : Tendsto (· + s) (cocompact Posn) (cocompact Posn) := (Homeomorph.addRight s).map_cocompact.le

theorem IsRat.isFn (a : IsRat Θ P A) (l : Θ.field ≤ P := by field_le) : Q.IsFn P A := (HasSections.of_rat l a).isFn

namespace IsFn

theorem const (x : P X) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun _ => X := (IsRat.const x).isFn
theorem tr (x : Θ.field X) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => Θ.tr t X := (IsRat.tr x).isFn

theorem K (F : Q.Factor) (p : Profile φ) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => F.K (shift t φ) := by
  simpa only [F.tr_K p] using tr (Q := Q) (F.K_mem φ) l

theorem K_strip (F : Q.Factor) (ℓ) {h} (p : 0 ≤ h) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => F.K (strip t ℓ h) := by
  simpa using K F (profile_strip (ξ := 0) (ℓ := ℓ) p) l

theorem inf (a : Q.IsFn P A) (b : Q.IsFn P B) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => A t ⊓ B t :=
  ((a.hasSections l).inf (b.hasSections l)).isFn

theorem map (a : Q.IsFn P A) (f : Mat ι κ) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).map f := ((a.hasSections l).map f).isFn
theorem comap (a : Q.IsFn P A) (f : Mat κ ι) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).comap f := ((a.hasSections l).comap f).isFn
protected theorem perm (a : Q.IsFn P A) (g) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => perm g (A t) := ((a.hasSections l).perm g).isFn

theorem prod {B : Posn → L.Sub κ} (a : Q.IsFn P A) (b : Q.IsFn P B) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).prod (B t) :=
  (a.comap _).inf (b.comap _)

theorem sup (a : Q.IsFn P A) (b : Q.IsFn P B) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => A t ⊔ B t := by
  simpa only [Lin.Sub.sup_eq_map] using (a.prod b).map (.fst + .snd)

theorem finsetInf {β : Type*} {s : Finset β} {A : Posn → β → L.Sub ι} (h : ∀ a ∈ s, Q.IsFn P fun t => A t a) (l : Θ.field ≤ P := by field_le) :
    Q.IsFn P fun t => s.inf (A t) := by
  induction s using Finset.cons_induction with
  | empty => exact const (Class.top _)
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.inf_cons] using h.1.inf (ih h.2)

theorem finsetSup {β : Type*} {s : Finset β} {A : Posn → β → L.Sub ι} (h : ∀ a ∈ s, Q.IsFn P fun t => A t a) (l : Θ.field ≤ P := by field_le) :
    Q.IsFn P fun t => s.sup (A t) := by
  induction s using Finset.cons_induction with
  | empty => exact const (Class.bot _)
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons] using h.1.sup (ih h.2)

theorem inter {A : Posn → α → L.Sub ι} (h : ∀ a, Q.IsFn P fun t => A t a) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => Lin.Sub.inter (A t) :=
  finsetInf fun a _ => h a

theorem pi {A : Posn → α → L.Sub ι} (h : ∀ a, Q.IsFn P fun t => A t a) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => Lin.Sub.pi (A t) :=
  inter fun a => (h a).comap _

theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {A : Posn → ∀ a, L.Sub (ι a)} (h : ∀ a, Q.IsFn P fun t => A t a) (l : Θ.field ≤ P := by field_le) :
    Q.IsFn P fun t => Lin.Sub.sigma (A t) := inter fun a => (h a).comap _

theorem reindex (a : Q.IsFn P A) (e : ι ≃ κ) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).reindex e := a.comap _
theorem left (a : Q.IsFn P A) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).left κ := inter fun _ => a.comap _
theorem right (a : Q.IsFn P A) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).right κ := pi fun _ => a
theorem pow {A : Posn → L.Sub Unit} (a : Q.IsFn P A) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).pow κ := inter fun _ => a.comap _

theorem tens {B : Posn → L.Sub κ} (a : Q.IsFn P A) (b : Q.IsFn P B) (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => (A t).tens (B t) :=
  (a.left l).inf (b.right l)

theorem relImage {R : Posn → L.Sub (ι ⊕ κ)} (r : Q.IsFn P R) (a : Q.IsFn P A) (l : Θ.field ≤ P := by field_le) :
    Q.IsFn P fun t => (R t).relImage (A t) := ((a.comap _).inf r).map _

theorem relPreimage {R : Posn → L.Sub (κ ⊕ ι)} (r : Q.IsFn P R) (a : Q.IsFn P A) (l : Θ.field ≤ P := by field_le) :
    Q.IsFn P fun t => (R t).relPreimage (A t) := ((a.comap _).inf r).map _

theorem add_const (a : Q.IsFn P A) (s : Posn) : Q.IsFn P fun t => A (t + s) := by
  refine ⟨let ⟨S, c, o⟩ := a.sites; ⟨S, c, fun _ => o _⟩, fun ε e => ?_⟩
  obtain ⟨F, φ, U, u, p, m, l, o, h⟩ := a.near ε e
  exact ⟨F, shift s φ, U, u, p.shift s, by simpa, by simpa, fun _ => o _, by simpa [add_comm s] using (tendsto_add_cocompact s).eventually h⟩

theorem const_add (a : Q.IsFn P A) (s : Posn) : Q.IsFn P fun t => A (s + t) := by simpa only [add_comm] using a.add_const s
theorem sub_const (a : Q.IsFn P A) (s : Posn) : Q.IsFn P fun t => A (t - s) := by simpa only [sub_eq_add_neg] using a.add_const (-s)

theorem of_near (s : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t)) (h : ∀ ε > 0, ∃ B, Q.IsFn P B ∧ ∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ ε)
    (l : Θ.field ≤ P := by field_le) : Q.IsFn P A := (HasSections.of_near s fun ε e => (h ε e).imp fun _ => And.imp_left (·.hasSections l)).isFn

theorem congr (a : Q.IsFn P A) (e : A =ᶠ[cocompact Posn] B) (s : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (B t)) (l : Θ.field ≤ P := by field_le) :
    Q.IsFn P B := of_near s fun _ p => ⟨A, a, e.mono fun t e => by simp [e, p.le]⟩

theorem induction {M : ∀ {ι : Type} [Finite ι], (Posn → L.Sub ι) → Prop} (l : Θ.field ≤ P)
    (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → M fun _ => X) (tr : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Θ.field X → M fun t => Θ.tr t X)
    (inf : ∀ {ι : Type} [Finite ι] (A B : Posn → L.Sub ι), Q.IsFn P A → Q.IsFn P B → M A → M B → M fun t => A t ⊓ B t)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A), Q.IsFn P A → M A → M fun t => (A t).map f)
    (lim : ∀ A : Posn → L.Sub ι, Q.IsFn P A → (∀ ε > 0, ∃ B, Q.IsFn P B ∧ M B ∧ ∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ ε) → M A) (a : Q.IsFn P A) : M A := by
  refine lim A a fun ε e => (a.exists_rat e).imp fun R ⟨r, d⟩ => ⟨r.isFn, ?_, d⟩
  obtain ⟨_, _, X, Y, f, x, y, h⟩ := r
  exact funext h ▸ map f _ ((IsFn.const x).inf (.tr y)) (inf _ _ (.const x) (.tr y) (const X x) (tr Y y))

theorem toTop (a : Q.IsFn P A) : Q.IsFn ⊤ A := a.mono le_top

theorem genericExcess_eq {P'} (a : Q.IsFn P A) (b : Q.IsFn P' B) : genericExcess A B = grk (fun t => A t ⊔ B t) - grk B :=
  (((a.toTop.sup b.toTop).tendsto_rk.sub b.tendsto_rk).mono_left Posn.atTop_le_cocompact).limUnder_eq

theorem tendsto_excess₂ {P'} (a : Q.IsFn P A) (b : Q.IsFn P' B) : Tendsto (fun t => exc (A t) (B t)) (cocompact Posn) (𝓝 (genericExcess A B)) :=
  a.genericExcess_eq b ▸ (a.toTop.sup b.toTop).tendsto_rk.sub b.tendsto_rk

theorem tendsto_dist {P'} (a : Q.IsFn P A) (b : Q.IsFn P' B) : Tendsto (fun t => dist (A t) (B t)) (cocompact Posn) (𝓝 (genericExcess A B + genericExcess B A)) :=
  (a.tendsto_excess₂ b).add (b.tendsto_excess₂ a)

theorem tendsto_jets (a : Q.IsFn P A) (F : Q.Factor) (p : Profile φ) (U : L.Sub ι) : Tendsto (fun t => F.jets (shift t φ) U (A t)) (cocompact Posn)
    (𝓝 (F.width * genericExcess (fun _ => U) (fun t => A t ⊔ (F.K (shift t φ)).pow ι) / mass φ)) := by
  simp only [Factor.jets, mass_shift]
  exact (((const (Q := Q) (P := ⊤) trivial).tendsto_excess₂ (a.toTop.sup (K F p).pow)).const_mul _).div_const _

theorem uniform (a : Q.IsFn P A) (e : 0 < ε) : ∃ δ > 0, ∀ᶠ t in cocompact Posn, ∀ s, ‖s - t‖ ≤ δ → dist (A s) (A t) ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨R, ⟨_, _, X, Y, f, -, y, h⟩, near⟩ := a.exists_rat p
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 (Θ.uniformContinuous_tr y) _ p
  simp only [← Metric.cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at near ⊢
  obtain ⟨r, -, near⟩ := near
  refine ⟨δ / 2, half_pos d, r + δ, trivial, fun t (l : r + δ ≤ ‖t‖) s k => ?_⟩
  have m : dist (R s) (R t) ≤ ε / 3 := by
    rw [h, h]; exact (dist_map_le ..).trans ((dist_inf_inf ..).trans (by simpa using (u ((dist_eq_norm s t).trans_lt (k.trans_lt (half_lt_self d)))).le))
  linarith [dist_triangle4_right (A s) (A t) (R s) (R t), @near t (show r ≤ ‖t‖ by linarith),
    @near s (show r ≤ ‖s‖ by linarith [norm_sub_norm_le t s, norm_sub_rev s t])]

end IsFn

macro "is_fn" : tactic => `(tactic| repeat' with_reducible first
  | assumption
  | (show (_ : SubField _) ≤ _; field_le)
  | (apply IsFn₂.toIsFn; solve_by_elim (maxDepth := 2) (exfalso := false))
  | (apply IsFn₂.mem; solve_by_elim (maxDepth := 2) (exfalso := false))
  | refine IsFn₂.mk ?_ fun _ => ?_
  | apply IsFn.const (l := ?_) | apply IsFn.tr (l := ?_) | apply IsFn.K (l := ?_) | apply IsFn.K_strip (l := ?_)
  | apply IsFn.inf (l := ?_) | apply IsFn.sup (l := ?_) | apply IsFn.map (l := ?_) | apply IsFn.comap (l := ?_) | apply IsFn.perm (l := ?_)
  | apply IsFn.prod (l := ?_) | apply IsFn.reindex (l := ?_) | apply IsFn.left (l := ?_) | apply IsFn.right (l := ?_) | apply IsFn.pow (l := ?_)
  | apply IsFn.tens (l := ?_) | apply IsFn.relImage (l := ?_) | apply IsFn.relPreimage (l := ?_)
  | refine IsFn.pi (fun _ => ?_) ?_ | refine IsFn.sigma (fun _ => ?_) ?_ | refine IsFn.inter (fun _ => ?_) ?_
  | refine IsFn.finsetInf (fun _ _ => ?_) ?_ | refine IsFn.finsetSup (fun _ _ => ?_) ?_
  | (apply IsFn.mono; (first | solve_by_elim (maxDepth := 2) (exfalso := false) |
      (apply IsFn₂.toIsFn; solve_by_elim (maxDepth := 2) (exfalso := false))); field_le)
  | exact SubField.top_apply | exact Class.top _ | exact Class.bot _ | exact Factor.K_mem .. | exact Factor.T_mem ..
  | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left
  | apply Class.right | apply Class.pow | apply Class.tens | apply Class.relImage | apply Class.relPreimage | apply SubField.perm_mem | apply Integers.Theta.tr_mem
  | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro)
  | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)
  | (apply SubField.mono (F := Integers.Theta.field _) ?_ ?_ <;> first | field_le | exact Factor.K_mem .. | exact Factor.T_mem .. | (apply Integers.Theta.neutral_mem; assumption)))

namespace IsFn₂

theorem const (x : Θ.field X) : Q.IsFn₂ fun _ => X := by is_fn
theorem tr (x : Θ.field X) : Q.IsFn₂ fun t => Θ.tr t X := by is_fn
theorem K (F : Q.Factor) (p : Profile φ) : Q.IsFn₂ fun t => F.K (shift t φ) := by is_fn
theorem inf (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) : Q.IsFn₂ fun t => A t ⊓ B t := by is_fn
theorem sup (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) : Q.IsFn₂ fun t => A t ⊔ B t := by is_fn
theorem map (a : Q.IsFn₂ A) (f : Mat ι κ) : Q.IsFn₂ fun t => (A t).map f := by is_fn
theorem comap (a : Q.IsFn₂ A) (f : Mat κ ι) : Q.IsFn₂ fun t => (A t).comap f := by is_fn
protected theorem perm (a : Q.IsFn₂ A) (g) : Q.IsFn₂ fun t => perm g (A t) := by is_fn
theorem prod {B : Posn → L.Sub κ} (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) : Q.IsFn₂ fun t => (A t).prod (B t) := by is_fn
theorem tens {B : Posn → L.Sub κ} (a : Q.IsFn₂ A) (b : Q.IsFn₂ B) : Q.IsFn₂ fun t => (A t).tens (B t) := by is_fn
theorem pow {A : Posn → L.Sub Unit} (a : Q.IsFn₂ A) : Q.IsFn₂ fun t => (A t).pow κ := by is_fn
theorem pi {A : α → Posn → L.Sub ι} (h : ∀ a, Q.IsFn₂ (A a)) : Q.IsFn₂ fun t => Lin.Sub.pi fun a => A a t := by is_fn
theorem add_const (a : Q.IsFn₂ A) (s : Posn) : Q.IsFn₂ fun t => A (t + s) := ⟨a.toIsFn.add_const s, fun _ => a.mem _⟩

end IsFn₂

theorem IsRat.isFn₂ (a : IsRat Θ Θ.field A) : Q.IsFn₂ A := by
  obtain ⟨_, _, X, Y, f, x, y, h⟩ := a
  rw [funext h]; is_fn

example (F : Q.Factor) (l : Θ.field ≤ P) (a : Q.IsFn₂ A) (b : Q.IsFn P B) (n : Neutral X) (p : Profile φ) (g : α → Equiv.Perm Site) :
    Q.IsFn P fun t => Lin.Sub.pi fun i => perm (g i) (A t ⊔ (F.K (shift t φ) ⊓ F.T 1).pow ι) ⊓ B t ⊔ X := by is_fn

example (F : Q.Factor) (a : Q.IsFn₂ A) (b : Q.IsFn P B) : Q.IsFn ⊤ fun t => A t ⊓ (F.T 1).pow ι ⊓ B t ⊔ X := by is_fn

end RankTwoForms.Square
