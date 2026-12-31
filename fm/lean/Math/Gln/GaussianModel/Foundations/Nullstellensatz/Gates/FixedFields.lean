import Gln.GaussianModel.Foundations.Nullstellensatz.Gates.Traces
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.Foundations.Existence.Constants.Field
import Gln.GaussianModel.Foundations.Existence.Constants.PackingsAndExchanges
import Gln.GaussianModel.Foundations.Existence.RationalFamilies.Embeddings

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Galois Existence Existence.Model

variable {R N N' : Type} [Field R] [Hermitian N] [Hermitian N'] {S T : Set Site} {a b : Big R} {P P' H : Subgroup (Big R)} {φ φ' : Big R → ℂ}
  {u : Big R → N} {u' : Big R → N'} {g : Perm Site}

theorem Within.inter {γ : Aut R} (h : Within S γ) (k : Within T γ) : Within (S ∩ T) γ := by
  classical
  refine ⟨fun x p n => (not_and_or.1 n).elim (h.1 x p) (k.1 x p), fun x z => ?_⟩
  rw [← x.filter_add_filter_not (·.1 ∈ S), map_add, k.2 _ fun p m => by simpa [Finsupp.filter_apply] using fun n => z p ⟨n, m⟩, h.2 _ fun p m => by simp [m]]

theorem exists_small (c : S.Countable) (g : Perm Site) :
    ∃ (h : Perm Site) (T : Set Site), T.Countable ∧ (∀ s ∉ T, h s = s) ∧ (∀ s ∈ T, g s ≠ s) ∧ ∀ s ∈ S, h s = g s := by
  classical
  let T := {s | g s ≠ s ∧ ∃ t ∈ S, g.SameCycle t s}
  refine ⟨.ofSubtype (g.subtypePerm (p := (· ∈ T)) (by simp [T])), T, (c.biUnion fun t _ => Set.countable_range fun n : ℤ => (g ^ n) t).mono
    fun s ⟨_, t, m, e⟩ => Set.mem_biUnion m e, fun _ => Perm.ofSubtype_apply_of_not_mem _, fun _ h => h.1, fun s m => ?_⟩
  by_cases k : s ∈ T
  exacts [Perm.ofSubtype_apply_of_mem _ k, (Perm.ofSubtype_apply_of_not_mem _ k).trans (not_not.1 fun n => k ⟨n, s, m, .rfl⟩).symm]

theorem IsModel.exists_embeds (m : IsModel P φ u) (r : IsRep (small P) φ u') (e : ∀ g, ∀ a ∈ small P, move g (u' a) = u' (moved g a)) :
    ∃ j : Embeds N N', ∀ a ∈ small P, j (u a) = u' a := by
  obtain ⟨f, t, q⟩ := m.exists_hom r m.spans
  exact ⟨⟨f, t, fun g x => eq_of_spans (m.spans x) (f.comp (move (N := N) g).toStarAlgHom) ((move (N := N') g).toStarAlgHom.comp f) (by simp [t]) (by simp [t])
    (Set.forall_mem_image.2 fun a h => by simp [m.move_eq g h, q a h, q _ (m.trace.moved h g), e g a h])⟩, q⟩

theorem small_mono (l : P ≤ P') : small P ≤ small P' := fun _ h => ⟨l h.1, h.2⟩

theorem IsModel.exists_over (m : IsModel (tri R) plain u) (m' : IsModel P φ u') (l : tri R ≤ P) : ∃ j : Embeds N N', ∀ a ∈ small (tri R), j (u a) = u' a :=
  m.exists_embeds (m'.toIsRep.mono (small_mono l) fun a h => by
    unfold plain; split_ifs with o; exacts [tri_eq_one h.1 o ▸ m'.trace.char.one, m'.trace.zero o]) fun g _ h => m'.move_eq g (small_mono l h)

variable [Constants N] [Constants N']

theorem emb_graphOf (j : Embeds N N') (x) : j.emb (graphOf x) = graphOf (j x) := by rw [graphOf, j.emb_image, graphOf]; congr 1; ext (_ | _) <;> simp

theorem image_le_graphOf {κ : Type} [Fintype κ] {f : Matrix _ κ N} {x : N} : image f ≤ graphOf x ↔ ∀ j, f (.inr ()) j = x * f (.inl ()) j := by
  refine ⟨fun l j => ?_, fun e => le_of_eq_of_le (congrArg image ?_) (image_mul_le _ (.of fun _ => f (.inl ())))⟩
  · have := image_le_kernel.1 (l.trans ((image_le_kernel (g := .of fun _ : Unit => Sum.elim (fun _ => -x) fun _ => 1)).2 (by ext; simp [Matrix.mul_apply])))
    symm; simpa [Matrix.mul_apply, neg_add_eq_zero] using congrFun₂ this () j
  ext (_ | _) <;> simp [Matrix.mul_apply, e]

theorem graphOf_comp (x y : N) : ∀ a b c, Sum.elim a b ∈ graphOf y → Sum.elim b c ∈ graphOf x → Sum.elim a c ∈ graphOf (x * y) :=
  comp_iff.2 <| le_of_forall_le fun A => by rw [← image_proj A, le_inf_iff]; simp +contextual [image_le_comap, image_le_graphOf, -image_proj, mul_assoc]

variable (H u) in
def graphs (γ : Aut R) : (k N).Sub (Unit ⊕ Unit) := graphOf (u (Function.invFunOn Prod.fst H γ))

variable (u) in
def fixedBy (a : Big R) : Sp N := im ((2⁻¹ : ℂ) • (1 + u a))

variable (R) in
def sign (p : Pt) : Big R := (1, negate p, -1)

theorem sign_sited (p) : sign R p ∈ sited {p.1} := ⟨.one, within_negate rfl⟩

theorem sign_mul_self (p) : sign R p * sign R p = 1 := by simp [sign]

theorem conj_sign (π p) : both R π * sign R p * (both R π)⁻¹ = sign R (π p) := by
  simp only [both_apply, sign, Prod.mk_mul_mk, Prod.inv_mk]; congr 2
  · simp
  ext x q; simp [negate_apply, symm_apply_eq]

namespace IsModel
variable (m : IsModel P φ u)
include m

theorem turn_eq (h : a ∈ small P) (A : Sp N) : turn (graphOf (u a)) A = u a • A := by
  rw [← image_proj A, turn_graphOf (m.isUnit h), image_unit, image_proj]; rfl

omit [Constants N] in
theorem along_mem (c : S.Countable) (f : ∀ s ∉ S, g s = s) : both R (along g) ∈ small P := ⟨m.trace.mem g, S, c, both_mem f⟩

theorem turn_along (c : S.Countable) (f : ∀ s ∉ S, g s = s) {ι : Type} [Finite ι] (A : (k N).Sub ι) : turn (graphOf (u (both R (along g)))) A = perm g A := by
  have := Fintype.ofFinite ι
  have h := m.along_mem c f
  refine turn_eq_perm (m.mem_unitary h) (fun x _ => eq_of_spans (m.spans x) (move (N := N) g).toStarAlgHom
    (Unitary.conjStarAlgAut ℂ N ⟨_, m.mem_unitary h⟩).toStarAlgHom (τ_move g) (fun x => (τ_cycle (u _) x (star (u _))).trans (by simp [(m.mem_unitary h).1]))
    (Set.forall_mem_image.2 fun a (k : a ∈ small P) => (m.move_eq g k).trans ?_)) (on_univ A)
  simp [m.star_eq h, m.mul h k, m.mul (mul_mem h k) (inv_mem h)]

section
variable (l : H ≤ small P) (o : ∀ a ∈ H, a.1 = 1 → φ a = 1)
include l o

theorem graphs_eq (h : a ∈ H) : graphs H u a.1 = graphOf (u a) :=
  let ⟨b, e⟩ := Function.invFunOn_pos (f := Prod.fst) (s := (H : Set (Big R))) ⟨a, h, rfl⟩
  congrArg _ (m.eq (l b) (l h) m.trace.char.one (o _ (mul_mem (inv_mem b) h) (by simp [e])))

theorem represents (w : ∀ a ∈ H, ∀ S, Within S a.1 → a ∈ sited S) : Represents (H.map (.fst ..)) (graphs H u) where
  iso := by rintro _ ⟨a, h, rfl⟩; exact (m.graphs_eq l o h).symm ▸ isPacking_graphOf (rank_of_isUnit (m.isUnit (l h)))
  mul := by
    rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩
    simp only [MonoidHom.coe_fst]
    rw [← Prod.fst_mul, m.graphs_eq l o h, m.graphs_eq l o k, m.graphs_eq l o (mul_mem h k), ← m.mul (l h) (l k)]
    exact graphOf_comp _ _
  on := by
    rintro _ S ⟨a, h, rfl⟩ s
    obtain ⟨T, c, t⟩ := (l h).2
    exact (m.graphs_eq l o h).symm ▸ on_graphOf (alg_mono Set.inter_subset_left (m.mem_alg (l h) (c.mono Set.inter_subset_right) (w a h _ (s.inter t.1))))

end

theorem pr_fixedBy_of_mul_self_eq_one (h : a ∈ small P) (i : a * a = 1) : pr (fixedBy u a) = (2⁻¹ : ℂ) • (1 + u a) :=
  projection_im_of_isStarProjection ⟨by simp [IsIdempotentElem, mul_add, add_mul, m.mul h h, i, m.one]; module, by simp [IsSelfAdjoint, m.star_eq h, inv_eq_of_mul_eq_one_left i]⟩

theorem rk_fixedBy (h : a ∈ small P) (i : a * a = 1) (z : φ a = 0) : rk (fixedBy u a) = 1 / 2 := by simp [← trace_projection, m.pr_fixedBy_of_mul_self_eq_one h i, tr_def, m.τ_eq h, z]

theorem perm_fixedBy (h : a ∈ small P) (g) : perm g (fixedBy u a) = fixedBy u (moved g a) := by simp [fixedBy, perm_im, m.move_eq g h]

theorem turn_fixedBy (h : a ∈ small P) (k : b ∈ small P) : turn (graphOf (u b)) (fixedBy u a) = fixedBy u (b * a * b⁻¹) := by
  rw [m.turn_eq k, fixedBy, smul_im, fixedBy, ← smul_top (_ • _), ← im_eq_top.2 (rank_of_isUnit (m.isUnit k)), smul_im]
  simp [mul_add, add_mul, m.mul k h, m.mul (mul_mem (mul_mem k h) (inv_mem k)) k]

end IsModel

section
variable (m : IsModel (tri R) plain u)
include m

theorem graphs_tri (h : a ∈ small (tri R)) : graphs (small (tri R)) u a.1 = graphOf (u a) := m.graphs_eq le_rfl (by simp [plain]) h

theorem represents_tri : Represents (upward R) (graphs (small (tri R)) u) := (m.represents le_rfl (by simp [plain]) fun _ h _ => sited_tri h.1).mono upward_le_tri

variable (m' : IsModel P φ u') {j : Embeds N N'} (e : ∀ a ∈ small (tri R), j (u a) = u' a)
include m' e

theorem swaps_range : j.emb.range.Swaps ⊤ := fun g F _ f ι _ A _ ε p => by
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨h, T, t, off, n, q⟩ := exists_small c g
  have i := m'.along_mem t off
  exact ⟨_, ⟨_, trivial, (emb_graphOf ..).trans (congrArg _ (e _ (m.along_mem t off)))⟩,
    on_graphOf (alg_mono (fun s a b => n s a (f s b)) (m'.mem_alg i t (both_mem off))), isPacking_graphOf (rank_of_isUnit (m'.isUnit i)),
    by simpa [m'.turn_along t off, On.congr o q]⟩

theorem preserved_sign (l : tri R ≤ P) (s : ∀ v, sign R (v, 1) ∈ P) (z : ∀ v, φ (sign R (v, 1)) = 0) :
    Preserved (graphs (small (tri R)) u) j.emb fun v => fixedBy u' (sign R (v, 1)) := by
  replace s v : sign R (v, 1) ∈ small P := ⟨s v, _, by simp, sign_sited _⟩
  have t {a} (h : a ∈ small (tri R)) (v) : turn (j.emb (graphs (small (tri R)) u a.1)) (fixedBy u' (sign R (v, 1))) = fixedBy u' (a * sign R (v, 1) * a⁻¹) := by
    rw [graphs_tri m h, emb_graphOf, e a h, m'.turn_fixedBy (s v) (small_mono l h)]
  refine ⟨fun g v => (m'.perm_fixedBy (s v) g).trans (congrArg _ (conj_sign ..)), fun v k => (t (swap_tri k) v).trans ?_,
    fun v => m'.rk_fixedBy (s v) (sign_mul_self _) (z v), fun v k => (t (gate_mem_small_tri k) v).trans (by simp [sign])⟩
  rw [conj_sign]; congr 2; grind

end

variable (R) in
def withSigns : Subgroup (Big R) := tri R ⊔ .closure (.range fun v => sign R (v, 1))

theorem exists_signs (m : IsModel (tri R) plain u) : ∃ (E : Extension (k N)) (X : _), E.j.range.Swaps ⊤ ∧ Preserved (graphs (small (tri R)) u) E.j X := by
  obtain ⟨N', _, u', m'⟩ := (isTrace_signed (P := withSigns R) le_sup_left).exists_model
  obtain ⟨_⟩ := nonempty_constants N'
  obtain ⟨j, e⟩ := m.exists_over m' le_sup_left
  exact ⟨⟨_, j.emb⟩, _, swaps_range m m' e, preserved_sign m m' e le_sup_left (fun v => Subgroup.mem_sup_right (Subgroup.subset_closure ⟨v, rfl⟩))
    fun v => ite_eq_right fun h => by have := congr($(h.2) (.single (v, 1) 1) (v, 1)); norm_num [sign, negate_apply] at this⟩

theorem exists_general (m : IsModel (tri R) plain u) : ∃ (E : Extension (k N)) (Θ : _), E.j.range.Swaps ⊤ ∧ Represents (general R) Θ ∧
    ∀ γ ∈ upward R, Θ γ = E.j (graphs (small (tri R)) u γ) := by
  obtain ⟨N', _, u', m'⟩ := (isTrace_plain (R := R) le_top).exists_model
  obtain ⟨_⟩ := nonempty_constants N'
  obtain ⟨j, e⟩ := m.exists_over m' le_top
  refine ⟨⟨_, j.emb⟩, graphs (small (.prod ⊤ ⊥)) u', swaps_range m m' e,
    (m'.represents (small_mono le_top) (by simp [plain]) fun a h S w => ⟨w, by simp [show a.2 = 1 from h.1.2]⟩).mono
      ((Subgroup.closure_le _).2 fun γ ⟨S, f, w⟩ => ⟨(γ, 1), ⟨⟨trivial, rfl⟩, S, f.countable, w, .one⟩, rfl⟩), fun γ t => ?_⟩
  obtain ⟨a, h, rfl⟩ := upward_le_tri t
  have i : ((a.1, 1) : Big R) ∈ small (.prod ⊤ ⊥) := ⟨⟨trivial, rfl⟩, h.2.imp fun _ w => ⟨w.1, w.2.1, .one⟩⟩
  refine (m'.graphs_eq (small_mono le_top) (by simp [plain]) i).trans ?_
  rw [MonoidHom.coe_fst, graphs_tri m h, emb_graphOf, e a h, m'.eq (small_mono le_top i) (small_mono le_top h)] <;> simp [plain]

theorem _root_.GaussianFoundations.Nullstellensatz.proposition111 : IncompatibleConsistentSystems := by
  obtain ⟨N, _, u, m⟩ := (isTrace_plain (R := ZMod 2) le_rfl).exists_model
  obtain ⟨_⟩ := nonempty_constants N
  obtain ⟨E', X, s', x⟩ := exists_signs m
  obtain ⟨E'', Θ, s'', r, e⟩ := exists_general m
  have no (E : Extension E''.Ω) (X) : ¬Preserved (graphs (small (tri _)) u) (E.j.comp E''.j) X := fun h =>
    r.not_preserved E.j ⟨h.copy, fun v l => e _ (swap_upward l) ▸ h.exchange v l, h.rk_eq, fun v l => e _ (gate_mem_upward l) ▸ h.gate v l⟩
  exact ⟨fun _ _ _ E _ h => h.not_preserved E.j, k N, _, _, _, E', E'', rich_top₂ N, s', s'', represents_tri m, ⟨X, x⟩, ⟨Θ, r, e⟩, no,
    fun E σ q => no E _ (q ▸ x.image σ), fun _ _ f h => let ⟨E, σ, q, _⟩ := FlatTheory.amalgam E''.j f; no E _ (q ▸ h.image σ)⟩

end GaussianFoundations.Nullstellensatz.Gates
