import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.PrimitiveRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.ApproximateVanishing

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite Matrix
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Grand.Variety (Consts emb)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F E ι ι' : Type} [OpField K] [OpField F] [Consts K F] [VField E] [Fintype ι] [Fintype ι'] {θ : Far.Pos} {δ δ' ε : ℝ} {B B' : (lin E).Sub Unit}
  {Z Z' P P' : Set F} {z z' w : F} {S T Λ Λ' : Set Site} {τ : F → E}

variable (K F E) in
structure View where
  y : Galois.Point (lin F) (lin E)
  κ : K →ₒ E
  int (c) : 0 ≤ v (κ c)
  const {ι : Type} [Finite ι] (X : (lin K).Sub ι) : y (linEmb (emb K F) X) = linEmb κ X

open Classical in
def graphOf (c : ι' → ι → F) : (lin F).Sub (ι' ⊕ ι) := Finset.univ.inf fun i => kerRow (Sum.elim (c · i) (-Pi.single i 1))

theorem mem_graphOf {c : ι' → ι → F} {x : ι' → F} {x' : ι → F} : Sum.elim x x' ∈ graphOf c ↔ ∀ i, (c · i) ⬝ᵥ x = x' i := by
  simp [graphOf, mem_kerRow, add_neg_eq_zero]

omit [Consts K F] in
theorem linEmb_graphOf (φ : K →ₒ F) (c : ι' → ι → K) : linEmb φ (graphOf c) = graphOf fun j i => φ (c j i) := by
  refine ((linEmb φ).toHom.map_finsetInf ..).trans (Finset.inf_congr rfl fun i _ => (linEmb_kerRow ..).trans (congrArg _ ?_))
  ext (j | j) <;> simp [Pi.single_apply, apply_ite φ]

theorem mem_span_range {n : ι → F} : z ∈ span Kᵐᵒᵖ (.range n) ↔ ∃ ξ : ι → K, n ⬝ᵥ (emb K F <| ξ ·) = z :=
  (Submodule.mem_span_range_iff_exists_fun _).trans ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨ξ, h⟩ => ⟨(op <| ξ ·), h⟩⟩

namespace View
variable (V : View K F E)

theorem comb {n : ι → F} {r : ι → E} (h : V.y (kerRow n) ≤ kerRow r) (ξ : ι' → ι → K) :
    V.y (kerRow fun j => n ⬝ᵥ (emb K F <| ξ j ·)) ≤ kerRow fun j => r ⬝ᵥ (V.κ <| ξ j ·) := fun (x : ι' → E) m => by
  have assoc {R : Type} [Ring R] (r : ι → R) (c : ι' → ι → R) (x) : (r ⬝ᵥ c ·) ⬝ᵥ x = r ⬝ᵥ fun i => (c · i) ⬝ᵥ x := (dotProduct_mulVec r (.of fun i j => c j i) x).symm
  have le := Reduction.Keeps.relImage_le (φ := V.y.toSpec) (R := linEmb (emb K F) (graphOf ξ)) (X := kerRow fun j => n ⬝ᵥ (emb K F <| ξ j ·))
    ((V.y.rk_eq _).ge.trans_eq (congrArg rk (by simpa [V.const] using V.const ((graphOf ξ).map .fst)))) fun x _ => by
      rw [linEmb_graphOf]; exact Lin.Sub.mem_map.2 ⟨Sum.elim x _, mem_graphOf.2 fun _ => rfl, by simp⟩
  rw [mem_kerRow, assoc, ← mem_kerRow]
  refine h (V.y.toLax.mono (fun (x' : ι → F) k => ?_) (le (Lin.Sub.mem_relImage.2 ⟨x, m, ((V.const _).trans (linEmb_graphOf ..)).ge (mem_graphOf.2 fun _ => rfl)⟩)))
  obtain ⟨x, m, e⟩ := Lin.Sub.mem_relImage.1 k
  rw [mem_kerRow, ← funext (mem_graphOf.1 ((linEmb_graphOf ..).le e)), ← assoc]; exact mem_kerRow.1 m

theorem excess_top_kerRow_le {n : ι → F} (h : ∀ i, w ∣ n i) : exc ⊤ (V.y (kerRow n)) ≤ ‖w‖ :=
  le_trans (by simpa using V.y.toSpec.excess_spec_le ⊤ (kerRow n)) (excess_kerRow_le_norm (X := ⊤) fun _ _ => Finset.dvd_sum fun i _ => (h i).mul_right _)

structure Fit (P : Set F) (τ : F → E) : Prop where
  int {z : F} : z ∈ span Kᵐᵒᵖ P → 0 ≤ v (τ z)
  le {ι : Type} [Fintype ι] {n : ι → F} : (∀ i, n i ∈ span Kᵐᵒᵖ P) → V.y (kerRow n) ≤ kerRow (τ <| n ·)

variable {V}

namespace Fit
variable (h : V.Fit P τ)
include h

theorem mono (l : P' ⊆ span Kᵐᵒᵖ P) : V.Fit P' τ := ⟨fun m => h.int (span_le.2 l m), fun m => h.le fun i => span_le.2 l (m i)⟩

theorem left (d : F) (l : ∀ z ∈ P', d * z ∈ span Kᵐᵒᵖ P) : V.Fit P' fun z => τ (d * z) := ⟨fun m => h.int (mul_span m l), fun m =>
  (V.y.toLax.mono fun x k => mem_kerRow.2 (by rw [mul_dot, mem_kerRow.1 k, mul_zero])).trans (h.le fun i => mul_span (m i) l)⟩

theorem map_dot {n : ι → F} (m : ∀ i, n i ∈ span Kᵐᵒᵖ P) (ξ : ι → K) : τ (n ⬝ᵥ (emb K F <| ξ ·)) = (τ <| n ·) ⬝ᵥ (V.κ <| ξ ·) := by
  have l := h.le (n := fun i : Option ι => i.elim (n ⬝ᵥ (emb K F <| ξ ·)) n) (Option.rec (span_le.2 (Set.range_subset_iff.2 m) (mem_span_range.2 ⟨ξ, rfl⟩)) m)
  replace l := (V.y.toLax.mono (X := linEmb (emb K F) (Converse.line fun i : Option ι => i.elim (-1) ξ))
    (by rw [Contact.linEmb_line, Converse.line_le, mem_kerRow]; simp [dotProduct])).trans l
  replace l := (V.const _).ge.trans l
  rw [Contact.linEmb_line, Converse.line_le, mem_kerRow] at l
  simpa [dotProduct, neg_add_eq_zero] using l

theorem lies (f : P.Finite) (s : Sits S P) (t : Sits S (τ '' P)) (m : z ∈ span Kᵐᵒᵖ P) (l : Lies S z) : Lies S (τ z) := by
  have := f.fintype
  obtain ⟨ξ, rfl⟩ := (mem_span_range (K := K) (n := (Subtype.val : P → F))).1 (by simpa using m)
  refine (lies_prod.2 ⟨l, lies_prod.2 ⟨s.val f, (lies_pi (x := fun a : P => τ a)).2 fun a => t _ ⟨a, a.2, rfl⟩⟩⟩).of fun g e => ?_
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  have k := h.map_dot fun a : P => subset_span a.2
  conv_rhs => rw [← e.1]
  rw [k, smul_dot, smul_dot, e.2.1, e.2.2]; simpa [Pi.smul_def] using (k (g • ξ)).symm

end Fit

theorem exists_values {n : ι → F} {r : ι → E} (h : V.y (kerRow n) ≤ kerRow r) (int : ∀ i, 0 ≤ v (r i)) : ∃ ρ, V.Fit (.range n) ρ ∧ ∀ i, ρ (n i) = r i := by
  classical
  choose! ξ e using fun z => (mem_span_range (K := K) (n := n) (z := z)).1
  refine ⟨fun z => r ⬝ᵥ (V.κ <| ξ z ·), ⟨fun _ => v_dot int fun _ => V.int _, fun {_ _ n} m => by simpa only [e _ (m _)] using V.comb h (ξ <| n ·)⟩, fun i => ?_⟩
  have k {R : Type} [OpField R] (φ : K →ₒ R) (r : ι → R) : r ⬝ᵥ (φ <| (ξ (n i) - Pi.single i 1 : ι → K) ·) = r ⬝ᵥ (φ <| ξ (n i) ·) - r i := by
    simp [dotProduct, mul_sub, Pi.single_apply, apply_ite φ]
  have l := V.comb h fun _ : Unit => ξ (n i) - Pi.single i 1
  rw [k, k, e _ (subset_span ⟨i, rfl⟩), show kerRow (fun _ : Unit => n i - n i) = ⊤ from top_unique fun _ _ => mem_kerRow.2 (by simp), V.y.map_top] at l
  simpa [sub_eq_zero] using mem_kerRow.1 (@l (1 : Unit → E) trivial)

variable (V) in
theorem exists_fit_factor (f : P.Finite) (c : S.Countable) (s : Sits Sᶜ P) [Fintype P] : ∃ (ρ : F → E) (u : P → E), V.Fit P ρ ∧ Sits Sᶜ (ρ '' P) ∧ Lies Sᶜ u ∧ (∀ i, 0 ≤ v (u i)) ∧
    ∀ τ, V.Fit P τ → ∀ z ∈ span Kᵐᵒᵖ P, τ z = (τ ·.1) ⬝ᵥ u * ρ z := by
  obtain ⟨r, u, h, lr, lu⟩ := exists_primitive ((V.excess_top_kerRow_le (n := (Subtype.val : P → F)) fun _ => one_dvd _).trans (rank_le_one _)) c (V.y.on (on_kerRow (s.val f)))
  obtain ⟨ρ, fit, e⟩ := exists_values h.ker.ge h.left
  rw [Subtype.range_coe] at fit
  refine ⟨ρ, u, fit, Set.forall_mem_image.2 fun z m => e ⟨z, m⟩ ▸ lr.apply _, lu, h.right, fun τ k z m => ?_⟩
  obtain ⟨ξ, rfl⟩ := (mem_span_range (K := K) (n := (Subtype.val : P → F))).1 (by simpa using m)
  have mem (a : P) : a.1 ∈ span Kᵐᵒᵖ P := subset_span a.2
  rw [k.map_dot mem, fit.map_dot mem, funext e, ← h.eq_mul (k.le mem)]

structure Dim (V : View K F E) (θ : Far.Pos) (P : Set F) (Λ : Set Site) (B : (lin E).Sub Unit) (δ : ℝ) (Z : Set F) : Prop where
  subset : Z ⊆ span Kᵐᵒᵖ P
  faint {τ : F → E} : V.Fit P τ → Sits Λᶜ (τ '' P) → Faint θ B δ (τ '' Z)

theorem mul_mem_span (f : P.Finite) (m : z ∈ span Kᵐᵒᵖ P) (m' : z' ∈ span Kᵐᵒᵖ P') (s : Sits S P) (l : Lies S z) (l' : Lies Sᶜ z') : z * z' ∈ span Kᵐᵒᵖ (P * P') :=
  (Apart.commute ⟨S, l, l'⟩).eq ▸ span_mul m m' fun x k => Apart.commute ⟨S, s x k, l'⟩

namespace Dim

theorem empty : V.Dim θ P Λ B 0 ∅ := ⟨by simp, fun _ _ => by simpa using .empty⟩

theorem one (s : Z ⊆ span Kᵐᵒᵖ P) : V.Dim θ P Λ B 1 Z := ⟨s, fun _ _ => .one⟩

theorem of_dvd (f : Z.Finite) (s : Z ⊆ span Kᵐᵒᵖ P) (h : ∀ z ∈ Z, w ∣ z) : V.Dim θ P Λ ⊥ ‖w‖ Z := ⟨s, fun {τ} k _ => by
  classical
  have := f.fintype
  obtain ⟨e, -, d, -, n⟩ := exists_pivot ⊤ fun z : Z => τ z
  exact (Faint.of_dvd (w := e) (Set.forall_mem_image.2 fun z m => ⟨τ z, by simpa using (d (Pi.single ⟨z, m⟩ 1) trivial).symm⟩)).weaken
    (n.trans_le (le_trans (by gcongr; exact k.le fun z : Z => s z.2) (V.excess_top_kerRow_le fun z : Z => h z z.2)))⟩

variable (h : V.Dim θ P Λ B δ Z)
include h

theorem weaken (l : δ ≤ δ') : V.Dim θ P Λ B δ' Z := ⟨h.1, fun a b => (h.2 a b).weaken l⟩

theorem union (k : V.Dim θ P Λ B δ' Z') : V.Dim θ P Λ B (δ + δ') (Z ∪ Z') := ⟨Set.union_subset h.1 k.1, fun a b => Set.image_union .. ▸ (h.2 a b).union (k.2 a b)⟩

theorem mono (l : P ⊆ span Kᵐᵒᵖ P') (f : P'.Finite) (s : Sits Λᶜ P) (s' : Sits Λᶜ P') : V.Dim θ P' Λ B δ Z :=
  ⟨h.1.trans (span_le.2 l), fun a b => h.2 (a.mono l) (Set.forall_mem_image.2 fun z m => a.lies f s' b (l m) (s z m))⟩

theorem left (d : F) : V.Dim θ ({d} * P) Λ B δ ({d} * Z) :=
  have l (z) (m : z ∈ P) : d * z ∈ span Kᵐᵒᵖ ({d} * P) := subset_span (Set.mul_mem_mul rfl m)
  ⟨Set.mul_subset_iff.2 fun _ e _ m => (e : _ = d).symm ▸ mul_span (h.1 m) l, fun a b => by
    rw [Set.singleton_mul, Set.image_image] at b ⊢; exact h.2 (a.left d l) b⟩

theorem mul (h' : V.Dim θ P' Λ' B' δ' Z') (f : P.Finite) (f' : P'.Finite) (g : Z.Finite) (g' : Z'.Finite) (c : Λ.Countable) (c' : Λ'.Countable) (o : Lies Λ B) (o' : Lies Λ' B')
    (sub : Λ ⊆ S) (sub' : Λ' ⊆ Sᶜ) (p : Sits (S \ Λ) P) (p' : Sits (Sᶜ \ Λ') P') (s : Sits S Z) (s' : Sits Sᶜ Z') : V.Dim θ (P * P') (Λ ∪ Λ') (B ⊔ B') (δ * δ') (Z * Z') := by
  have q := p.mono Set.sdiff_subset; have q' := p'.mono Set.sdiff_subset
  refine ⟨Set.mul_subset_iff.2 fun z m z' m' => mul_mem_span f (h.1 m) (h'.1 m') q (s z m) (s' z' m'), fun {τ} fit off => ?_⟩
  have := f.fintype; have := f'.fintype
  obtain ⟨T, le, ct, t⟩ := ((q'.union s').val (f'.union g')).exists_countable
  replace t : Sits T (P' ∪ Z') := fun z m => t.apply ⟨z, m⟩
  obtain ⟨ρ, u, a, b, lu, iu, e⟩ := V.exists_fit_factor f (c.union (ct.union c')) (p.mono (by grind))
  have l : S ⊆ (T ∪ Λ')ᶜ := by tauto_set
  have b₁ := b.mono (Set.compl_subset_compl.2 Set.subset_union_right)
  have on : Sits (T ∪ Λ')ᶜ (ρ '' Z) := Set.forall_mem_image.2 fun z m => a.lies f (q.mono l) b₁ (h.1 m) ((s z m).mono l)
  obtain ⟨R, le', cr, r⟩ := (lies_prod.2 ⟨on.val (g.image ρ), lu.mono (Set.compl_subset_compl.2 Set.subset_union_right)⟩).exists_countable
  rw [lies_prod] at r
  replace t : Sits (R ∪ Λ)ᶜ (P' ∪ Z') := t.mono (by grind)
  obtain ⟨ρ', u', a', b', lu', iu', e'⟩ := V.exists_fit_factor f' (c'.union (cr.union c)) fun z m => ((p' z m).inter (t z (.inl m))).mono (by grind)
  have on' (z) (m : z ∈ Z') : Lies (R ∪ Λ)ᶜ (ρ' z) :=
    a'.lies f' (fun z m => t z (.inl m)) (b'.mono (Set.compl_subset_compl.2 Set.subset_union_right)) (h'.1 m) (t z (.inr m))
  have both := (h.2 a (b.mono (by grind))).mul (h'.2 a' (b'.mono (by grind))) (S := R ∪ Λ) (g.image _) (g'.image _) (Set.image_subset_iff.2 fun _ m => a.int (h.1 m))
    (Set.image_subset_iff.2 fun _ m => a'.int (h'.1 m)) (o.mono Set.subset_union_right) (o'.mono (by grind)) (fun z m => (r.1.apply ⟨z, m⟩).mono Set.subset_union_left)
    (Set.forall_mem_image.2 on')
  have mem (x : P) (y : P') : x.1 * y ∈ P * P' := Set.mul_mem_mul x.2 y.2
  refine (both.left (z := (fun x : P => (fun y : P' => τ (x * y)) ⬝ᵥ u') ⬝ᵥ u) ⟨Λ ∪ Λ', lies_sup o o', ?_⟩
    (v_dot (fun x => v_dot (fun y => fit.int (subset_span (mem x y))) iu') iu)).subset ?_
  · have dot {ι : Type} [Fintype ι] {r x : ι → E} {S} (a : ∀ i, Lies S (r i)) (b : Lies S x) : Lies S (r ⬝ᵥ x) :=
      (lies_prod.2 ⟨lies_pi.2 a, b⟩).of fun g e => by rw [smul_dot]; exact congr($(e).1 ⬝ᵥ $(e).2)
    exact dot (fun x => dot (fun y => off _ ⟨_, mem x y, rfl⟩) (lu'.mono (by grind))) (lu.mono (by grind))
  rintro _ ⟨_, ⟨z, m, z', m', rfl⟩, rfl⟩
  refine ⟨_, Set.mul_mem_mul ⟨z, m, rfl⟩ ⟨z', m', rfl⟩, ?_⟩
  have comm {x} (l : Lies S x) : z' * x = x * z' := (Apart.commute ⟨S, l, s' z' m'⟩).symm
  dsimp only
  rw [← comm (s z m), e _ (fit.left z' fun x k => comm (q x k) ▸ mul_span (h'.1 m') fun y n => subset_span (Set.mul_mem_mul k n)) z (h.1 m),
    (Apart.commute ⟨_, (r.1.apply ⟨_, z, m, rfl⟩).mono Set.subset_union_left, on' z' m'⟩).eq, ← mul_assoc, ← dot_mul]
  refine congrArg (· * _) (Finset.sum_congr rfl fun x _ => ?_)
  dsimp only
  rw [comm (q x x.2), e' _ (fit.left x fun y n => subset_span (Set.mul_mem_mul x.2 n)) z' (h'.1 m'),
    (Apart.commute ⟨_, (r.2.apply x).mono Set.subset_union_left, on' z' m'⟩).eq, mul_assoc]

end Dim
end View
end FormsAsCovers.Blur.Thick.Rules
