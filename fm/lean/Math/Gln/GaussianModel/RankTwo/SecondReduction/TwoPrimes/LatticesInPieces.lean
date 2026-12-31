import Gln.GaussianModel.RankTwo.SecondReduction.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Torsion
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Finset Equiv

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] {S : GenericSurface Ω} {T T' : Set Site} {φ φ' : K.Map Unit Unit}

theorem preimage_sup_off {A B : K.Sub Unit} (o : On T φ.graph) (a : On T A) (b : On Tᶜ B) : φ.preimage (A ⊔ B) = φ.preimage A ⊔ B := by
  have e (X) : exc ⊤ (φ.preimage X) = exc φ.range X := by
    have := φ.rk_preimage X; have := φ.rk_preimage ⊤
    simp_all [excess_eq_rank_sub_rank_inf₂]
  have k {N X : K.Sub Unit} (n : On T N) (x : On T X) : exc N (X ⊔ B) = exc N X * exc ⊤ B := by simpa using excess_inf_sup_of_on_compl₂ n x (Class.top _) b
  have := k (Class.top _) (Class.HasMap.preimage o a)
  rw [e, ← k (Class.HasMap.image o (Class.top _)) a, ← e] at this
  refine (eq_of_le_of_rk_le (sup_le (by gcongr; exact le_sup_left) fun x m => Lin.Map.mem_preimage.2 ?_) (by simp only [exc, top_sup_eq] at this; linarith)).symm
  exact le_sup_right (a := A) (Planes.mem_of_rk_tens (Tensor.rk_tens o b) m)

namespace Piece
variable (N N' : Piece S) (f : SitedFieldEmbedding S.const.lin K) (v : Member → K.Sub Unit) (σ : Perm Site)

def sites : Set Site := ⋃ a, N.copy a '' S.sites

theorem finite_sites (h : S.sites.Finite) : N.sites.Finite := Set.finite_iUnion fun _ => h.image _

theorem subset_sites (a) : N.copy a '' S.sites ⊆ N.sites := Set.subset_iUnion (N.copy · '' S.sites) a

def eval : K.Sub Unit := (univ.sup fun a => perm (N.copy a) (v (N.member a))) ⊔ f N.C'

variable {v} in
theorem on_plain (o : ∀ m, On S.sites (v m)) : On N.sites (univ.sup fun a => perm (N.copy a) (v (N.member a))) :=
  Class.finsetSup _ fun a _ => On.mono (On.image (o _) _) (N.subset_sites a)

variable {v} in
theorem on_eval (o : ∀ m, On S.sites (v m)) : On N.sites (N.eval f v) := Class.sup _ (N.on_plain o) (f.on N.on_C')

variable (S) in
@[simps C] def single (m : Member) : Piece S := ⟨Unit, fun _ => 1, fun _ => m, Subsingleton.pairwise, ⊤, ⊥, bot_le, Class.top _, Class.bot _⟩

@[simp] theorem eval_single (m) : (single S m).eval f v = v m := by
  change (univ : Finset Unit).sup (fun _ => perm 1 (v m)) ⊔ f ⊥ = _; simp

@[simp] theorem sites_single (m) : (single S m).sites = S.sites := by simp [sites, single, Set.iUnion_const]

@[simps C] def move : Piece S where
  α := N.α
  copy a := σ * N.copy a
  member := N.member
  apart _ _ n := by simpa only [Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff σ.injective] using N.apart n
  C := perm σ N.C
  C' := perm σ N.C'
  le := (perm σ).mono N.le
  on_C := by simpa only [Perm.coe_mul, Set.image_comp, Set.image_iUnion] using On.image N.on_C σ
  on_C' := by simpa only [Perm.coe_mul, Set.image_comp, Set.image_iUnion] using On.image N.on_C' σ

@[simp] theorem sites_move : (N.move σ).sites = σ '' N.sites := by simp only [sites, move, Perm.coe_mul, Set.image_comp, Set.image_iUnion]

@[simp] theorem eval_move : (N.move σ).eval f v = perm σ (N.eval f v) := by simp [eval, move, perm_mul, f.map_perm]; rfl

variable (d : Disjoint N.sites N'.sites)

@[simps C] def mul : Piece S where
  α := N.α ⊕ N'.α
  copy := Sum.elim N.copy N'.copy
  member := Sum.elim N.member N'.member
  apart
    | .inl _, .inl _, n => N.apart (by simpa using n)
    | .inr _, .inr _, n => N'.apart (by simpa using n)
    | .inl a, .inr b, _ => d.mono (N.subset_sites a) (N'.subset_sites b)
    | .inr b, .inl a, _ => (d.mono (N.subset_sites a) (N'.subset_sites b)).symm
  C := N.C ⊓ N'.C
  C' := N.C ⊓ N'.C ⊓ (N.C' ⊔ N'.C')
  le := inf_le_left
  on_C := Set.iUnion_sum ▸ Class.inf _ (On.inl N.on_C) (On.inr N'.on_C)
  on_C' := Set.iUnion_sum ▸ Class.inf _ (Class.inf _ (On.inl N.on_C) (On.inr N'.on_C)) (Class.sup _ (On.inl N.on_C') (On.inr N'.on_C'))

@[simp] theorem sites_mul : (N.mul N' d).sites = N.sites ∪ N'.sites := Set.iUnion_sum

variable {v} in
theorem eval_mul (o : ∀ m, On S.sites (v m)) : f N.C ⊓ f N'.C ⊓ (N.mul N' d).eval f v = f N.C ⊓ f N'.C ⊓ (N.eval f v ⊔ N'.eval f v) := by
  have a := N.on_plain o; have b := On.compl (N'.on_plain o) d
  have c : On N.sites _ := f.on N.on_C; have c' := On.compl (f.on N'.on_C) d
  rw [← inf_inf_sup c (N.on_eval f o) c' (On.compl (N'.on_eval f o) d)]
  have e {C C' A : K.Sub Unit} (l : C' ≤ C) : C ⊓ (A ⊔ C') = C ⊓ A ⊔ C' := (inf_sup_assoc_of_le _ l).symm
  have : (N.mul N' d).eval f v = ((univ.sup fun a => perm (N.copy a) (v (N.member a))) ⊔ univ.sup fun a => perm (N'.copy a) (v (N'.member a))) ⊔
      f N.C ⊓ f N'.C ⊓ (f N.C' ⊔ f N'.C') := by
    rw [← Hom.map_sup, ← Hom.map_inf, ← Hom.map_inf]
    exact congrArg (· ⊔ _) (sup_disjSum univ univ fun a => perm (Sum.elim N.copy N'.copy a) (v (Sum.elim N.member N'.member a)))
  have k {A B : K.Sub Unit} (a : On N.sites A) (b : On N.sitesᶜ B) (l : A ≤ f N.C) (m : B ≤ f N'.C) : f N.C ⊓ f N'.C ⊓ (A ⊔ B) = A ⊓ f N'.C ⊔ f N.C ⊓ B := by
    rw [inf_assoc, e m, sup_comm, e (inf_le_right.trans l), sup_comm, inf_comm]
  have x : On N.sites _ := f.on N.on_C'; have y := On.compl (f.on N'.on_C') d
  rw [this, e inf_le_left, ← inf_inf_sup c a c' b, eval, eval, e (f.mono N.le), e (f.mono N'.le), k x y (f.mono N.le) (f.mono N'.le),
    k (Class.inf _ c a) (Class.inf _ c' b) inf_le_left inf_le_left,
    k (by sites) (by sites) (sup_le inf_le_left (f.mono N.le)) (sup_le inf_le_left (f.mono N'.le)),
    Indep.sup_inf (Q := f N'.C) (by sites) (by sites), Indep.inf_sup (R := f N.C) (by sites) (by sites)]
  exact sup_sup_sup_comm ..

variable [ValuedField K]

structure Spans (T : Set Site) (φ : K.Map Unit Unit) : Prop where
  sites : N.sites ⊆ T
  on : On T φ.graph
  le : φ.act (ball 0) ≤ lat (f N.C)
  ge : lat (f N.C) ≲ φ.act (ball 0)

theorem spans_single (m) : (single S m).Spans f S.sites 1 := ⟨by simp, Class.HasMap.one, by simp [lat], 0, by simp [lat]⟩

namespace Spans
variable {N N' f v} (h : N.Spans f T φ) (h' : N'.Spans f T' φ')
include h

theorem on_kernel (o : ∀ m, On S.sites (v m)) : On T (φ.preimage (N.eval f v)) := Class.HasMap.preimage h.on (On.mono (N.on_eval f o) h.sites)

theorem move : (N.move σ).Spans f (σ '' T) ((perm σ).onMap φ) := by
  have e : ((perm σ).onMap φ).act (ball 0) = ValuedField.move σ (φ.act (ball 0)) := by simp [move_act]
  refine ⟨by simpa using h.sites, by simpa only [Hom.map_graph] using On.image h.on σ, ?_, h.ge.imp fun t l => ?_⟩
  · simpa [e, f.map_perm] using (ValuedField.move σ).mono h.le
  · simpa [e, f.map_perm] using (ValuedField.move σ).mono l

theorem preimage_inf (A) : φ.preimage (f N.C ⊓ A) = φ.preimage A := by
  have : φ.image ⊤ ≤ f N.C := by simpa using ValuedField.span.mono h.le
  ext x; simpa using fun _ => Lin.Map.mem_preimage.1 (Lin.Map.image_le_iff.1 this (Lin.Sub.mem_top (x := x)))

include h'
variable (k : Disjoint T T')

theorem mul : (N.mul N' (k.mono h.sites h'.sites)).Spans f (T ∪ T') (φ * φ') := by
  have a := h.on; have b := h'.on
  have c := On.mono (f.on N.on_C) h.sites; have c' := On.mono (f.on N'.on_C) h'.sites
  have m : Lies T (φ.act (ball 0)) := by rw [act_eq_relImage]; sites
  have m' : Lies T' (φ'.act (ball 0)) := by rw [act_eq_relImage]; sites
  have e : (φ * φ').act (ball 0) = φ'.act (ball 0) • φ.act (ball 0) := by
    rw [← Frames.act_smul_eq φ (ball 0), act_mul]; congr 1; ext; simp [Unique.forall_iff]
  have l : lat (f (N.C ⊓ N'.C)) = lat (f N'.C) • lat (f N.C) := by rw [← mul_eq_smul, lat_mul_lat, Hom.map_inf, inf_comm]
  obtain ⟨t, p⟩ := h.ge; obtain ⟨t', p'⟩ := h'.ge
  refine ⟨by grw [sites_mul, h.sites, h'.sites], Class.HasMap.comp (On.inl a) (On.inr b), ?_, t + t', ?_⟩ <;> rw [e, mul_C, l]
  · exact smul_le_smul_of_apart h'.le h.le
  · simpa [twist_twist] using smul_le_smul_of_apart p' p

theorem kernel_mul (o : ∀ m, On S.sites (v m)) :
    (φ * φ').preimage ((N.mul N' (k.mono h.sites h'.sites)).eval f v) = φ.preimage (N.eval f v) ⊔ φ'.preimage (N'.eval f v) := by
  have e (A) : (φ * φ').preimage A = φ'.preimage (φ.preimage A) := by ext; simp
  have i := (h.mul h' k).preimage_inf
  simp only [mul_C, Hom.map_inf] at i
  rw [← i, eval_mul _ _ _ _ o, i, e, preimage_sup_off h.on (On.mono (N.on_eval f o) h.sites) (On.compl (On.mono (N'.on_eval f o) h'.sites) k), sup_comm,
    preimage_sup_off h'.on (On.mono (N'.on_eval f o) h'.sites) (On.compl (h.on_kernel o) k.symm), sup_comm]

end RankTwoForms.Integers.Piece.Spans
