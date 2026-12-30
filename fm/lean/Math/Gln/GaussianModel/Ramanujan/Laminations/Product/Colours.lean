import Gln.GaussianModel.Ramanujan.Averaging.Coefficients
import Gln.GaussianModel.Ramanujan.Pigeonhole.EntropyOfProducts

noncomputable section

namespace RamanujanBound

open scoped Pointwise

instance prodAction {Γ Δ Ω Ω' : Type*} [Monoid Γ] [Monoid Δ] [MulAction Γ Ω] [MulAction Δ Ω'] : MulAction (Γ × Δ) (Ω × Ω') where
  smul γ ω := (γ.1 • ω.1, γ.2 • ω.2)
  one_smul _ := Prod.ext (one_smul Γ _) (one_smul Δ _)
  mul_smul γ δ _ := Prod.ext (mul_smul γ.1 δ.1 _) (mul_smul γ.2 δ.2 _)

@[simp] theorem prodAction_smul {Γ Δ Ω Ω' : Type*} [Monoid Γ] [Monoid Δ] [MulAction Γ Ω] [MulAction Δ Ω'] (γ : Γ × Δ) (ω : Ω × Ω') :
    γ • ω = (γ.1 • ω.1, γ.2 • ω.2) := rfl

namespace Colours

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (𝒞 : Colours Ω) (𝒟 : Colours Ω')

def prod : Colours (Ω × Ω') where
  sets :=
    { carrier := {S | ∃ f : Ω → 𝒟, 𝒞.IsStep f ∧ {p | p.2 ∈ (f p.1).1} = S}
      supClosed' := by rintro _ ⟨f, h, rfl⟩ _ ⟨g, h', rfl⟩; exact ⟨_, h.comp₂ h' (· ⊔ ·), rfl⟩
      infClosed' := by rintro _ ⟨f, h, rfl⟩ _ ⟨g, h', rfl⟩; exact ⟨_, h.comp₂ h' (· ⊓ ·), rfl⟩
      compl_mem' := by rintro _ ⟨f, h, rfl⟩; exact ⟨_, h.comp compl, rfl⟩
      bot_mem' := ⟨_, .const ⊥, rfl⟩ }
  measurable := by
    rintro _ ⟨f, h, rfl⟩
    convert h.finite.measurableSet_biUnion fun B _ => (𝒞.measurable _ (h.mem {B})).prod (𝒟.measurable _ B.2) using 1
    ext p
    exact ⟨fun m => Set.mem_biUnion ⟨p.1, rfl⟩ ⟨rfl, m⟩, fun m => by obtain ⟨_, -, rfl, m⟩ := Set.mem_iUnion₂.1 m; exact m⟩
  μ := 𝒞.μ.prod 𝒟.μ

@[simp] theorem prod_μ : (𝒞.prod 𝒟).μ = 𝒞.μ.prod 𝒟.μ := rfl

variable {𝒞 𝒟} {A A' : 𝒞} {B B' : 𝒟} {α β M : Type*} [AddCommGroup M]

theorem isStep_mem (A : 𝒞) : 𝒞.IsStep (· ∈ A.1) := by simpa using (IsStep.indicator A (1 : ℕ)).comp (· ≠ 0)

open Classical in
def box (A : 𝒞) (B : 𝒟) : 𝒞.prod 𝒟 :=
  ⟨A.1 ×ˢ B.1, _, (isStep_mem A).comp fun h => if h then B else ⊥, by ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod]; split_ifs with h <;> simp only [h] <;> simp⟩

@[simp] theorem coe_box : (box A B).1 = A.1 ×ˢ B.1 := rfl

theorem fst_mem_prod (S) (h : S ∈ 𝒞.sets) : Prod.fst ⁻¹' S ∈ (𝒞.prod 𝒟).sets := Set.prod_univ (s := S) ▸ (box ⟨S, h⟩ (⊤ : 𝒟)).2

theorem snd_mem_prod (S) (h : S ∈ 𝒟.sets) : Prod.snd ⁻¹' S ∈ (𝒞.prod 𝒟).sets := Set.univ_prod (t := S) ▸ (box (⊤ : 𝒞) ⟨S, h⟩).2

@[simp] theorem box_top : box (⊤ : 𝒞) (⊤ : 𝒟) = ⊤ := Subtype.ext Set.univ_prod_univ

theorem box_inf : box A B ⊓ box A' B' = box (A ⊓ A') (B ⊓ B') := Subtype.ext Set.prod_inter_prod

@[simp] theorem mass_box : (𝒞.prod 𝒟).mass (box A B) = 𝒞.mass A * 𝒟.mass B := MeasureTheory.measureReal_prod_prod ..

variable (𝒞 𝒟) in
@[simps] def inl : BoundedLatticeHom 𝒞 (𝒞.prod 𝒟) where
  toFun A := box A ⊤
  map_sup' _ _ := Subtype.ext Set.union_prod
  map_inf' _ _ := Subtype.ext Set.inter_prod
  map_top' := box_top
  map_bot' := Subtype.ext Set.empty_prod

variable (𝒞 𝒟) in
@[simps] def inr : BoundedLatticeHom 𝒟 (𝒞.prod 𝒟) where
  toFun := box ⊤
  map_sup' _ _ := Subtype.ext Set.prod_union
  map_inf' _ _ := Subtype.ext Set.prod_inter
  map_top' := box_top
  map_bot' := Subtype.ext Set.prod_empty

@[elab_as_elim] theorem prod_induction {P : 𝒞.prod 𝒟 → Prop} (box : ∀ A B, P (box A B)) (sup : ∀ S T, Disjoint S T → P S → P T → P (S ⊔ T)) (S) :
    P S := by
  classical
  obtain ⟨f, h, e⟩ := S.2
  have key (t : Finset 𝒟) : P (S ⊓ Colours.box ⟨_, h.mem t⟩ ⊤) := by
    induction t using Finset.induction with
    | empty => convert box ⊥ ⊥; ext; simp
    | insert B t n ih =>
      convert sup _ _ (disjoint_coe.1 (Set.disjoint_left.2 (by rintro p ⟨rfl, -⟩ b; exact n b.2.1))) (box ⟨_, h.mem {B}⟩ B) ih
      ext p; by_cases q : f p.1 = B <;> simp [← e, q, n]
  convert key h.finite.toFinset
  ext; simp

theorem exists_extension (m : 𝒞 → 𝒟 → M) (left : ∀ {A A'} B, Disjoint A A' → m (A ⊔ A') B = m A B + m A' B)
    (right : ∀ A {B B'}, Disjoint B B' → m A (B ⊔ B') = m A B + m A B') :
    ∃ e : 𝒞.prod 𝒟 → M, (∀ A B, e (box A B) = m A B) ∧ ∀ {S T}, Disjoint S T → e (S ⊔ T) = e S + e T := by
  classical
  choose f h q using fun S : 𝒞.prod 𝒟 => S.2
  have mem (S ω ω') : ω' ∈ (f S ω).1 ↔ (ω, ω') ∈ S.1 := Set.ext_iff.1 (q S) (ω, ω')
  have sum {α : Type} {g : Ω → α} (s : 𝒞.IsStep g) (t : Finset α) (B) : m ⟨_, s.mem t⟩ B = ∑ a ∈ t, m ⟨_, s.mem {a}⟩ B := by
    induction t using Finset.induction with
    | empty => rw [Finset.sum_empty]; convert (by simpa using left (A := ⊥) B disjoint_bot_right : m ⊥ B = 0) using 2; ext; simp
    | insert a t n ih =>
      rw [Finset.sum_insert n, ← ih, ← left B (disjoint_coe.1 (Disjoint.preimage g (by simpa)))]
      congr 1; ext; simp
  have key {α : Type} {g : Ω → α} (s : 𝒞.IsStep g) (t : Finset α) (ht : ∀ ω, g ω ∈ t) (u : α → 𝒟) (S) (e : ∀ ω, f S ω = u (g ω)) :
      ∑ᶠ B, m ⟨_, (h S).mem {B}⟩ B = ∑ a ∈ t, m ⟨_, s.mem {a}⟩ (u a) := by
    have fibre B : m ⟨_, (h S).mem {B}⟩ B = ∑ a ∈ t with u a = B, m ⟨_, s.mem {a}⟩ (u a) := by
      rw [Finset.sum_congr rfl fun a h => by rw [(Finset.mem_filter.1 h).2], ← sum s]
      congr 1; ext; simp [ht, e]
    simp only [fibre]
    rw [← Finset.sum_fiberwise_of_maps_to (s := t) fun _ => Finset.mem_image_of_mem u]
    exact finsum_eq_sum_of_support_subset _ fun B n => by simpa [Finset.Nonempty] using Finset.nonempty_of_sum_ne_zero n
  refine ⟨fun S => ∑ᶠ B, m ⟨_, (h S).mem {B}⟩ B, fun A B => ?_, fun {S T} d => ?_⟩ <;> beta_reduce
  · have bot A : m A ⊥ = 0 := by simpa using right A (B := ⊥) disjoint_bot_right
    rw [key (isStep_mem A) .univ (fun _ => Finset.mem_univ _) (fun h => if h then B else ⊥) _ fun ω => by ext; by_cases ω ∈ A.1 <;> simp [*]]
    rw [Fintype.sum_eq_single True (by simp +contextual [bot])]
    exact congrArg₂ m (by ext; simp) (by simp)
  · have s := (h S).pair (h T)
    have := key s s.finite.toFinset (fun ω => s.finite.mem_toFinset.2 ⟨ω, rfl⟩)
    rw [this (fun p => p.1 ⊔ p.2) _ (fun ω => by ext; simp [mem]), this Prod.fst S fun _ => rfl, this Prod.snd T fun _ => rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => right _ ?_
    obtain ⟨ω, rfl⟩ := s.finite.mem_toFinset.1 hp
    exact disjoint_coe.1 (Set.disjoint_left.2 fun _ a b => Set.disjoint_left.1 (disjoint_coe.2 d) ((mem ..).1 a) ((mem ..).1 b))

variable {Γ Δ : Type} [Group Γ] [Group Δ] [MulAction Γ Ω] [MulAction Δ Ω'] [𝒞.Invariant Γ] [𝒟.Invariant Δ]

theorem smul_coe_box (γ : Γ × Δ) : γ • (box A B).1 = (box (γ.1 • A) (γ.2 • B)).1 := by ext; simp [Set.mem_smul_set_iff_inv_smul_mem]

instance : (𝒞.prod 𝒟).Invariant (Γ × Δ) := by
  suffices ∀ (γ : Γ × Δ) (S : 𝒞.prod 𝒟), γ • S.1 ∈ (𝒞.prod 𝒟).sets ∧ (𝒞.prod 𝒟).μ (γ • S.1) = (𝒞.prod 𝒟).μ S from
    ⟨fun γ S h => (this γ ⟨S, h⟩).1, fun γ S h => (this γ ⟨S, h⟩).2⟩
  refine fun γ => prod_induction (fun A B => ?_) fun S T d a b => ?_
  · rw [smul_coe_box]
    exact ⟨Subtype.property _, by simp [Invariant.measure_smul _ _ A.2, Invariant.measure_smul _ _ B.2]⟩
  · rw [show (S ⊔ T).1 = S.1 ∪ T.1 from rfl, Set.smul_set_union, MeasureTheory.measure_union (disjoint_coe.2 d) (measurableSet T),
      MeasureTheory.measure_union (Set.disjoint_smul_set.2 (disjoint_coe.2 d)) ((𝒞.prod 𝒟).measurable _ b.1), a.2, b.2]
    exact ⟨BooleanSubalgebra.sup_mem a.1 b.1, rfl⟩

@[simp] theorem smul_box (γ : Γ × Δ) : γ • box A B = box (γ.1 • A) (γ.2 • B) := Subtype.ext (smul_coe_box γ)

private structure Factor (𝒞 : Colours Ω) (Γ : Type) [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] where
  {Ω' Δ : Type}
  [space : MeasurableSpace Ω']
  {𝒟 : Colours Ω'}
  [group : Group Δ]
  [action : MulAction Δ Ω']
  [invariant : 𝒟.Invariant Δ]
  entropy : 𝒟.FiniteEntropy Δ
  j : BoundedLatticeHom 𝒟 𝒞
  mass (B : 𝒟) : 𝒞.mass (j B) = 𝒟.mass B
  smul (γ : Γ) : ∃ δ : Δ, ∀ B, γ • j B = j (δ • B)

attribute [local instance] Factor.space Factor.group Factor.action Factor.invariant in
instance [h : 𝒞.FiniteEntropy Γ] [h' : 𝒟.FiniteEntropy Δ] : (𝒞.prod 𝒟).FiniteEntropy (Γ × Δ) := by
  let F (i : Bool) : Factor (𝒞.prod 𝒟) (Γ × Δ) := bif i
    then ⟨h, inl 𝒞 𝒟, fun B => mass_box.trans (by simp), fun γ => ⟨γ.1, fun B => (smul_box γ).trans (by rw [smul_top]; rfl)⟩⟩
    else ⟨h', inr 𝒞 𝒟, fun B => mass_box.trans (by simp), fun γ => ⟨γ.2, fun B => (smul_box γ).trans (by rw [smul_top]; rfl)⟩⟩
  refine .of_factors (fun i => (F i).entropy) (fun i => (F i).j) (fun i => (F i).mass) (fun i => (F i).smul) (top_unique fun S _ => ?_)
  refine prod_induction (fun A B => ?_) (fun _ _ _ => BooleanSubalgebra.sup_mem) S
  rw [show box A B = box A ⊤ ⊓ box ⊤ B by simp [box_inf]]
  exact BooleanSubalgebra.inf_mem (BooleanSubalgebra.subset_closure (Set.mem_iUnion.2 ⟨true, A, rfl⟩))
    (BooleanSubalgebra.subset_closure (Set.mem_iUnion.2 ⟨false, B, rfl⟩))

end Colours

end RamanujanBound
