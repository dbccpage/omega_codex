import Gln.GaussianModel.RankTwo.Foundations.Mean
import Gln.GaussianModel.MaassForms.Variety.Systems
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K K' : Lin} {P ι : Type} [Finite ι] {S T : Set Site}

section
variable [Ranked K] (w : Weight P) (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι)

def Weight.share (J : K.Sub ι) : ℝ := w fun z => exc J (A z)

def Weight.hull : ℝ := ⨅ J, exc N J + Λ * w.share A J

structure Weight.IsMinimiser (J : K.Sub ι) : Prop where
  le : J ≤ N
  eq : exc N J + Λ * w.share A J = w.hull Λ N A

def Weight.deficit : ℝ := Λ * w.share A N - w.hull Λ N A

end

variable [Tensor K] [Tensor K'] {N N' : K.Sub Unit} {A A' : P → K.Sub Unit}

variable (K P) in
structure Samp.Rep where
  source : K.Sub Unit
  kernel : P → K.Sub Unit
  le (z) : kernel z ≤ source
  hasLim : HasLim kernel

variable (K P) in
def Samp.setoid : Setoid (Samp.Rep K P) where
  r p q := ∃ g, perm g p.source = q.source ∧ ∀ z, perm g (p.kernel z) = q.kernel z
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨g, a, b⟩ => ⟨g⁻¹, by simp [← a, ← b]⟩, fun ⟨g, a, b⟩ ⟨h, c, d⟩ => ⟨h * g, by simp [perm_mul, a, b, c, d]⟩⟩

variable (K P) in
def Samp : Type := Quotient (Samp.setoid K P)

open Classical in
def sampledSystem₂ (N : K.Sub Unit) (A : P → K.Sub Unit) : Samp K P :=
  Quotient.mk _ (if _ : HasLim A then ⟨N, fun z => N ⊓ A z, fun _ => inf_le_left, inferInstance⟩ else ⟨N, fun _ => ⊥, fun _ => bot_le, inferInstance⟩)

theorem sample_eq_iff [h : HasLim A] [h' : HasLim A'] : sampledSystem₂ N A = sampledSystem₂ N' A' ↔ ∃ g, perm g N = N' ∧ ∀ z, perm g (N ⊓ A z) = N' ⊓ A' z := by
  simp only [sampledSystem₂, dite_eq_left h, dite_eq_left h']; exact Quotient.eq (r := Samp.setoid K P)

theorem exists_common_sites (N : K.Sub ι) (A : P → K.Sub ι) [h : HasLim A] : ∃ S : Set Site, S.Countable ∧ On S N ∧ ∀ z, On S (A z) := by
  obtain ⟨⟨S, s, a⟩, T, t, n⟩ := And.intro h.out (Site.exists_large (eventually_on N))
  exact ⟨S ∪ T, s.union t, On.inr n, fun z => On.inl (a z)⟩

theorem inf_inf_sup {A A' : K.Sub Unit} (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    N ⊓ N' ⊓ (N ⊓ A ⊔ N' ⊓ A') = N ⊓ N' ⊓ (A ⊔ A') := by
  have e (X Y : K.Sub Unit) : rk (X ⊓ Y) = rk X - exc X Y := by rw [exc]; linarith [rk_sup_add_inf X Y]
  have f (X Y : K.Sub Unit) : exc X (X ⊓ Y) = exc X Y := by have := e X (X ⊓ Y); rw [inf_left_idem, e] at this; linarith
  refine eq_of_le_of_rk_le (inf_le_inf_left _ (sup_le_sup inf_le_right inf_le_right)) ?_
  rw [e (N ⊓ N'), e (N ⊓ N'), excess_inf_sup_of_on_compl₂ n a n' a', excess_inf_sup_of_on_compl₂ n (Class.inf _ n a) n' (Class.inf _ n' a'), f, f]

namespace Samp

@[irreducible] def source (X : Samp K P) : K.Sub Unit := (Quotient.out X).source

@[irreducible] def kernel (X : Samp K P) : P → K.Sub Unit := (Quotient.out X).kernel

instance (X : Samp K P) : HasLim X.kernel := by unfold kernel; exact Rep.hasLim _

@[simp] theorem kernel_le (X : Samp K P) (z) : X.kernel z ≤ X.source := by unfold kernel source; exact Rep.le ..

@[simp] theorem sampled_source_kernel (X : Samp K P) : sampledSystem₂ X.source X.kernel = X := by
  simp only [sampledSystem₂, dite_eq_left (inferInstance : HasLim X.kernel), inf_of_le_right (X.kernel_le _)]; unfold source kernel; exact Quotient.out_eq X

theorem exists_perm (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] :
    ∃ g, (sampledSystem₂ N A).source = perm g N ∧ (sampledSystem₂ N A).kernel = fun z => perm g (N ⊓ A z) :=
  (sample_eq_iff.1 (sampled_source_kernel (sampledSystem₂ N A)).symm).imp fun _ h => ⟨h.1.symm, funext fun z => by rw [h.2, inf_of_le_right (kernel_le ..)]⟩

@[elab_as_elim] theorem ind {p : Samp K P → Prop} (h : ∀ N A [HasLim A], p (sampledSystem₂ N A)) (X) : p X := X.sampled_source_kernel ▸ h _ _

theorem exists_off (X : Samp K P) (c : S.Countable) :
    ∃ (N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ (∀ z, On T (A z)) ∧ (∀ z, A z ≤ N) ∧ sampledSystem₂ N A = X := by
  obtain ⟨T, t, n, a⟩ := exists_common_sites X.source X.kernel
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, t.image g, d, On.image n g, fun z => On.image (a z) g, fun z => (perm g).mono (X.kernel_le z),
    (sample_eq_iff.2 ⟨g, rfl, fun _ => Hom.map_inf ..⟩).symm.trans X.sampled_source_kernel⟩

theorem exists_mul (X Y : Samp K P) : ∃ Z : Samp K P, ∀ S N A N' A' [HasLim A] [HasLim A'], On S N → (∀ z, On S (A z)) → On Sᶜ N' →
    (∀ z, On Sᶜ (A' z)) → sampledSystem₂ N A = X → sampledSystem₂ N' A' = Y → Z = sampledSystem₂ (N ⊓ N') fun z => A z ⊔ A' z := by
  obtain ⟨M, B, T, t, -, m, b, l, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨M', B', T', t', d, m', b', l', rfl⟩ := Y.exists_off t
  have := HasLim.of_on t b; have := HasLim.of_on t' b'
  refine ⟨sampledSystem₂ (M ⊓ M') fun z => B z ⊔ B' z, fun S N A N' A' _ _ n a n' a' e e' => ?_⟩
  obtain ⟨g, eN, eA⟩ := sample_eq_iff.1 e.symm
  obtain ⟨h, eN', eA'⟩ := sample_eq_iff.1 e'.symm
  simp only [inf_of_le_right (l _), inf_of_le_right (l' _)] at eA eA'
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := T ∩ g ⁻¹' S) (T := T' ∩ h ⁻¹' Sᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) g h
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S)).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  have p {C D : K.Sub Unit} (c : On T C) (d : On S D) (e : perm g C = D) : perm u C = D := by
    subst e; rw [on_perm] at d; exact On.congr (On.inter c d) p
  have q {C D : K.Sub Unit} (c : On T' C) (d : On Sᶜ D) (e : perm h C = D) : perm u C = D := by
    subst e; rw [on_perm] at d; exact On.congr (On.inter c d) q
  refine sample_eq_iff.2 ⟨u, by rw [Hom.map_inf, p m n eN, q m' n' eN'], fun z => ?_⟩
  rw [Hom.map_inf, Hom.map_inf, Hom.map_sup, p m n eN, q m' n' eN', p (b z) (Class.inf _ n (a z)) (eA z), q (b' z) (Class.inf _ n' (a' z)) (eA' z),
    inf_inf_sup n (a z) n' (a' z)]

@[irreducible] def mul (X Y : Samp K P) : Samp K P := (exists_mul X Y).choose

instance instMul : Mul (Samp K P) := ⟨mul⟩
instance inst : One (Samp K P) := ⟨sampledSystem₂ ⊤ fun _ => ⊥⟩
instance instInhabited : Inhabited (Samp K P) := ⟨1⟩

theorem one_def : (1 : Samp K P) = sampledSystem₂ ⊤ fun _ => ⊥ := rfl

theorem _root_.RankTwoForms.sampledSystem_mul [HasLim A] [HasLim A'] (n : On S N) (a : ∀ z, On S (A z)) (n' : On Sᶜ N') (a' : ∀ z, On Sᶜ (A' z)) :
    sampledSystem₂ N A * sampledSystem₂ N' A' = sampledSystem₂ (N ⊓ N') fun z => A z ⊔ A' z := by
  change mul _ _ = _
  unfold mul
  exact (exists_mul (sampledSystem₂ N A) (sampledSystem₂ N' A')).choose_spec S _ _ _ _ n a n' a' rfl rfl

theorem _root_.RankTwoForms.sampled_mul_of_disjoint [HasLim A] [HasLim A'] (d : Disjoint S T) (n : On S N) (a : ∀ z, On S (A z)) (n' : On T N')
    (a' : ∀ z, On T (A' z)) : sampledSystem₂ N A * sampledSystem₂ N' A' = sampledSystem₂ (N ⊓ N') fun z => A z ⊔ A' z := sampledSystem_mul n a (On.compl n' d) fun z => On.compl (a' z) d

theorem exists_pair (X Y : Samp K P) : ∃ (N A N' A' : _) (_ : HasLim A) (_ : HasLim A') (S : Set Site), S.Countable ∧ On S N ∧ (∀ z, On S (A z)) ∧
    On Sᶜ N' ∧ (∀ z, On Sᶜ (A' z)) ∧ sampledSystem₂ N A = X ∧ sampledSystem₂ N' A' = Y := by
  obtain ⟨N, A, S, s, -, n, a, -, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨N', A', T, t, d, n', a', -, rfl⟩ := Y.exists_off s
  exact ⟨_, _, _, _, .of_on s a, .of_on t a', S, s, n, a, On.compl n' d, fun z => On.compl (a' z) d, rfl, rfl⟩

protected theorem mul_comm (X Y : Samp K P) : X * Y = Y * X := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  rw [sampledSystem_mul n a n' a', sampledSystem_mul n' a' (by rwa [compl_compl]) (by rwa [compl_compl])]; simp only [inf_comm, sup_comm]

protected theorem mul_one (X : Samp K P) : X * 1 = X := by
  induction X using ind with | _ N A =>
  rw [one_def, sampledSystem_mul (on_univ N) (fun _ => on_univ _) (Class.top _) fun _ => Class.bot _]; simp

instance : CommMonoid (Samp K P) where
  mul_comm := Samp.mul_comm
  mul_one := Samp.mul_one
  one_mul X := (Samp.mul_comm ..).trans X.mul_one
  mul_assoc X Y Z := by
    obtain ⟨N, A, S, s, -, n, a, -, rfl⟩ := X.exists_off Set.countable_empty
    obtain ⟨N', A', T, t, d, n', a', -, rfl⟩ := Y.exists_off s
    obtain ⟨M, B, U, u, e, m, b, -, rfl⟩ := Z.exists_off (s.union t)
    have ⟨e₁, e₂⟩ := Set.disjoint_union_left.1 e
    have := HasLim.of_on s a; have := HasLim.of_on t a'; have := HasLim.of_on u b
    rw [sampled_mul_of_disjoint d n a n' a', sampled_mul_of_disjoint e₂ n' a' m b,
      sampled_mul_of_disjoint e (Class.inf _ (On.inl n) (On.inr n')) (fun z => Class.sup _ (On.inl (a z)) (On.inr (a' z))) m b,
      sampled_mul_of_disjoint (Set.disjoint_union_right.2 ⟨d, e₁⟩) n a (Class.inf _ (On.inl n') (On.inr m)) fun z => Class.sup _ (On.inl (a' z)) (On.inr (b z))]
    simp only [inf_assoc, sup_assoc]

variable (X Y : Samp K P) (w : Weight P) (Λ : ℝ)

def size : ℝ := rk X.source

def rank (z : P) : ℝ := exc X.source (X.kernel z)

def hull : ℝ := w.hull Λ X.source X.kernel

def deficit : ℝ := Λ * w X.rank - X.hull w Λ

def map (x : Galois.Point K K') : Samp K' P := sampledSystem₂ (x X.source) fun z => x (X.kernel z)

def IsSub : Prop := ∃ (J N A : _) (_ : HasLim A), J ≤ N ∧ sampledSystem₂ J A = X ∧ sampledSystem₂ N A = Y

def Iso : Prop := ∃ (N N' A R : _) (_ : HasLim A), GraphIso R ⊥ N ⊥ N' ∧ sampledSystem₂ N A = X ∧ sampledSystem₂ N' (fun z => R.relImage (A z)) = Y

end Samp
end RankTwoForms
