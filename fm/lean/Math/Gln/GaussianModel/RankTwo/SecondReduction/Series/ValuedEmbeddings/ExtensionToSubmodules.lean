import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ValuedSubfields
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.GreatestSubspace

noncomputable section
open RankTwoForms GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  {P Q : Class K} {σ : PartialRankEmbedding P K'} {X : K.Sub ι} {M N : K.Mod ι} {M' N' : K'.Mod ι} {r : ℝ}

namespace RankTwoForms.ValuedField

def ballImage (t : κ → ℝ) (R : K.Sub (κ ⊕ ι)) : K.Mod ι := (sub R).relImage (polyball t)

section
variable (t : κ → ℝ) (R : K.Sub (κ ⊕ ι))

theorem ballImage_inf (u : μ → ℝ) (S : K.Sub (μ ⊕ ι)) :
    ballImage (Sum.elim t u) (R.comap (Mat.fst.prod 1) ⊓ S.comap (Mat.snd.prod 1)) = ballImage t R ⊓ ballImage u S := by
  ext; simp [ballImage, polyball_elim, (Equiv.sumArrowEquivProdArrow κ μ _).symm.surjective.exists]; grind

theorem ballImage_comp (S : K.Sub (ι ⊕ μ)) : ballImage t (S.relComp R) = (sub S).relImage (ballImage t R) := by simp [ballImage]

theorem ballImage_sub (X : K.Sub ι) : ballImage t (X.comap .snd) = sub X := by ext; simpa [ballImage] using fun _ => ⟨0, zero_mem _⟩

theorem sub_le_ballImage : sub X ≤ ballImage t R ↔ X ≤ R.relImage ⊥ := by
  obtain ⟨s, -, -, l⟩ := (eventually_polyball (K := K) t).exists
  refine ⟨fun h => (sub_le_relImage_ball R).1 ((sub_le_twist (t := -s)).1 (h.trans ?_)), fun h => (sub.mono h).trans ?_⟩ <;>
    simp [ballImage] <;> gcongr
  exact bot_le

theorem ballImage_pair (z : sub (R.relImage ⊥) ≤ N) : ∃ A : K.Mod (κ ⊕ ι), A.map .snd = ballImage t R ∧ A.map .fst = polyball t ⊓ sub (R.map .fst) ∧
    A ⊓ N.comap .snd = A ⊓ ((sub R).relPreimage N).comap .fst := by
  refine ⟨(polyball t).comap .fst ⊓ sub R, rfl, ?_, rel_ext fun x y => ?_⟩
  · ext; rw [mem_inf, Hom.map_map, mem_map_fst, mem_map_fst]; simp
  simp only [rel_inf, rel_comap_fst, rel_comap_snd, mem_relPreimage]
  exact and_congr_right fun r => ⟨fun m => ⟨y, m, r.2⟩, fun ⟨u, m, q⟩ => by
    simpa using add_mem (show y - u ∈ N from z (by simpa using r.2.sub q)) m⟩

theorem ballImage_le_iff (z : sub (R.relImage ⊥) ≤ N) : ballImage t R ≤ N ↔ polyball t ⊓ sub (R.map .fst) ≤ (sub R).relPreimage N := by
  obtain ⟨A, a, b, e⟩ := ballImage_pair t R z
  rw [← a, ← b, map_le_iff, map_le_iff, ← inf_eq_left, e, inf_eq_left]

theorem len_ballImage (w : ballImage t R ≲ N) : polyball t ⊓ sub (R.map .fst) ≲ (sub R).relPreimage N ∧
    len (ballImage t R) N = len (polyball t ⊓ sub (R.map .fst)) ((sub R).relPreimage N) := by
  obtain ⟨A, a, b, e⟩ := ballImage_pair t R (sub_within_iff.1 (((sub_le_ballImage t R).2 le_rfl).trans_within w))
  rw [← a] at w ⊢
  have v := map_within_iff.2 ((e ▸ (by simpa using map_within_iff.1 w : A ≲ A ⊓ N.comap .snd)).trans_le inf_le_right)
  rw [← b, len_map _ _ _ w, len_map _ _ _ v]; exact ⟨v, len_congr_right e⟩

end

theorem SameLengthsAtAllDepths.len_ballImage {R : K.Sub (κ ⊕ ι)} {R' : K'.Sub _} (h : SameLengthsAtAllDepths R R') (t r s) :
    len (ballImage t R' ⊓ ball r) (ball s) = len (ballImage t R ⊓ ball r) (ball s) := by
  let u : κ ⊕ ι → ℝ := Sum.elim t fun _ => r
  obtain ⟨n, ⟨-, -, l⟩, -, -, l'⟩ := ((eventually_polyball (K := K) u).and (eventually_polyball (K := K') u)).exists
  have e {K : Lin} [Tensor K] [ValuedField K] (R : K.Sub (κ ⊕ ι)) (l : (polyball u : K.Mod _) ≤ ball (-n)) :
      len (ballImage t R ⊓ ball r) (ball s) = len (lat R ⊓ twist n (polyball u)) ((ball (n + s)).comap .snd) := by
    have : ballImage t R ⊓ ball r = (sub R ⊓ polyball u).map .snd := by
      ext; rw [mem_map_snd, polyball_elim, polyball_const]; simp only [ballImage, rel_inf, rel_prod, mem_inf, mem_relImage]; tauto
    have b : twist n (polyball u : K.Mod _) ≤ ball 0 := twist_le_iff.2 (by simpa using l)
    rw [← len_map .., ← len_twist n .., this, lat, inf_assoc, inf_eq_right.2 b]; simp
  rw [e R l, e R' l', h.len_inf (.twist n (.polyball u)) (.comap _ (.ball _))]

variable (σ) in
def SameBallImagePresentation (M : K.Mod ι) (M' : K'.Mod ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (t : κ → ℝ) (R : _), P R ∧ ballImage t R = M ∧ ballImage t (σ R) = M'

namespace SameBallImagePresentation

protected theorem sub (x : P X) : SameBallImagePresentation σ (sub X) (sub (σ X)) := ⟨ι, ‹_›, 0, X.comap .snd, P.comap x, by simp [x, ballImage_sub]⟩

protected theorem polyball (t : ι → ℝ) : SameBallImagePresentation σ (polyball t) (polyball t) := ⟨ι, ‹_›, t, relOfMat 1, by simp, by simp [ballImage]⟩

protected theorem ball (s : ℝ) : SameBallImagePresentation σ (ball s : K.Mod ι) (ball s) := by simpa using SameBallImagePresentation.polyball (σ := σ) fun _ : ι => s

protected theorem inf : SameBallImagePresentation σ M M' → SameBallImagePresentation σ N N' → SameBallImagePresentation σ (M ⊓ N) (M' ⊓ N') := by
  rintro ⟨_, _, t, R, r, rfl, rfl⟩ ⟨_, _, u, S, s, rfl, rfl⟩
  exact ⟨_, inferInstance, _, _, by in_class, ballImage_inf .., by simp (disch := in_class) [ballImage_inf]⟩

protected theorem relImage {S : K.Sub (ι ⊕ κ)} (s : P S) : SameBallImagePresentation σ M M' → SameBallImagePresentation σ ((sub S).relImage M) ((sub (σ S)).relImage M') := by
  rintro ⟨_, _, t, R, r, rfl, rfl⟩; exact ⟨_, inferInstance, _, _, P.relComp s r, ballImage_comp .., by simp [s, r, ballImage_comp]⟩

protected theorem relPreimage {S : K.Sub (κ ⊕ ι)} (s : P S) (m : SameBallImagePresentation σ M M') : SameBallImagePresentation σ ((sub S).relPreimage M) ((sub (σ S)).relPreimage M') := by
  simpa [s] using m.relImage (P.relSymm s)

protected theorem map (f : Mat ι κ) (m : SameBallImagePresentation σ M M') : SameBallImagePresentation σ (M.map f) (M'.map f) := by simpa using m.relImage (S := relOfMat f) (by simp)

protected theorem comap (f : Mat κ ι) (m : SameBallImagePresentation σ M M') : SameBallImagePresentation σ (M.comap f) (M'.comap f) := by
  simpa using m.relPreimage (S := relOfMat f) (by simp)

protected theorem sup (m : SameBallImagePresentation σ M M') (n : SameBallImagePresentation σ N N') : SameBallImagePresentation σ (M ⊔ N) (M' ⊔ N') := by
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map]; exact ((m.comap _).inf (n.comap _)).map _

protected theorem twist (s : ℝ) : SameBallImagePresentation σ M M' → SameBallImagePresentation σ (twist s M) (twist s M') := by
  rintro ⟨_, _, t, R, r, rfl, rfl⟩; exact ⟨_, inferInstance, (s + t ·), R, r, by simp [ballImage]⟩

variable (m : SameBallImagePresentation σ M M') (n : SameBallImagePresentation σ N N') (h : σ.IsValued)
include m n h

theorem len_sup_ball (l : M ≤ ball r) (l' : M' ≤ ball r) (s) : len M' (N' ⊔ ball s) = len M (N ⊔ ball s) := by
  have e {M : K.Mod ι} {M'} (m : SameBallImagePresentation σ M M') (l : M ≤ ball r) (l' : M' ≤ ball r) : len M' (ball s) = len M (ball s) := by
    obtain ⟨_, _, t, R, x, rfl, rfl⟩ := m
    simpa only [inf_eq_left.2 l, inf_eq_left.2 l'] using (h.same x).len_ballImage t r s
  linarith [e m l l', e (m.inf (n.sup (.ball s))) (inf_le_of_left_le l) (inf_le_of_left_le l'),
    len_eq_of_le_right M (le_sup_right : ball s ≤ N ⊔ _), len_eq_of_le_right M' (le_sup_right : ball s ≤ N' ⊔ _)]

theorem mono (l : M ≤ N) : M' ≤ N' := by
  obtain ⟨_, _, t, R, x, rfl, rfl⟩ := m
  obtain ⟨r, ⟨-, -, b⟩, -, -, b'⟩ := ((eventually_polyball (K := K) t).and (eventually_polyball (K := K') t)).exists
  have z := ((sub_le_ballImage t R).2 le_rfl).trans l
  refine (ballImage_le_iff _ _ ?_).2 (le_of_forall_le_sup_ball fun s => le_of_len (by within) ?_)
  · obtain ⟨_, _, u, S, y, rfl, rfl⟩ := n
    rw [sub_le_ballImage, relImage_bot, relImage_bot] at z ⊢
    simpa only [σ.map_comap, x, y] using σ.mono (P.comap x) (P.comap y) z
  rw [← σ.map_map _ x, ((SameBallImagePresentation.polyball t).inf (.sub (P.map x))).len_sup_ball (n.relPreimage x) h (inf_le_of_left_le b) (inf_le_of_left_le b'),
    len_of_le (le_sup_of_le_left ((ballImage_le_iff _ _ z).1 l))]

theorem within (w : M ≲ N) : M' ≲ N' := w.imp fun t => (m.twist t).mono n h

theorem len_eq (w : M ≲ N) : len M' N' = len M N := by
  have w' := m.within n h w
  obtain ⟨_, _, t, R, x, rfl, rfl⟩ := m
  obtain ⟨r, ⟨-, -, b⟩, -, -, b'⟩ := ((eventually_polyball (K := K) t).and (eventually_polyball (K := K') t)).exists
  rw [(len_ballImage _ _ w).2, (len_ballImage _ _ w').2]
  refine tendsto_nhds_unique ((tendsto_len_sup_ball _ _ (len_ballImage _ _ w').1).congr fun s => ?_) (tendsto_len_sup_ball _ _ (len_ballImage _ _ w).1)
  rw [← σ.map_map _ x, ((SameBallImagePresentation.polyball t).inf (.sub (P.map x))).len_sup_ball (n.relPreimage x) h (inf_le_of_left_le b) (inf_le_of_left_le b')]

end SameBallImagePresentation
end RankTwoForms.ValuedField

namespace GaussianFoundations.Class

theorem exists_sameBallImagePresentation_iff (σ : PartialRankEmbedding P K') : (∃ M', SameBallImagePresentation σ M M') ↔ SameBallImagePresentation (.id P) M M :=
  ⟨fun ⟨_, _, _, t, R, r, e, _⟩ => ⟨_, inferInstance, t, R, r, e, e⟩, fun ⟨_, _, t, R, r, e, _⟩ => ⟨_, _, ‹_›, t, R, r, e, rfl⟩⟩

variable (P) in
def mods : Class (Data.lin K) := ⟨fun M => SameBallImagePresentation (.id P) M M, fun {ι} _ => by simpa using SameBallImagePresentation.sub (ι := ι) (σ := .id P) P.top, .inf, .map _, .comap _⟩

@[simp] theorem submoduleClass_sub (x : P X) : P.mods (sub X) := SameBallImagePresentation.sub (σ := .id P) x
@[simp] theorem submoduleClass_ball (t : ℝ) : P.mods (ball t : K.Mod ι) := SameBallImagePresentation.ball t
@[simp] theorem submoduleClass_lat (x : P X) : P.mods (lat X) := P.mods.inf (submoduleClass_sub x) (submoduleClass_ball 0)
@[simp] theorem submoduleClass_twist (t : ℝ) (m : P.mods M) : P.mods (twist t M) := SameBallImagePresentation.twist t m

theorem submoduleClass_mono (l : P ≤ Q) : P.mods ≤ Q.mods := fun _ _ _ ⟨_, _, t, R, r, e⟩ => ⟨_, inferInstance, t, R, l r, e⟩

theorem span_mem_of_submoduleClass : P.mods M → P (ValuedField.span M) := fun ⟨_, _, _, _, r, e, _⟩ => by simp [← e, ballImage]; exact P.relImage r P.top

theorem modules_move_of_perm_invariant {g} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → P (perm g X)) : P.mods M → P.mods (move g M) :=
  fun ⟨_, _, t, _, r, e, _⟩ => ⟨_, inferInstance, t, _, h r, by simp [← e, ballImage]⟩

end GaussianFoundations.Class

@[simp] theorem GaussianFoundations.Galois.SubField.subField_modules_move {F : SubField K} (g) (m : F.mods M) : F.mods (move g M) := Class.modules_move_of_perm_invariant (fun _ _ _ => F.perm_mem g) m

namespace GaussianFoundations.PartialRankEmbedding.IsValued
variable (h : σ.IsValued)

include h in
theorem exists_mod : ∃ φ : PHom P.mods (Data.lin K'), ∀ {ι : Type} [Finite ι] {M : K.Mod ι} {M'}, SameBallImagePresentation σ M M' → φ M = M' := by
  let φ (ι : Type) [Finite ι] (M : K.Mod ι) := Classical.epsilon (SameBallImagePresentation σ M)
  have r (ι : Type) [Finite ι] (M) (m : P.mods M) : SameBallImagePresentation σ M (φ ι M) := Classical.epsilon_spec ((Class.exists_sameBallImagePresentation_iff σ).2 m)
  have e {ι : Type} [Finite ι] {M : K.Mod ι} {M'} (m : SameBallImagePresentation σ M M') : φ ι M = M' :=
    have n := r ι M ((Class.exists_sameBallImagePresentation_iff σ).1 ⟨_, m⟩); (n.mono m h le_rfl).antisymm (m.mono n h le_rfl)
  exact ⟨⟨φ _, fun m n => e ((r _ _ m).inf (r _ _ n)), fun f _ m => e ((r _ _ m).map f), fun f _ m => e ((r _ _ m).comap f)⟩, e⟩

def mod : PHom P.mods (Data.lin K') := h.exists_mod.choose

theorem mod_eq (m : SameBallImagePresentation σ M M') : h.mod M = M' := h.exists_mod.choose_spec m

theorem sameBallImagePresentation_mod (m : P.mods M) : SameBallImagePresentation σ M (h.mod M) := have ⟨_, r⟩ := (Class.exists_sameBallImagePresentation_iff σ).2 m; h.mod_eq r ▸ r

@[simp] theorem mod_sub (x : P X) : h.mod (sub X) = sub (σ X) := h.mod_eq (.sub x)
@[simp] theorem mod_ball (t : ℝ) : h.mod (ball t : K.Mod ι) = ball t := h.mod_eq (.ball t)
@[simp] theorem mod_lat (x : P X) : h.mod (lat X) = lat (σ X) := h.mod_eq (.inf (.sub x) (.ball 0))
@[simp] theorem mod_twist (t : ℝ) (m : P.mods M) : h.mod (twist t M) = twist t (h.mod M) := h.mod_eq ((h.sameBallImagePresentation_mod m).twist t)

@[simp] theorem span_mod (m : P.mods M) : span (h.mod M) = σ (span M) := by
  obtain ⟨_, _, t, R, r, rfl, e⟩ := h.sameBallImagePresentation_mod m; rw [← e]; simp [ballImage, r]

theorem sameBallImagePresentation_symm_mod (m : P.mods M) : SameBallImagePresentation σ.symm (h.mod M) M :=
  have ⟨_, _, t, _, r, e, e'⟩ := h.sameBallImagePresentation_mod m; ⟨_, inferInstance, t, _, σ.range_self r, e', by rwa [σ.symm_apply_apply r]⟩

theorem mod_mem (m : P.mods M) : σ.range.mods (h.mod M) := (Class.exists_sameBallImagePresentation_iff σ.symm).1 ⟨_, h.sameBallImagePresentation_symm_mod m⟩

theorem symm_mod (m : P.mods M) : h.symm.mod (h.mod M) = M := h.symm.mod_eq (h.sameBallImagePresentation_symm_mod m)

@[simp] theorem mod_le_iff (m : P.mods M) (n : P.mods N) : h.mod M ≤ h.mod N ↔ M ≤ N :=
  ⟨(h.sameBallImagePresentation_symm_mod m).mono (h.sameBallImagePresentation_symm_mod n) h.symm, (h.sameBallImagePresentation_mod m).mono (h.sameBallImagePresentation_mod n) h⟩

@[simp] theorem mod_inj (m : P.mods M) (n : P.mods N) : h.mod M = h.mod N ↔ M = N := by simp [le_antisymm_iff, m, n]

@[simp] theorem mod_within_iff (m : P.mods M) (n : P.mods N) : h.mod M ≲ h.mod N ↔ M ≲ N :=
  exists_congr fun t => by rw [← h.mod_twist t m, h.mod_le_iff (Class.submoduleClass_twist t m) n]

theorem len_mod (m : P.mods M) (n : P.mods N) (w : M ≲ N := by within) : len (h.mod M) (h.mod N) = len M N := (h.sameBallImagePresentation_mod m).len_eq (h.sameBallImagePresentation_mod n) h w

theorem mod_congr {τ : PartialRankEmbedding Q K'} (k : τ.IsValued) (e : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → Q X ∧ τ X = σ X) (m : P.mods M) : k.mod M = h.mod M :=
  have ⟨_, _, t, _, r, a⟩ := h.sameBallImagePresentation_mod m; k.mod_eq ⟨_, inferInstance, t, _, (e r).1, (e r).2 ▸ a⟩

theorem comp_mod {K'' : Lin} [Tensor K''] [ValuedField K''] {P' : Class K'} {τ : PartialRankEmbedding P' K''} (k : τ.IsValued) (l) (m : P.mods M) :
    (h.comp k l).mod M = k.mod (h.mod M) :=
  have ⟨_, _, t, _, r, a⟩ := h.sameBallImagePresentation_mod m; (h.comp k l).mod_eq ⟨_, inferInstance, t, _, r, a.1, (k.mod_eq ⟨_, inferInstance, t, _, l r, a.2, rfl⟩).symm⟩

theorem mod_move_of {g} (e : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → P (perm g X) ∧ σ (perm g X) = perm g (σ X)) (m : P.mods M) :
    h.mod (move g M) = move g (h.mod M) :=
  have ⟨_, _, t, _, r, a, b⟩ := h.sameBallImagePresentation_mod m; h.mod_eq ⟨_, inferInstance, t, _, (e r).1, by simp [← a, ballImage], by simp [← b, (e r).2, ballImage]⟩

@[simp] theorem mod_move {F : SubField K} {σ : PartialFieldEmb F K'} (h : σ.IsValued) (g) (m : F.mods M) : h.mod (move g M) = move g (h.mod M) :=
  h.mod_move_of (fun _ _ _ x => ⟨F.perm_mem g x, σ.map_perm g x⟩) m

end GaussianFoundations.PartialRankEmbedding.IsValued
