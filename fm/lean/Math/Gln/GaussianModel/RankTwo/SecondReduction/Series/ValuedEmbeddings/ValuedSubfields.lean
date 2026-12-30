import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ReducedTests
import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {L L' K K' K'' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {s θ : ℝ}

structure Pairing (L L' : Lin) where
  Rel : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι → Prop
  top {ι : Type} [Finite ι] : Rel (⊤ : L.Sub ι) ⊤
  prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} {X' Y'} : Rel X X' → Rel Y Y' → Rel (X.prod Y) (X'.prod Y')

namespace Pairing
variable (b : Pairing L L') {X Y : L.Sub ι} {X' Y' : L'.Sub ι}

def Expr (Y : L.Sub ι) (Y' : L'.Sub ι) : Prop := ∃ (κ μ : Type) (_ : Finite κ) (_ : Finite μ) (X X' : _) (g : Mat κ μ) (f : Mat κ ι),
  b.Rel X X' ∧ (X ⊓ Lin.Sub.ker g).map f = Y ∧ (X' ⊓ Lin.Sub.ker g).map f = Y'

variable {b} in
theorem Expr.of (r : b.Rel X X') : b.Expr X X' := by refine ⟨ι, ι, _, ‹_›, _, _, 0, 1, r, ?_, ?_⟩ <;> ext <;> simp

def matching [Ranked L] [Ranked L'] (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X X'⦄, b.Rel X X' → rk (X'.map f) = rk (X.map f)) :
    Matching L L' where
  Rel := b.Expr
  top := .of b.top
  inf := by
    rintro ι _ _ _ _ _ ⟨κ, _, _, _, _, _, g, f, r, rfl, rfl⟩ ⟨μ, _, _, _, _, _, g', f', r', rfl, rfl⟩
    refine ⟨_, _, _, inferInstance, _, _, ((g.comp .fst).pair (g'.comp .snd)).pair (f.comp .fst - f'.comp .snd), f.comp .fst, b.prod r r', ?_, ?_⟩ <;>
      ext <;> simp [(Equiv.sumArrowEquivProdArrow κ μ _).symm.surjective.exists, ← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero] <;> grind
  map k := by
    rintro _ _ ⟨κ, _, _, _, _, _, g, f, r, rfl, rfl⟩
    refine ⟨_, _, _, ‹_›, _, _, g, k.comp f, r, ?_, ?_⟩ <;> ext <;> simp
  comap {ι _ _ _} k := by
    rintro _ _ ⟨κ, _, _, _, _, _, g, f, r, rfl, rfl⟩
    refine ⟨_, _, _, inferInstance, _, _, (g.comp .fst).pair (f.comp .fst - k.comp .snd), .snd, b.prod r b.top, ?_, ?_⟩ <;>
      ext <;> simp [(Equiv.sumArrowEquivProdArrow κ ι _).symm.surjective.exists, ← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero, and_assoc]
  rk_eq := by
    rintro ι _ _ _ ⟨κ, _, _, _, _, _, g, f, r, rfl, rfl⟩
    have e {L : Lin} [Ranked L] (X : L.Sub κ) : rk ((X ⊓ Lin.Sub.ker g).map f) = rk (X.map (g.pair f)) - rk (X.map g) := by
      have : X ⊓ Lin.Sub.ker g ⊓ Lin.Sub.ker f = X ⊓ Lin.Sub.ker (g.pair f) := by ext; simp [← Sum.elim_zero_zero, Sum.elim_eq_iff, and_assoc]
      linarith [this ▸ rk_exact f (X ⊓ Lin.Sub.ker g), rk_exact g X, rk_exact (g.pair f) X]
    rw [e, e, h _ r, h _ r]

end Pairing

theorem _root_.GaussianFoundations.Matching.exists_partialFieldEmb_of_matching [Sited L] [Sited L'] [Complete L'] (m : Matching L L')
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (g) ⦃X : L.Sub ι⦄ ⦃X'⦄, m.Rel X X' → m.Rel (perm g X) (perm g X')) :
    ∃ (F : SubField L) (σ : PartialFieldEmb F L'), (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ ⦃X'⦄, m.Rel X X' → F X ∧ σ X = X') ∧
      ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → (X, σ X) ∈ closure {p : _ × _ | m.Rel p.1 p.2} := by
  obtain ⟨φ, e⟩ := m.exists_pEmb le_rfl
  have r ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ ⦃X'⦄ (r : m.Rel X X') : m.dom.closure X ∧ φ.closure X = X' :=
    ⟨m.dom.le_closure ⟨_, r⟩, (φ.closure_apply ⟨_, r⟩).trans (e r)⟩
  have p (g) : m.dom.closure ≤ m.dom.closure.preimage (perm g).toHom :=
    (m.dom.closed_closure.preimage (perm g)).closure_le.2 fun _ _ _ ⟨_, x⟩ => (r (h g x)).1
  refine ⟨⟨_, m.dom.closed_closure, fun g _ x => p g x⟩, ⟨φ.closure, fun g _ x => ?_⟩, r, fun ι _ X x => ?_⟩
  · exact PartialRankEmbedding.ext_closure (φ.closure.comp ((perm g).toPartialRankEmbedding _) (p g)) ((perm g).compPEmb φ.closure)
      (fun _ ⟨_, x⟩ => (r (h g x)).2.trans (congrArg _ (r x).2.symm)) x
  · exact (continuousWithinAt_id.prodMk ((φ.closure.continuousOn X x).mono subset_closure)).mem_closure x fun _ ⟨_, y⟩ => show m.Rel _ (φ.closure _) from (r y).2 ▸ y

variable [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor K''] [ValuedField K'']

theorem ValuedField.eq_ball_of_len {M : K.Mod ι} (l : M ≤ ball 0) (p : 0 ≤ s) (h : ∀ θ > 0, len M (ball θ) = len (ball s : K'.Mod ι) (ball θ)) :
    M = ball s := by
  have k : M ≤ ball s := p.eq_or_lt.elim (· ▸ l) fun p => le_of_len (by within) (by simp [h s p])
  have e := len_eq_of_le_left k (ball (1 + s))
  rw [h _ (by positivity), len_ball_ball (by simp), len_ball_ball (by simp)] at e
  exact k.antisymm (nakayama (le_of_len (by within) (by rw [twist_ball]; linarith)) one_pos)

theorem ValuedField.polyball_eq_sup [Fintype ι] (t : ι → ℝ) :
    (polyball t : K.Mod ι) = Finset.univ.sup fun i => (ball (t i) : K.Mod Unit).map (.extend fun _ => i) := by
  classical
  have e (i : ι) (x : Unit → (Data.lin K).M) : (Mat.extend fun _ => i).app x = Pi.single i (x ()) := by
    ext; simp [Function.extend_def, Pi.single_apply, eq_comm]; rfl
  refine le_antisymm (fun x m => ?_) (Finset.sup_le fun i _ => map_le_iff.2 fun x m => Lin.Sub.mem_comap.2 (mem_polyball.2 fun k => ?_))
  · rw [← Finset.univ_sum_single x]
    exact sum_mem fun i u => Finset.le_sup (α := K.Mod ι) u (Lin.Sub.mem_map.2 ⟨_, mem_polyball.1 m i, e ..⟩)
  · rw [e]; by_cases h : k = i <;> simp [h]; all_goals first | exact m | exact zero_mem _

theorem ValuedField.rel_polyball {R : K.Mod ι → K'.Mod ι → Prop} (bot : R ⊥ ⊥)
    (sup : ∀ {M N : K.Mod ι} {M' N'}, R M M' → R N N' → R (M ⊔ N) (M' ⊔ N')) {t : ι → ℝ}
    (h : ∀ i (f : Mat Unit ι), R ((ball (t i)).map f) ((ball (t i)).map f)) : R (polyball t) (polyball t) := by
  have := Fintype.ofFinite ι
  rw [polyball_eq_sup, polyball_eq_sup]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact bot
  | cons i _ _ k => simpa only [Finset.sup_cons] using sup (h i _) k

theorem ValuedField.map_lat_prod {μ : Type} [Finite μ] (f : Mat ι μ) (g : Mat κ μ) (X : K.Sub ι) (Y : K.Sub κ) :
    (lat (X.prod Y)).map (f.comp .fst + g.comp .snd) = (lat X).map f ⊔ (lat Y).map g := by
  ext; simp [Lin.Sub.mem_sup, (Equiv.sumArrowEquivProdArrow ι κ _).symm.surjective.exists, and_assoc]

theorem ValuedField.map_lat_eq_ball {X : K.Sub ι} {X' : K'.Sub ι} {f : Mat ι κ} (e : (lat X).map f = ball s) (p : 0 ≤ s)
    (h : ∀ θ > 0, test θ f X' = test θ f X) : (lat X').map f = ball s :=
  eq_ball_of_len (K' := K) (map_le_ball f (lat_le_ball _)) p fun θ q => by rw [← e, ← mul_test .., ← mul_test .., h θ q]

theorem Pairing.sameTests_of_rel (b : Pairing K K') (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X X'⦄, b.Rel X X' → ∀ θ > 0, test θ f X' = test θ f X)
    (twists : ∀ t : ℚ, 0 < t → ∃ (ι : Type) (_ : Finite ι) (Z Z' : _) (f : Mat ι Unit), b.Rel Z Z' ∧ (lat Z).map f = ball t)
    {X : K.Sub ι} {X'} (r : b.Rel X X') : SameLengthsAtAllDepths X X' := by
  rintro _ _ ⟨κ, _, f, t, rfl, rfl⟩
  have w {K : Lin} [Tensor K] [ValuedField K] (X : K.Sub ι) (t) : (lat X).map f ≲ polyball t :=
    (map_le_ball f (lat_le_ball X)).trans_within (SameCongruences.polyball (K' := K) t).ball_within
  rw [← len_map _ _ _ (w ..), ← len_map _ _ _ (w ..)]
  refine (DenseRange.piMap fun _ : κ => Rat.denseRange_cast (𝕜 := ℝ)).induction_on t (isClosed_eq
    (continuous_len continuous_const continuous_polyball (w X')) (continuous_len continuous_const continuous_polyball (w X))) fun t => ?_
  obtain ⟨μ, _, Z, Z', g, z, e, e'⟩ := rel_polyball (t := fun i => max (t i : ℝ) 0)
    (R := fun M M' => ∃ (μ : Type) (_ : Finite μ) (Z : K.Sub μ) (Z' g : _), b.Rel Z Z' ∧ (lat Z).map g = M ∧ (lat Z').map g = M')
    (by refine ⟨_, _, _, _, 0, r, ?_, ?_⟩ <;> exact le_bot_iff.1 (map_le_iff.2 fun _ _ => by simp))
    (fun ⟨_, _, _, _, f, r, e⟩ ⟨_, _, _, _, g, r', e'⟩ => ⟨_, _, _, _, f.comp .fst + g.comp .snd, b.prod r r', by simp only [map_lat_prod, e, e', and_self]⟩)
    fun i k => by
      obtain l | p := le_or_gt (t i) 0
      · exact ⟨_, _, _, _, k, b.top, by simp [l]⟩
      obtain ⟨_, _, Z, Z', g, z, e⟩ := twists _ p
      rw [max_eq_left (mod_cast p.le), ← e, ← map_lat_eq_ball e (mod_cast p.le) (h g z)]
      refine ⟨_, _, _, _, k.comp g, z, ?_, ?_⟩ <;> ext <;> simp
  obtain ⟨s, ⟨p, l, -⟩, -, l', -⟩ := ((eventually_polyball (K := K) fun i => max (t i : ℝ) 0).and (eventually_polyball (K := K') fun i => max (t i : ℝ) 0)).exists
  have k {K : Lin} [Tensor K] [ValuedField K] (X : K.Sub ι) {Z : K.Sub μ} (e : (lat Z).map g = polyball fun i => max (t i : ℝ) 0) (l : ball s ≤ (lat Z).map g) :
      len ((lat X).map f) (polyball (t ·)) = s * test s (f.comp .fst + g.comp .snd) (X.prod Z) - s * test s g Z := by
    rw [mul_test .., mul_test .., map_lat_prod, len_sup_eq .., add_sub_cancel_right, sup_eq_left.2 l, e, polyball_max, polyball_const,
      len_inf_of_le (map_le_ball f (lat_le_ball X))]
  exact (k X' e' (e' ▸ l')).trans (by rw [h _ (b.prod r z) s p, h _ z s p]; exact (k X e (e ▸ l)).symm)

def _root_.GaussianFoundations.Class.HasTwists (P : Class K) : Prop := ∀ t : ℚ, 0 < t → ∃ Z : K.Sub (Unit ⊕ Unit), P Z ∧ (lat Z).map .snd = ball t

theorem ValuedField.map_lat_scalarGraph (p : 0 ≤ s) : (lat (scalarGraph s : K.Sub _)).map .snd = ball s := by
  have e : (scalarRel s : K.Sub (Unit ⊕ Unit)) = scalarGraph s := by ext x; simp [scalarRel, show Sum.map (fun _ => ()) (fun _ => ()) = @id (Unit ⊕ Unit) from Sum.map_id_id]
  have h := twist_eq_relImage s (ball 0 : K.Mod Unit)
  rw [e, twist_ball, add_zero] at h
  rw [← inf_eq_left.2 (ball_le_ball (K := K) (ι := Unit) p), h]
  ext; rw [mem_map_snd, lat, ← ball_prod]; simp only [rel_inf, rel_prod, mem_inf, mem_relImage]; tauto

theorem _root_.GaussianFoundations.Class.HasTwists.of_scalar {P : Class K} (h : ∀ t : ℚ, P (scalarGraph t)) : P.HasTwists :=
  fun t p => ⟨_, h t, map_lat_scalarGraph (mod_cast p.le)⟩

theorem _root_.GaussianFoundations.Class.HasTwists.mono {P Q : Class K} (h : P.HasTwists) (l : P ≤ Q) : Q.HasTwists := fun t p => (h t p).imp fun _ h => ⟨l h.1, h.2⟩

structure _root_.GaussianFoundations.PartialRankEmbedding.IsValued {P : Class K} (σ : PartialRankEmbedding P K') : Prop where
  same {ι : Type} [Finite ι] {X : K.Sub ι} : P X → SameLengthsAtAllDepths X (σ X)

theorem Pairing.exists_isValued (b : Pairing K K') (copy : ∀ ⦃ι : Type⦄ [Finite ι] (g) ⦃X : K.Sub ι⦄ ⦃X'⦄, b.Rel X X' → b.Rel (perm g X) (perm g X'))
    (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X X'⦄, b.Rel X X' → ∀ θ > 0, test θ f X' = test θ f X)
    (twists : ∀ t : ℚ, 0 < t → ∃ (ι : Type) (_ : Finite ι) (Z Z' : _) (f : Mat ι Unit), b.Rel Z Z' ∧ (lat Z).map f = ball t) :
    ∃ (F : SubField K) (σ : PartialFieldEmb F K'), σ.IsValued ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄ ⦃X'⦄, b.Rel X X' → F X ∧ σ X = X' := by
  obtain ⟨F, σ, e, c⟩ := (b.matching fun _ _ _ _ f _ _ r => (b.sameTests_of_rel h twists r).rk_map f).exists_partialFieldEmb_of_matching <| by
    rintro _ _ u _ _ ⟨_, _, _, _, _, _, g, f, r, rfl, rfl⟩; exact ⟨_, _, _, ‹_›, _, _, g, f, copy u r, by simp⟩
  refine ⟨F, σ, ⟨fun x => closure_minimal ?_ SameLengthsAtAllDepths.isClosed (c x)⟩, fun _ _ _ _ r => e (Expr.of r)⟩
  rintro ⟨_, _⟩ ⟨_, _, _, _, _, _, g, f, r, rfl, rfl⟩
  exact ((b.sameTests_of_rel h twists r).inf_ker g).map f

end RankTwoForms

namespace GaussianFoundations.PartialRankEmbedding.IsValued
open RankTwoForms Galois Lin.Sub ValuedField

variable {K K' K'' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor K''] [ValuedField K''] {ι κ : Type} [Finite ι] [Finite κ]
  {P Q : Class K} {P' : Class K'} {σ : PartialRankEmbedding P K'} {τ : PartialRankEmbedding P' K''} {X Y : K.Sub ι}

theorem of_test (t : P.HasTwists) (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, P X → ∀ θ > 0, test θ f (σ X) = test θ f X) : σ.IsValued :=
  ⟨fun x => Pairing.sameTests_of_rel ⟨fun X X' => P X ∧ σ X = X', ⟨P.top, by simp⟩, fun x y => ⟨P.prod x.1 y.1, by simp [x, y]⟩⟩
    (fun _ _ _ _ f _ _ x => x.2 ▸ h f x.1) (fun s p => have ⟨_, z, e⟩ := t s p; ⟨_, _, _, _, _, ⟨z, rfl⟩, e⟩) ⟨x, rfl⟩⟩

protected theorem id (P : Class K) : (PartialRankEmbedding.id P).IsValued := ⟨fun _ => .refl _⟩

variable (h : σ.IsValued)
include h

protected theorem restrict (l : Q ≤ P) : (σ.restrict l).IsValued := ⟨fun x => h.same (l x)⟩

protected theorem comp (k : τ.IsValued) (m) : (τ.comp σ m).IsValued := ⟨fun x => (h.same x).trans (k.same (m x))⟩

protected theorem symm : σ.symm.IsValued := ⟨fun ⟨_, x, e⟩ => by simpa [← e, x] using (h.same x).symm⟩

theorem test_eq (x : P X) (θ : ℝ) (f : Mat ι κ) : test θ f (σ X) = test θ f X := (h.same x).test_eq f θ

theorem excMod_eq {θ} (x : P X) (y : P Y) (p : 0 < θ := by positivity) : excMod θ (σ X) (σ Y) = excMod θ X Y := by
  rw [excMod_eq_test _ _ p, excMod_eq_test _ _ p, ← h.test_eq (P.prod x y), σ.map_prod x y, σ.rk_eq y]

theorem distMod_eq {θ} (x : P X) (y : P Y) (p : 0 < θ := by positivity) : distMod θ (σ X) (σ Y) = distMod θ X Y := by
  rw [distMod, h.excMod_eq x y p, h.excMod_eq y x p, distMod]

theorem hasTwists (t : P.HasTwists) : σ.range.HasTwists := fun s p =>
  have ⟨_, z, e⟩ := t s p; ⟨_, σ.range_self z, map_lat_eq_ball e (mod_cast p.le) fun θ _ => h.test_eq z θ _⟩

end GaussianFoundations.PartialRankEmbedding.IsValued
