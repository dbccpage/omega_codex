import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.MeasureSupport
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Measure
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory Set Spectrum

variable {K Z : Lin} [Tensor K] [Complete K] [Sited Z] {V : ℕ → Type} {B : Family V Z} {i : SitedFieldEmbedding K Z} {T : ∀ n, V n → Set Site}

theorem exists_induce (B : Family V Z) {n} (e : Term V n) : ∃ R : Set Site, R.Countable ∧ ∀ (θ : Emb Z (MatrixExtension Z)) (S : Subquot Z Unit) (l) (φ : Lax Z S.lin),
    let S' : Subquot _ Unit := ⟨θ S.bot, θ S.top, l⟩
    ∀ ψ : Lax Z S'.lin, (∀ (ι : Type) [Finite ι] (X : Z.Sub ι), On R X → S'.raise (ψ X) = θ (S.raise (φ X))) →
      S'.raise (e.induce B ψ) = θ (S.raise (e.induce B φ)) := by
  induction e with
  | var a => obtain ⟨R, c, o⟩ := exists_on (B _ a); exact ⟨R, c, fun _ _ _ _ _ h => h _ _ o⟩
  | top => exact ⟨∅, by simp⟩
  | copy k e h =>
    obtain ⟨R, c, h⟩ := h
    exact ⟨_, c.image k, fun θ S l φ ψ e => h θ S l _ _ fun ι _ X o => e ι _ (On.image o k)⟩
  | inf _ _ a b =>
    obtain ⟨R, c, a⟩ := a; obtain ⟨R', c', b⟩ := b
    exact ⟨_, c.union c', fun θ S l φ ψ h => by simp [a θ S l φ ψ fun _ _ _ o => h _ _ (On.inl o), b θ S l φ ψ fun _ _ _ o => h _ _ (On.inr o)]⟩
  | map _ _ a | comap _ _ a =>
    obtain ⟨R, c, a⟩ := a
    exact ⟨R, c, fun θ S l φ ψ h => by simp [a θ S l φ ψ h, Subquot.raise_map, Subquot.raise_comap]⟩

theorem induce_eq {Y : Lin} [Sited Y] {φ : Lax Z Y} (h : ∀ (ι : Type) [Finite ι] (g) (X : Z.Sub ι), φ (perm g X) = perm g (φ X)) {n} (e : Term V n) :
    e.induce B φ = e.eval fun n a => φ (B n a) := by
  suffices ∀ g (ψ : Lax Z Y), (∀ (ι : Type) [Finite ι] (X : Z.Sub ι), ψ X = perm g (φ X)) → e.induce B ψ = perm g (e.eval fun n a => φ (B n a)) by
    simpa using this 1 φ
  induction e with
  | copy k e a => intro g ψ p; simpa [perm_mul] using a (g * k) (ψ.comp (perm k).toLax) (by simp [p, h, perm_mul])
  | inf _ _ a b => intro g ψ p; simp [a g ψ p, b g ψ p]
  | map _ _ a | comap _ _ a => intro g ψ p; simp [a g ψ p]
  | _ => intro g ψ p; simp [p]

variable [Complete Z] (rich : Rich K) (flat : FlatExt i) (c : ∀ n a, (T n a).Countable) (o : ∀ n a, On (T n a) (B n a))
include rich flat c o

theorem pieceType_flat (s : Scalars i) (b : ∀ n a, Free (B n a)) (S : Subquot Z Unit) : ((Family.ofEmb i.toEmb).join B).pieceType S ∈ flatTypes K T := by
  obtain ⟨R, r, ob⟩ := exists_on S.bot; obtain ⟨R', r', ot⟩ := exists_on S.top
  let θ (k : Equiv.Perm Site) : Emb Z (MatrixExtension Z) := (MatrixExtension.toMatrixOnSites (⇑k⁻¹ '' (R ∪ R'))).comp (perm k⁻¹)
  let P (k) : Subquot _ Unit := ⟨θ k S.bot, θ k S.top, by simpa [lt_iff_le_not_ge] using S.lt⟩
  have hide (k) {X : Z.Sub Unit} (x : On (R ∪ R') X) : On ∅ (θ k X) := On.mono (MatrixExtension.on_diff_bury (On.image x k⁻¹)) (by simp)
  let _ (k) := subquotSited (P k) (hide k (On.inl ob)) (hide k (On.inr ot))
  choose j f e using fun k => flat.flatExt_scalar_comp.subquot rich (P k) (hide k (On.inl ob)) (hide k (On.inr ot))
  let φ (k) := (P k).lax.comp (MatrixExtension.scalar Z).toLax
  have p (k) (ι : Type) [Finite ι] (g) (X : Z.Sub ι) : φ k (perm g X) = perm g (φ k X) := (P k).lift_inj.1 <| by
    have b := hide k (On.inl ob); have t := hide k (On.inr ot)
    refine .trans ?_ (lift_induce_perm (P k) b t ..).symm
    simp [φ, Subquot.lax_apply, Subquot.lift_induce, P, On.fixed b, On.fixed t]
  refine isClosed_flatTypes.mem_of_tendsto (b := far) (f := fun k => typeOver (j k) fun n a => φ k (B n a)) (tendsto_pi_nhds.2 fun x => ?_)
    (.of_forall fun k => ((f k).family _).mem c fun n a => ⟨_, subset_rfl, c n a, fun g h => by rw [← p, On.fixed (o n a) h]⟩)
  obtain ⟨U, u, h⟩ := exists_induce ((Family.ofEmb i.toEmb).join B) x.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(nears_term (B := (Family.ofEmb i.toEmb).join B) s (fun n => Sum.rec s.free (b n)) x).piece S, eventually_disjoint ((r.union r').union u)] with k q d
  have := congrArg rk <| h (θ k) S (P k).lt (S.lax.comp (perm k).toLax) (φ k) fun ι _ X x => by
    have := MatrixExtension.bury_eq_scalar_of_on_compl (R := ⇑k⁻¹ '' (R ∪ R')) (On.mono x (by rintro _ m ⟨s, n, rfl⟩; exact disjoint_left.1 d (.inl n) ⟨_, .inr m, by simp⟩))
    simp [φ, P, Subquot.raise_lax, θ, ← this]
  rw [(θ k).rk_eq, Subquot.rk_raise, Subquot.rk_raise, show (P k).size = S.size by simp [P, Subquot.size], induce_eq (p k)] at this
  simp only [P, Emb.rk_eq, add_left_inj, mul_eq_mul_left_iff, S.size_pos.ne', or_false] at this
  rw [← q, ← this]
  exact congrArg (fun B => rk (x.2.eval B)) (by funext n a; cases a <;> simp [e, φ])

theorem support_flat (h : ((Family.ofEmb i.toEmb).join B).IsModule i) : (spec i ((Family.ofEmb i.toEmb).join B)).law.support ⊆ flatTypes K T := fun t m => by
  obtain ⟨Y, _, _, σ, j, C, rfl, e, s, b, sub⟩ := exists_model h
  have piece (S) : C.pieceType S ∈ flatTypes K T := by
    convert pieceType_flat (B := fun n a => C n (.inr a)) rich (flat.of_comp σ) c (fun n a => σ.on_iff.1 ((congrArg (On _ ·) (congrFun₂ e n (.inr a))).mpr (o n a))) s (fun _ _ => b ..) S
    funext n a; rcases a with a | a; exacts [σ.eq_iff.1 (congrFun₂ e n (.inl a)), rfl]
  rw [← e, show spec _ (C.image σ) = _ from spec_eq s b σ, label_eq s b] at m
  rw [← e] at sub
  by_contra n
  obtain ⟨f, cf, f0, f1⟩ := CompletelyRegularSpace.completely_regular t _ isClosed_flatTypes n
  obtain ⟨F, cF, mF, bF, eF⟩ := exists_extension (F := fun t => 1 - f t) ((TermValueList.isCompact_box).insert t) (by fun_prop) zero_le_one
    fun t _ => abs_le.2 ⟨by linarith [(f t).2.2], by linarith [(f t).2.1]⟩
  have box : flatTypes K T ⊆ TermValueList.box _ := closure_minimal (image_subset_iff.2 fun _ _ => Family.type_mem_box _) TermValueList.isCompact_box.isClosed
  have z (S) : F (C.pieceType S) = 0 := by simp [eF (.inr (box (piece S))), f1 (piece S)]
  have int : ∫ t, |F t| ∂(stone Y).law.map (typeAt C) ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε e => by
    obtain ⟨c, r, l⟩ := (isMeasure s b sub (whole Y)).2 _ cF.abs mF.abs ε e _ .refl
    obtain ⟨c, -, rfl⟩ := (refines_iff sub (c := {whole Y})).1 r
    refine (le_abs_self _).trans ?_
    have : pieceLaw (whole Y) = (stone Y).law := Measure.ext fun W m =>
      (measureReal_eq_measureReal_iff (by simp) (by simp)).1 (by simp [pieceLaw_apply _ m, rk_bot, Label.rk_eq _ m])
    simpa [pieceType_push, z, this] using l _ .refl
  have := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (.of_bound mF.abs.aestronglyMeasurable 1 (.of_forall (by simpa using bF)))).1
    (int.antisymm (by positivity))
  exact clusterPt_iff_frequently.1 (mem_support.1 m) _ (cF.continuousAt.eventually_ne (y := 0) (by simp [eF (.inl rfl), f0])) (this.mono (by simp))

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
