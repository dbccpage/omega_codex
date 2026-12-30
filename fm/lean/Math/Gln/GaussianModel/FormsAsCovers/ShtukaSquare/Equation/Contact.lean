import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.JetOperators
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Separation
import Gln.GaussianModel.AllRanks.Values.Frames
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois Set Filter Topology
open scoped Matrix
open QuaternionForms hiding red
open Maass (Profile)

variable {F E I γ : Type} [OpField F] [VField E] [Fintype I] [MulAction 𝔖 γ] {θ δ ε W : ℝ}

theorem exists_idem_apart {X : (lin F).Sub Unit} {z : γ} (h : X ⫫ z) : ∃ e : F, (e * e = e ∧ ran e = X) ∧ e ⫫ z := by
  refine h.exists_fresh ?_ fun g f e ⟨b, c⟩ => ⟨by rw [← smul_mul', b], by rw [← smul_ran, c, f]⟩
  obtain ⟨a, rfl⟩ := ran_surjective X
  obtain ⟨b, e⟩ := OpField.regular a
  exact ⟨a * b, by rw [← mul_assoc, e], (ran_mul_le ..).antisymm (by simpa only [e] using ran_mul_le (a * b) a)⟩

theorem rel_mul {Θ : (lin F).Sub (Unit ⊕ Unit)} {a b : F} (h : Θ.Rel (fun _ => a) fun _ => b) (c : F) : Θ.Rel (fun _ => a * c) fun _ => b * c := by
  have k : _ ∈ Θ := (Converse.mod Θ).smul_mem (MulOpposite.op c) h
  exact (congrArg (· ∈ Θ) (funext fun i => by cases i <;> rfl)).mp k

variable {n : ℕ} [NeZero n]

theorem exists_transfer {U T : Maass.Frame (lin F) (FarGroup n) (V n)} (h : U.IsCopy T) (pos : 0 < U.width) (top : U.K 0 = ⊤) (top' : T.K 0 = ⊤) (same : U.unit = T.unit)
    (D : I → _) (p : 0 < δ) {R S : Set Site} (c : R.Countable) (sub : S ⊆ R) (d : Disjoint (U.sites ∪ T.sites) S) {z : γ} (o : Lies S z) :
    ∃ (Q Q' : (lin F).Sub Unit) (a : F), On Rᶜ Q ∧ On Rᶜ Q' ∧ 0 < rk Q ∧ rk Q' = rk Q ∧ a ⫫ z ∧ (∀ e, Q ≤ ran e → Q' ≤ ran (a * e)) ∧
      ∀ i e, ran e ≤ U.K (D i) ⊓ Q → exc (ran (a * e)) (T.K (D i)) ≤ δ * rk Q := by
  obtain ⟨A, Q, Q', Θ, -, out, q, q', -, ne, u, iso, near⟩ := h.exists_iso pos D p c
  rw [top, top', top_inf_eq, top_inf_eq] at iso
  replace out := (disjoint_union_left.1 out).2.subset_compl_left
  have off {X : (lin F).Sub Unit} (q : On A X) : Lies Rᶜ X := (on_iff_lies.1 q).mono out
  have ker {T : Maass.Frame (lin F) (FarGroup n) (V n)} (d : Disjoint T.sites S) : Lies Sᶜ fun i => T.K (D i) :=
    lies_pi.2 fun _ => (on_iff_lies.1 (T.on_K _)).mono d.subset_compl_right
  rw [disjoint_union_left] at d
  obtain ⟨e, ⟨idem, rfl⟩, -⟩ := exists_idem_apart (X := Q) (z := z) (.symm ⟨_, o, (off q).mono (by simpa)⟩)
  obtain ⟨a, rel⟩ : ∃ a : F, Θ.Rel (fun _ => e) fun _ => a := have ⟨a, r⟩ := Lin.Sub.mem_map_fst.1 (iso.source.ge (ran_le.1 le_rfl)); ⟨a (), r⟩
  have image {x} (l : ran x ≤ ran e) : Θ.Rel (fun _ => x) fun _ => a * x := by simpa only [(ran_le_idem idem).1 l] using rel_mul rel x
  have onto (x) (l : ran e ≤ ran x) : Q' ≤ ran (a * x) := fun y m => by
    obtain ⟨b, r⟩ := Lin.Sub.mem_map_snd.1 (iso.target.ge m)
    have mem : b ∈ ran e := iso.source.le (Lin.Sub.mem_map_fst.2 ⟨y, r⟩)
    have k := r.sub (image (x := b ()) (ran_le.2 mem))
    obtain ⟨c, eq⟩ := mem_ran.1 (l mem)
    have zero := Lin.Sub.mem_bot.1 (iso.slack.le (show y - (fun _ => a * b ()) ∈ Θ.comap .inr by simpa using! (sub_self b ▸ k : Θ.Rel 0 _)))
    exact mem_ran.2 ⟨c, by rw [mul_assoc, ← eq]; exact congrFun (sub_eq_zero.1 zero) ()⟩
  obtain ⟨g, fix, new⟩ := Apart.exists_copy (.symm ⟨_, o, lies_prod.2 ⟨lies_prod.2 ⟨(off q).mono (by simpa), (off q').mono (by simpa)⟩, lies_prod.2 ⟨ker d.1, ker d.2⟩⟩⟩) a
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at fix
  refine ⟨_, Q', g • a, on_iff_lies.2 (off q), on_iff_lies.2 (off q'), (rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 ne.1), (mul_left_cancel₀ T.unit_pos.ne' (same ▸ u)).symm, new, fun x l => ?_, fun i x l => ?_⟩
  all_goals obtain ⟨x, rfl⟩ := MulAction.surjective g x; dsimp only at l ⊢
  · rw [← fix.1.1, ← smul_ran] at l
    rw [← fix.1.2, ← smul_mul', ← smul_ran]; exact (perm g).mono (onto x ((perm g).le_iff.1 l))
  rw [← fix.1.1, ← fix.2.1, ← smul_ran, le_inf_iff] at l
  replace l := le_inf ((perm g).le_iff.1 l.1) ((perm g).le_iff.1 l.2)
  rw [← fix.2.2, ← smul_mul', ← smul_ran]
  refine ((perm g).excess_hom_eq ..).trans_le (le_trans ?_ ((excess_le_dist₂ ..).trans (near i)))
  gcongr; exacts [ran_le.2 (Lin.Sub.mem_relImage.2 ⟨_, ran_le.1 l, image (l.trans inf_le_right)⟩), inf_le_left]

variable [P : Fact (0 < θ)]

theorem size_sum_le {U T : Maass.Frame (lin F) (FarGroup n) (V n)} (h : U.IsCopy T) (pos : 0 < U.width) (top : U.K 0 = ⊤) (top' : T.K 0 = ⊤) (same : U.unit = T.unit)
    {Y : F →ₒ E} (int : ∀ a, 0 ≤ v (Y a)) {D : I → _} {X : I → (lin E).Sub Unit} {S : Set Site} (c : S.Countable) (dis : Disjoint (U.sites ∪ T.sites) S) (o : Lies S X)
    {d : E} (small : ∀ i, length θ (linEmb Y (U.K (D i)) ⊔ X i) d ≤ ε) {M : I → E} (iM : ∀ i, 0 ≤ v (M i))
    (kills : ∀ i e, ran e ≤ linEmb Y (T.K (D i)) ⊔ X i → M i * e = 0) : size θ (∑ i, M i) ≤ ‖1 - d‖ + Fintype.card I * ε := le_of_forall_pos_le_add fun r pr => by
  obtain ⟨δ, p, tiny⟩ := exists_pos_mul_lt pr (Fintype.card I)
  have map {a : F} {γ : Type} [MulAction 𝔖 γ] {z : γ} (o : a ⫫ z) : Y a ⫫ z := o.of fun g f => by rw [← map_smul, f]
  choose k hk ok using fun i => exists_idem_apart ((on_iff_lies.1 (U.on_K (D i))).apart o (disjoint_union_left.1 dis).1)
  obtain ⟨R, cR, oR⟩ := exists_lies ((∑ i, M i, d), k)
  obtain ⟨Q, Q', a, off, off', big, eq, oa, onto, near⟩ := exists_transfer h pos top top' same D p (cR.union c) subset_union_right dis o
  have all := lies_prod.2 ⟨oR.mono (subset_union_left (t := S)), o.mono subset_union_right⟩
  obtain ⟨q, ⟨idem, rfl⟩, oq⟩ := exists_idem_apart (.symm ⟨_, all, on_iff_lies.1 off⟩)
  obtain ⟨q', ⟨idem', rfl⟩, oq'⟩ := exists_idem_apart (.symm ⟨_, all, on_iff_lies.1 off'⟩)
  simp only [apart_prod] at oq oq'
  simp only [rk_ran] at big eq near
  have proj {q} (i : q * q = q) : Curves.IsProj (Y q) := ⟨int q, by rw [← map_mul, i]⟩
  have qd := oq.1.1.2
  have term (i) : size θ (M i * Y a * (Y q * d)) ≤ ‖q‖ * (ε + δ) := by
    obtain ⟨p', hp', op⟩ := exists_projAlong_apart (((map oa).prod ((map (ok i)).prod oq.2)).symm.apply i)
    obtain ⟨pa, pk, _⟩ := by simpa only [apart_prod] using op
    obtain ⟨p, hp⟩ := exists_projAlong (linEmb Y (T.K (D i)))
    have fix {Z p} (h : ProjAlong Z p) (l : Z ≤ linEmb Y (T.K (D i)) ⊔ X i) : M i = M i * p := by simpa [mul_sub, sub_eq_zero] using kills i _ (h.ker.trans_le l)
    have kq := oq.1.2.symm.apply i
    have qk := map (map kq).symm
    have one : ‖M i * Y (a * (k i * q))‖ ≤ δ * ‖q‖ := by
      grw [fix hp le_sup_left, mul_assoc, rank_mul_le_right, hp.rank_mul, ← linEmb_ran, Emb.excess_hom_eq]
      exact near i _ (by rw [ran_mul kq, (hk i).2])
    have comm : Commute (1 - Y (k i)) p' := (Commute.one_left _).sub_left pk.symm.commute
    have two := small i
    rw [← (hk i).2, linEmb_ran, length_eq ((projAlong_one_sub (int _) (proj (hk i).1).idem).mul hp' comm)] at two
    have apart : Y q ⫫ (1 - Y (k i)) * p' := by apart
    have e : M i * Y a * (Y q * ((1 - Y (k i)) * p')) = M i * Y a * Y q - M i * Y (a * (k i * q)) := by
      rw [apart.commute.eq, comm.eq, mul_assoc p', ← mul_assoc _ p', pa.symm.commute.right_comm, ← fix hp' le_sup_right, map_mul, map_mul]; noncomm_ring
    grw [← mul_assoc _ (Y q), ← eq_sub_iff_add_eq.1 e, add_mul, size_add_le, size_le_rank (_ * Y _ * d), rank_mul_le_left, one, mul_assoc _ _ d,
      size_mul_le_right (v_mul_nonneg (iM i) (int a)), mul_assoc, (proj idem).size_mul (by apart), two, OpHom.rank_map]
    linarith
  obtain ⟨b, e⟩ := mem_ran.1 (ran_le.1 (onto q le_rfl))
  have key := size_mul_le_left (η := θ) (int b) ((∑ i, M i) * Y (a * q))
  rw [mul_assoc, ← map_mul, ← e, ← (map oq'.1.1.1).commute.eq, (proj idem').size_mul (map oq'.1.1.1), OpHom.rank_map, eq,
    show (∑ i, M i) * Y (a * q) = (∑ i, M i) * Y a * (Y q * (1 - d)) + ∑ i, M i * Y a * (Y q * d) by simp only [← Finset.sum_mul, map_mul]; noncomm_ring] at key
  grw [size_add_le, size_le_rank (_ * _), rank_mul_le_right, Apart.rank_mul (by apart), OpHom.rank_map,
    (Finset.le_sum_of_subadditive _ size_zero.le size_add_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => term i), Finset.card_univ, nsmul_eq_mul] at key
  exact le_of_mul_le_mul_left (by linear_combination key + ‖q‖ * tiny) big

omit P

open Contact in
theorem exists_depth {L : Lin} [World L] [Arith L] [HasField n] {U} (full : Value.Full (Sht.line (matrices L) n) W U) (α ψ : Profile (FarGroup n)) (I : Type) [Fintype I] (p : 0 < ε) :
    ∃ θ > 0, ∀ {F E : Type} [OpField F] [VField E] {j : SitedFieldEmbedding (Sht (matrices L) n) (lin F)} {Y X : F →ₒ E} {h}, h ∈ linearGL n → 𝔸.absDet h = 1 → (∀ a, 0 ≤ v (Y a)) →
      IsContact ((linEmb Y).comp (j.comp (Sht.act _ h))) ((linEmb X).comp j) → ∀ {T T'}, Value.Full (Sht.line _ n) W T → Value.Full (Sht.line _ n) W T' →
      Disjoint (U.sites ∪ T.sites) T'.sites → ∀ (u u' : I → V n) (w : V n),
      (∀ i s s', 0 < α (shift s) → 0 < α (shift s') → α (shift s) + α (shift s') ≤ ψ (shift (h⁻¹.1 *ᵥ (u i + s) - (u' i + s') - w))) →
      ∀ M : I → E, (∀ i, 0 ≤ v (M i)) → (∀ i e, ran e ≤ linEmb Y (j (T.K (α.about (u i)))) ⊔ linEmb X (j (T'.K (α.about (u' i)))) → M i * e = 0) →
      size θ (∑ i, M i) ≤ 2 * ψ.mass / W + ε := by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (Fintype.card I)
  obtain ⟨θ, congr⟩ := (frame_congruence full.mem α q).exists
  refine ⟨θ, θ.2, fun {F E _ _ j Y X h} lin det int c T T' t t' dis u u' w box M iM kills => ?_⟩
  have : Fact (0 < θ.1) := ⟨θ.2⟩
  obtain ⟨U', mem, width, sites, K⟩ := Sht.exists_frame_act (inv_mem lin) full.mem
  have full' : Value.Full _ W U' := ⟨mem, by simpa [det, full.width] using width, by
    have k := K 0
    rw [full.top, show Sht.act (matrices L) h⁻¹ (⊤ : Lin.Sub _ Unit) = ⊤ by simp] at k; rw [← k]; congr 1; ext; simp⟩
  obtain ⟨d, i, idem, e⟩ := exists_int_idem (linEmb X (j (U'.D T' (ψ.about (shift w)))))
  refine (size_sum_le (ε := δ) (d := d) (((Sht.line _ n).isCopy full.mem t.mem (t.width.trans full.width.symm)).map j) (full.pos.trans_eq full.width.symm)
    (by simp [full.top]) (by simp [t.top]) (full.unit.trans t.unit.symm) int T'.countable dis (lies_pi.2 fun _ => on_iff_lies.1 ((linEmb X).on (j.on (T'.on_K _))))
    (fun k => ?_) iM kills).trans (add_le_add ?_ small.le)
  · have le := U'.D_le_box T' (ψ := ψ.about (shift w)) (A := ((α.about (u k)).divisorProfile.move h⁻¹).div) (B := α.about (u' k)) fun y x => by
      simpa [← sub_eq_add_neg] using box k (h.1 *ᵥ y - u k) (x - u' k)
    simp only [Maass.Frame.box, full'.top, t'.top, inf_top_eq, top_inf_eq, K] at le
    have near := congr E _ _ c h⁻¹ (u k) (by simp [det])
    have sup := dist_eq_zero.1 (((Contact.red θ).dist_sup_eq_loss ..).trans (c.right.loss (Sht.act _ h⁻¹ (U.K (α.about (u k)))) (T'.K (α.about (u' k)))))
    simp only [SitedFieldEmbedding.comp_apply] at near sup
    rw [show Sht.act _ h (Sht.act _ h⁻¹ (U.K (α.about (u k)))) = U.K (α.about (u k)) by simp [Sht.act_act, lin], dist_comm] at near
    grw [length, ← exc_red_ran_eq_lenQuot_div i idem, e, (Contact.red θ).mono ((linEmb X).mono (j.mono le)), Hom.map_sup, Hom.map_sup, sup, ← Lax.sup_le, excess_sup_sup, excess_self₃, add_zero, excess_le_dist₂]
    exact near
  have pW := full.pos
  have := ψ.mass_nonneg
  rw [rank_one_sub idem, ← rk_ran, e, Emb.rk_eq, Emb.rk_eq, Maass.Curve.IsAdditive.rk_D mem t'.mem (sites ▸ (disjoint_union_left.1 dis).1), full'.unit, t'.unit, full'.width, t'.width,
    Maass.Divisor.mass_about]
  field_simp
  obtain l | l := le_total (W - ψ.mass) 0 <;> simp only [max_eq_right, max_eq_left, l] <;> nlinarith

end FormsAsCovers.Blur.Equation
