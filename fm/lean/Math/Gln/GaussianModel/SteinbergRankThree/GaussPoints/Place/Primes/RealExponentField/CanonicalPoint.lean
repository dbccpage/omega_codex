import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Field
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.LeadingTerms

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Function
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (diag pol HasValue Aut)

variable {K F k : Lin} [Tensor K] [Tensor F] [Tensor k] [Complete k] {ι κ : Type} [Finite ι] [Finite κ] {x : Galois.Point K k}

structure Choice (R : Ruler x) (F : Lin) [Tensor F] where
  j : SitedFieldEmbedding K F
  t : AddChar ℝ (Scalars F)
  rational : Rational j t
  w : ℝ → Aut K
  pure (s) : R.Pure s (w s)
  w_zero : w 0 = 1

omit [Complete k] in
theorem exists_choice [CharZero (Scalars K)] (R : Ruler x) : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F), Nonempty (Choice R F) := by
  obtain ⟨F, _, _, j, t, h⟩ := exists_rational K; choose w p using R.exists_pure
  exact ⟨F, _, ‹_›, j, t, h, (w · * (w 0)⁻¹), fun s => by simpa using R.mul (p s) (R.inv (p 0)), by simp⟩

namespace Choice
variable {R : Ruler x} (C : Choice R F) (P Q : Poly K ι) {A B : F.Sub ι}

def leading (A : F.Sub ι) : k.Sub ι := ⨆ P : {P : Poly K ι // P.val C.j C.t ≤ A}, lead x C.w P.1.e P.1.Y

theorem le_leading (l : P.val C.j C.t ≤ A) : lead x C.w P.e P.Y ≤ C.leading A := le_iSup_of_le ⟨P, l⟩ le_rfl

theorem leading_mono (l : A ≤ B) : C.leading A ≤ C.leading B := iSup_le fun P => C.le_leading _ (P.2.trans l)

theorem map_leading_le (f : Mat ι κ) (A) : (C.leading A).map f ≤ C.leading (A.map f) := map_le_iff.2 <| iSup_le fun P => map_le_iff.1 <|
  (lead_each ..).trans (C.le_leading (P.1.map f) (by simpa using map_mono f P.2))

omit [Complete k] in
theorem rk_lead_le : rk (lead x C.w P.e P.Y) ≤ rk (P.val C.j C.t) := le_of_windows P.e (rk_nonneg _) fun v => by
  refine le_trans ?_ (C.rational.rk_span P.Y v)
  rw [← sum_rk_lead _ C.pure v.d_inj]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := .map ⟨v.base, fun a b e => v.r_inj (by simp [← v.d_base, e])⟩ .univ) fun _ => rk_nonneg _)
  rw [Finset.sum_map, ← nsmul_eq_mul]; refine Finset.card_nsmul_le_sum _ _ _ fun g m => rk_mono ?_
  have := (lead_push x C.w P.Y (v.d · - v.r g) (v.shift g)).trans (lead_mono _ _ (Finset.le_sup (f := fun g => P.Y.map (push (v.shift g))) m))
  simp only [v.d_shift, add_sub_cancel_left] at this; rwa [← v.d_base] at this

theorem rk_leading : rk (C.leading (P.val C.j C.t)) = rk (P.val C.j C.t) := by
  have : Nonempty {Q : Poly K ι // Q.val C.j C.t ≤ P.val C.j C.t} := ⟨P, le_rfl⟩
  refine le_antisymm (rk_iSup_le (fun P Q => ⟨⟨P.1.sup Q, by simp [P.2, Q.2]⟩, ?_, ?_⟩) fun Q => (C.rk_lead_le _).trans (rk_mono Q.2))
    (le_of_windows P.e (rk_nonneg _) fun v => (C.rational.le_rk P.Y v).trans ?_)
  · exact (lead_push x C.w _ (P.1.sup Q).e .inl).trans (lead_mono _ _ le_sup_left)
  · exact (lead_push x C.w _ (P.1.sup Q).e .inr).trans (lead_mono _ _ le_sup_right)
  rw [← sum_rk_lead _ C.pure v.d_inj, ← nsmul_eq_mul]; simp only [sub_eq_neg_add]
  exact Finset.sum_le_card_nsmul _ _ _ fun b _ => rk_mono (C.le_leading ⟨_, _⟩ ((value_shift ..).trans (value_span ..)))

theorem move_leading {φ : Emb K K} {ψ : Emb k k} {χ : Emb F F} (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), x (φ X) = ψ (x X)) {c : ℝ} (p : 0 < c)
    (pure : ∀ {s τ}, R.Pure s τ → R.Pure (c * s) (mapAut φ.toHom τ)) (e : ∀ P : Poly K ι, (P.move φ c).val C.j C.t = χ (P.val C.j C.t)) :
    ψ (C.leading (P.val C.j C.t)) = C.leading ((P.move φ c).val C.j C.t) := by
  refine eq_of_le_of_rk_le ((ψ.map_iSup _).trans_le (iSup_le fun Q => ?_)) (by rw [ψ.rk_eq, rk_leading, rk_leading, e, χ.rk_eq])
  rw [map_lead _ _ _ h p]
  exact ((lead_change _ (fun s => by simpa [mul_div_cancel₀, p.ne'] using pure (C.pure (s / c))) C.pure).2 (by simp [C.w_zero])).trans
    (C.le_leading (Q.1.move φ c) (by simpa [e] using Q.2))

theorem exists_point : ∃ z : Galois.Point F k, ∀ {ι : Type} [Finite ι] (P : Poly K ι), z (P.val C.j C.t) = C.leading (P.val C.j C.t) :=
  C.rational.exists_point _ C.rk_leading (fun _ _ => sup_le (C.leading_mono (by simp)) (C.leading_mono (by simp))) (by simp [map_leading_le])
    fun P g => (C.move_leading P (fun _ _ => x.map_perm g) one_pos (fun h => by simpa using R.copy g h) (·.val_perm _ _ g)).symm

def point : Galois.Point F k := C.exists_point.choose

theorem point_val : C.point (P.val C.j C.t) = C.leading (P.val C.j C.t) := C.exists_point.choose_spec P

theorem mem_point {w : ℝ → Aut K} (p : ∀ s, R.Pure s (w s)) (o : w 0 = 1) (e : ι → ℝ) (X : K.Sub ι) (y) (m : y ∈ x ((weigh fun i => (w (e i)).1).image X))
    (z : ∀ i, e i < 0 → y i = 0) : (fun i => if e i = 0 then y i else 0) ∈ C.point ((Poly.of e X).val C.j C.t) := by
  classical
  let := Fintype.ofFinite ι
  rw [point_val]; refine C.le_leading _ le_rfl ((lead_change _ p C.pure).2 (o.trans C.w_zero.symm) ?_)
  exact (mem_lowest (e := e)).2 ⟨_, app_mem_image x (f := apart) (b := weigh fun p => (w (e p.1)).1) m (by simp +contextual), by simp +contextual [z], by simp⟩

@[simp] theorem point_comp_incl (X : K.Sub ι) : C.point (C.j X) = x X := .symm <| eq_of_le_of_rk_le (fun y m => by
  simpa [Poly.val_const, -Poly.val_of] using C.mem_point C.pure C.w_zero 0 X y (x.mono (fun _ => by simp [C.w_zero]) m) (by simp)) (by simp)

theorem point_divide {s : ℝ} (p : 0 < s) {τ} (h : R.Pure s τ) (X : K.Sub (ι ⊕ κ)) :
    rk ((C.point ((weigh (Sum.elim 1 fun _ => Scalars.val (C.t (-s)))).image (C.j X))).comap .inr) =
      rk ((x ((weigh (Sum.elim 1 fun _ => τ⁻¹.1)).image X)).map .snd) := by
  set A := (weigh _).image (C.j X); set B := (weigh _).image X
  have ex {s τ} (n : s ≠ 0) (h : R.Pure s τ) : ∃ w : ℝ → Aut K, (∀ s, R.Pure s (w s)) ∧ w 0 = 1 ∧ w s = τ :=
    ⟨update C.w s τ, (forall_update_iff _ R.Pure).2 ⟨h, fun s _ => C.pure s⟩, by simp [n.symm, C.w_zero], by simp⟩
  have a : (x B).comap .inl ≤ (C.point A).map .fst := fun u m => by
    obtain ⟨w, q, o, e⟩ := ex (by simpa using p.ne') (R.inv h)
    have := C.mem_point q o (Sum.elim 0 fun _ => -s) X (Sum.elim u 0) 
      (x.mono (le_of_eq (by unfold B; congr; ext1 (_ | _) <;> simp [o, e])) (show _ ∈ x B by simpa using m)) (by simp)
    exact Lin.Sub.mem_map.2 ⟨_, C.point.mono (le_of_eq (by rw [Poly.val_of]; unfold A; congr; ext1 (_ | _) <;> simp)) this, by simp⟩
  have b : rk ((x B).map .snd) ≤ rk ((C.point A).comap .inr) := by
    obtain ⟨τ', h', f⟩ := exists_pure_indep R s X; obtain ⟨w, q, o, e⟩ := ex p.ne' h'; obtain ⟨u, v⟩ := exists_ratio (R.inv h) (R.inv h')
    rw [← Lin.Map.rk_image_eq _ _ (Lin.Map.isUnit_iff.1 (u.isUnit.map (diag κ))).1]
    refine rk_mono (Lin.Map.image_le_iff.2 (map_le_iff.2 fun y m => ?_))
    have := C.mem_point q o (fun i => s + Sum.elim (0 : ι → ℝ) (fun _ => -s) i) X _ ((hasValue_weigh x (c := Sum.elim 1 fun _ => _) (d := Sum.elim 1 fun _ => u.1)
      (Sum.forall.2 ⟨fun _ => .one, fun _ => v⟩)).mem m fun _ m => ?_) (by simp [p.not_gt])
    · replace this := C.point.mono (Y := A) ?_ this
      · refine mem_comap.2 (Lin.Map.mem_preimage.2 (mem_comap.2 ?_)); convert this using 1; ext (_ | _) <;> simp [p.ne', diag_eq_smul]
      let := Fintype.ofFinite (ι ⊕ κ)
      exact (value_shift _ _ _ _ s).trans_eq ((value_apart ..).trans (by unfold A; congr; ext1 (_ | _) <;> simp))
    obtain ⟨y, n, rfl⟩ := Lin.Map.mem_image.1 m; obtain ⟨y, l, rfl⟩ := Lin.Map.mem_image.1 (f.ge n)
    exact Lin.Map.mem_image.2 ⟨y, l, by ext (_ | _) <;> simp [diag_eq_smul, smul_smul, o, e, mul_assoc]⟩
  have inj {L : Lin} (τ : Aut L) : Injective (weigh (Sum.elim (1 : ι → _) fun _ : κ => τ.1)) :=
    LeftInverse.injective (g := weigh (Sum.elim 1 fun _ => τ⁻¹.1)) fun _ => by ext (_ | _) <;> simp [smul_smul]
  have r : rk A = rk B := (Lin.Map.rk_image_eq _ _ (inj ((C.t.val_isUnit _).map Scalars.val).unit)).trans (by simp [B, Lin.Map.rk_image_eq _ _ (inj _)])
  have c := Reduction.ValuationRanks.Valuations.rk_poles C.point.toSpec A
  have d : rk ((x B).comap .inl) + rk ((x B).map .snd) = rk B := by
    rw [← x.rk_eq B, ← rk_exact .snd (x B), ← rk_map_eq (f := (.inl : Mat ι (ι ⊕ κ))) (by simp [funext_iff])]; congr 2; ext v
    exact ⟨by rintro ⟨u, m, rfl⟩; simpa [funext_iff] using m, fun m => have e : Mat.inl.app (fun i => v (.inl i)) = v := by simp_all [funext_iff]
      ⟨_, mem_comap.2 (e.symm ▸ m.1), e⟩⟩
  unfold Reduction.ValuationRanks.Valuations.poles at c; linarith [rk_mono a]

theorem hasValue_zero {s : ℝ} (p : 0 < s) : HasValue C.point.toSpec (Scalars.val (C.t s)) 0 := .of_ge fun u => by
  have := C.mem_point C.pure C.w_zero (Sum.elim 0 fun _ => s) (1 : K.Map Unit Unit).graph (Sum.elim u 0)
    (x.mono (fun v m => Lin.Map.mem_image.2 ⟨fun _ => v (.inl ()), Lin.Map.mem_graph.2 rfl, ?_⟩) ((R.zero (C.pure s) p).rel.2 rfl)) (by simp)
  · rw [Poly.val_number] at this; unfold Lin.Sub.Rel; convert this using 1; ext (_ | _) <;> simp [p.ne']
  rw [weigh_apply]; ext (_ | _); exacts [by simp [C.w_zero], congrFun (Lin.Map.mem_graph.1 m) ()]

end Choice
end SteinbergRankThree.Gauss.Primes.Numbers
