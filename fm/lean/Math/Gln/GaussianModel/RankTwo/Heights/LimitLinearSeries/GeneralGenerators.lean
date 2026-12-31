import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.LinearRelationLattices

noncomputable section
namespace RankTwoForms.Heights.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField ValuedField.Hall Filter Topology
variable {E K : Lin} [Tensor E] [Complete E] [Tensor K] [ValuedField K] {β ι κ : Type} [Finite β] [Finite ι] [Finite κ] {S T : Set Site} {c c' r ε θ : ℝ}

theorem nearly_ball (Y : K.Mod ι) : Nearly 0 (rk (fib Y)) Y (ball 0) :=
  let ⟨X, h⟩ := exists_isStage 0 Y
  ⟨le_rfl, X, by rw [← lead_zero, ← h.red_eq]; simp, by rw [twist_zero, sup_comm]; exact h.high.trans (sup_le_sup_right inf_le_right _)⟩

theorem ball_nearly (Y : K.Mod ι) : Nearly 0 (Nat.card ι - rk (fib Y)) (ball 0) Y := by simpa using Nearly.of_gens (ball 0) Y

theorem le_hallLen_ball {J : K.Mod κ} (cT : T.Countable) (j : Lies T J) (p : 0 < θ) :
    θ * min r (Nat.card κ - rk (lead θ J)) ≤ hallLen' T (ball 0) r (ball 0 : K.Mod Unit) ((J ⊔ ball θ).right Unit) ∨ r < 0 := by
  refine or_iff_not_imp_right.2 fun r0 => le_hallLen' fun Y l w y => ?_
  obtain ⟨C, o, n, rC⟩ : ∃ C : K.Sub κ, Apart Y (sub C) ∧ sub C ⊓ (J ⊔ ball θ) ≤ ball θ ∧ rk C = Nat.card κ - rk (lead θ J) := by
    obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := lead θ J))
    obtain ⟨C, rfl⟩ := red_surjective C
    obtain ⟨g, f, a⟩ := Apart.exists_move (Y := J) (Z := Y) (by sites) (sub C)
    have : sub C ⊓ (J ⊔ ball θ) ≤ ball θ := le_ball_iff_lead.2 fun s h => eq_bot_iff.2 <| (lead_inf_le ..).trans <| by
      rw [lead_sub, lead_sup_ball _ h, ← c.symm.inf_eq_bot]; gcongr
    refine ⟨perm g C, by simpa using a.symm, by simpa [f] using (move g).mono this, ?_⟩
    have := rk_sup_add_inf (lead θ J) (red C)
    simp [c.sup_eq_top, c.inf_eq_bot] at this ⊢; linarith
  have a : len Y (ball θ) * rk C ≤ len (Y ⊡ (ball 0 : K.Mod κ)) ((J ⊔ ball θ).right Unit) := by
    have v : Y.left κ ≲ (J ⊔ ball θ).right Unit := by within
    have i : Y.tens (sub C) ≤ Y.left κ := inf_le_left
    rw [← len_tens Y (ball θ), product_ball, twist_zero]
    refine le_trans ?_ (len_mono_left i _)
    rw [← len_inf _ (Lin.Sub.right ..)]
    refine len_mono_right _ (fun x m => ?_)
    rw [ball_left, ← ball_right (ι := κ) (κ := Unit)]
    exact mem_right.2 fun i => n ⟨mem_right.1 m.1.2 i, mem_right.1 m.2 i⟩
  have b := len_triangle (ball 0) Y (ball θ)
  rw [len_ball_ball p.le] at b
  simp only [sub_zero, Nat.card_unique, Nat.cast_one, mul_one] at b
  rw [← rC]
  nlinarith [min_le_left r (rk C), min_le_right r (rk C), le_min (not_lt.1 r0) (rk_nonneg C), len_nonneg (ball 0) Y, len_nonneg Y (ball θ)]

namespace Family
variable (F : Family E K)

theorem exists_general {J : β → MainLog → K.Mod κ} (j : ∀ b, ∃ c, F.IsBoundedRelationImage c Tᶜ (J b)) (cT : T.Countable) (lo : 0 ≤ r) (hi : r ≤ Nat.card κ) (e : 0 < ε) :
    ∃ W : E.Sub κ, F.neutral W ∧ On Tᶜ W ∧ ∀ b u t x, 0 ≤ x →
      (r + rk (fib (twist t (J b u))) ≤ Nat.card κ + x → Nearly 0 (x + ε) (twist t (J b u) ⊓ sub (F.emb u W)) (ball 0)) ∧
      (Nat.card κ ≤ r + rk (fib (twist t (J b u))) + x → Nearly 0 (x + ε) (ball 0) (lat (F.emb u W) ⊔ twist t (J b u))) := by
  choose _ μ _ Ψ _ o h using j
  obtain ⟨S, l, cS, o⟩ := On.exists_countable_family o
  obtain ⟨W, Q, -, d, n, oW, -, rW, k⟩ := exists_hall_uniform' (K := K) (T := S) (N := (⊤ : E.Sub κ)) (r := r) F.rich F.all (Class.top _) (Class.top _) cS cT lo (by simpa) e
    (ι := fun _ => Unit) fun b => (relOfMat ((Mat.pull Prod.snd).comp (.fst + .snd))).relComp ((Ψ b).relProd (relOfMat (1 : Mat κ κ)))
  refine ⟨W, n, by sites, fun b u t x p => ?_⟩
  have g : min r (Nat.card κ - rk (fib (twist t (J b u)))) ≤ exc (red (F.emb u W)) (fib (twist t (J b u))) + ε := by
    rw [← fib_lat]
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.min ((tendsto_lead_zero _).const_sub _)) ((tendsto_len_sup_div (lat_le_ball _) _).add_const ε) ?_
    filter_upwards [self_mem_nhdsWithin] with θ (p : 0 < θ)
    have a := k (F.emb u) b (ball 0) ((ball t).prod (ball θ)) ((twist t (J b u) ⊔ ball θ).right Unit) θ (F.trivial u) (by simp) (by sites)
      (by
        rw [← h]; simp only [Hom.map_relComp, Hom.map_relOfMat, Hom.map_relProd, relImage_relComp, relImage_relProd, relImage_relOfMat]
        rw [← Lin.Sub.map_map, ← Lin.Sub.sup_eq_map, Hom.map_relImage, twist_sub, twist_ball, add_zero]
        ext x; exact ⟨by rintro ⟨y, m, rfl⟩; simpa [Function.comp_def] using m, fun m => ⟨_, by simpa using mem_right.1 m (), by ext; simp⟩⟩) p.le
      (by simp only [Lax.map_top, lat_top, ball_product, twist_zero, Lax.map_right, twist_ball, add_zero]; exact fun _ m => mem_right.2 fun i => AddSubgroup.mem_sup_right (mem_right.1 m i))
    have c := (le_hallLen_ball (r := r) (J := twist t (J b u)) cS (by rw [← h]; sites [(F.emb u).on (o b)]) p).resolve_right lo.not_gt
    rw [Lax.map_top, lat_top, ball_product, twist_zero, len_right _ _] at a
    simp only [Nat.card_unique, Nat.cast_one, one_mul] at a
    rw [← sub_le_iff_le_add, le_div_iff₀ p]; linarith
  generalize twist t (J b u) = Y at g
  have m := rk_sup_add_inf (red (F.emb u W)) (fib Y)
  have w : rk (red (F.emb u W)) = r := by simpa
  rw [exc] at g
  refine ⟨fun l => (nearly_ball _).mono le_rfl ?_, fun l => (ball_nearly _).mono le_rfl ?_⟩
  · have : rk (fib (Y ⊓ sub (F.emb u W))) ≤ rk (red (F.emb u W) ⊓ fib Y) := rk_mono (le_inf (fib_le_red inf_le_right) (fib.mono inf_le_left))
    grind
  · rw [fib_sup (lat_le_ball _), fib_lat]; grind

theorem exists_generators {D G : MainLog → K.Mod ι} (d : F.IsBoundedRelationImage c Tᶜ D) (g : F.IsBoundedRelationImage c' Tᶜ G) (cT : T.Countable) (e : 0 < ε) :
    ∃ Ξ : E.Sub (Unit ⊕ ι), F.Costs c Ξ ∧ On Tᶜ Ξ ∧ ∀ u, Nearly 0 ε (ball 0) ((sub (F.emb u Ξ)).relPreimage (D u)) ∧
      Nearly 0 (2 * ε) ((sub (F.emb u Ξ)).relImage (ball 0)) (D u) ∧
      (∀ t x, 0 ≤ x → 1 - x ≤ gens (D u) (twist t (G u)) → Nearly 0 (x + ε) ((sub (F.emb u Ξ)).relPreimage (twist t (G u))) (ball 0)) ∧
      (gens (D u) (G u) ≤ 1 → Nearly 0 ε (D u) ((sub (F.emb u Ξ)).relImage (ball 0) ⊔ G u)) := by
  obtain ⟨κ, _, Ψ, a, o, h⟩ := d
  have := rk_le_card (Ψ.map .fst)
  obtain ⟨Γ, n, o', k⟩ := F.exists_general (κ := Unit ⊕ κ) (r := 1 + Nat.card κ - rk (Ψ.map .fst))
    (J := fun b u => bif b then sub (F.emb u ((Ψ.map .fst).map .inr)) else ((sub (F.emb u Ψ)).relPreimage (G u)).comap .snd)
    (Bool.rec ⟨_, (g.relPreimage a o).comap _⟩ ⟨_, F.relationLattice_sub_emb (F.map (F.map a _) _) (by sites)⟩)
    cT (by linarith) (by simp [Nat.card_sum]) e
  refine ⟨Ψ.relComp Γ, by simpa using F.relComp a (F.of_neutral n), Class.relComp _ o o', fun u => ?_⟩
  have k₁ := k true u 0 0 le_rfl
  have k₂ := k false u
  have r : rk (Ψ.map .fst) = rk ((F.emb u Ψ).map .fst) := by rw [← Hom.map_map, Emb.rk_eq]
  simp only [Bool.cond_true, Bool.cond_false, twist_zero, (F.emb u).toHom.map_map, r, Nat.card_sum, Nat.card_unique, Nat.cast_add, Nat.cast_one] at k₁ k₂
  simp only [Hom.map_relComp, relImage_relComp, relPreimage_relComp]
  replace h := h u
  generalize F.emb u Ψ = R, F.emb u Γ = W at *
  have inr {L : Lin} (X : L.Sub κ) : X.map .inr = (⊥ : L.Sub Unit).prod X := rel_ext fun x y =>
    ⟨fun ⟨z, m, e⟩ => by obtain ⟨rfl, rfl⟩ := Sum.elim_eq_iff.1 (show Sum.elim (0 : Unit → L.M) z = Sum.elim x y by simpa using e); simpa, fun m => ⟨y, (rel_prod.1 m).2, by simp [mem_bot.1 (rel_prod.1 m).1]⟩⟩
  have r₁ : rk (fib (sub ((R.map .fst).map (.inr : Mat κ (Unit ⊕ κ))))) = rk (R.map .fst) := by rw [fib_sub, red.rk_eq, inr]; simp
  have r₂ (t) : rk (fib (twist t (((sub R).relPreimage (G u)).comap (.snd : Mat (Unit ⊕ κ) κ)))) = 1 + rk (R.map .fst) - gens (D u) (twist t (G u)) := by
    have := gens_relImage h (twist t (G u)) 0
    rw [twist_zero, lead_zero] at this
    rw [show ∀ X : K.Mod κ, X.comap .snd = (⊤ : K.Mod Unit).prod X by simp [Lin.Sub.prod], this]; simp; ring
  have i₁ : Nearly 0 ε (ball 0) ((sub W).relPreimage ((sub R).relPreimage (D u))) := by
    refine ((((k₁.2 (by linarith)).comap .inl).of_le_left (ball_le_comap ..)).trans_le fun x m => ?_).mono
    obtain ⟨v, ⟨v₁, v₂⟩, w, m, s⟩ := mem_sup.1 (mem_comap.1 m)
    rw [Hom.map_map, Hom.map_map] at m
    obtain ⟨y, m, rfl⟩ := m
    obtain rfl : v = Sum.elim x (-y) := by rw [eq_sub_of_add_eq s]; ext (i | i) <;> simp
    obtain ⟨z, m⟩ := mem_map_fst.1 (neg_mem m)
    exact mem_relPreimage.2 ⟨-y, mem_relPreimage.2 ⟨z, h ▸ mem_relImage.2 ⟨-y, (rel_prod.1 ((ball_prod 0).ge v₂)).2, m⟩, m⟩, v₁⟩
  have i₂ : Nearly 0 ε ((sub R).relImage ((sub W).relImage ⊥)) (D u) := by
    have := ((k₁.1 (by linarith)).map .snd).relImage (sub R)
    rw [ball_map_snd, h] at this
    refine (this.of_le_left fun z m => ?_).mono
    obtain ⟨y, m, n⟩ := mem_relImage.1 m
    obtain ⟨x, o, m⟩ := mem_relImage.1 m
    refine mem_relImage.2 ⟨y, mem_map_snd.2 ⟨x, ?_, m⟩, n⟩
    rw [Hom.map_map, Hom.map_map, inr]; exact rel_prod.2 ⟨o, mem_map_fst.2 ⟨z, n⟩⟩
  refine ⟨i₁, ?_, fun t x p l => ?_, fun l => ?_⟩
  · simp only [← relImage_relComp, ← relPreimage_relComp] at i₁ i₂ ⊢
    exact (((i₁.relImage _).trans_le (relImage_relPreimage_le ..)).trans i₂.sup_self).mono
  · simpa [relPreimage] using ((k₂ t x p).1 (by linarith [r₂ t])).map .fst
  · have := (((k₂ 0 0 le_rfl).2 (by rw [r₂, twist_zero]; linarith)).comap .inr).relImage (sub R)
    rw [ball_comap_inr, h, twist_zero] at this
    refine (this.trans_le fun z m => ?_).mono
    obtain ⟨y, m, n⟩ := mem_relImage.1 m
    obtain ⟨v, ⟨v₁, v₂⟩, w, m, s⟩ := mem_sup.1 (mem_comap.1 m)
    obtain ⟨q, g, m⟩ := mem_relPreimage.1 (mem_comap.1 m)
    refine mem_sup.2 ⟨z - q, mem_relImage.2 ⟨_, mem_relImage.2 ⟨_, (rel_prod.1 (mem_iff_rel.1 ((ball_prod 0).ge v₂))).1, mem_iff_rel.1 v₁⟩, ?_⟩, q, g, by simp⟩
    convert n.sub m; rename_i i; simpa [eq_sub_iff_add_eq] using congrFun s (.inr i)

theorem exists_limit {D G : MainLog → K.Mod ι} (d : F.IsBoundedRelationImage c Tᶜ D) (g : F.IsBoundedRelationImage c' Tᶜ G) (cT : T.Countable) (e : 0 < ε) :
    ∃ Ξ : E.Sub (Unit ⊕ ι), F.Costs (c' + c + c) Ξ ∧ On Tᶜ Ξ ∧ ∀ u k x, 0 ≤ x → span (D u) ≤ span (G u) → 1 - x ≤ gens (twist k (D u)) (G u) →
      Nearly 0 ε (ball 0) ((sub (F.emb u Ξ)).relPreimage (G u)) ∧ Nearly ε (x + 3 * ε) ((sub (F.emb u Ξ)).relPreimage (G u)) (ball 0) ∧
      Nearly 0 (x + 5 * ε) ((sub (F.emb u Ξ)).relImage (ball 0)) (twist k (D u)) := by
  obtain ⟨P, a, o, h⟩ := F.exists_generators d g cT e
  obtain ⟨Q, b, o', h'⟩ := F.exists_generators (g.relPreimage a o) (g.relPreimage a o) cT e
  refine ⟨P.relComp Q, F.relComp a b, Class.relComp _ o o', fun u k x p s l => ?_⟩
  obtain ⟨⟨p₁, p₂, p₃, -⟩, q₁, q₂, q₃, -⟩ := And.intro (h u) (h' u)
  simp only [Hom.map_relComp, relImage_relComp, relPreimage_relComp]
  replace p₃ : Nearly 0 (x + ε) ((sub (F.emb u P)).relPreimage (G u)) (ball k) := by
    simpa [twist_twist, twist_zero] using (p₃ (-k) x p (by rwa [← gens_twist k, twist_twist, add_neg_cancel, twist_zero])).twist k
  have r₁ := p₃.rankModulo_core_le_of_nearly
  have r₂ := p₁.excess_span_le
  have r₃ : rk (span ((sub (F.emb u P)).relPreimage (D u))) ≤ rk (span ((sub (F.emb u P)).relPreimage (G u))) := rk_mono (by simp only [Hom.map_relPreimage]; gcongr)
  generalize (sub (F.emb u P)).relPreimage (G u) = A at *
  simp only [core_ball, span_ball, exc, sup_bot_eq, rk_bot, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one] at r₁ r₂
  have p₄ : Nearly 0 (2 * ε) ((sub (F.emb u P)).relImage (ball k)) (twist k (D u)) := by simpa using p₂.twist k
  refine ⟨q₁, ?_, (((q₂.trans p₃).relImage _).trans p₄).mono⟩
  have := len_le_mul_gens (Y := A) e.le le_rfl
  rw [len_twist_eq_freeRk A e.le, freeRk] at this
  have := q₃ ε (x + 2 * ε) (by positivity) (by linarith [le_of_mul_le_mul_left this e])
  exact Nearly.of_twist_left (by simpa using this.mono le_rfl (e' := x + 3 * ε)) e.le

end Family
end RankTwoForms.Heights.Limit
