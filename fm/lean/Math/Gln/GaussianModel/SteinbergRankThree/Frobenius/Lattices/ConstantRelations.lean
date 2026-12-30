import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {F : Lin} [Tensor F] (k : SubField F) {P X Y V : Sys F} {N A N' A' J : F.Sub Unit} {c c' e e' κ γ δ δ' : ℝ}

def EntersBy (δ : ℝ) (P X Y : Sys F) : Prop :=
  ∃ (κ : ℝ) (N A D N' A' : _) (f : F.Map Unit Unit), P.Over k ⊤ ∧ 0 < κ ∧ (1 - δ) * κ ≤ P.hull k κ ∧ sys N A = P * X ∧ sys N' A' = Y ∧
    k D ∧ D ≤ N ∧ exc N D ≤ δ * κ * Y.rank ∧ k f.graph ∧ f.image D ≤ N' ∧ exc N A ∈ Set.Icc ((1 - δ) * Y.rank) Y.rank ∧
    dist (D ⊓ A) (D ⊓ f.preimage A') ≤ δ * Y.rank

def Relates (c e : ℝ) (X Y : Sys F) : Prop :=
  ∃ N A N' A' R, sys N A = X ∧ sys N' A' = Y ∧ k R ∧ R ≤ N.prod N' ∧ exc N (R.map .fst) ≤ c ∧ exc (R.relPreimage A') A ≤ e

variable {k}

theorem EntersBy.mono (h : EntersBy k δ P X Y) (l : δ ≤ δ') : EntersBy k δ' P X Y := by
  obtain ⟨κ, N, A, D, N', A', f, o, p, w, x, y, d, le, e, g, i, r, near⟩ := h
  have := Y.rank_nonneg
  exact ⟨κ, N, A, D, N', A', f, o, p, by grw [← w, l], x, y, d, le, by grw [e, l], g, i, ⟨by grw [← r.1, l], r.2⟩, by grw [near, l]⟩

theorem excess_relPreimage_eq_sub {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ)) (A A') :
    exc (R.relPreimage A') A = exc R (.prod A A') - exc R (.prod ⊤ A') := by
  have a := rk_exact (.fst : Mat (ι ⊕ κ) ι) (A'.comap .snd ⊓ R)
  have b := rk_exact (.fst : Mat (ι ⊕ κ) ι) (A'.comap .snd ⊓ R ⊓ A.comap .fst)
  rw [map_inf_comap, inf_assoc _ (A.comap _), ← Lin.Sub.comap_inf, inf_bot_eq] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show R ⊓ .prod A A' = A'.comap .snd ⊓ R ⊓ A.comap .fst by rw [Lin.Sub.prod]; ac_rfl,
    show R ⊓ .prod ⊤ A' = A'.comap .snd ⊓ R by simp [Lin.Sub.prod, inf_comm], relPreimage]; linarith

theorem relates_sys (n : k N) (n' : k N') (j : k J) (A) : Relates k (exc N (J ⊔ N')) (exc (J ⊓ (N ⊔ N')) A) (sys N A) (sys N' A) := by
  have rel {u v} : (N.prod N' ⊓ J.comap (.fst - .snd)).Rel u v ↔ (u ∈ N ∧ v ∈ N') ∧ u - v ∈ J := by rw [rel_inf, rel_prod]; simp [Lin.Sub.Rel]
  refine ⟨N, A, N', A, _, rfl, rfl, k.inf (k.prod n n') (k.comap (f := .fst - .snd) j), inf_le_left, ?_, ?_⟩
  · refine (excess_mono₃ (d := N ⊓ (J ⊔ N')) le_rfl ?_).trans (by simp [excess_eq_rank_sub_rank_inf₂])
    rintro _ ⟨m, s⟩
    obtain ⟨u, p, v, q, rfl⟩ := Lin.Sub.mem_sup.1 s
    exact mem_map_fst.2 ⟨v, rel.2 ⟨⟨m, q⟩, by simpa⟩⟩
  · refine (excess_mono₃ (c := J ⊓ (N ⊔ N') ⊔ A) (fun u m => ?_) le_rfl).trans (by simp [exc])
    obtain ⟨v, a, r⟩ := mem_relPreimage.1 m
    obtain ⟨⟨p, q⟩, r⟩ := rel.1 r
    exact Lin.Sub.mem_sup.2 ⟨u - v, ⟨r, show u - v ∈ N ⊔ N' from sub_mem (le_sup_left (a := N) p) (le_sup_right (a := N) q)⟩, v, a, by simp⟩

namespace Relates

theorem mono (h : Relates k c e X Y) (l : c ≤ c') (l' : e ≤ e') : Relates k c' e' X Y :=
  let ⟨N, A, N', A', R, x, y, r, i, a, b⟩ := h; ⟨N, A, N', A', R, x, y, r, i, a.trans l, b.trans l'⟩

theorem exists_rel (h : Relates k c e (sys N A) Y) :
    ∃ N' A' R, sys N' A' = Y ∧ k R ∧ R ≤ N.prod N' ∧ exc N (R.map .fst) ≤ c ∧ exc (R.relPreimage A') A ≤ e := by
  obtain ⟨_, _, N', A', R, x, h⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x
  refine ⟨perm g N', perm g A', perm g R, ?_⟩
  simpa only [← Lax.map_prod, ← Hom.map_map, ← Hom.map_relPreimage, sys_perm, SubField.perm_iff, Emb.excess_hom_eq, Emb.le_iff] using h

theorem trans (h : Relates k c e X Y) (h' : Relates k c' e' Y V) : Relates k (c + c') (e + e') X V := by
  obtain ⟨N, A, N', A', R, x, rfl, r, l, a, b⟩ := h
  obtain ⟨M, B, Q, v, q, l', a', b'⟩ := h'.exists_rel
  simp only [rel_le_iff, rel_prod] at l l'
  refine ⟨N, A, M, B, Q.relComp R, x, v, k.relComp q r, rel_le_iff.2 fun _ _ m => ?_, ?_, ?_⟩
  · obtain ⟨_, m, n⟩ := rel_relComp.1 m; exact rel_prod.2 ⟨(l _ _ m).1, (l' _ _ n).2⟩
  · have : R.map .fst ≤ R.relPreimage N' := fun _ m => let ⟨y, m⟩ := mem_map_fst.1 m; mem_relPreimage.2 ⟨y, (l _ _ m).2, m⟩
    rw [← relPreimage_top, relPreimage_relComp, relPreimage_top]
    grw [excess_triangle₄ _ (R.map .fst), a, this, excess_relPreimage_le, excess_self₃, zero_add, a']
  · grw [relPreimage_relComp, excess_triangle₄ _ (R.relPreimage A'), b, excess_relPreimage_le, excess_self₃, zero_add, b', add_comm]

theorem mul (h : Relates k 0 e X Y) (v : k V.source) : Relates k 0 (e * V.rank) (X * V) (Y * V) := by
  obtain ⟨N, A, N', A', R, rfl, rfl, r, l, c, near⟩ := h
  obtain ⟨S, s, n, a, n', a', o⟩ := Site.exists_large ((eventually_on N).and <| (eventually_on A).and <| (eventually_on N').and <|
    (eventually_on A').and (eventually_on R))
  obtain ⟨M, B, T, -, d, m, b, rfl⟩ := V.exists_off s
  have p (Q : F.Sub Unit) : Q.pow (Unit ⊕ Unit) = Q.prod Q := by ext; simp [Unique.forall_iff]
  refine ⟨_, _, _, _, R ⊓ M.pow _, (sys_mul_of_disjoint d n a m b).symm, (sys_mul_of_disjoint d n' a' m b).symm,
    k.inf r (k.pow (by simpa using v)), ?_, ?_, ?_⟩
  · grw [l, p, Lin.Sub.prod_inf]
  · grw [map_inf_pow (by sites), pow_unit, excess_inf_right_le, c]
  · have (A) (_ : On S A) : exc (R ⊓ M.pow _) (.prod (A ⊔ B) (A' ⊔ B)) = exc R (.prod A A') * exc M B := by
      rw [Lin.Sub.prod_sup, ← p, RankTwoForms.excess_inf_sup_pow o] <;> sites
    rw [excess_relPreimage_eq_sub] at near ⊢
    rw [← top_sup_eq B, this _ a, this _ (by sites), ← sub_mul, Sys.rank_sys]; gcongr; simp

theorem exists_sub (h : Relates k c e (sys N A) Y) {T : Set Site} (t : T.Countable) (n : On Tᶜ N) (a : On Tᶜ A) :
    ∃ D, k D ∧ On Tᶜ D ∧ D ≤ N ∧ exc N D ≤ c ∧ Relates k 0 e (sys D A) Y := by
  obtain ⟨N', A', R, y, r, l, c, near⟩ := h.exists_rel
  obtain ⟨g, f, o⟩ := exists_perm_off_family t (X := ![N, A]) (Fin.forall_fin_two.2 ⟨n, a⟩) fun _ : Unit => R.map .fst
  obtain ⟨n : perm g N = N, a : perm g A = A⟩ := Fin.forall_fin_two.1 f
  refine ⟨_, k.perm_mem g (k.map r), o (), ?_, by rwa [← n, Emb.excess_hom_eq], ?_⟩
  · rw [← n, Emb.le_iff]; exact map_le_iff.2 (l.trans inf_le_left)
  · rw [← a, sys_perm]; exact ⟨_, _, _, _, R, rfl, y, r, le_inf (map_le_iff.1 le_rfl) (l.trans inf_le_right), by simp, near⟩

variable [Complete F] (rich : k.Rich)
include rich

theorem times (h : Relates k c e (P * X) Y) (p : k P.source) (x : k X.source) (v : k V.source) {t Λ H : ℝ} (t0 : 0 ≤ t) (l : 0 < Λ)
    (few : (P * V).raw k Λ < H) : ∃ B : Sys F, B.IsSub k P ∧ t * (P.size - B.size) ≤ H ∧
      Relates k (t * c) (H / Λ * X.rank + e * V.rank) (B * (X * V)) (Y * V) := by
  obtain ⟨M, E, N, A, T, cT, m, o, n, a, rfl, rfl⟩ := V.exists_pair P
  rw [mul_comm, sys_mul m o n a, Sys.raw_sys_eq_unnormalisedHull] at few
  obtain ⟨J, kj, few⟩ : ∃ J, k J ∧ exc (M ⊓ N) J + Λ * exc J (E ⊔ A) < H := by contrapose! few; exact le_rawHull few
  obtain ⟨B, pet, -⟩ := exists_isPetridis k t0 cT m N J
  have off := pet.off
  obtain ⟨S, cS, sub, b, j, n₁, a₁⟩ := Site.exists_large ((Site.eventually_subset cT).and <| (eventually_on B).and <| (eventually_on J).and <|
    (eventually_on N).and (eventually_on A))
  obtain ⟨N', A', U, -, d, n', a', rfl⟩ := X.exists_off cS
  rw [sys_mul_of_disjoint d n₁ a₁ n' a'] at h
  rw [Sys.source_mem_sys] at p x v
  obtain ⟨D, kd, od, le, corank, h⟩ := h.exists_sub cT (by sites) (by sites)
  have h := h.mul (V := sys M E) (by simpa)
  rw [sys_mul (S := Tᶜ) od (by sites) (by sites) (by sites)] at h
  refine ⟨sys B A, ⟨B, N, A, pet.mem, pet.le, rfl, rfl⟩, ?_, ?_⟩
  · have := pet.min p le_rfl n
    rw [Sys.size_sys, Sys.size_sys]; rw [inf_comm] at few
    linarith [exc_nonneg (B ⊓ M) J, mul_nonneg l.le (exc_nonneg J (E ⊔ A))]
  rw [← mul_assoc, sys_mul_of_disjoint d b a₁ n' a', sys_mul (S := Tᶜ) (by sites) (by sites) (by sites) (by sites)]
  refine ((relates_sys (k.inf (k.inf pet.mem x) v) (k.inf kd v) kj _).trans h).mono ?_ ?_
  · grw [add_zero, pet.exc_le_petridis rich sub b j x (by sites) kd od, pet.le, corank]
  · have : exc J (E ⊔ A) ≤ H / Λ := (le_div_iff₀' l).2 (by linarith [exc_nonneg (M ⊓ N) J])
    have := exc_nonneg N' A'
    grw [show B ⊓ N' ⊓ M ⊔ D ⊓ M ≤ N' by order, show A ⊔ A' ⊔ E = E ⊔ A ⊔ A' by ac_rfl, excess_inf_sup_of_on_compl₂ j (by sites) (by sites) (by sites), Sys.rank_sys N']
    gcongr

theorem entersBy (h : Relates k (δ * κ * Y.rank) (δ * Y.rank) (P * X) Y) (p : P.Over k ⊤) (x : X.Over k ⊤) (pos : 0 < κ) (wide : (1 - δ) * κ ≤ P.hull k κ)
    (lo : (1 - γ) * Y.rank ≤ (P * X).rank) (hi : (P * X).rank ≤ Y.rank) : EntersBy k (4 * δ + γ) P X Y := by
  have r0 := (p.mul x).pos
  obtain ⟨N, A, N', A', R, e, rfl, r, l, corank, near⟩ := h
  simp only [← e, Sys.rank_sys] at r0 lo hi corank near
  have r1 := r0.trans_le hi
  obtain ⟨C, c, i⟩ := rich.exists_isCompl (le_baseConstantPart (k.comap (f := .inr) r))
  obtain ⟨f, kf, g, -⟩ := rich.exists_extension (k.inf r (k.comap (f := .snd) c))
    (by rw [← i.inf_eq_bot]; ext; rw [mem_comap_inr, Lin.Sub.mem_inf, mem_comap_inr]; simp)
  have rel {v} (m : v ∈ R.map .fst) : R.Rel v (f v) := by
    obtain ⟨y, m⟩ := mem_map_fst.1 m
    obtain ⟨a, ha, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 (i.sup_eq_top.ge (Lin.Sub.mem_top (x := y)))
    have h : R.Rel v b := by simpa using m.sub (mem_comap_inr.1 ha)
    rwa [Lin.Map.rel_graph.1 (rel_le_iff.1 g v b (by simp [h, hb]))]
  have mem {v} (m : v ∈ R.map .fst) := rel_prod.1 (rel_le_iff.1 l _ _ (rel m))
  have d : k (R.map .fst) := k.map r
  generalize R.map .fst = D at *
  have im : D ≤ f.preimage N' := fun _ m => Lin.Map.mem_preimage.2 (mem m).2
  have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans near) r1
  have g0 : 0 ≤ γ := nonneg_of_mul_nonneg_left (by linarith) r1
  refine ⟨κ, N, A, D, N', A', f, p, pos, le_trans (by gcongr; linarith) wide, e, rfl, d, fun _ m => (mem m).1, ?_, kf, Lin.Map.image_le_iff.2 im, ?_, ?_⟩
  all_goals rw [Sys.rank_sys]
  · grw [corank]; gcongr; linarith
  · exact ⟨le_trans (by gcongr; linarith) lo, hi⟩
  have share : (1 - δ) * exc N A ≤ exc D A + δ * exc N' A' := by
    have := wide.trans ((Sys.covers_mul rich p x).hull_le pos.le)
    rw [zero_mul, add_zero, ← e, Sys.hull_sys, le_div_iff₀ r0] at this
    exact le_of_mul_le_mul_left (by linarith [rawHull_le (N := N) (A := A) pos.le d]) pos
  have a : exc (D ⊓ f.preimage A') (D ⊓ A) ≤ δ * exc N' A' := by
    grw [excess_inf_le₂, excess_eq_zero₂.2 inf_le_left, zero_add, ← near]
    exact excess_mono₃ (fun v m => mem_relPreimage.2 ⟨f v, Lin.Map.mem_preimage.1 m.2, rel m.1⟩) le_rfl
  have b : exc D (f.preimage A') ≤ exc N' A' := by grw [im, f.excess_preimage_le₄]
  rw [excess_eq_rank_sub_rank_inf₂ D] at b share
  rw [dist_comm, dist_eq_two_mul_excess]; linarith [mul_le_mul_of_nonneg_left hi d0]

end Relates
end SteinbergRankThree.Frobenius
