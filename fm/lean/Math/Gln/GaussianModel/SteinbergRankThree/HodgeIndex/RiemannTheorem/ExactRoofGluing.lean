import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import Gln.GaussianModel.MaassForms.Variety.Roof.Gluing

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A N' A' Q : Ω.Sub Unit} {s : ℝ}

namespace Riemann
open Maass.Roofs

theorem incl_zero (q : k Q) (r : 0 < rk Q) (n : Indep N Q) (a : Indep A Q) (l : N ⊓ Q ≤ N') (g : N' ≤ N ⊓ Q ⊔ A') (z : N ⊓ Q ⊓ A ≤ A')
    (h : exc N A * rk Q ≤ exc N' A') : Sys.Incl k 0 (sys N A) (sys N' A') :=
  incl_of_const q r n a l (by simp [excess_eq_zero₂.2 g]) (by simpa [excess_eq_zero₂.2 g, excess_eq_zero₂.2 z])

variable [Complete Ω]

theorem exists_glues (h : k.Rich) {M B : Fin 2 → Ω.Sub Unit} (n : k N) (s : 0 < exc N A) (l : ∀ a, N ≤ M a) (d : ∀ a, N ⊓ A = N ⊓ B a)
    (g : ∀ a, M a ≤ N ⊔ B a) : ∃ N' A' C, Glues k 0 (sys N A) (fun a => sys (M a) (B a)) N' A' C fun _ => 2⁻¹ := by
  obtain ⟨S, c, on, oa, om, ob⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and
    ((eventually_all.2 fun a => eventually_on (M a)).and (eventually_all.2 fun a => eventually_on (B a)))))
  obtain ⟨P, D, r, kp, op, rd, kd, od, top⟩ := exists_halves h c
  have off {Z : Ω.Sub Unit} (z : On S Z) := op.off_compl z
  have same (a) : exc N (B a) = exc N A := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, d a]
  have rank (a) : exc (M a) (B a) = exc N A := by rw [exc_eq_add_exc_sup (l a), excess_eq_zero₂.2 (g a), same, add_zero]
  have whole : exc (P.mix M) (P.mix B) = exc N A := by
    rw [P.excess_mix₂ (fun a => off (om a)) fun a => off (ob a)]; simp only [Fin.sum_univ_two, r, rank]; ring
  have le : N ⊓ D ≤ P.mix M := inf_le_left.trans ((P.le_mix_iff (off on) fun a => off (om a)).2 fun a _ => l a)
  have span (a) : N ⊓ P a ⊔ N ⊓ D = N := by rw [← (off on a).inf_sup (On.indep_compl on od), top, inf_top_eq]
  have ker : N ⊓ D ⊓ P.mix B = N ⊓ D ⊓ A := by
    have := P.mix_inf (fun _ => N) B
    simp only [← d, P.mix_const (off on), P.mix_const (off (Class.inf _ on oa))] at this
    rw [inf_right_comm, ← this, inf_right_comm]
  have half : exc (N ⊓ D) (P.mix B) = exc N A * 2⁻¹ := by
    rw [excess_eq_rank_sub_rank_inf₂, ker, ← excess_eq_rank_sub_rank_inf₂, Roofs.excess_inf_eq_mul_rk₂ (On.indep_compl on od) (On.indep_compl oa od), rd]
  refine ⟨P.mix M, P.mix B, N ⊓ D, k.inf n kd, le,
    ⟨P, M, B, kp, rfl, fun a => ⟨off (om a), off (ob a), rfl, by simp only [r, Sys.rank_sys, whole, rank]⟩⟩, by simp,
    by simp [half, whole, s.ne'], ?_, fun a => ?_⟩
  · exact incl_zero kd (by simp [rd]) (On.indep_compl on od) (On.indep_compl oa od) le_rfl le_sup_left (ker ▸ inf_le_right) (by rw [half, rd])
  have sub (X : Fin 2 → Ω.Sub Unit) : X a ⊓ P a ≤ P.mix X := P.mix_inf_event_unit X a ▸ inf_le_left
  refine incl_zero (kp a) (by simp [r]) (off (om a) a) (off (ob a) a) (sub M) ?_
    (le_sup_of_le_left (le_trans (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (sub B))) (by rw [Hulls.exc_sup_eq_sub_of_le le, whole, half, r, rank]; linarith)
  refine (P.mix_mono g).trans ?_
  rw [P.mix_sup (fun _ => off on) fun a => off (ob a), P.mix_const (off on)]
  exact sup_le ((span a).ge.trans (sup_le_sup (inf_le_inf_right _ (l a)) le_sup_right)) (le_sup_of_le_right le_sup_left)

theorem exists_quotient (h : k.Rich) {α : Type} [Finite α] {C : α → Ω.Sub Unit} (n : k N) (o : old k A) (c : ∀ a, k (C a)) (l : ∀ a, C a ≤ N)
    (p : 0 < s) (big : ∀ a, s ≤ exc (C a) A) (le : s ≤ exc N A) :
    ∃ D, k D ∧ D ≤ N ∧ s ≤ exc N (A ⊔ D) ∧ ∀ a, Sys.Incl k 0 (sys (C a) A) (sys N (A ⊔ D)) := by
  have shrink (a) : ∃ Q : Ω.Sub Unit, k Q ∧ exc (C a) A * rk Q = s ∧ Indep (C a) Q ∧ Indep A Q := by
    have z := p.trans_le (big a)
    obtain ⟨Q, q, -, r, -⟩ := h.exists_general (N := (⊤ : Ω.Sub Unit)) (Y := Empty.elim) (t := s / exc (C a) A) nofun (Class.top _) (by positivity)
      (by simpa [div_le_one z] using big a)
    obtain ⟨S, c, _, _⟩ := Sys.exists_sites (C a) A
    obtain ⟨g, i⟩ := exists_on_compl c Q
    exact ⟨perm g Q, k.perm_mem g q, by simp [r, mul_div_cancel₀ _ z.ne'], by sites, by sites⟩
  choose Q q r i j using shrink
  have rank (a) : exc (C a ⊓ Q a) A = s := (Roofs.excess_inf_eq_mul_rk₂ (i a) (j a)).trans (r a)
  obtain ⟨D, d, u, t, g⟩ := h.exists_general (Y := fun a => A ⊔ C a ⊓ Q a) (t := exc N A - s)
    (fun a => Class.sup _ o (h.swaps_iff_le_exchangeable.1 h.swaps (k.inf (c a) (q a)))) n (by linarith) (by linarith [excess_le_rk₂ N A])
  have low : s ≤ exc N (A ⊔ D) := by rw [Hulls.exc_sup_eq_sub_of_le u]; linarith [excess_le_rk₂ D A]
  refine ⟨D, d, u, low, fun a => incl_zero (q a) (pos_of_mul_pos_right (r a ▸ p) (exc_nonneg ..)) (i a) (j a) (inf_le_left.trans (l a)) ?_
    (inf_le_right.trans le_sup_left) ((r a).trans_le low)⟩
  rw [← excess_eq_zero₂, ← sup_assoc, sup_comm _ A, Hulls.exc_sup_eq_sub_of_le u, g a, Hulls.exc_sup_eq_sub_of_le (inf_le_left.trans (l a)), rank]
  simp

end Riemann

namespace Variety
variable [Complete Ω] {V : Variety Ω} {X Y Z X' Y' C R R' : Sys Ω}

variable (V) in
structure IsRoof (R X Y : Sys Ω) : Prop where
  finite : V.Finite R
  left : Sys.Incl V.const 0 X R
  right : Sys.Incl V.const 0 Y R

omit [Complete Ω] in
theorem incl_trans (h : Sys.Incl k 0 X Y) (h' : Sys.Incl k 0 Y Z) : Sys.Incl k 0 X Z := by simpa using h.trans h' le_rfl

theorem incl_mul (X : Sys Ω) (y : V.Finite Y) : Sys.Incl V.const 0 X (X * Y) := Sys.incl_mul V.polarised_const_rich V.swaps X y.over

theorem cls_le_of_incl (h : Sys.Incl V.const 0 X Y) (x : V.Finite X) (y : V.Finite Y) : V.cls X ≤ V.cls Y :=
  cls_le_of_covers y (by simpa using h.covers V.polarised_const_rich x.over y.over)

namespace IsRoof

omit [Complete Ω] in
theorem refl (x : V.Finite X) : V.IsRoof X X X := ⟨x, .refl .., .refl ..⟩

omit [Complete Ω] in
theorem mono (h : V.IsRoof R X Y) (x : Sys.Incl V.const 0 X' X) (y : Sys.Incl V.const 0 Y' Y) : V.IsRoof R X' Y' :=
  ⟨h.finite, incl_trans x h.left, incl_trans y h.right⟩

theorem mul (h : V.IsRoof R X Y) (h' : V.IsRoof R' X' Y') : V.IsRoof (R * R') (X * X') (Y * Y') :=
  ⟨h.finite.mul h'.finite, by simpa using h.left.mul h'.left le_rfl, by simpa using h.right.mul h'.right le_rfl⟩

theorem pow (h : V.IsRoof R X Y) : ∀ m : ℕ, V.IsRoof (R ^ m) (X ^ m) (Y ^ m)
  | 0 => by simpa using refl .one
  | m + 1 => by simpa only [pow_succ] using (pow h m).mul h

theorem glue (h : V.IsRoof R X Y) (h' : V.IsRoof R' Y Z) (y : V.Finite Y) : ∃ P, V.IsRoof P X Z ∧ V.cls P + V.cls Y ≤ V.cls R + V.cls R' := by
  obtain ⟨Q, q, z, i⟩ := Roofs.exists_around h.right
  obtain ⟨Q', q', z', i'⟩ := Roofs.exists_around h'.left
  have c := Sys.over_const (F := V.const) q z
  have c' := Sys.over_const (F := V.const) q' z'
  obtain ⟨N, A, e⟩ := (Y * sys Q ⊥ * sys Q' ⊥).exists_rep
  obtain ⟨M, B, m, l, d, g⟩ := i Q' N A e
  obtain ⟨M', B', m', l', d', g'⟩ := i' Q N A (e.trans (mul_right_comm ..))
  have f : V.Finite (sys N A) := e ▸ (y.mul (.const c)).mul (.const c')
  have o := Sys.over_sys.1 f.over
  simp only [zero_mul, dist_le_zero, (exc_nonneg _ _).ge_iff_eq', excess_eq_zero₂] at d d' g g'
  obtain ⟨N', A', C, x⟩ := Riemann.exists_glues V.polarised_const_rich (M := ![M, M']) (B := ![B, B']) o.1 o.2.2 (Fin.forall_fin_two.2 ⟨l, l'⟩)
    (Fin.forall_fin_two.2 ⟨d, d'⟩) (Fin.forall_fin_two.2 ⟨g, g'⟩)
  have terms : ∀ a, V.Finite (sys (![M, M'] a) (![B, B'] a)) :=
    Fin.forall_fin_two.2 ⟨by simpa [m] using h.finite.mul (.const c'), by simpa [m'] using h'.finite.mul (.const c)⟩
  have sum := Polarised.Finite.mix x.mix terms
  have p := (Sys.over_sys.1 sum.over).2.2
  have half : exc C A' = 2⁻¹ * exc N' A' := (div_eq_iff p.ne').1 (dist_le_zero.1 x.share)
  have rest : exc N' (A' ⊔ C) = 2⁻¹ * exc N' A' := by rw [Hulls.exc_sup_eq_sub_of_le x.le]; linarith
  have sub : V.Finite (sys C A') := by simpa using sum.piece (C := ⊥) x.const (Class.bot _) x.le bot_le (by simp [half, p])
  refine ⟨_, ⟨sum.piece (Sys.over_sys.1 sum.over).1 x.const le_rfl x.le (by linarith),
    incl_trans h.left (.of_mul_const (by simpa [m] using x.quot 0) q' z'), incl_trans h'.right (.of_mul_const (by simpa [m'] using x.quot 1) q z)⟩, fun H => ?_⟩
  have a := chern_add_le sum x.const x.le H
  have b := cls_le_of_incl (((e ▸ x.sub).of_mul_const q' z').of_mul_const q z) y sub H
  simp [chern, half, rest, cls_mix x.mix terms, m, m', cls_mul h.finite (.const c'), cls_mul h'.finite (.const c), cls_const c, cls_const c'] at a ⊢
  nlinarith

theorem cancel (h : V.IsRoof R (C * X) (C * Y)) (c : V.Finite C) (x : V.Finite X) (y : V.Finite Y) :
    ∀ m : ℕ, ∃ P, V.IsRoof P (X ^ m * C) (Y ^ m * C) ∧ V.cls P ≤ V.cls C + (m : ℝ) • (V.cls R - V.cls C)
  | 0 => ⟨C, by simpa using refl c, by simp⟩
  | m + 1 => by
    obtain ⟨P, p, l⟩ := cancel h c x y m
    obtain ⟨P', p', l'⟩ := (p.mul (refl x)).glue (mul_assoc (Y ^ m) C X ▸ (refl (y.pow m)).mul h) (((y.pow m).mul c).mul x)
    refine ⟨P', by simpa only [pow_succ, mul_assoc, mul_comm C] using p', fun H => ?_⟩
    have a := l H
    have b := l' H
    simp [cls_mul ((y.pow m).mul c) x, cls_mul (y.pow m) c, cls_mul p.finite x, cls_mul (y.pow m) h.finite] at a b ⊢
    linarith

end IsRoof

theorem exists_isRoof_cls_le_chern (r : V.Finite R) (x : X.IsSub V.const R) (y : Y.IsSub V.const R) (p : 0 < s) (a : s ≤ X.rank) (b : s ≤ Y.rank) :
    ∃ P, V.IsRoof P X Y ∧ s • V.cls P ≤ V.chern R := by
  have le := a.trans x.rank_le
  obtain ⟨N, A, rfl⟩ := R.exists_rep
  obtain ⟨C, c, l, rfl⟩ := Sys.isSub_sys_iff.1 x
  obtain ⟨C', c', l', rfl⟩ := Sys.isSub_sys_iff.1 y
  obtain ⟨n, o, -⟩ := Sys.over_sys.1 r.over
  rw [Sys.rank_sys] at a b le
  obtain ⟨D, d, u, low, i⟩ := Riemann.exists_quotient V.polarised_const_rich (C := ![C, C']) n (V.polarised_const_rich.swaps_iff_le_exchangeable.1 V.swaps o) (Fin.forall_fin_two.2 ⟨c, c'⟩)
    (Fin.forall_fin_two.2 ⟨l, l'⟩) p (Fin.forall_fin_two.2 ⟨a, b⟩) le
  refine ⟨_, ⟨r.piece n d le_rfl u (p.trans_le low), i 0, i 1⟩, le_trans (le_add_of_nonneg_of_le ?_ ?_) (chern_add_le r d u)⟩
  · exact smul_nonneg (Sys.rank_nonneg _) (nef_cls _).nonneg
  · exact smul_le_smul_of_nonneg_right (by simpa) (nef_cls _).nonneg

end Variety
end SteinbergRankThree.Hodge
