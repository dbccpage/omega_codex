import Gln.GaussianModel.SteinbergForms.Descent.Shadows.CornerBounds

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] {I Λ : Type} [DecidableEq I] [DecidableEq Λ] {F : Family Ω (Finset I) Λ} {s s' : Form Ω Λ} {k : I} {S : Finset I}
  {K : Kernel Ω I Λ} {G : Cx Ω (Finset I)} {x : Ω.Sub Unit}

structure ActsAsIdentity (F : Family Ω (Finset I) Λ) (s : Form Ω Λ) : Prop where
  nonempty : Nonempty s.α
  sub : F.sub (0 - s.width) = F.sub 0
  move (c : s.α) (i : F.ι) : F.move (s.exp c) i = i

variable (Λ) in
abbrev plain (x : Ω.Sub Unit) : Form Ω Λ := ⟨Unit, 0, 0, x, fun _ => le_rfl, fun _ => le_rfl⟩

omit [Tensor Ω] [DecidableEq Λ] in
theorem constantOn_plain : ActsAsIdentity F (plain Λ x) := ⟨⟨()⟩, by simp, by simp⟩

omit [Tensor Ω] in
theorem constantOn_value_line {L l} (o : K.Only L) (m : l ∉ L) (v g) : ActsAsIdentity (value K G) (.line l v g) := by
  have z (c : ℤ) i (h : i ∈ L) : (Pi.single l c : Λ → ℤ) i = 0 := Pi.single_eq_of_ne (ne_of_mem_of_not_mem h m) _
  refine (⟨⟨0⟩, ?_, fun c i => Prod.ext rfl (o.move (z _) _)⟩ : ActsAsIdentity (K.act G) (.line l v g))
  simp only [o.box (j := 0 - Pi.single l (v : ℤ)) (j' := 0) (by simp +contextual [z])]

omit [DecidableEq Λ] in
theorem ActsAsIdentity.h_eq (h : ActsAsIdentity F s) (n S) : (F.twist (0 - s.width)).h n S = (F.twist 0).h n S := by simp only [Cx.h, Cx.cycles, Cx.bounds, h.sub]

omit [Tensor Ω] [DecidableEq Λ] in
theorem ActsAsIdentity.span (h : ActsAsIdentity F s) (U : Ω.Sub F.ι) : (U.left s.α).map (mult F s) = U := eq_of_forall_ge_iff fun Y => by
  have := h.nonempty
  simp only [map_mult_le]; simp [SetLike.le_def, h.move]

omit [DecidableEq Λ] in
theorem ActsAsIdentity.rank_le [Complete Ω] [IsRich Ω] (h : ActsAsIdentity F s) (h' : ActsAsIdentity F s') (r : rk s'.sub = rk s.sub) {C : CoinSiteAssignment Ω I} {Q V : Set Site} {ε : ℝ}
    (g : Generic (C.sites k) (C.spare k) Q (C.swap k) s.sub ε) (o : On (C.sites k ∪ V) s'.sub) (q : Q.Countable) (v : V.Countable)
    (d : Disjoint Q (C.sites k ∪ C.spare k)) (a : ∀ j n S, C.fits k (F.sub j n S) ∧ On (Q ∪ V)ᶜ (F.sub j n S))
    (b : ∀ j n, On (C.sites k ∪ C.spare k)ᶜ (F.sub j n S)) (n) : arrowRank F s' 0 k n S ≤ arrowRank F s 0 k n S + ε * (F.twist 0).h n S := by
  obtain ⟨U, -, l, u, u', c⟩ := cost_exists_le_arrowRank_add 0 n g q v d a b
  rw [cost, h.span, h.h_eq] at c
  have e : (F.twist (0 - s'.width)).cycles n S = (F.twist (0 - s.width)).cycles n S := by simp only [Cx.cycles, h.sub, h'.sub]
  have i n : Indep (F.sub (0 - s'.width) n S) s'.sub := by sites [(a (0 - s'.width) n S).2, b (0 - s'.width) n]
  refine ((cost_arrowRank_le_add_quotRank 0 n i (l.trans e.ge) (by sites)).trans ?_).trans c
  rw [r, e]; exact add_le_add le_rfl (excess_mono₃ ((map_mono _ inf_le_left).trans (h'.span U).le) le_rfl)

theorem h_value_arrow (c : k ∉ K.coins) (m : k ∉ S) (i : ∀ n, Indep ((value K G).sub 0 n S) x) (n) :
    ((value K (G.arrow k x).cone).twist 0).h n S = ((value K G).arrow (plain Λ x) 0 k).cone.h n S := by
  have r n : arrowRank (value K G) (plain Λ x) 0 k n S =
      exc (((value K G).twist 0).cycles n S ⊓ x.pow _) (((value K G).twist 0).bounds n (insert k S)) := by
    simp only [arrowRank, Cx.cycles, sub_self]; congr 1
    refine le_antisymm (map_le_iff.2 fun y h => ?_) fun y h => ⟨(y ·.1), mem_tens.2 ⟨fun _ => h.1, mem_pow.1 h.2⟩, by simp [mult]⟩
    rw [Lin.Sub.mem_comap, show (mult (value K G) (plain Λ x)).app y = fun i => y (i, ()) by simp [mult]]
    exact ⟨(mem_tens.1 h).1 (), mem_pow.2 (mem_tens.1 h).2⟩
  have main (T : Test Ω I) (c : k ∉ T.coins) (i : ∀ n, Indep ((T.act G).sub n S) x) n :
      (T.act (heads G k)).h n S = (T.act G).h n (insert k S) ∧ (T.act ((tails G k).cut x)).h n S = (T.act G).h n S * rk x ∧
        (T.actHom (G.arrow k x)).rank n S = exc ((T.act G).cycles n S ⊓ x.pow _) ((T.act G).bounds n (insert k S)) := by
    have a n : (T.act (heads G k)).sub n S = (T.act G).sub n (insert k S) := by simp only [Finset.insert_sdiff_of_notMem _ c, Finset.insert_union]
    have b n : (T.act ((tails G k).cut x)).sub n S = (T.act G).sub n S ⊓ x.pow _ := by
      have (a : T.κ) : k ∉ T.corner a := mt (T.corner_subset a ·) c
      ext; simp [this, m, forall_and, and_assoc]; exact fun _ _ => forall_comm
    simp only [Cx.h, Cx.Hom.rank]; unfold Cx.cycles Cx.bounds
    rw [a, a, b, b, inf_right_comm _ (x.pow _), map_inf_pow (i _)]
    refine ⟨rfl, excess_inf_pow₃ ((i n).inf_left (by indep)) ((Apart _).map (i _)), congrArg (exc · _) ?_⟩
    exact (fun U => by ext; simp [Test.actHom, Cx.arrow] : ∀ U : Ω.Sub (G.ι × T.κ), U.map (T.actHom (G.arrow k x)).mat = U) _
  replace main := main (K.twist 0) c i
  rw [h_arrow _ _ m (by simpa using i), r, r, constantOn_plain.h_eq, h_value, Test.h_act_cone, (main n).1, (main n).2.2, (main _).2.1, (main _).2.2, mul_comm]; rfl

end SteinbergForms.Descent.Shadow
