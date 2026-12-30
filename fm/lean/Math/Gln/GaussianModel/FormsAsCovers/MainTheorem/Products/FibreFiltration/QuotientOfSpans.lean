import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.NearlyLinearModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.StepHypotheses

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e t : Lat.Point}
  {I J S : W.Part} {A N V : W.Sub} {r r' : ℝ} {u : W.Endo e} {𝒟 : Lat.Family W}

section
variable (x : F.Axis) (θ : ℚ≥0)

theorem fault_pull (pos : g.Pos) (tame : ∀ t, A.IsTame (g + e + t)) (u : W.Endo e) :
    fault (W.vertex x θ) g (u.pull A) ⊤ ≤ fault (W.vertex x θ) (g + e) A (u.push ⊤ ⊔ A) := by
  classical
  let o (T : Finset (Fin (x.r + 1))) := #T • x.i.by θ
  let C g (Z : W.Sub) n := Submodule.pi .univ fun T => (Z n).1 (F.deg (g + o T) n)
  let D g n := W.koszul x θ n fun T => F.deg (g + o T) n
  have len g (N A : W.Sub) : Scales W (fun n => xs (C g N n) (C g A n)) (∑ T, exc (g + o T) ↓N ↓A) := by
    simpa only [C, relLength_pi₂] using Scales.sum univ fun T => scales (g + o T) N A
  have keeps g N n : (C g N n).map (D g n) ≤ C g N n := by
    rintro _ ⟨v, m, rfl⟩ U -
    simp only [D, Summit.Model.block_apply]; exact Submodule.sum_mem _ fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _
  have some g (N A : W.Sub) : ∃ r, Scales W (fun n => xs ((C g N n).map (D g n)) (C g A n)) r :=
    ⟨_, tendsto_limUnder_of_abs ((Tendsto.eventually_le_const (lt_add_one _) (len g N A)).mono fun n h => by
      rw [abs_of_nonneg (div_nonneg (relLength_nonneg ..) (W.pos n).le)]; exact (div_le_div_of_nonneg_right (relLength_mono₂ (keeps ..) le_rfl) (W.pos n).le).trans h)⟩
  choose ρ lim using some
  have eq g (N A : W.Sub) : fault (W.vertex x θ) g A N = ∑ T, exc (g + o T) ↓N ↓A - 2 * ρ g N A :=
    ((Tendsto.sub (len g N A) (Tendsto.const_mul 2 (lim g N A))).congr fun n => by
      rw [← mul_div_assoc, ← sub_div]; refine congrArg (· / _) (congrArg₂ (· - 2 * ·) ?_ (blockRank_step (N n) (A n) _ _).symm)
      simp only [dim_step, C, relLength_pi₂, o]).limUnder_eq
  have near {g} {N A N' A' : W.Sub} {r} (h : ∀ T, gap (g + o T) ↓N ↓N' + gap (g + o T) ↓A' ↓A ≤ r) : ρ g N A ≤ ρ g N' A' + 2 ^ (x.r + 1) * r := by
    have := (lim g N A).le ((len g N N').add ((lim g N' A').add (len g A' A))) fun n => (relLength_triangle₂ ..).trans (add_le_add (relLength_map_le₂ ..) (relLength_triangle₂ ..))
    have k := sum_le_card_nsmul univ _ r fun T _ => (add_le_add (excess_le_gap₂ ..) (excess_le_gap₂ ..)).trans (h T)
    simp [sum_add_distrib] at k; linarith
  have push {e} {u : W.Endo e} (sharp : IsSharp u) g N A : ρ (g + e) (u.push N) A = ρ g N (u.pull A) := (lim ..).eq (lim ..) fun n => by
    have deg T : F.deg (g + o T) n + u.shift n = F.deg (g + e + o T) n := by rw [sharp.deg, add_right_comm]
    let f := LinearMap.piMap fun T => (u.u n).app (F.deg (g + o T) n) (F.deg (g + e + o T) n)
    have a : C (g + e) (u.push N) n = (C g N n).map f := by
      simp only [C, Endo.push, Shifted.map_apply _ (deg _)]; exact SetLike.coe_injective (Set.piMap_image_univ_pi ..).symm
    have b : C g (u.pull A) n = (C (g + e) A n).comap f := by simp only [C, Endo.pull, Shifted.comap_apply _ (deg _)]; rfl
    have c : D (g + e) n ∘ₗ f = f ∘ₗ D g n := LinearMap.ext fun v => funext fun U => by
      simp only [D, f, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, Summit.Model.block_apply, map_sum]
      exact sum_congr rfl fun T _ => ((u.u n).comm (deg T) (deg U) _ _).symm
    rw [a, b, ← relLength_map_left, ← Submodule.map_comp, c, Submodule.map_comp]
  have same : ρ (g + e) (u.push ⊤ ⊔ A) A ≤ ρ (g + e) (u.push ⊤) A := (lim ..).le (lim ..) fun n => le_of_le_of_eq (relLength_mono₂ (by
    rintro _ ⟨v, m, rfl⟩
    choose a p b q eq using fun T => Submodule.mem_sup.1 (m T trivial)
    exact Submodule.mem_sup.2 ⟨_, ⟨a, fun T _ => p T, rfl⟩, _, keeps _ A n ⟨b, fun T _ => q T, rfl⟩, (map_add ..).symm.trans (congrArg _ (funext eq))⟩) le_rfl) (relLength_sup_self ..)
  suffices ρ (g + e) (u.push ⊤) A ≤ ρ g ⊤ (u.pull A) by
    rw [eq, eq, ← sum_congr rfl fun T _ => (Sub.IsTame.top (pos.add (o T))).excess_principal_push_eq_pull (add_right_comm g e _ ▸ tame _) u (pos.add _)]
    simp only [principal_sup, excess_sup_self₂, add_right_comm g e]; linarith
  refine Family.le_of_forall_mul (18 * 2 ^ (x.r + 1)) fun η p => ?_
  have one : (Scalar.one W).endo.pull A = A := (Scalar.one W).endo.gc_push.u_unique .id Scalar.push_one
  obtain ⟨c, ⟨v, sharp, h⟩, y, sharp', k⟩ := ((exists_sharp u (univ.image (g + o ·)) ⊤ A (forall_mem_image.2 fun i _ =>
    (add_right_comm g .. ▸ tame (o i)).pull u (pos.add _)) p).and (exists_sharp (Scalar.one W).endo (univ.image (g + e + o ·)) (u.push ⊤) A (by simp [one, tame]) p)).exists
  simp only [forall_mem_image, mem_univ, forall_const, one, Scalar.push_one] at h k
  have a := near (g := g + e) (N := u.push ⊤) (N' := u.push ⊤) fun T => add_le_add gap_self.le (@k T).1
  have b := near (g := g) (N := ⊤) (N' := ⊤) fun T => add_le_add gap_self.le ((gap_comm ..).trans_le (@h T).1)
  have row : g + e + ((fun _ => c / 2) + 0) = g + ((fun _ => c / 2) + e) := by abel
  have := near (g := g + ((fun _ => c / 2) + e)) (N := y.push (u.push ⊤)) (N' := v.push ⊤) (A := A) (A' := A) (r := 8 * η) fun T => by
    have a := (@h T).2; have b := (@k T).2
    have top := Sub.IsTame.top (W := W) (pos.add (o T))
    rw [add_right_comm, top.jump, gap_comm] at a; rw [add_right_comm, row, add_right_comm g e, (top.push u (pos.add _)).jump] at b
    grw [gap_trans _ _ ↓(u.push ⊤), a, b, gap_self]; linarith
  linarith [push sharp g ⊤ A, row ▸ push sharp' (g + e) (u.push ⊤) A]

end

theorem plain_comap (h : W.plain.Def (g + e) I) (p : g.Pos) (u : W.Endo e) (z : e .slow = 0) : W.plain.Def g (u.comap I) := .comap z trivial p h

theorem plain_top (p : g.Pos) : W.plain.Def g ↓⊤ := (Family.Formula.top (𝒟 := W.plain) p).isDef

structure Matches (g : Lat.Point) (u : W.Endo e) (N : W.Sub) (I J : W.Part) (r : ℝ) : Prop where
  slow : e .slow = 0
  linear : IsLinear g N
  left : W.plain.Def (g + e) I
  right : W.plain.Def (g + e) J
  ker : gap g ↓N (u.comap I) ≤ r
  onto : gap (g + e) (u.map ↓⊤ ⊔ I) J ≤ r

theorem abs_excess_sub_le_gap_add_gap (g) (I I' J J' : W.Part) : |exc g I J - exc g I' J'| ≤ gap g I I' + gap g J J' := by
  rw [abs_le, gap, gap]; constructor <;> linarith [excess_triangle₃ g I I' J, excess_triangle₃ g I' J' J, excess_triangle₃ g I' I J', excess_triangle₃ g I J J',
    excess_nonneg₃ g I I', excess_nonneg₃ g I' I, excess_nonneg₃ g J J', excess_nonneg₃ g J' J]

theorem IsLinear.gap_part (h : IsLinear g N) (k : W.plain.Def g I) {s} (l : s ≤ g .slow) : gap (g + Dir.slow.by s) ↓N I ≤ 2 * gap g ↓N I := by
  obtain ⟨J, a, p⟩ := add_zero g ▸ h.near 0
  rw [gap_congr (p s) gap_self, gap_slow a k, gap_congr (g := g) (I := ↓N) (I' := J) (by simpa using p 0) gap_self]
  exact ratio_le l (gap_nonneg ..)

namespace Matches

variable (h : Matches g u N I J r)
include h

theorem nonneg : 0 ≤ r := (gap_nonneg ..).trans h.ker

theorem mono (l : r ≤ r') : Matches g u N I J r' := { h with ker := h.ker.trans l, onto := h.onto.trans l }

theorem matches_add_slow {s} (l : s ≤ g .slow) : Matches (g + Dir.slow.by s) u N I J (2 * r) where
  slow := h.slow
  linear := h.linear.add _
  left := add_right_comm g e _ ▸ h.left.add _
  right := add_right_comm g e _ ▸ h.right.add _
  ker := by grw [h.linear.gap_part (plain_comap h.left h.linear.pos u h.slow) l, h.ker]
  onto := by grw [add_right_comm, gap_slow (((plain_top h.linear.pos).plain_map u h.slow).sup h.left) h.right, ratio_le (g := g + e) (le_add_right l) (gap_nonneg ..), h.onto]

theorem excess_map_eq_excess_comap₄ (v : IsLinear g V) : exc (g + e) (u.map ↓V) I = exc g ↓V (u.comap I) := v.part.excess_map_eq_comap_of_isTame h.left.tame v.pos u

theorem size : |exc g ↓⊤ ↓N - exc (g + e) J I| ≤ 2 * r := by
  grw [abs_sub_le _ (exc g ↓⊤ (u.comap I)), abs_excess_sub_le_gap_add_gap, ← h.excess_map_eq_excess_comap₄ (.top h.linear.pos), ← excess_sup_self₂ _ (u.map _), abs_excess_sub_le_gap_add_gap, h.ker, h.onto]
  simp [two_mul]

theorem abs_le (v : IsLinear g V) (a : IsLinear g A) (l : N ≤ A) : |exc g ↓V ↓A - exc (g + e) (u.map ↓V ⊔ I) (u.map ↓A ⊔ I)| ≤ r := by
  have := h.excess_map_eq_excess_comap₄ (v.sup a)
  rw [principal_sup, u.gc.l_sup, excess_sup_left₂, excess_sup_left₂, h.excess_map_eq_excess_comap₄ a, add_left_inj] at this
  rw [excess_sup_left₂, excess_eq_zero_of_le (I := I) le_sup_right, add_zero, sup_of_le_right (a := I) le_sup_right, this]
  have := gap_sup g ↓A ↓N ↓A (u.comap I)
  rw [sup_of_le_left (down_mono l)] at this
  grw [abs_excess_sub_le_gap_add_gap, this, h.ker]; simp

theorem excess_map_principal_le : exc (g + e) (u.map ↓N) I ≤ r := by grw [h.excess_map_eq_excess_comap₄ h.linear, excess_le_gap₂, h.ker]

theorem gap_image (k : Matches g u V S J r') (a : I ≤ S) : gap (g + e) (u.map ↓V ⊔ I) S ≤ r + 4 * r' := by
  have top := IsLinear.top (W := W) h.linear.pos
  have b := excess_sup_left_le (g + e) (u.map ↓V) I S
  have c := excess_triangle₃ g ↓⊤ ↓V (u.comap I)
  have f := excess_triangle₃ g ↓⊤ (u.comap S) ↓V
  rw [← h.excess_map_eq_excess_comap₄ top, ← h.excess_map_eq_excess_comap₄ k.linear, exc, exc.eq_def (g + e)] at c; rw [← k.excess_map_eq_excess_comap₄ top, exc.eq_def (g + e)] at f
  have x := size_sub (g + e) (u.map ↓⊤ ⊔ S) (u.map ↓⊤ ⊔ I)
  have y := excess_triangle₃ (g + e) (u.map ↓⊤ ⊔ S) J (u.map ↓⊤ ⊔ I)
  rw [gap]; linarith [excess_eq_zero_of_le a (g + e), k.excess_map_principal_le, size_sub (g + e) (u.map ↓V ⊔ I) S, (excess_swap_le_gap ..).trans k.ker, (excess_le_gap₂ ..).trans k.onto,
    (excess_swap_le_gap ..).trans h.onto, excess_nonneg₃ (g + e) (u.map ↓⊤ ⊔ I) (u.map ↓⊤ ⊔ S)]

theorem pull (s : W.plain.Def (g + e) S) (a : I ≤ S) (b : S ≤ J) (lin : IsLinear (g + e) A) (near : gap (g + e) ↓A S ≤ r) : Matches g u (u.pull A ⊔ N) S J (2 * r) where
  __ := h
  linear := (lin.pull h.linear.pos u h.slow).sup h.linear
  left := s
  ker := by grw [← sup_of_le_left (u.gc.monotone_u a), principal_sup, gap_sup, h.ker, ← u.comap_principal, gap_comap_le lin.part s.tame h.linear.pos, near, two_mul]
  onto := by
    have := gap_sup (g + e) (u.map ↓⊤ ⊔ I) S J S
    rw [sup_assoc, sup_of_le_right a, sup_of_le_left b, gap_self] at this; linarith [h.onto, h.nonneg]

theorem gap_pull (lin : IsLinear (g + e) A) : gap g ↓(u.pull A) ↓N ≤ gap (g + e) ↓A I + r := by
  grw [gap_trans _ _ (u.comap I), ← u.comap_principal, gap_comap_le lin.part h.left.tame h.linear.pos, gap_comm g, h.ker]

theorem enlarge {I' J' : W.Part} (a : W.plain.Def (g + e) I') (b : W.plain.Def (g + e) J') (l : I ≤ I') (m : J ⊔ I' ≤ J') :
    Matches g u N I' J' (2 * r + (exc (g + e) (J ⊓ I') I + exc (g + e) J' (J ⊔ I'))) where
  __ := h
  left := a
  right := b
  ker := by
    have p := h.linear.pos
    have c := excess_triangle₃ (g + e) (u.map (u.comap I')) (J ⊓ I') I
    grw [excess_inf_right_le₂, excess_eq_zero_of_le (u.gc.l_u_le I'), (plain_comap a p u h.slow).tame.excess_map_eq_comap_of_isTame h.left.tame p,
      excess_mono₂ (I := u.map _) (I' := u.map ↓⊤ ⊔ I) (le_sup_of_le_left (u.gc.monotone_l (by simp))) (le_refl J), excess_le_gap₂ _ _ J, h.onto] at c
    grw [gap_trans _ _ (u.comap I), h.ker, gap, excess_eq_zero_of_le (u.gc.monotone_u l)]; linarith [excess_nonneg₃ (g + e) J' (J ⊔ I')]
  onto := by
    have := gap_sup (g + e) (u.map ↓⊤ ⊔ I) I' J I'
    rw [sup_assoc, sup_of_le_right l, gap_self] at this
    grw [gap_trans _ _ (J ⊔ I'), this, h.onto, gap, excess_eq_zero_of_le m]; linarith [h.nonneg, excess_nonneg₃ (g + e) (J ⊓ I') I]

theorem torsion_le {I' J' : W.Part} (k : Matches (g + t) u N I' J' r) (s : Finset (W.Scalar t)) :
    torsion s g N ≤ exc (g + e) (J ⊓ s.inf (·.endo.comap I')) I + (#s + 2) * r := by
  have p := h.linear.pos
  set K := s.inf (·.endo.pull N) with eq
  have tame : Part.IsTame ↓K g := frequently_principal (N := K) (p := (Sub.IsTame · g))
    (inf_induction (p := (Sub.IsTame · g)) (.top p) (fun _ a _ b => a.inf b p) fun z _ => (h.linear.tame t).pull z.endo p)
  have a : exc (g + e) (u.map ↓K) J ≤ r :=
    (excess_mono₂ (le_sup_of_le_left (u.gc.monotone_l (down_mono le_top))) le_rfl _).trans ((excess_le_gap₂ ..).trans h.onto)
  have b := (excess_finsetInf_le_sum₂ s (g + e) (u.map ↓K) (·.endo.comap I')).trans (sum_le_card_nsmul _ _ r fun z m => by
    rw [← z.scalar_excess_map_eq_comap, ← z.map_comm u, add_right_comm, z.endo.map_principal]
    exact (excess_mono₂ (u.gc.monotone_l (down_mono (z.endo.gc_push.l_le (inf_le (f := (·.endo.pull N)) m)))) le_rfl _).trans k.excess_map_principal_le)
  rw [nsmul_eq_mul] at b; rw [torsion, ← eq]
  linarith [excess_triangle₃ g ↓K (u.comap I) ↓N, (excess_swap_le_gap ..).trans h.ker, tame.excess_map_eq_comap_of_isTame h.left.tame p u, excess_inf_right_le₂ (g + e) (u.map ↓K) J (s.inf (·.endo.comap I')),
    excess_triangle₃ (g + e) (u.map ↓K) (J ⊓ s.inf (·.endo.comap I')) I]

end Matches

theorem exists_spans (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (s : Finset Lat.Point) (p : 0 < r) : ∃ N, IsLinear g N ∧ ∀ t ∈ s, gap (g + t) ↓N (𝒟.span t I) ≤ r ∧ gap (g + t) ↓N (span t I) ≤ r :=
  (exists_linear (fine.plain h) s p).imp fun _ k => ⟨k.1, fun t m => ⟨(gap_congr gap_self (gap_eq_zero.2
    ⟨.sup_le (.of_le le_rfl) (Sits.mono (fine.gen t h.has).le le_rfl (span_mono t (h.bot_le fine))), .of_le le_sup_left⟩)).trans_le (k.2 t m), k.2 t m⟩⟩

theorem fault_source {x : F.Axis} {C D} (R : 𝒟.Reg x 1 C D) (fine : 𝒟.IsFine) (a : 𝒟.Def (g + e) I) (b : 𝒟.Def (g + e) J) (l : I ≤ J) {θ t : ℚ≥0} (p : 0 < θ)
    (le : t + (x.r + 1) * θ ≤ 1) (pos : 0 < r) (h : ∀ j ≤ x.r + 1, letI s := x.i.by (t + j * θ); Matches (g + s) u N (𝒟.span s I) (𝒟.span s J) r ∧ R.irr (g + e) (t + j * θ) I J ≤ r) :
    fault (W.vertex x θ) (g + x.i.by t) N ⊤ ≤ (|D θ| * (x.r + 5) + 2 ^ (x.r + 3)) * r := by
  classical
  obtain ⟨A, lin, near⟩ := exists_spans fine a ((Iic (x.r + 1)).image fun j : ℕ => x.i.by (t + j * θ)) pos
  simp only [forall_mem_image, mem_Iic] at near
  have first := R.fault (A := A) (N := u.push ⊤ ⊔ A) (η := 3 * r) a b l p le fun j m => by
    have := (h j m).1.onto
    rw [add_right_comm] at this
    grw [(near m).1, gap_trans _ _ (u.map ↓⊤ ⊔ 𝒟.span (x.i.by (t + j * θ)) I), this, principal_sup, gap_sup, (near m).1, u.map_principal, gap_self]; linarith
  have last := (isIrregularityMeasure_koszul x θ).le_add (g := g + x.i.by t) (N := u.pull A) (N' := N) (r := r + r) fun T => by
    have m : #T ≤ x.r + 1 := by simpa using T.card_le_univ
    rw [show g + x.i.by t + #T • x.i.by θ = g + x.i.by (t + #T * θ) by rw [add_assoc, ← nsmul_eq_mul]; simp only [Dir.by, Pi.single_add, Pi.single_smul]]
    grw [(h _ m).1.gap_pull (lin.add (x.i.by (t + #T * θ))).cast, add_right_comm g, (near m).1]
  grw [last, fault_pull x θ (g := g + x.i.by t) (by simpa using (h 0 (by simp)).1.linear.pos) ((lin.add (x.i.by t)).cast (add_right_comm ..)).tame u, add_right_comm g, first,
    mul_le_mul_of_nonneg_right (le_abs_self (D θ)) (add_nonneg (sum_nonneg fun _ _ => R.nonneg ..) (by positivity)),
    sum_le_card_nsmul _ _ r fun j m => (h j (mem_range_succ_iff.1 m)).2]
  simp; linarith [show (2 : ℝ) ^ (x.r + 3) * r = 2 ^ (x.r + 1) * (4 * r) by ring]

end FormsAsCovers.Summit.Products.Steps
