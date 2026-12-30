import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.GeneratingSubspaces
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss
open scoped NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (ζ : B.Pt) {N A C : F.Sub Unit} {M : B.κ.Sub Unit} {U U' : Sys F} {κ γ r : ℝ}

def Wide (κ γ : ℝ) (M : B.κ.Sub Unit) (A : F.Sub Unit) : Prop := ∀ D ≤ M, (1 - γ) * κ * ζ.type (A, M) ≤ exc M D + κ * ζ.type (A, D)

def Spreads (κ γ r : ℝ) (U : Sys F) (M : B.κ.Sub Unit) (A : F.Sub Unit) : Prop := ∃ O ∈ 𝓝 ζ.type, ∀ e v, Has ζ U e v → e < 1 → ∃ Y ≤ M,
  (∀ w : B.Arc, w.type ∈ O → ∀ t, short (w.j Y) (w.x A) t ≤ v w t * (2 * r)) ∧
  ∀ D, (1 - γ) * κ * ((1 - e) * r) ≤ exc Y D + κ * exc (ζ.j D) (ζ.x A)

def Carries (c e : ℝ) (M : B.κ.Sub Unit) (A : F.Sub Unit) (U' : Sys F) : Prop := ∃ (N' A' : _) (R : B.κ.Sub (Unit ⊕ Unit)), sys N' A' = U' ∧
  R.map .snd ≤ B.c N' ∧ exc M (R.map .fst) ≤ c ∧ exc (ζ.j R) (ζ.x (A.prod (N' ⊓ A'))) ≤ exc (ζ.j R) (ζ.x ((N' ⊓ A').comap .snd)) + e

variable {ζ}

theorem wide_of_const (lim : ζ.IsLimit) (closed : ∀ C C' : F.Sub Unit, k C → k C' → ∃ K, k K ∧ B.c K = B.c C ⊓ B.c C') (n : k N)
    (r : 0 < ζ.type (A, B.c N)) (p : 0 < κ) (g : γ ∈ Set.Ioc 0 1)
    (h : ∀ K, k K → (1 - γ) * κ * ζ.type (A, B.c N) ≤ exc (B.c N) (B.c K) + κ * ζ.type (A, B.c K)) : Wide ζ (γ * κ) (5 * γ) (B.c N) A := fun D d => by
  have key (j : ℕ) (b : j ≤ ⌈γ * κ⌉₊) : ∃ K, k K ∧ B.c K ≤ B.c N ∧ exc (B.c N) (B.c K) ≤ 2 * j * ζ.type (A, B.c N) ∧
      j * ((1 - 5 * γ) * ζ.type (A, B.c N) - ζ.type (A, D)) ≤ exc (B.c N) (B.c K) - exc D (B.c K) := by
    induction j with
    | zero => exact ⟨N, n, le_rfl, by simp, by simp [excess_eq_zero₂.2 d]⟩
    | succ j ih =>
      classical
      obtain ⟨K, c, l, u, v⟩ := ih (by omega)
      obtain ⟨C, c', m⟩ := lim A {B.c K, D} _ (mul_pos g.1 r)
      obtain ⟨K', c'', q⟩ := closed K C c c'
      have x := abs_le.1 (m (B.c K) (by simp))
      have y := abs_le.1 (m D (by simp))
      have hi : ζ.type (A, B.c K) ≤ ζ.type (A, B.c N) := excess_mono₃ (ζ.j.mono l) le_rfl
      have lo : (1 - 3 * γ) * ζ.type (A, B.c N) ≤ ζ.type (A, B.c K) :=
        le_of_mul_le_mul_left (by nlinarith [h K c, mul_le_mul_of_nonneg_right (Nat.lt_ceil.1 b).le r.le]) p
      have s : exc (B.c N) (B.c K ⊓ B.c C) = exc (B.c N) (B.c K) + exc (B.c K) (B.c C) := by
        rw [excess_of_ge₂ l, excess_of_ge₂ (inf_le_left.trans l), excess_eq_rank_sub_rank_inf₂]; ring
      refine ⟨K', c'', ?_⟩
      rw [q, s]; push_cast
      exact ⟨inf_le_left.trans l, by nlinarith [g.2], by linarith [excess_inf_le₂ D (B.c K) (B.c C)]⟩
  obtain ⟨K, -, -, -, v⟩ := key _ le_rfl
  have := mul_pos g.1 p
  obtain z | z := le_total 0 ((1 - 5 * γ) * ζ.type (A, B.c N) - ζ.type (A, D))
  · linarith [excess_triangle₄ (B.c N) D (B.c K), mul_le_mul_of_nonneg_right (Nat.le_ceil (γ * κ)) z]
  · nlinarith [exc_nonneg (B.c N) D]

theorem Wide.spreads {S : Set Site} (wide : Wide ζ κ γ M C) (p : 0 ≤ κ) (r : 0 < ζ.type (C, M)) (s : S.Countable) (m : On S M) (c : On S C)
    (n : On Sᶜ N) (a : On Sᶜ A) : Spreads ζ κ γ (ζ.type (C, M) * exc N A) (sys N A) (M ⊓ B.c N) (C ⊔ N ⊓ A) := by
  refine ⟨_, ((continuous_apply (C, M)).tendsto _).eventually_le_const (lt_two_mul_self r), fun e v h small => ?_⟩
  obtain ⟨Y, f, y⟩ : ∃ Y, Fits ζ N A Y e v ∧ On Sᶜ Y := by
    obtain ⟨Y, f⟩ := h.exists_fits
    obtain ⟨T, l, t, o⟩ := Class.prod _ n a
    obtain ⟨g, T', fix, -, -, _, _⟩ := exists_perm_fresh t s Y
    have q := o g fix
    rw [Lax.map_prod] at q
    refine ⟨perm g Y, ?_, by sites⟩
    convert f.copy g using 1
    exacts [by simpa using congrArg (Lin.Sub.map .fst) q.symm, by simpa using congrArg (Lin.Sub.map .snd) q.symm]
  have b : On Sᶜ (N ⊓ A) := by sites
  refine ⟨M ⊓ Y, inf_le_inf_left _ f.le, fun w (o : exc _ _ ≤ _) t => ?_, fun D => ?_⟩
  · have := short_inf_le (θ := 0) (c := 0) (t := t) (w.j.on m) (w.x.on c) (w.j.on y) (w.x.on b) (by simp)
    rw [w.x.map_sup_of_indep (by sites), Hom.map_inf]; rw [f.short, add_zero] at this
    linarith [mul_le_mul_of_nonneg_right o (mul_nonneg (h.short_nonneg w t) f.pos.le)]
  have u : (1 - γ) * κ ≤ (sys (ζ.j M) (ζ.x C)).hull ζ.j.range κ := by
    rw [Sys.hull_sys]
    refine (le_div_iff₀ r).2 (le_unnormalisedHull_of_le (ζ.j.range_self M) p ?_)
    rintro _ ⟨K, -, rfl⟩ l
    simpa [Fibre.Pt.type] using wide K (by simpa using l)
  have pos := mul_pos (sub_pos.2 small) f.pos
  have := u.trans (Sys.hull_le_mul ζ.j.rich_range (Sys.over_sys (F := ⊤).2 ⟨ζ.j.range_self M, trivial, r⟩).source
    (Sys.over_sys (F := ⊤).2 ⟨ζ.j.range_self Y, trivial, f.share ▸ pos⟩) p)
  rw [sys_mul (ζ.j.on m) (ζ.x.on c) (ζ.j.on y) (ζ.x.on b), Sys.hull_sys, excess_inf_sup_of_on_compl₂ (ζ.j.on m) (ζ.x.on c) (ζ.j.on y) (ζ.x.on b), f.share,
    ← Hom.map_inf, ← ζ.x.map_sup_of_indep (by sites)] at this
  simpa only [Emb.excess_hom_eq, mul_left_comm (1 - e)] using ((le_div_iff₀ (mul_pos r pos)).1 this).trans (rawHull_le p (ζ.j.range_self D))

theorem excess_sub_excess_mono_left {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b z r : α} (l : z ≤ r) (m : b ≤ a) : exc z b - exc z a ≤ exc r b - exc r a := by
  have := excess_mono₃ (inf_le_inf_right a l) (le_refl b)
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 m] at this ⊢; linarith

theorem excess_comap₆ {L : Lin} [Ranked L] {ι μ : Type} [Finite ι] [Finite μ] (f : Mat ι μ) (R : L.Sub ι) (A) : exc R (.comap f A) = exc (R.map f) A :=
  le_antisymm ((excess_mono₃ (map_le_iff.1 le_rfl) le_rfl).trans (excess_comap_le₄ f _ _)) ((excess_mono₃ le_rfl (map_le_iff.2 le_rfl)).trans (excess_map_le₃ f _ _))

theorem redMod_map (w : B.Arc) {ι μ : Type} [Finite ι] [Finite μ] (f : Mat ι μ) (R : B.κ.Sub ι) {θ} (p : 0 < θ) :
    (redMod θ (w.j R)).map f = redMod θ (w.j (R.map f)) := by
  refine eq_of_le_of_rk_le (map_le_iff.2 ((redMod θ).le_comap (w.j.le_comap (map_le_iff.1 le_rfl)))) ?_
  rw [← test_eq_rk _ _ p, Spec.rk_eq, ← red.rk_eq]
  rw [show red (w.j (R.map f)) = (red (w.j R)).map f from w.centre.j.map_map f R]; exact rk_map_red_le_test f _ p

theorem Carries.generatesAndVanishes_of_relation (c : Carries ζ (γ * κ * U'.rank) (γ * U'.rank) M A U') (pk : B.HasPackings) (wide : Spreads ζ κ γ r U M A) (p : 0 < κ)
    (g : γ ∈ Set.Ioo 0 1) (u : U'.Over k ⊤) (rank : r ∈ Set.Icc ((1 - γ) * U'.rank) U'.rank) :
    ∃ O ∈ 𝓝 ζ.type, ∀ h s, 0 ≤ s → (∀ p ∈ h, p.1.type ∈ O ∧ p.1.centre.type ∈ O) → GeneratesAndVanishes ζ h U s γ → GeneratesAndVanishes ζ h U' s (9 * γ) := by
  obtain ⟨N', A', R, rfl, into, dom, inj⟩ := c
  obtain ⟨O, o, wide⟩ := wide
  obtain ⟨n', -, r'⟩ := Sys.over_sys.1 u
  obtain ⟨g0, g1⟩ := g
  simp only [Sys.rank_sys] at rank dom inj
  have gr := mul_pos g0 r'
  obtain ⟨t, c, -, both⟩ := pk.exists_test (A.prod (N' ⊓ A')) R
  refine ⟨O ∩ {τ | c * τ t < c * ζ.type t + γ * exc N' A' ∧ ζ.type (A, R.map .fst) - γ * exc N' A' < τ (A, R.map .fst)},
    inter_mem o (IsOpen.mem_nhds (by apply IsOpen.and <;> apply isOpen_lt <;> fun_prop) (by simpa)), ?_⟩
  rintro h s s0 near ⟨e, v, has, le, van⟩
  obtain ⟨Y, y, sh, gen⟩ := wide e v has (le.trans_lt g1)
  obtain ⟨Z, z, d⟩ : ∃ Z ≤ R, Z.map .fst = R.map .fst ⊓ Y := ⟨R ⊓ Y.comap .fst, inf_le_left, map_inf_comap ..⟩
  have share : (1 - 4 * γ) * exc N' A' ≤ exc (ζ.j (Z.map .fst)) (ζ.x A) := by
    have a := gen (Y ⊓ R.map .fst)
    have g2 := sub_pos.2 g1
    have := (mul_pos g2 r').trans_le rank.1
    grw [excess_inf_of_le₇ le_rfl, excess_mono₃ y le_rfl, dom, inf_comm, ← d, le, ← rank.1] at a
    exact le_of_mul_le_mul_left (by nlinarith [show 0 ≤ κ * exc N' A' * γ ^ 2 * (2 + (1 - γ)) by positivity]) p
  have fst {L : Lin} (X X' : L.Sub Unit) : X.prod X' ≤ X.comap .fst := inf_le_left
  have snd {L : Lin} (X X' : L.Sub Unit) : X.prod X' ≤ X'.comap .snd := inf_le_right
  rw [ζ.x.map_comap_snd, excess_comap₆, ← Hom.map_map] at inj
  obtain ⟨e', v', f⟩ := exists_fits ζ n' r' ((Lin.Sub.map_mono _ z).trans into)
  refine ⟨e', v', ⟨_, _, _, rfl, f⟩, ?_, fun ⟨w, o⟩ m => ?_⟩
  · have a := excess_sub_excess_mono_left (ζ.j.mono z) (snd (ζ.x A) (ζ.x (N' ⊓ A')))
    have b := excess_mono₃ (le_refl (ζ.j Z)) (fst (ζ.x A) (ζ.x (N' ⊓ A')))
    simp only [excess_comap₆, ← Hom.map_map, f.share, ← Lax.map_prod] at a b
    exact le_of_mul_le_mul_right (by linarith) r'
  have van := van _ m
  obtain ⟨⟨mem, hi, -⟩, -, -, lo⟩ := near _ m
  have pos := mul_nonneg s0 o.coe_nonneg
  dsimp only at van hi lo ⊢
  generalize s * o = θ at pos van
  obtain rfl | pos := pos.eq_or_lt
  · simpa using Has.short_le ⟨_, _, _, rfl, f⟩ w le_rfl
  have a := excess_sub_excess_mono_left ((redMod θ).mono (w.j.mono z)) (fst (redMod θ (w.x A)) (redMod θ (w.x (N' ⊓ A'))))
  have b := excess_mono₃ (le_refl (redMod θ (w.j Z))) (snd (redMod θ (w.x A)) (redMod θ (w.x (N' ⊓ A'))))
  simp only [excess_comap₆, redMod_map w _ _ pos, ← Lax.map_prod, ← excMod_eq_excess _ _ pos] at a b
  rw [← both, ← both] at hi
  have lo := lo.trans_le (red_le_excMod (w.j (R.map .fst)) (w.x A) pos)
  have top := (excess_mono₃ (le_value ζ n' into) le_rfl).trans_eq (excess_value₃ ζ.x.toSpec N' A')
  have most : _ ≤ ζ.type (A, R.map .fst) := share.trans (excess_mono₃ (ζ.j.mono (Lin.Sub.map_mono _ z)) le_rfl)
  have few : excMod θ (w.j (Z.map .fst)) (w.x A) ≤ 2 * γ * exc N' A' := by
    have := (mul_pos (sub_pos.2 g1) r').trans_le rank.1
    grw [d, inf_le_right (b := Y), ← mul_le_mul_iff_right₀ pos, ← short_eq pos.le, sh w mem, van, rank.2]; exact le_of_eq (by ring)
  rw [← mul_le_mul_iff_left₀ r', ← f.short, short_eq pos.le, mul_comm _ θ, mul_assoc, mul_le_mul_iff_right₀ pos]
  linarith [reducedExcess_le_excess (w.j R) (w.x (A.prod (N' ⊓ A'))) pos]

end SteinbergRankThree.Frobenius.Radius
