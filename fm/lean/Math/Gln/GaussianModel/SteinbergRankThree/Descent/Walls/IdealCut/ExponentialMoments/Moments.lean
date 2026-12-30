import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.FiltrationProducts
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.ExponentialMoments.IsomorphicSubsystems

noncomputable section
namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls RankTwoForms RankTwoForms.Surf Real

theorem exists_filled {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {V : Sys Ω} {N A P : Ω.Sub Unit} (r : k.Rich) (v : k V.source) (p : k P)
    (e : sys N A = V * sys P ⊥) : ∃ J Q, sys ⊤ J = V.fill k ∧ k Q ∧ rk Q = rk P ∧ Indep J Q ∧ N ≤ Q ∧ N ⊓ J = N ⊓ A ∧ exc Q J = V.rank * rk P := by
  obtain ⟨N, A, Z, -, -, c, rfl, fill⟩ := Maass.Cut.exists_fill r v
  obtain ⟨S, Q, O, ⟨n, a, j⟩, q, -, same⟩ := Maass.Cut.exists_apart (sys P ⊥) (fun S => On S N ∧ On S A ∧ On S (N ⊓ A ⊔ Z))
  obtain ⟨h, rfl, rfl⟩ := sys_eq_iff.1 same.symm
  rw [← same, show perm h (⊥ : Ω.Sub Unit) = ⊥ by simp, sys_mul n a q (Class.bot _), sup_bot_eq] at e
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  have inf := Maass.Cut.inf_fill (A := A) c
  have rank := excess_inf_sup_of_on_compl₂ (Class.top _) j q (Class.bot _)
  rw [Maass.Cut.excess_top_inf_sup_of_isCompl c] at rank
  generalize N ⊓ A ⊔ Z = J at *
  refine ⟨perm g J, perm g (perm h P), by rw [← fill, ← sys_perm g ⊤ J]; congr 1; simp, by simpa, by simp,
    On.indep (On.image j g) (On.image q g) (by simp [Set.disjoint_image_iff g.injective, disjoint_compl_right]), by simp, ?_, by simpa using rank⟩
  rw [← Hom.map_inf, ← Hom.map_inf, inf_right_comm, inf, inf_right_comm]

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {A R : (Fun K.k).Sub Unit} {N B P : (Fun F.k).Sub Unit} {V : Sys (Fun F.k)} {μ c δ h t w : ℝ}

theorem Filters.total_le_total_add_mul_excess {l} (f : Filters ⊥ A l) (m : ∀ p ∈ l, p.slope ∈ Set.Icc (-μ) 0) (Y C) :
    total e Y l id ≤ total e C l id + μ * exc (C ⊓ Fun.map e.emb A) Y := by
  have : total e Y l id + total e (C ⊓ Y) l (fun _ => μ * 1) ≤ total e C l id + total e C l fun _ => μ * 1 := by
    simp only [total, ← Multiset.sum_map_add, id]
    refine Multiset.sum_map_le_sum_map _ _ fun p h => ?_
    nlinarith [(m p h).1, (m p h).2, p.part_mono (e := e) (inf_le_left (a := C) (b := Y)), p.part_mono (e := e) (inf_le_right (a := C) (b := Y))]
  simp only [total_mul, f.total_one, show Fun.map e.emb (⊥ : (Fun K.k).Sub Unit) = ⊥ by simp, inf_bot_eq] at this
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm]; linarith

theorem blade_of_link (v : V.Over F.S.V.const F.S.V.field) (p : F.S.V.const P) (p0 : P ≠ ⊥) (eq : sys N B = V * sys P ⊥) (small : rk P + rk R ≤ 1)
    (link : Link F.S.V.const N B (Fun.map e.emb R) (Fun.map e.emb A) c δ) (r : K.S.V.const R) (a : K.S.V.Subsheaf A) (le : A ≤ R)
    (bound : K.S.SlopeBound (1, 0) A R μ) (m0 : 0 ≤ μ) (t0 : 0 ≤ t) (t1 : 2 * t * μ ≤ 1)
    (filt : ∀ C, F.S.V.const C → C ≤ Fun.map e.emb R → c ≤ rk C → ∃ l, Filters ⊥ A l ∧ (∀ p ∈ l, p.slope ∈ Set.Icc (-μ) 0) ∧ total e C l id ≤ -(μ * h))
    (first : w * exc N B ≤ (1 - t * μ) * h - 2 * δ) (second : exc R A ≤ 3 * exc N B) :
    Blade e V t (exp (-(1 + t * μ * w) * V.rank)) (exp (6 * V.rank)) := by
  obtain ⟨C, f, c, o, sub, into, d, big, near⟩ := link
  obtain ⟨J, Q, fill, q, rank, indep, nq, inf, corank⟩ := exists_filled F.S.rich v.source p eq
  obtain ⟨g, o', d', meet⟩ := exists_embedding F.S.rich o c q (e.change.toChange_apply R ▸ e.change.toChange.const r) (sub.trans nq) into d (by simpa [rank])
  have inj {f : (Fun F.k).Map Unit Unit} {X} (d : Disjoint X f.ker) : rk (f.image X) = rk X := by rw [f.rk_image, excess_eq_rank_sub_rank_inf₂, d.eq_bot, rk_bot, sub_zero]
  obtain ⟨l, filt, mem, mean⟩ := filt _ (o.image c) (Lin.Map.image_le_iff.2 into) (inj d ▸ big)
  let p₁ : Piece K := ⟨A, R, μ, a, subsheaf_const r, le, bound⟩
  let p₂ : Piece K := ⟨R, ⊤, 0, subsheaf_const r, Class.top _, le_top, fun Y _ _ _ => by
    rw [Chern.const r]; have := (nef_chern (S := K.S) Y).fst_nonneg; simp; linarith [this 0, this 1]⟩
  have grow {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : exp x - 1 ≤ 2 * x := by
    simpa [abs_of_nonneg a] using le_of_abs_le (abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg a]))
  have key (Y) {t s : ℝ} (t0 : 0 ≤ t) (t1 : t * μ ≤ 1) (h : ∀ x ∈ Set.Icc (-μ) 0, exp (t * x) ≤ 1 + s * x) :
      total e Y (l + {p₁} + {p₂}) (fun x => exp (t * x)) ≤ rk Y + s * total e Y l id + 2 * (t * μ) * exc (Y ⊓ Fun.map e.emb R) (Fun.map e.emb A) := by
    have := exc_nonneg (Y ⊓ Fun.map e.emb R) (Fun.map e.emb A)
    grw [total_append, total_append, total_le (l := l) (g := fun x => 1 + s * id x) fun p m => h _ (mem p m), total_add, total_mul, filt.total_one,
      ← grow (by positivity) t1, ← show p₁.part e Y = exc (Y ⊓ Fun.map e.emb R) (Fun.map e.emb A) from p₁.part_eq Y]
    simp [Piece.part, p₁, p₂, rk_bot]; linarith
  rw [show exc N B = V.rank * rk Q by simpa [rank] using congrArg Sys.rank eq] at first second
  have q0 := rk_nonneg Q
  refine ⟨J, Q, g, _, fill, q, by rwa [Ne, ← rk_eq_zero, rank, rk_eq_zero], indep, o', d', (filt.add (.single p₁)).add (.single p₂), ?_, ?_⟩
  · replace meet : g.image (J ⊓ Q) ⊓ Fun.map e.emb R = f.image (C ⊓ B) := by
      rw [meet _ inf_le_right, inf_comm J, ← inf_assoc, inf_eq_left.2 (sub.trans nq), ← inf_eq_left.2 sub, inf_assoc, inf, inf_assoc]
    have out : exc (f.image (C ⊓ B)) (Fun.map e.emb A) ≤ exc (C ⊓ B) (C ⊓ f.preimage (Fun.map e.emb A)) :=
      (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 inf_le_right)).trans (f.excess_image_le₄ ..)
    have miss : exc (f.image C ⊓ Fun.map e.emb A) (g.image (J ⊓ Q)) ≤ exc (C ⊓ f.preimage (Fun.map e.emb A)) (C ⊓ B) :=
      (excess_mono₃ (f.image_inf_preimage ..).ge (meet.ge.trans inf_le_left)).trans (f.excess_image_le₄ ..)
    have s1 : 0 ≤ 1 - t * μ := by linarith
    grw [key _ (s := t * (1 - t * μ)) t0 (by linarith) fun x ⟨lo, hi⟩ => ?_, filt.total_le_total_add_mul_excess mem _ (f.image C), mean, meet, out, miss, ← add_one_le_exp,
      inj (d'.mono_left inf_le_right)]
    · rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← rank] at corank
      grw [← near, dist_eq_excess_add_excess] at first
      linarith [mul_le_mul_of_nonneg_left first (mul_nonneg t0 m0), mul_nonneg (by positivity : 0 ≤ t * μ * (1 + t * μ)) (exc_nonneg (C ⊓ f.preimage (Fun.map e.emb A)) (C ⊓ B))]
    · have := le_of_abs_le (abs_exp_sub_one_sub_id_le (x := t * x) (abs_le.2 ⟨by nlinarith only [lo, t0, t1], by nlinarith only [hi, t0]⟩))
      linarith [mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 hi))]
  · grw [key _ (s := 0) (by positivity) t1 fun x m => by simpa using mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * t) m.2, ← add_one_le_exp,
      inf_le_right, inj d', show exc (Fun.map e.emb R) (Fun.map e.emb A) = exc R A by simp]
    nlinarith [exc_nonneg R A]

end SteinbergRankThree.Descent.Walls
