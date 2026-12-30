import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Order
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.CommonValuedField

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology

theorem exists_lead {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {f : GaussianFoundations.Mat ι κ} {B : K.Sub ι} {a b : ℝ} (pa : 0 < a) (pb : 0 < b)
    (h : test a f B < test b f B) : ∃ a > 0, rk (lead a ((lat B).map f)) < rk (lead b ((lat B).map f)) := by
  contrapose! h
  have mono := monotone_rk_lead ((lat B).map f)
  have int {a : ℝ} (p : 0 < a) := (mono.comp (monotone_mul_right_of_nonneg p.le)).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := 1)
  rw [test_eq_integral _ _ pa, test_eq_integral _ _ pb]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (int pb) (int pa) fun t m => (mono (mul_le_of_le_one_left pb.le m.2.le)).trans (h _ (mul_pos m.1 pa))

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [SteinbergRankThree.Datum] (A : Approach X 𝒱)

theorem Approach.exists_jump {δ} (p : 0 < δ) : ∃ (f : GaussianFoundations.Mat (Unit ⊕ Unit) Unit) (B : _), ∃ a > 0, test a f (A.emb B) < test δ f (A.emb B) := by
  obtain ⟨Y, u, m, moves, -⟩ := A.swift
  have n := C.N.le m
  let B := (T.second.const (T.first.old Y)).prod (T.second.old Y)
  have lt : rk ((red (A.emb B)).map (.fst + .snd)) < rk ((A.emb B).map (.fst + .snd)) := by
    simp only [B, Lax.map_prod, ← Lin.Sub.sup_eq_map, ← A.isDiagonal.2 n, sup_idem, red.rk_eq, ← Hom.map_sup, Emb.rk_eq]
    refine sub_pos.1 ((exc_nonneg ..).lt_of_ne' fun z => moves ?_)
    have e := eq_of_le_of_rk_le (excess_eq_zero₂.1 z) (by rw [Emb.rk_eq, T.first.old.rk_eq n, T.second.old.rk_eq n])
    refine (C.N.apply_eq O.codes.Θ.cover.toAbove (u := C.Z.real u) (by simp) m).symm.trans ?_
    rw [← dist_eq_zero, ← T.second.old.dist_eq (C.N.act.mem _ n) n, dist_eq_zero, ← T.second.act_original _ n, ← e, T.second.act_const]
  obtain ⟨b, pb, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_test_atTop ..).eventually_const_lt lt)).exists
  obtain ⟨a, lt, pa : 0 < a⟩ := (((tendsto_test_zero ..).eventually_lt_const lt).and self_mem_nhdsWithin).exists
  obtain ⟨g, flow, -⟩ := X.exists_flow (Real.log (δ / b))
  rw [← A.test_flow A.swift A.isDiagonal flow pa, ← A.test_flow A.swift A.isDiagonal flow pb, Real.exp_log (by positivity), mul_div_cancel₀ _ pb.ne'] at lt
  exact ⟨_, _, _, by positivity, lt⟩

end SteinbergForms.Canonical
