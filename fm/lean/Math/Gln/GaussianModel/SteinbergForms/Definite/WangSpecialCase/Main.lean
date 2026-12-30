import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.FarClasses
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.Main
import Gln.GaussianModel.SteinbergForms.Definite.Forms.TestFunctionAction
import Gln.GaussianModel.SteinbergForms.Main

namespace SteinbergForms.Definite
open GaussianFoundations GaussianFoundations.Integers Filter Crossing Actual Far

theorem rank_le [RankAtLeast] {L : Lin} [World L] [Integers.Large L] {n : ℕ} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] (equipped : LanglandsGroupTheory.Equipped L)
    (h : Statement.Admissible n F D) (f : Statement.Eigenform n F D) : f.IsSteinberg → f.Ramanujan → LanglandsGroupTheory.Reaches L fun L' _ Θ => LanglandsGroupTheory.Equipped L' ∧
      ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover Θ Z) (Λ : LanglandsGroupTheory.Labels N F) (φ : _), LanglandsGroupTheory.IsAbsolute N ∧ Interpolates Λ φ (∑ i, f.α · i) ∧ Actual.rank φ ≤ n ^ 2 := by
  have admissible := h
  revert admissible
  revert f
  refine h.induction fun f admissible st ramanujan => ?_
  obtain ⟨_⟩ := SteinbergRankThree.Isogeny.Tate.nonempty
  obtain ⟨O, inherits, fin, -⟩ := equipped.exists_isogeny SteinbergRankThree.Isogeny.Tate.parameter_eq
  obtain ⟨U, e, Q, test, zero, comm, ⟨A⟩⟩ := Wang.exists_family admissible st ramanujan
  obtain ⟨𝓘, k, eq⟩ := exists_pool U (a := Sum.elim A.b A.b) (φ := Sum.elim (act e <| A.φ ·) A.φ) (Sum.forall.2 ⟨fun j => Wang.isForm_act test (A.isForm j), A.isForm⟩)
  have same (j) : 𝓘.φ (k (.inr j)) = A.φ j ∧ 𝓘.a (k (.inr j)) = A.b j := eq _
  have seen : 𝓘.Seen e := by
    refine ⟨fun y => Wang.isForm_act test (𝓘.isForm y), fun h y g => by rw [test.act_mul h.2, funext (𝓘.φ_smul h y)], k (.inl 0), k (.inr 0), fun z => ?_⟩
    have f := Wang.isForm_act test (A.isForm 0)
    exact (Far.formMeanProduct_self_re_pos f.continuous f.left (A.lives (one_mem _)).choose_spec).ne' (by simpa [Pool.gram, eq] using congrArg Complex.re z)
  obtain ⟨c, pos, map⟩ := exists_map_toGc
  obtain ⟨C, Λ, H, u, V, abs, group, val, count, traces⟩ := seen.exists_turned (O := O) Q test zero pos.ne' map fin
  have fixed (j i) : toGroup (u i) • k (.inr j) = k (.inr j) := 𝓘.ext (funext fun g => by simpa [𝓘.φ_smul, same, val] using A.fixed i j g (one_mem _)) (𝓘.a_smul ..)
  obtain ⟨θ, int, le⟩ := traces.exists_rank_le_of_mem seen group (count.trans (Nat.mul_le_mul_left _ ((Q.finrank_le (t := test) (zero := zero) (comm := comm)).trans A.finrank_le))) (x := (k <| .inl ·)) (y := (k <| .inr ·))
    (by simp [eq]) (by simpa only [same] using A.independent) (fun j => V.mem_range (by simp [val]) (fixed j)) (fun _ m => by simpa only [same] using A.lives m) fun j θ i =>
      RankAtLeast.out (LanglandsGroupTheory.equipped_origin O) abs admissible st ramanujan i ((same j).2 ▸ A.norm_eq j)
  rw [(same 0).2, A.first] at int
  exact inherits.reaches (LanglandsGroupTheory.reaches_self ⟨LanglandsGroupTheory.equipped_origin O, _, _, Λ, θ, abs, int, le⟩)

end SteinbergForms.Definite
