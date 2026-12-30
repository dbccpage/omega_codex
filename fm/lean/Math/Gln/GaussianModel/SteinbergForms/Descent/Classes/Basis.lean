import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowClasses
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Algebraic
import Gln.GaussianModel.SteinbergForms.Descent.Classes.ClosedConstants
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology MeasureTheory Cyc Legs
open Nullstellensatz (fEmb_congr)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {𝓜 : Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ} {α β : Type} {r : ℕ}

omit [Datum] in
theorem eventually_isAbsolute : ∀ᶠ C in trueCovers O, LanglandsGroupTheory.IsAbsolute C.N := by
  obtain ⟨Z, N, a⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute O.codes.Θ
  filter_upwards [eventually_trueCovers (P := (N.field ≤ ·.2.field)) (mem_iInf_of_mem ⟨Z, N⟩ (mem_principal_self _))] with C l
  rwa [LanglandsGroupTheory.IsAbsolute, ← l.antisymm (a.le C.N)]

variable (𝓜) in
theorem exists_tower_agrees {T T' : Tower C.N} (j : SitedFieldEmbedding T.k T'.k) (b : T'.first.base = j.compPartialFieldEmb T.first.base) :
    ∃ σ : SitedFieldEmbedding T.K T'.K, Agrees (atLegs 𝓜 T.legs) σ (atLegs 𝓜 T'.legs) := by
  obtain ⟨i, -, o⟩ := (genericOver_of_conjugate (j := T'.first.const.comp j) fun z => ⟨T'.first.act z, SitedFieldEmbedding.ext fun _ _ _ => T'.first.act_const ..,
    fun _ _ _ => T'.first.act_original z⟩).exists_emb T.first fun _ _ _ x => by rw [T'.first.eq_const_base x, b]; rfl
  obtain ⟨σ, c, s⟩ := exists_tower_hom T T' i fun _ _ _ x => o _ _ (C.N.act.constants_le x)
  exact ⟨σ, agrees_legs σ fun _ _ A a => ⟨(fEmb_congr c _).trans (congrArg (T'.second.const ·) (o _ _ a)), s _ _ a⟩⟩

theorem flatRankLe_of_tower {T T' : Tower C.N} (h : FlatRankLe (atLegs 𝓜 T'.legs) e r) (j : SitedFieldEmbedding T.k T'.k) (b : T'.first.base = j.compPartialFieldEmb T.first.base) :
    FlatRankLe (atLegs 𝓜 T.legs) e r := h.comap (exists_tower_agrees 𝓜 j b).choose_spec

theorem FiniteRank.exists_tower (h : FiniteRank 𝓜 e) :
    ∃ T : Tower C.N, ∀ r, FlatRankLe (atLegs 𝓜 T.legs) e r → ∀ T : Tower C.N, FlatRankLe (atLegs 𝓜 T.legs) e r := by
  have mono {T : Tower C.N} {r n} (h : FlatRankLe (atLegs 𝓜 T.legs) e r) (l : r ≤ n) : FlatRankLe (atLegs 𝓜 T.legs) e n :=
    Nat.le_induction h (fun _ _ h _ _ _ _ _ f => (h f).succ) n l
  obtain ⟨r, h⟩ := h
  induction r with
  | zero =>
    have := (Integers.rich (le_refl (constants O.L))).isRich_lin
    refine ⟨tower C (base := (constants O.L).toLin) ?_, fun r _ T => mono (h T) r.zero_le⟩
    unfold AbsoluteOver; convert Absolute.refl (constants O.L).lin; exact SitedFieldEmbedding.ext (by simp)
  | succ r ih =>
  by_cases! all : ∀ T : Tower C.N, FlatRankLe (atLegs 𝓜 T.legs) e r
  exacts [ih all, all.imp fun T no n k T' => mono (h T') (not_le.1 fun l => no (mono k l))]

theorem exists_large_tower (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) (int : Integrable e) (T₀ : Tower C.N) :
    ∃ (T : Tower C.N) (j : SitedFieldEmbedding T₀.k T.k), T.first.base = j.compPartialFieldEmb T₀.first.base ∧ Nullstellensatz.SeparablyClosed T.K ∧
      ∀ {r}, (∀ T : Tower C.N, FlatRankLe (atLegs 𝓜 T.legs) e r) → ∀ {α β : Type} {A : α → β → ℝ} (u : Fin (r + 1) → α) (v),
        OnRow 𝓜 e T.first.base A → ((Matrix.of A).submatrix u v).det = 0 := by
  obtain ⟨A, sat⟩ := AbsoluteExt.exists_saturated T₀.k (ℕ × RowIndex C ·)
  obtain ⟨k, _, _, _, m, -, flat, closed⟩ := SteinbergRankThree.Descent.exists_closure A.Ω
  have a := Absolute.of_flatExt flat.1
  replace sat : (A.trans a).Saturated (ℕ × RowIndex C ·) := fun B l => (sat B ((A.types_subset a).trans l)).trans (A.types_subset a)
  have abs' : AbsoluteOver ((A.trans a).j.compPartialFieldEmb T₀.first.base) := T₀.absolute.trans (A.trans a).absolute
  exact ⟨tower C abs', _, tower_base abs', separablyClosed abs fin (.of_fields O.W O.separating) (tower C abs').second
    (separablyClosed abs fin (.of_fields O.W O.separating) (tower C abs').first closed), fun top _ _ _ p q row =>
      OnRow.det_eq_zero top int sat T₀.absolute (tower_base (C := C) abs' ▸ row) p q⟩

theorem exists_basis_top (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g)
    (h : FiniteRank 𝓜 e) {V} (n : V ∈ 𝓝 (1 : 𝔾c)) :
    ∃ B : Basis 𝓜 e, (∀ a, (B.y a).cell.supp ⊆ V) ∧ ∀ T : Tower C.N, FlatRankLe (atLegs 𝓜 T.legs) e B.r := by
  obtain ⟨T₀, top⟩ := h.exists_tower
  obtain ⟨T, j, base, cl, row⟩ := exists_large_tower (𝓜 := 𝓜) abs fin int T₀
  obtain ⟨r, y, rank, b, det, small⟩ := (h.choose_spec T).exists_algebraic symm int cl 𝓜.flatExt_incl Nat.hyperfilter_le_atTop n
  obtain ⟨v, b⟩ := b.eventually.exists
  have all := top r (flatRankLe_of_tower rank j base)
  exact ⟨⟨T, _, Nat.hyperfilter_le_atTop, r, v, y, b, det, cl, rank, row all⟩, small, all⟩

theorem exists_basis (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g)
    (h : FiniteRank 𝓜 e) {V} (n : V ∈ 𝓝 (1 : 𝔾c)) : ∃ B : Basis 𝓜 e, ∀ a, (B.y a).cell.supp ⊆ V :=
  (exists_basis_top abs fin int symm h n).imp fun _ => And.left

omit [𝓜.S.Smooth] in
theorem Basis.kunneth (B : Basis 𝓜 e) {A : α → β → ℝ} (h : OnRow 𝓜 e B.first.base A) {u : Fin B.r → α} {v : Fin B.r → β}
    (g : ∀ c d, A (u c) (v d) = B.matrix c d) (a b) : A a b = ∑ c, ∑ d, A a (v c) * B.matrix⁻¹ c d * A (u d) b := by
  replace g : (Matrix.of A).submatrix u v = B.matrix := Matrix.ext g
  rw [Finset.sum_comm]; simpa [g, Matrix.mul_apply, Finset.sum_mul] using congrFun₂ (schur (fun u v => B.row u v h) (g ▸ B.det_ne : ((Matrix.of A).submatrix u v).det ≠ 0)) a b

end SteinbergForms.Descent
