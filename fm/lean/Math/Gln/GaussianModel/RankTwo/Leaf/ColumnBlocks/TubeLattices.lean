import Gln.GaussianModel.RankTwo.Leaf.Columns.BlockChangeOfBasis
import Gln.GaussianModel.RankTwo.Leaf.Columns.CellMeans
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.SubmoduleValues

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Filter
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (T : Setting K 𝓛) {I : G × Pt → K.Sub Unit}
  {X Y : Samp K (G × Pt)} {a b v : ℝ}

abbrev level (t : ℚ) : Weight (G × Pt) := (mean T.𝒰).prod (ultrafilterLimitMean (T.S.point t))

abbrev quadric (z : G × Pt) : Lattices.Lat := neighbour T.V.p z.1

abbrev part (t : ℚ) (U : Set Lattices.Lat) : Weight (G × Pt) := (level T t).restrict (quadric T ⁻¹' U)

def Based (b : ℝ) (X : Samp K (G × Pt)) : Prop := ∃ (I v : _) (_ : HasLim I), T.Rebased I v b ∧ sampledSystem₂ ⊤ I = X

theorem part_apply (t U f) : part T t U f = T.above U fun g => ultrafilterLimitMean (T.S.point t) fun q => f (g, q) := by
  simp only [Weight.restrict_apply, Weight.prod_apply]
  exact (mean T.𝒰).congr fun g => by by_cases h : neighbour T.V.p g ∈ U <;> simp [h]

theorem gap_part (t U) (I : G × Pt → K.Sub Unit) (L M) : gap (part T t U) I L M = T.above U (tubeLen (T.S.point t) I L M) := part_apply ..

theorem mass_part (t) {U} (m : MeasurableSet U) : (part T t U).mass = MeasureTheory.volume.real U := by
  rw [← T.mass_above m, Weight.mass, part_apply]; simp

theorem lattice_up {Λ L : K.Mod Unit} (β : Basis Λ (⊤ : K.Sub Unit)) (w : Λ ≋ ball 0) (l : L ≋ ball 0) : β.up L ≋ ball 0 :=
  ⟨Within.trans (by simpa using β.up_within l.1) w.1, w.2.trans (by simpa using β.up_within l.2)⟩

theorem exists_basis_mul {P : Type} {Λ Λ' : K.Mod Unit} (C C' : P → K.Sub Unit) [HasLim C] [HasLim C'] (β : Basis Λ (⊤ : K.Sub Unit))
    (β' : Basis Λ' (⊤ : K.Sub Unit)) (w : Λ ≋ ball 0) (w' : Λ' ≋ ball 0) : ∃ (E : _) (_ : HasLim E) (M : K.Mod Unit) (γ : Basis M (⊤ : K.Sub Unit)),
      M ≋ ball 0 ∧ sampledSystem₂ ⊤ E = sampledSystem₂ ⊤ C * sampledSystem₂ ⊤ C' ∧
      sampledSystem₂ ⊤ (fun z => γ.rel.relPreimage (E z)) = sampledSystem₂ ⊤ (fun z => β.rel.relPreimage (C z)) * sampledSystem₂ ⊤ fun z => β'.rel.relPreimage (C' z) := by
  obtain ⟨g, S, -, o, r, o', r', e⟩ := exists_apart C C' (fun _ : Unit => sub β.rel) fun _ => sub β'.rel
  simp only [move_sub, lies_sub, forall_const] at r r'
  have i : GraphIso β.rel ⊥ ⊤ ⊥ ⊤ := by simpa [w.span_eq, w.core_eq] using β.iso
  have i' : GraphIso (perm g β'.rel) ⊥ ⊤ ⊥ ⊤ := by simpa [w'.span_eq, w'.core_eq] using β'.iso.hom (perm g).toHom
  have j := graphIso_trans i' i
  have step {Φ : K.Sub (Unit ⊕ Unit)} (i : GraphIso Φ ⊥ ⊤ ⊥ ⊤) {X Z} (d : Indep Φ Z) : Φ.relImage (Z ⊔ Φ.relPreimage X) = X ⊔ Z := by
    rw [sup_comm, i.relImage_sup le_top]
    exact congrArg₂ _ (by simp [i.relImage_relPreimage]) (by simpa [i.relImage_source] using relImage_inf_pow i d ⊤)
  refine ⟨_, inferInstance, β.up (move g Λ'), ⟨_, j.1, j.2, by simp [Basis.up, ← β'.image]⟩, lattice_up β w (Setting.lattice_move w' g), e, ?_⟩
  rw [← sample_top_perm g fun z => β'.rel.relPreimage (C' z)]
  simp only [Hom.map_relPreimage]
  rw [sampledSystem_mul (S := S) (Class.top _) (fun z => by sites [o z]) (Class.top _) fun z => by sites [o' z], inf_idem]
  refine congrArg _ (funext fun z => ?_)
  rw [← step i (On.indep_compl r (o' z)), ← step i' (Z := β.rel.relPreimage (C z)) (by sites [o z]), ← relImage_relComp, j.relPreimage_relImage]
  simp

end Near

namespace Column.Setting.Rebased
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Near Filter
open Lattices hiding move Lat
variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {I : G × Pt → K.Sub Unit} {b v : ℝ}
  (h : T.Rebased I v b)
include h

theorem exists_up : ∃ C Λ, ∃ β : Basis Λ (⊤ : K.Sub Unit), T.System C v b ∧ Λ ≋ ball 0 ∧ (∀ L, L ≋ ball 0 → β.up L ≋ ball 0) ∧
    ∀ P L M, L ≲ M → tubeLen P C (β.up L) (β.up M) = tubeLen P I L M := by
  obtain ⟨C, σ, Λ, β, s, w, rfl⟩ := h
  refine ⟨_, Λ, β, s.system.copy σ, w, fun _ => lattice_up β w, fun P L M l => funext fun g => Weight.congr _ fun q => ?_⟩
  rw [← β.len_up (U := L) (by simp), β.up_sup (by simp), ← β.down_sub, β.up_down_of_le (by simp [w.span_eq]) (by simp [w.core_eq])]

theorem target (t U) : Target (part T t U) I v := by
  obtain ⟨C, Φ, s, i, e, -⟩ := h.exists_iso
  have a z : exc ⊤ (I z) = exc ⊤ (C z) := by rw [← i.excess_relImage le_rfl bot_le, i.relImage_source, e]
  refine ⟨s.pos, by simp, fun {f} d => ?_⟩
  simp only [part_apply, a, ← s.above_mul U fun g => ultrafilterLimitMean (T.S.point t) fun q => f (g, q)]
  exact Weight.congr _ fun g => ultrafilterLimitMean_eq ((s.tendsto (T.generic t) g).mul (tendsto_ultrafilterLimitMean ..))

theorem rank_eq [HasLim I] (t) : level T t (sampledSystem₂ ⊤ I).rank = v := by simpa [Weight.share, part] using (h.target t .univ).mean

theorem rank_mul [HasLim I] (t) (X : Samp K (G × Pt)) : level T t (sampledSystem₂ ⊤ I * X).rank = v * level T t X.rank := by
  simpa [Samp.rank_mul', part] using (h.target t .univ).mul (f := X.rank) (by fun_prop)

theorem rank_pow [HasLim I] (t) : ∀ n : ℕ, level T t (sampledSystem₂ ⊤ I ^ n).rank = v ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ', h.rank_mul, rank_pow t n, pow_succ']

theorem le_one [HasLim I] : v ≤ 1 := h.rank_eq 0 ▸ Weight.le_const _ (Samp.rank_le_one _)

theorem gap_le {t δ U} (l : T.Outer t δ) (J : K.Mod Unit) (s : ℝ) (w : J ≲ ball 0 := by within) :
    gap (part T t U) I J (ball s) ≤ gap (part T T.ρ U) I J (ball s) + 2 * (v * b) * δ := by
  obtain ⟨C, Λ, β, c, -, u, e⟩ := h.exists_up
  have a := u (ball s) (by within); have b := u (J ⊔ ball s) (by within)
  have k := (T.above_abs_le U _ ((c.tame_exp T.ρ _ _ (a.trans b.symm)).sub (c.tame_exp t _ _ (a.trans b.symm)))).trans
    (c.lipschitz (t := t) (t' := T.ρ) (by linarith [l.eq, l.le, T.inside]) (by have := l.eq ▸ l.pos; exact_mod_cast (sub_pos.1 this).le) a b)
  replace k := neg_le_of_abs_le (((T.above U).abs_le ((c.tame_exp T.ρ _ _ (a.trans b.symm)).sub (c.tame_exp t _ _ (a.trans b.symm))).bdd).trans k)
  simp only [exp_of_le (β.up_mono (le_sup_right (a := J))), e _ (J ⊔ ball s) (ball s) (by within), Weight.map_sub, ← gap_part, gap_sup_of_le le_rfl, l.eq] at k
  linarith

end Column.Setting.Rebased

namespace Near.Based
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Filter
open Lattices hiding move Lat
variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {I : G × Pt → K.Sub Unit}
  {X Y : Samp K (G × Pt)} {a b : ℝ}

theorem mono (h : Based T a X) (l : a ≤ b := by linarith) : Based T b X := have ⟨I, v, i, h, e⟩ := h; ⟨I, v, i, h.mono l, e⟩

theorem rebased [HasLim I] (h : Based T b (sampledSystem₂ ⊤ I)) : T.Rebased I (level T T.ρ (sampledSystem₂ ⊤ I).rank) b := by
  obtain ⟨J, v, _, h, e⟩ := h
  rw [← e, h.rank_eq]
  obtain ⟨g, rfl⟩ := exists_perm_of_eq e
  exact h.copy g

theorem mul (h : Based T a X) (k : Based T b Y) : Based T (a + b) (X * Y) := by
  obtain ⟨⟨_, v, _, ⟨C, σ, Λ, β, s, w, rfl⟩, rfl⟩, _, v', _, ⟨C', σ', Λ', β', s', w', rfl⟩, rfl⟩ := And.intro h k
  obtain ⟨E, _, M, γ, b, e, k⟩ := exists_basis_mul (fun z => perm σ (T.V.tube C z)) (fun z => perm σ' (T.V.tube C' z)) β β' w w'
  rw [sample_top_perm, sample_top_perm, ← T.V.sampledSystem_tube_times] at e
  obtain ⟨u, rfl⟩ := exists_perm_of_eq e.symm
  exact ⟨_, v * v', inferInstance, ⟨C.times C', u, M, γ, s.mul (Y := C'.fresh C.countable) ⟨s'.pos, s'.rank, s'.sharp.fresh _⟩ _, b, rfl⟩, k⟩

theorem pow (h : Based T b X) {n : ℕ} (p : 0 < n) : Based T (n * b) (X ^ n) := by
  induction n, p using Nat.le_induction with
  | base => simpa
  | succ n _ ih => simpa [add_mul, pow_succ] using ih.mul h

theorem exists_off (h : Based T b X) {S : Set Site} (c : S.Countable) :
    ∃ (A : _) (_ : HasLim A) (S' : Set Site), S'.Countable ∧ Disjoint S S' ∧ (∀ z, On S' (A z)) ∧ sampledSystem₂ ⊤ A = X := by
  obtain ⟨A, -, _, -, rfl⟩ := h
  obtain ⟨g, S', c, d, o⟩ := exists_copy_off A c
  exact ⟨_, inferInstance, S', c, d, o, sample_top_perm ..⟩

end Near.Based
end RankTwoForms.Leaf
