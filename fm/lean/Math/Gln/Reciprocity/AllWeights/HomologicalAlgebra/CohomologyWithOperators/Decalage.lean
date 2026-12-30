import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.SpectralSequence
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.TotalComplex

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

namespace Double

theorem sqMap_inj {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} (f : M.Hom N) {Z B : Submodule A M.X} {Z' B' : Submodule A N.X}
    (hZ : M.Stable Z) (hB : M.Stable B) (hZ' : N.Stable Z') (hB' : N.Stable B') (z : ∀ x ∈ Z, f.f x ∈ Z')
    (b : ∀ x ∈ B, f.f x ∈ B') (b' : ∀ x, f.f x ∈ B' → x ∈ B) :
    ∃ g : (M.sq Z B hZ hB).Hom (N.sq Z' B' hZ' hB'), Function.Injective g.f := by
  refine ⟨sqMap f hZ hB hZ' hB' z b, (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have : Submodule.Quotient.mk (p := B'.submoduleOf Z') ⟨f.f y.1, z y.1 y.2⟩ = 0 := hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (b' y.1 ((Submodule.Quotient.mk_eq_zero (B'.submoduleOf Z')).1 this :))

variable {k : ℕ} (D : DoubleComplexDecalage.{u} S k) {m : ℕ}

def ec (m : ℕ) : ∀ a q : ℕ, a + q = m → (D.B.X m).Hom ((D.K a).X q)
  | 0, q, h => (show q = m by omega) ▸ D.ε q
  | _ + 1, _, _ => zero _ _

def aug (m : ℕ) : (D.B.X m).Hom (T D m) := piHom fun c => ec D m _ _ c.2

theorem aug_zero (h) (x : (D.B.X m).X) : (co D 0 m h).f ((aug D m).f x) = (D.ε m).f x := rfl

theorem aug_succ (a q h) (x : (D.B.X m).X) : (co D (a + 1) q h).f ((aug D m).f x) = 0 := rfl

theorem aug_d (x : (D.B.X m).X) : (dt D m).f ((aug D m).f x) = (aug D (m + 1)).f ((D.B.d m).f x) :=
  T_ext D fun a q h => by
    rw [component_totalDifferential]
    rcases a with _ | _ | a
    · obtain rfl : q = m + 1 := by omega
      rw [aug_zero, dv_succ_apply, aug_zero, horizontalDifferential_zero, smul_zero, add_zero, D.ε_d]
    · obtain rfl : q = m := by omega
      rw [aug_succ, dh_succ_apply, aug_zero, (D.ex₀ q).apply_apply_eq_zero, smul_zero, add_zero]
      cases q with
      | zero => rfl
      | succ q => rw [dv_succ_apply, aug_succ, map_zero]
    · rw [aug_succ, dh_succ_apply, aug_succ, map_zero, smul_zero, add_zero]
      cases q with
      | zero => rfl
      | succ q => rw [dv_succ_apply, aug_succ, map_zero]

theorem zigzag {y : (T D m).X} (hy : ∀ a q h, (co D (a + 1) q h).f ((dt D m).f y) = 0) : ∀ q a h,
    ∃ w, (D.h a q).f w = 0 ∧ ((D.K a).d q).f w = ((D.K a).d q).f ((co D a q h).f y)
  | 0, a, h => by
    have h3 := hy a 0 (by omega)
    rw [component_totalDifferential, verticalDifferential_zero, dh_succ_apply, zero_add, pow_zero, one_smul] at h3
    exact ⟨_, h3, rfl⟩
  | q + 1, a, h => by
    obtain ⟨w, h1, h2⟩ := zigzag hy q (a + 1) (by omega)
    obtain ⟨z, rfl⟩ := (D.ex a q w).1 h1
    have h3 := hy a (q + 1) (by omega)
    rw [component_totalDifferential, dv_succ_apply, dh_succ_apply, ← h2] at h3
    refine ⟨(co D a (q + 1) h).f y + (-1 : ℤ) ^ (q + 1) • ((D.K a).d q).f z, ?_, by simp [Cx.dd]⟩
    rw [map_add, map_zsmul, D.h_d, eq_neg_of_add_eq_zero_left h3, smul_neg, smul_smul, ← mul_pow]
    simp

theorem aug_bd : ∀ (m : ℕ) (x : (D.B.X m).X), x ∈ D.B.top.bd m ↔ (aug D m).f x ∈ (tot D).top.bd m
  | 0, x => by
    change x = 0 ↔ (aug D 0).f x = 0
    refine ⟨fun h => by rw [h, map_zero], fun h => D.inj 0 ?_⟩
    rw [← aug_zero D rfl, h, map_zero, map_zero]
  | m + 1, x => by
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨_, trivial, aug_d D y⟩
    · rintro ⟨y, -, hy⟩
      change (T D m).X at y
      replace hy : (dt D m).f y = (aug D (m + 1)).f x := hy
      obtain ⟨w, h1, h2⟩ := zigzag D (y := y) (fun a q h => by rw [hy, aug_succ]) m 0 (by omega)
      obtain ⟨c, rfl⟩ := (D.ex₀ m w).1 h1
      refine ⟨c, trivial, D.inj _ ?_⟩
      rw [D.ε_d, h2, ← aug_zero D (by omega) x, ← hy, component_totalDifferential, dv_succ_apply, horizontalDifferential_zero, smul_zero, add_zero]

theorem edge (m : ℕ) : ∃ f : (D.B.H m).Hom ((tot D).H m), Function.Injective f.f := by
  have b : ∀ x, x ∈ D.B.bot.W m ⊔ D.B.top.bd m ↔ (aug D m).f x ∈ (tot D).bot.W m ⊔ (tot D).top.bd m := fun x => by
    have e1 : D.B.bot.W m ⊔ D.B.top.bd m = D.B.top.bd m := bot_sup_eq _
    have e2 : (tot D).bot.W m ⊔ (tot D).top.bd m = (tot D).top.bd m := bot_sup_eq _
    rw [e1, e2]
    exact aug_bd D m x
  have z : ∀ x ∈ D.B.top.W m ⊓ (D.B.bot.W (m + 1)).comap (D.B.d m).f,
      (aug D m).f x ∈ (tot D).top.W m ⊓ ((tot D).bot.W (m + 1)).comap ((tot D).d m).f := fun x hx => by
    have : (D.B.d m).f x = 0 := hx.2
    refine ⟨trivial, (aug_d D x).trans ?_⟩
    rw [this]
    exact map_zero _
  unfold Cx.H Cx.QuotientComplexCohomology
  exact sqMap_inj (N := (tot D).X m) (aug D m) _ _ _ _ z (fun x => (b x).1) fun x => (b x).2

end Double

theorem DoubleComplexDecalage.hasWeights (T : S.AxTate) {k : ℕ} (D : ℕ → DoubleComplexDecalage.{u} S k)
    (tw : ∀ a j q : ℕ, j < k → HasTwist ((j : ℤ) - q) fun n => Cx.QuotientComplexCohomology ((D n).W a j) ((D n).W a (j + 1)) q) (i : ℕ) :
    HasWeights (Finset.Ico (-i : ℤ) k) fun n => (D n).B.H i := by
  choose e he using fun n => Double.edge (D n) i
  refine HasWeights.comap (hasWeights_of_filtered T (fun n => Double.tot (D n)) (fun n => Double.F (D n)) (fun n m => ?_)
    (fun n s m x hx => ?_) (fun s m => ?_) fun n => ?_) e ⟨0, fun n x hx => ?_⟩
  · refine eq_top_iff.2 fun x _ => (Double.mem_decalageFiltration _).2 fun a q h => ?_
    rw [Nat.zero_sub, (D n).W_zero]
    trivial
  · exact (Double.mem_decalageFiltration _).2 fun a q h =>
      Double.W_anti _ a q (by omega : s - a ≤ s + 1 - a) ((Double.mem_decalageFiltration _).1 hx a q h)
  · choose f hf using fun n => Double.graded (D n) s m
    refine HasTwist.comap (HasTwist.pi (M := fun (c : Double.AntidiagonalIndex m) n =>
      Cx.QuotientComplexCohomology ((D n).W c.1.1 (s - c.1.1)) ((D n).W c.1.1 (s + 1 - c.1.1)) c.1.2) ?_) f ⟨0, fun n => isoUp_of_bijective (hf n)⟩
    rintro ⟨⟨a, q⟩, h⟩
    dsimp only at h ⊢
    by_cases H : a ≤ s ∧ s - a < k
    · rw [(by omega : s + 1 - a = s - a + 1), (by omega : (s : ℤ) - m = (s - a : ℕ) - q)]
      exact tw a _ q H.2
    · refine HasTwist.of_kill _ ⟨0, fun n x => Double.Hq_eq_zero_of_W_le ?_ _⟩
      by_cases H' : a ≤ s
      · exact (Double.W_anti _ a q (by omega : k ≤ s - a)).trans (((D n).W_last a q).le.trans bot_le)
      · exact Double.W_anti _ a q (by omega : s + 1 - a ≤ s - a)
  · refine eq_bot_iff.2 fun x hx => Double.T_ext _ fun a q h => ?_
    have := Double.W_anti _ a q (by omega : k ≤ i + k - a) ((Double.mem_decalageFiltration _).1 hx a q h)
    exact (Submodule.mem_bot A).1 (((D n).W_last a q).le this)
  · rw [(injective_iff_map_eq_zero _).1 (he n) x hx, smul_zero]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
