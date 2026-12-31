import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.ThreeLattices
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.ChangeOfBasis
import Gln.GaussianModel.RankTwo.Congruence.Fibre.Defs

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Heights.Complete Filter Topology MeasureTheory RankTwoForms.Congruence.Fibre.Keeps
open RankTwoForms.Integers (Piece DegreeLe Model)
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (Y : Coordinate W)
  {Φ : Far W} (𝓢 : Component.Surface Φ.K Φ.Pt) (f : SitedFieldEmbedding S.const.lin Φ.K) (𝓒 : Class (Data.lin Φ.K))

structure Concrete : Prop where
  w : Φ.w = 𝓢.w
  g : Φ.gauss = 𝓢.g
  plane : Φ.plane = 𝓢.plane

structure InPiece (X : Heights.Complete.Frame Φ.K Φ.Pt) (a b : ℝ) where
  N : Piece S
  M : Φ.K.Mod Unit
  second : DegreeLe S N.sys 0 b
  first : DegreeLe S N.sys 1 a
  rank : N.sys.rank = X.rank
  mem : 𝓒 M ∧ M ≤ lat (f N.C) ∧ lat (f N.C) ≲ M
  presents : Presents 𝓢 X M (N.kernel Y Φ f)

namespace InPiece
variable {Y 𝓢 f 𝓒} {X : Heights.Complete.Frame Φ.K Φ.Pt} {a b r C n ε ℓ : ℝ} (p : InPiece Y 𝓢 f 𝓒 X a b) {U N : Φ.K.Mod Unit} {M : Fin 2 → Φ.K.Mod Unit}

theorem lattice (i : U ≤ X.lat) (v : X.lat ≲ U) : p.presents.φ.act U ≤ lat (f p.N.C) ∧ lat (f p.N.C) ≲ p.presents.φ.act U :=
  ⟨((p.presents.le_iff.2 i).trans_eq p.presents.act).trans p.mem.2.1, (p.mem.2.2.trans (.of_le p.presents.act.ge)).trans (v.act _)⟩

theorem sys_over (x : X.Valid) : p.N.sys.Over S.const ⊤ :=
  Sys.over_sys.2 ⟨by simp, trivial, by simpa [Piece.sys] using x.rank_pos.trans_eq p.rank.symm⟩

abbrev family (M : Fin 2 → Φ.K.Mod Unit) (N : Φ.K.Mod Unit) (j : Option (Fin 2)) : Φ.K.Mod Unit := p.presents.φ.act (j.elim N M)

theorem sup_family (i : ∀ j, M j ≤ N) : Finset.univ.sup (p.family M N) = p.presents.φ.act N :=
  (p.presents.act_univ _).trans (congrArg _ (eq_of_forall_ge_iff fun U => by simpa [Option.forall, -Fin.forall_fin_two] using fun l j => (i j).trans l))

theorem orders {𝓜 : Model S Y Φ} {φ : Fin 2 → Component.Level} {η : ℝ} (p : InPiece Y 𝓢 f 𝓒 X a (C * r + ℓ)) (B : 𝓜.Basis f p.N (p.family M N)) (c : Concrete 𝓢)
    (h : Chosen 𝓢 X r C n ε ℓ φ U M N) (x : X.Valid) (far : ∀ j, IsFar r C n (φ j)) (pos : 0 < ℓ) (small : 7 * ℓ ≤ η) :
    Orders 𝓜 (fun z => B.φ.preimage (p.N.kernel Y Φ f z)) B.X (B.leads ∘ some) (fun j Λ => C * r - n - r * φ j Λ) X.rank (C * r) ⌈2 * (C * r)⌉₊ η := by
  intro Z z
  have r0 := x.rank_pos
  have bound := mul_le_mul_of_nonneg_right small r0.le
  obtain ⟨ν, t, tν, tt, degree, mean, most⟩ := B.orders (m := ⌈2 * (C * r)⌉₊) (o := (·.elim (fun _ => 0) fun j => (Kind.far r C n (φ j)).m))
    (δ := (·.elim 0 fun _ => ℓ * X.rank)) (fun k j => j.elim ⊥ (Z k)) (p.rank ▸ r0) p.second (by
      rw [p.sup_family h.le_top, c.w, c.plane]
      rintro (_ | j)
      · exact ⟨measurable_const, by simp, (Weight.lenShare_eq_zero _ fun _ => by simp [vanish, family]).le⟩
      refine ⟨SimpleFunc.measurable _, fun Λ => ⟨(far j).valid.m Λ, le_trans ?_ (Nat.le_ceil _)⟩,
        (p.presents.lenShare_eq (.inl rfl) N (M j) (fun z => (Kind.far r C n (φ j)).m (𝓢.plane z)) (.of_le (h.le_top j))).trans_le (h.exponent j)⟩
      have := (far j).abs_order Λ; simp; grind) (by rintro k (_ | j); exacts [⟨Class.bot _, bot_le⟩, z k j]) _ (mul_pos pos r0)
  rw [p.rank] at mean
  refine ⟨ν, t, tν, tt, degree, mean.mono fun _ l => l.trans (by linarith [mul_pos pos r0]), fun k => ?_⟩
  obtain ⟨e, s, l⟩ := most k
  refine ⟨e, { s with le := s.le.mono fun _ l => l.trans (by simp [Fintype.sum_option]; linarith) }, fun g => ?_⟩
  have : (Finset.univ.sup fun j : Option (Fin 2) => j.elim ⊥ (Z k)) = Finset.univ.sup (Z k) := eq_of_forall_ge_iff (by simp [Option.forall])
  simpa [this, Fintype.sum_option] using l g

end InPiece
end RankTwoForms.Congruence.Fibre.Choice
