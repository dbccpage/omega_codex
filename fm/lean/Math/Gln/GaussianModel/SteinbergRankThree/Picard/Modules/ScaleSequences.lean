import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.SignedSum

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι Λ : Type}
  (W : Windows v ι Λ) (𝓛 : LeafFamily v) (β : Profile G) (C : ℝ)

structure Run (D : Finset Λ) where
  u : ℕ → ℝ
  root : ι → ℤˣ → ℕ → Root Ω G P
  sites : ι → ℕ → Set Site
  one_le (n) : 1 ≤ u n
  large : Tendsto u (hyperfilter ℕ) atTop
  apart (n) : (W.sheaves D (u n)).Apart (sites · n)
  lies (i e n) : (root i e n).Lies v (sites i n)
  width_eq (i e n) : (root i e n).frame.width = u n
  size (i e) : ∀ᶠ n in hyperfilter ℕ, exc (root i e n).source (root i e n).null ≤ C * (root i e n).unit
  flat (i e h) {d : ℕ → Λ} : (∀ a, d a ∈ D) → IsFlat 𝓛 h u β (fun n a => (W.sheaves D (u n)).frame (d a) i) (root i e)

namespace Run

variable {W 𝓛 β C}

abbrev signed {D} (r : Run W 𝓛 β C D) (n : ℕ) : Signed W :=
  ⟨D, r.u n, (r.root · · n), (r.sites · n), r.one_le n, r.apart n, (r.lies · · n), (r.width_eq · · n)⟩

variable (r : ∀ D, Run W 𝓛 β C D)

noncomputable def filter : Filter (Signed W) := atTop.bind fun D => .map (r D).signed (hyperfilter ℕ)

theorem eventually {p : Signed W → Prop} : (∀ᶠ c in filter r, p c) ↔ ∀ᶠ D in atTop, ∀ᶠ n in hyperfilter ℕ, p ((r D).signed n) := .rfl

theorem flattens [Fintype ι] [DecidableEq ι] [IsRich Ω] (cell : IsCell S β) : Flattens W 𝓛 β (filter r) where
  neBot := ⟨fun e => ((eventually r).1 (eventually_false_iff_eq_bot.2 e)).exists.choose_spec.exists.choose_spec⟩
  cell := cell
  large _ m := (eventually r).2 ((mem_curry_iff.1 m).mono fun D => (r D).large.eventually)
  size := ⟨C, (eventually r).2 (.of_forall fun D => eventually_all.2 fun i => eventually_all.2 ((r D).size i))⟩
  exact {h d t} x σ ε e := (eventually r).2 <| by
    classical
    filter_upwards [x, eventually_ge_atTop ((Iic h).image d)] with D x l
    have m {a} (k : a ≤ h) : d a ∈ D := l (mem_image_of_mem _ (mem_Iic.2 k))
    let X : Setup 𝓛 h (r D).u ι Λ := {
      β, d, cell
      M n := W.sheaves D ((r D).u n)
      t n := t D ((r D).u n)
      r i := (r D).root i (σ i)
      Q := (r D).sites
      pos n := one_pos.trans_le ((r D).one_le n)
      large := (r D).large
      width i k := ⟨_, W.one_le _ i, fun n => W.width_eq i ((r D).one_le n) (m k)⟩
      complex n := x.isComplex ((r D).one_le n)
      lies i := (r D).lies i _
      root i := (r D).width_eq i _
      size i := ⟨C, (r D).size i _⟩
      flat i := (r D).flat i _ h fun _ => m (min_le_right ..)
      flat_leaf i k := (r D).flat i _ _ fun _ => m k
      exact := x.eventually (r D).large }
    refine (X.nearly (r D).apart _ (mul_pos e (prod_pos (s := univ) fun (_ : ι) _ => Divisor.area_pos.2 cell.ne_zero))).mono fun n y => y.defect_le.trans_eq ?_
    rw [mul_assoc, ← prod_mul_distrib]; rfl

end Run

end SteinbergRankThree.Picard.Modules
