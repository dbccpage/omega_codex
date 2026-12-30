import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Piece

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I M ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

def iterated (𝒱 : Ultrafilter M) (𝒰 : Ultrafilter I) : Ultrafilter (M × I) := 𝒱.bind fun m => 𝒰.map (m, ·)

section
variable {𝒱 : Ultrafilter M} {𝒰 : Ultrafilter I}

theorem eventually_iterated {p : M × I → Prop} : (∀ᶠ i in iterated 𝒱 𝒰, p i) ↔ ∀ᶠ m in 𝒱, ∀ᶠ n in 𝒰, p (m, n) := .rfl
theorem tendsto_snd_iterated : Tendsto Prod.snd (iterated 𝒱 𝒰 : Filter (M × I)) 𝒰 := fun _ h => eventually_iterated.2 (.of_forall fun _ => h)
theorem tendsto_fst_iterated : Tendsto Prod.fst (iterated 𝒱 𝒰 : Filter (M × I)) 𝒱 := fun _ h =>
  eventually_iterated.2 (Eventually.mono h fun _ h => .of_forall fun _ => h)

instance [Unbounded (𝒰 : Filter I)] : Unbounded (iterated 𝒱 𝒰 : Filter (M × I)) := .of_tendsto tendsto_snd_iterated

theorem tendsto_iterated {f : M × I → ℝ} {g : M → ℝ} {a : ℝ} (h : ∀ m, Tendsto (fun n => f (m, n)) 𝒰 (𝓝 (g m))) :
    Tendsto f (iterated 𝒱 𝒰) (𝓝 a) ↔ Tendsto g 𝒱 (𝓝 a) :=
  ⟨fun t => (closed_nhds_basis a).tendsto_right_iff.2 fun _ s => (eventually_iterated.1 (t.eventually_mem s.1)).mono fun m => s.2.mem_of_tendsto (h m),
    fun t => tendsto_nhds.2 fun _ o m => eventually_iterated.2 ((t.eventually_mem (o.mem_nhds m)).mono fun i m => h i (o.mem_nhds m))⟩

end

namespace Stages

structure Chain (W : Stages c U I) where
  step : ℕ → W.Family Unit
  fin (l) : W.Fin (step l)
  mono : Monotone step

namespace Chain
variable {W : Stages c U I} (C : W.Chain) (N : ℕ) (r : ℝ≥0) (n : I) (x : U)

abbrev pow (l : ℕ) : W.Family ι := fun n j => (C.step l n j).pow ι

theorem pow_le (l) : (C.pow l : W.Family ι) ≤ C.pow (l + 1) := fun n j _ m => mem_pow.2 fun i => C.mono l.le_succ n j (mem_pow.1 m i)

@[reducible] def piece (j : (W n).J) (l : ℕ) : Piece c U :=
  ⟨(W n j).vars, (W n j).probe, C.step l n j, C.step (l + 1) n j, (W n j).form, ((C.fin l).piece n j).isSubbundlePair_of_fin ((C.fin _).piece n j) (C.mono l.le_succ n j)⟩

@[reducible] def stage : Stage c U where
  J := (W n).J × _root_.Fin N
  piece p := C.piece n p.1 p.2
  weight p := r * (W n).weight p.1
  nonneg _ := mul_nonneg r.2 ((W n).nonneg _)

@[reducible] def stages : Stages c U I :=
  ⟨C.stage N r, W.sites, W.countable, fun n p => W.subset n p.1, fun n p => (C.fin _).on n p.1, fun n p => (C.fin _).on n p.1⟩

theorem sum_eq (f : ℕ → (W n).J → ℝ) : (C.stage N r n).sum (fun p => f p.2 p.1) = r * ∑ l ∈ .range N, (W n).sum (f l) := by
  simp only [Stage.sum, Finset.sum_range, Finset.mul_sum, mul_assoc]; exact Fintype.sum_prod_type_right _

theorem sum_size (f : (W n).J → ℝ) : (C.stage N r n).sum (fun p => (C.stage N r n p).size * f p.1) =
    r * (W n).sum fun j => (rk (C.step N n j) - rk (C.step 0 n j)) * f j := by
  refine (C.sum_eq N r n fun l j => (rk (C.step (l + 1) n j) - rk (C.step l n j)) * f j).trans ?_
  simp only [← Stage.sum_sum, ← Finset.sum_mul, fun j => Finset.sum_range_sub fun l => rk (C.step l n j)]

theorem size_eq : (C.stage N r n).size = r * (W n).exc (C.step N n) (C.step 0 n) := by
  simpa only [mul_one, Stage.size, Stage.exc, fun j => excess_of_ge₂ (C.mono N.zero_le n j)] using C.sum_size N r n fun _ => 1

theorem sum_size_le {f : (W n).J → ℝ} (p : ∀ j, 0 ≤ f j) :
    (C.stage N r n).sum (fun p => (C.stage N r n p).size * f p.1) ≤ r * (W n).sum fun j => (W n j).size * f j := by
  rw [sum_size]; unfold Piece.size; gcongr with j
  exacts [p j, by simpa using ((C.fin N).has n j).le_top, by simpa using ((C.fin 0).has n j).bot_le]

variable (X Y : ℕ → (W n).J → L.Sub ι) (t : ℝ)

theorem stage_excess_eq_mul_sum : (C.stage N r n).exc (fun p => X p.2 p.1) (fun p => Y p.2 p.1) = r * ∑ l ∈ .range N, (W n).exc (X l) (Y l) :=
  C.sum_eq N r n fun l j => exc (X l j) (Y l j)

theorem h0_eq : (C.stage N r n).h0 x (fun p => X p.2 p.1) (fun p => Y p.2 p.1) t = r * ∑ l ∈ .range N, (W n).h0 x (X l) (Y l) t :=
  C.sum_eq N r n fun l j => (W n j).h0 x (X l j) (Y l j) t

theorem rk_eq : (C.stage N r n).rk (fun p => X p.2 p.1) = r * ∑ l ∈ .range N, ((W n).rk (X l) - (W n).rk (C.pow (ι := ι) l n)) := by
  simp only [Stage.rk, ← Stage.sum_sub, ← C.sum_eq]
  exact Stage.sum_congr _ fun _ => by simp only [Piece.rk]; ring

theorem ht_eq : (C.stage N r n).ht x (fun p => X p.2 p.1) = r * ∑ l ∈ .range N, ((W n).ht x (X l) - (W n).ht x (C.pow (ι := ι) l n)) := by
  simp only [Stage.ht, ← Stage.sum_sub, ← C.sum_eq]
  exact Stage.sum_congr _ fun _ => by simp only [Piece.ht, Piece.rk]; ring

theorem price_stageDegreeExcess_eq_mul_sum : (C.stage N r n).price x (fun p => X p.2 p.1) t =
    r * ∑ l ∈ .range N, ((W n).h0 x (X l) (C.pow (l + 1) n) (-t) + (W n).h1 x (C.pow l n) (X l) t) := by
  simp only [Stage.h0, Stage.h1, ← Stage.sum_add, ← C.sum_eq]; rfl

end Chain

@[reducible] def graded (W : Stages c U I) (C : M → W.Chain) (N : M → ℕ) : Stages c U (M × I) :=
  ⟨fun i => (C i.1).stage (N i.1) 1 i.2, W.sites, W.countable, fun i p => W.subset i.2 p.1, fun i p => ((C _).fin _).on i.2 p.1,
    fun i p => ((C _).fin _).on i.2 p.1⟩

def induced {W : Stages c U I} (C : M → W.Chain) (N : M → ℕ) (X : M → ℕ → W.Family ι) : (W.graded C N).Family ι :=
  fun i p => X i.1 p.2 i.2 p.1 ⊓ (C i.1).pow (p.2 + 1) i.2 p.1 ⊔ (C i.1).pow p.2 i.2 p.1

end Stages
end GaussianFoundations.Points.Construction.Flat
