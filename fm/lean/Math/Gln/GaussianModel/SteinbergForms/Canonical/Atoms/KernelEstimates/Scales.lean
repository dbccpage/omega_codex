import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.ProportionalDepths

noncomputable section
namespace SteinbergForms.Canonical.Steady
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Lin.Sub Filling
open Local.Slow.Approach (Holds)
open scoped Topology

variable {J : Type} {Ω : Lin} {K : J → Lin} [Tensor Ω] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {ι ν : Type} [Fintype ι] [Fintype ν] [SteinbergRankThree.Datum] {n : ℕ} [NeZero n]
  {Y : ∀ i, Fibre n (K i)} (𝓕 : ∀ i, Local.Slow.Approach (Y i)) {A B : ∀ i, ℝ → (Y i).Pt → (K i).Sub ι}

def Scales (A : ∀ i, ℝ → (Y i).Pt → (K i).Sub ι) : Prop := ∀ ε > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ i, ∀ s ≤ 0, (𝓕 i).Holds (Real.exp s * κ) ε (A i s)

namespace Scales
variable {𝓕}

theorem const (X : ∀ i, ℝ → (K i).Sub ι) : Scales 𝓕 fun i s _ => X i s := fun _ e =>
  eventually_mem_nhdsWithin.mono fun _ p _ s _ => (Local.Slow.Approach.Holds.const _).mono (mul_pos s.exp_pos p) e.le

protected theorem map (a : Scales 𝓕 A) (f : Mat ι ν) : Scales 𝓕 fun i s y => (A i s y).map f := fun ε e => (a ε e).mono fun _ a i s l => (a i s l).map f

theorem sup (a : Scales 𝓕 A) (b : Scales 𝓕 B) : Scales 𝓕 fun i s y => A i s y ⊔ B i s y := fun ε e => by
  filter_upwards [a _ (half_pos e), b _ (half_pos e)] with κ a b i s l using add_halves ε ▸ (a i s l).sup (b i s l)

theorem inf (a : Scales 𝓕 A) (b : Scales 𝓕 B) : Scales 𝓕 fun i s y => A i s y ⊓ B i s y := fun ε e => by
  have z : 0 < ε / 3 := by positivity
  filter_upwards [a _ z, b _ z, self_mem_nhdsWithin] with κ a b p i s l using (a i s l).inf (mul_pos s.exp_pos p) (by linarith) (b i s l)

protected theorem comap (a : Scales 𝓕 A) (f : Mat ν ι) : Scales 𝓕 fun i s y => (A i s y).comap f := by
  convert ((((const fun i _ => (⊤ : (K i).Sub ν)).map .inl).sup (a.map .inr)).inf (const fun _ _ => (Lin.Map.ofMat f).graph)).map .fst using 4
  ext x; rw [← prod_eq_sup, mem_map_fst]; simp [Lin.Sub.Rel, Lin.Map.mem_graph]

end Scales

variable (φ : ∀ i, ℝ → (Y i).Pt → SitedFieldEmbedding Ω (K i))

def scales : Class Ω where
  Mem {ι} _ X := ∀ _ : Fintype ι, Scales 𝓕 (φ · · · X)
  top _ := by simpa using Scales.const fun _ _ => ⊤
  inf a b i := by simpa using (a i).inf (b i)
  map {ι _ _ _ f _} a _ := by have i := Fintype.ofFinite ι; simpa using (a i).map f
  comap {_ ι _ _ f _} a _ := by have i := Fintype.ofFinite ι; simpa using (a i).comap f

theorem closed_scales : (scales 𝓕 φ).Closed := fun _ _ => isClosed_of_closure_subset fun X h i ε e => by
  obtain ⟨Z, a, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  filter_upwards [a i _ (half_pos e), self_mem_nhdsWithin] with κ a p i s l
  exact (a i s l).near (mul_pos s.exp_pos p) (fun _ => by simpa [dist_comm] using d.le) (add_halves ε).le

theorem scales_of_adjoin {Q : Type*} {k : SubField Ω} {B : Q → Ω.Sub Unit} (gen : k.adjoin B = ⊤)
    (const : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → ∀ i s, ∃ C, ∀ y, φ i s y X = C) (h : ∀ q, Scales 𝓕 (φ · · · (B q))) (X : Ω.Sub ι) : Scales 𝓕 (φ · · · X) := by
  refine SubField.adjoin_le_class (closed_scales 𝓕 φ) (fun _ _ X m _ => ?_) (fun g q i ε e => ?_) (gen.ge (X := X) trivial) _
  · choose C q using const m
    simpa only [q] using Scales.const C
  obtain rfl := Subsingleton.elim i PUnit.fintype
  exact (h q ε e).mono fun _ a i s l => by simpa using (a i s l).perm g

end SteinbergForms.Canonical.Steady
