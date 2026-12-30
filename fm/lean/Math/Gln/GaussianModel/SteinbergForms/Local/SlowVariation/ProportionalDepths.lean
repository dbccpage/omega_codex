import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.ClosureProperties

noncomputable section
namespace SteinbergForms.Local.Slow.Approach
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Lin.Sub Filling
open scoped Topology
variable {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {ι ν : Type} [Fintype ι] [Fintype ν] [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Fibre n K} (𝓕 : Approach Y)
  {A B : ℝ → Y.Pt → K.Sub ι}

def Scales (A : ℝ → Y.Pt → K.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ s ≤ 0, 𝓕.Holds (Real.exp s * κ) ε (A s)

namespace Scales
variable {𝓕}

theorem const (X : ℝ → K.Sub ι) : 𝓕.Scales fun s _ => X s := fun _ e =>
  eventually_mem_nhdsWithin.mono fun _ p s _ => (Holds.const _).mono (mul_pos s.exp_pos p) e.le

protected theorem map (a : 𝓕.Scales A) (f : Mat ι ν) : 𝓕.Scales fun s y => (A s y).map f := fun ε e => (a ε e).mono fun _ a s l => (a s l).map f

theorem sup (a : 𝓕.Scales A) (b : 𝓕.Scales B) : 𝓕.Scales fun s y => A s y ⊔ B s y := fun ε e => by
  filter_upwards [a _ (half_pos e), b _ (half_pos e)] with κ a b s l using add_halves ε ▸ (a s l).sup (b s l)

theorem inf (a : 𝓕.Scales A) (b : 𝓕.Scales B) : 𝓕.Scales fun s y => A s y ⊓ B s y := fun ε e => by
  have z : 0 < ε / 3 := by positivity
  filter_upwards [a _ z, b _ z, self_mem_nhdsWithin] with κ a b p s l using (a s l).inf (mul_pos s.exp_pos p) (by linarith) (b s l)

protected theorem comap (a : 𝓕.Scales A) (f : Mat ν ι) : 𝓕.Scales fun s y => (A s y).comap f := by
  convert ((((const fun _ => (⊤ : K.Sub ν)).map .inl).sup (a.map .inr)).inf (const fun _ => (Lin.Map.ofMat f).graph)).map .fst using 3
  ext x; rw [← prod_eq_sup, mem_map_fst]; simp [Lin.Sub.Rel, Lin.Map.mem_graph]

end Scales

variable (φ : ℝ → Y.Pt → SitedFieldEmbedding Ω K)

def scales : Class Ω where
  Mem {ι} _ X := ∀ _ : Fintype ι, 𝓕.Scales (φ · · X)
  top _ := by simpa using Scales.const fun _ => ⊤
  inf a b i := by simpa using (a i).inf (b i)
  map {ι _ _ _ f _} a _ := by have i := Fintype.ofFinite ι; simpa using (a i).map f
  comap {_ ι _ _ f _} a _ := by have i := Fintype.ofFinite ι; simpa using (a i).comap f

theorem closed_scales : (𝓕.scales φ).Closed := fun _ _ => isClosed_of_closure_subset fun X h i ε e => by
  obtain ⟨Z, a, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  filter_upwards [a i _ (half_pos e), self_mem_nhdsWithin] with κ a p s l
  exact (a s l).near (mul_pos s.exp_pos p) (fun _ => by simpa [dist_comm] using d.le) (add_halves ε).le

theorem scales_of_adjoin {Q : Type*} {k : SubField Ω} {B : Q → Ω.Sub Unit} (gen : k.adjoin B = ⊤)
    (const : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → ∀ s, ∃ C, ∀ y, φ s y X = C) (h : ∀ q, 𝓕.Scales (φ · · (B q))) (X : Ω.Sub ι) : 𝓕.Scales (φ · · X) := by
  refine SubField.adjoin_le_class (𝓕.closed_scales φ) (fun _ _ X m _ => ?_) (fun g q i ε e => ?_) (gen.ge (X := X) trivial) _
  · choose C q using const m
    simpa only [q] using Scales.const C
  obtain rfl := Subsingleton.elim i PUnit.fintype
  exact (h q ε e).mono fun _ a s l => by simpa using (a s l).perm g

end SteinbergForms.Local.Slow.Approach
