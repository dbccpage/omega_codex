import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.GenericRank
import Gln.GaussianModel.SteinbergRankThree.Labels.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.Basic

noncomputable section

namespace SteinbergRankThree.Near
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} {ι κ P : Type} [Finite ι] [Finite κ] [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S T : Set Site}
  {Γ : Type} [Group Γ] [MulAction Γ P] [LeafAction P Γ]

variable (σ P) in
structure Thick where
  t : ℕ
  R : Chart fun i => Jet P (t * σ.N i)
  z : P

variable (K P) in
def thick : Filter (Thick σ P) where
  sets := {s | ∀ᶠ S : Set Site in Site.large, ∀ ρ, ∀ᶠ t in atTop, ∀ R : Chart fun i => Jet P (t * σ.N i),
    ordMap K R (fun _ => 1) = 1 → Disjoint S R.sites → ∀ z ∈ region P ρ, Thick.mk t R z ∈ s}
  univ_sets := by simp
  sets_of_superset h l := h.out.mono fun _ h ρ => (h ρ).mono fun _ h R o d z m => l (h R o d z m)
  inter_sets h k := (h.out.and k.out).mono fun _ h ρ => ((h.1 ρ).and (h.2 ρ)).mono fun _ h R o d z m => ⟨h.1 R o d z m, h.2 R o d z m⟩

theorem eventually_thick {q : Thick σ P → Prop} : (∀ᶠ p in thick P K, q p) ↔ ∀ᶠ S : Set Site in Site.large, ∀ ρ, ∀ᶠ t in atTop, ∀ R : Chart fun i => Jet P (t * σ.N i),
    ordMap K R (fun _ => 1) = 1 → Disjoint S R.sites → ∀ z ∈ region P ρ, q ⟨t, R, z⟩ := .rfl

theorem eventually_chart_one : ∀ᶠ p in thick P K, ordMap K p.R (fun _ => 1) = 1 := by simp +contextual [eventually_thick]

theorem eventually_off (c : S.Countable) : ∀ᶠ p in thick P K, Disjoint S p.R.sites :=
  (Site.eventually_subset c).mono fun _ l _ => .of_forall fun _ _ _ d _ _ => d.mono_left l

instance : Unbounded (thick P K) := ⟨(·.t), tendsto_atTop.2 fun n => eventually_thick.2 <| .of_forall fun _ _ =>
  (eventually_ge_atTop n).mono fun _ l _ _ _ _ _ => l⟩

def Thick.shift (p : Thick σ P) (γ : Γ) : Thick σ P := ⟨p.t, p.R, γ • p.z⟩

variable (K) in
def Thick.pull (p : Thick σ P) (γ : Γ) : K.Map Unit Unit := ordMap K p.R fun i => jetPull (p.t * σ.N i) (γ • ·) p.z

theorem tendsto_shift (γ : Γ) : Tendsto (·.shift γ) (thick P K) (thick P K) := fun _ h => eventually_thick.2 <| (eventually_thick.1 h).mono fun _ h ρ =>
  let ⟨ρ', m⟩ := exists_mapsTo_region (LeafAction.isFn (P := P) γ) ρ
  (h ρ').mono fun _ h R o d _ z => h R o d _ (m _ z)

theorem eventually_pull (γ : Γ) : ∀ᶠ p in thick P K, p.pull K γ * (p.shift γ).pull K γ⁻¹ = 1 ∧ (p.shift γ).pull K γ⁻¹ * p.pull K γ = 1 :=
  eventually_chart_one.mono fun p o =>
    have h (γ : Γ) (z : P) := ordMap_jetPull_inverse (z := z) o (LeafAction.isFn γ) (LeafAction.isFn γ⁻¹) (by simp)
    ⟨h γ p.z, by simpa [Thick.pull, Thick.shift] using h γ⁻¹ (γ • p.z)⟩

variable (F : Formula κ P K)

theorem eventually_within : ∀ᶠ p in thick P K, F.Within (↑p.R.sites)ᶜ :=
  let ⟨_, c, w⟩ := F.exists_within; (eventually_off c).mono fun _ d => w.mono d.subset_compl_right

theorem eventually_disjoint : ∀ᶠ p in thick P K, Disjoint p.R.sites F.chart.sites :=
  (eventually_off F.chart.sites.countable_toSet).mono fun _ d => by simpa using d.symm

theorem tendsto_jets {r} (h : Tendsto (fun z => rk (F.value z)) (generic P) (𝓝 r)) : Tendsto (fun p => rk (F.jets p.R p.z)) (thick P K) (𝓝 r) :=
  let ⟨_, c, w⟩ := F.exists_within
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => eventually_thick.2 <| (Site.eventually_subset c).mono fun _ l ρ =>
    (F.eventually_jets h ρ e).mono fun _ h R o d => h R o (w.mono (l.trans d.subset_compl_right))

theorem exists_inf {F F' : Formula κ P K} (h : F.Apart F') : ∃ G : Formula κ P K, G.chart.sites = F.chart.sites ∪ F'.chart.sites ∧
    (G.value = fun z => F.value z ⊓ F'.value z) ∧ ∀ᶠ p in thick P K, G.jets p.R p.z = F.jets p.R p.z ⊓ F'.jets p.R p.z :=
  have e (X Y : K.Sub κ) : (X.prod Y).comap (.pair 1 1) = X ⊓ Y := by ext; simp
  ⟨(F.prod F' h).comap (.pair 1 1), by simp, by ext1; simp [e], ((eventually_disjoint F).and (eventually_disjoint F')).mono fun p d => by
    rw [Formula.jets_comap _ (by simpa using d), Formula.jets_prod _ d.1 d.2, e]⟩

end SteinbergRankThree.Near
