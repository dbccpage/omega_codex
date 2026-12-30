import Gln.GaussianModel.SteinbergForms.Theta.Adic.Family

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Abelian MvPowerSeries Matrix
open Fintype (card)
open scoped ComplexOrder

set_option linter.unusedSectionVars false

theorem Config.Equiv.of_map {K K' : Lin} [Tensor K] [Tensor K'] {J : Type} {c c' : Config K J} (j : Galois.SitedFieldEmbedding K K') (h : (c.map j).Equiv (c'.map j)) : c.Equiv c' :=
  fun _ _ p Y => by simpa [← Config.map_comap] using h p fun a => j (Y a)

namespace Polarised
variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] {A : Torus V ι} [A.Algebraic]
  {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ : Qbar →+* Qbar) (y : Polarised A) {v w ν ν' : ℝ}

variable {y} in
theorem Basis.low (b : y.Basis τ w) (a) : Low (b.ker a) := b.monomials.low y a

theorem exists_family_eq (h : 0 < w) : ∃ (b : y.Basis τ w) (R : Chart _), IsFull W R ∧ ∀ γ, y.family W γ w = .ofSubspaces W γ R b.ker :=
  have e : ∃ (b : y.Basis τ w) (R : Chart fun i => Fin (b.dim i)), IsFull W R :=
    let ⟨b⟩ := y.nonempty_basis τ h; ⟨b, (exists_isFull W (b.sized h).poly (b.sized h).nonempty Set.countable_empty).imp fun _ => And.right⟩
  ⟨_, _, e.choose_spec.choose_spec, fun _ => by rw [family, dite_eq_left e]⟩

private theorem family_cases {P : ((Qbar →+* Qbar) → Config L (V × ℝ)) → Prop} (w) (h : ∀ (b : y.Basis τ w) R, IsFull W R → P fun γ => .ofSubspaces W γ R b.ker)
    (k : P fun _ => ⟨∅, Set.countable_empty, fun _ => ⊤, fun _ => Class.top _⟩) : P fun γ => y.family W γ w := by
  simp only [family]; split
  · rename_i e; exact h _ _ e.choose_spec.choose_spec
  exact k

theorem map_family [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [Complete K] [SteinbergRankThree.AdicAction τ K] (j : AdicEmb W K) (h : 0 < w) :
    ((y.family W γ w).map j.toSitedFieldEmbedding).Equiv (y.adic K (j.num.comp γ) w) := by
  obtain ⟨b, R, f, e⟩ := y.exists_family_eq W h
  rw [e, show b.ker = y.vanishingCombinations b.sec from rfl, b.monomials.map_config y j γ f]; exact b.adic_equiv h (j.full f) _

variable {y W} in
theorem Basis.equiv (b : y.Basis τ w) (h : 0 < w) {R : Chart _} (f : IsFull W R) : (Config.ofSubspaces W γ R b.ker).Equiv (y.family W γ w) :=
  let ⟨_, _, _, _, _, _, ⟨j⟩⟩ := HasAdic.out (W := W)
  .of_map j.toSitedFieldEmbedding (.trans (by rw [show b.ker = y.vanishingCombinations b.sec from rfl, b.monomials.map_config y j γ f]; exact b.adic_equiv h (j.full f) _) (y.map_family W γ j h).symm)

theorem family_ker_property (w a) : Bdl ((y.family W γ w).ker a) := y.family_cases W (P := fun x => Bdl ((x γ).ker a)) w (fun b _ f => f.admissibleCommonKer_property_of_low (b.low a)) (Class.top _)

theorem ker_of_nonpos (w a) (h : ν ≤ 0) : (y.family W γ w).ker (a, ν) = ⊤ :=
  y.family_cases W (P := fun x => (x γ).ker (a, ν) = ⊤) w (fun b _ f => (f.admissibleCommonKer_eq (Rat.castHom _) .zero (.of_forall fun i => (top_unique fun _ _ =>
    y.ideal_anti (mul_nonpos_of_nonpos_of_nonneg h (τ.N i).cast_nonneg) (y.pull_mem_above.1 (mem_above_zero y.weight_pos _))).trans (by simp))).trans (by simp [ker_zero_map])) rfl

theorem ker_anti (w a) : Antitone fun ν => (y.family W γ w).ker (a, ν) :=
  y.family_cases W (P := fun x => Antitone fun ν => (x γ).ker (a, ν)) w (fun b _ _ _ _ l => admissibleCommonKer_mono (.of_forall fun i => y.antitone_kernels (F := b.sec) a i l)) antitone_const

theorem ker_congr (w ν) {a b : V} (h : a - b ∈ y.Λ) : (y.family W γ w).ker (a, ν) = (y.family W γ w).ker (b, ν) := by
  have key {a b : V} (h : a - b ∈ y.Λ) := y.family_cases W (P := fun x => (x γ).ker (a, ν) ≤ (x γ).ker (b, ν)) w (fun B _ f => admissibleCommonKer_mono <| by
    filter_upwards [B.monomials.mem, f.nonempty] with i m n x k
    obtain ⟨c, e⟩ := exists_smul_jet ((m n.some).2.2.rational (m n.some).2.1) h
    exact (y.mem_vanishingCombinations (F := B.sec)).2 (by simpa only [e _ (m _).1, smul_comm _ c, Finset.smul_sum] using Submodule.smul_mem _ c ((y.mem_vanishingCombinations (F := B.sec)).1 k))) le_rfl
  exact (key h).antisymm (key (sub_mem_comm_iff.1 h))

theorem sites_eq (γ' w) : (y.family W γ w).sites = (y.family W γ' w).sites := y.family_cases W (P := fun x => (x γ).sites = (x γ').sites) w (by simp) rfl

theorem exists_level (w a) : ∃ s : Finset Qbar, ∀ γ γ' : Qbar →+* Qbar, Set.EqOn γ γ' s → (y.family W γ w).ker a = (y.family W γ' w).ker a :=
  y.family_cases W (P := fun x => ∃ s : Finset Qbar, ∀ γ γ' : Qbar →+* Qbar, Set.EqOn γ γ' s → (x γ).ker a = (x γ').ker a) w (fun b _ f => f.exists_level (b.low a)) (by simp)

theorem exists_uniform_level [Finite α] (a : α → V) : ∃ s : Finset Qbar, ∀ γ γ' : Qbar →+* Qbar, Set.EqOn γ γ' s → ∀ w > 0,
    ((y.family W γ).comap a w).Equiv ((y.family W γ').comap a w) := by
  classical
  obtain ⟨T, fin, sec, k⟩ := y.exists_generators τ
  obtain ⟨s, m, frame⟩ := ((fin.eventually_all.2 fun x m => eventually_all.2 fun k => let ⟨s, h⟩ := A.overNumberField (sec x m).1 (sec x m).2 (a k)
    show ∀ᶠ s : Finset Qbar in atTop, ∀ d, coeff d (x.2 (a k)) ∈ Subfield.closure (s : Set Qbar) from (eventually_ge_atTop s).mono fun _ l d => Subfield.closure_mono l (h d)).and
    (eventually_all.2 fun q : ι × ι => eventually_ge_atTop {y.frame q.1 q.2})).exists
  refine ⟨s, fun γ γ' e w h => ?_⟩
  obtain ⟨H, c⟩ := exists_classes A y.Λ τ (Submodule.smul_mem _ w y.real)
  obtain ⟨b, -, gen⟩ := k h c
  obtain ⟨_, K, _, _, _, _, ⟨j⟩⟩ := HasAdic.out (W := W)
  obtain ⟨R, f⟩ := (b.sized h).exists_full K
  have t γ := ((y.map_family W γ j h).trans (b.adic_equiv h f _).symm).comap fun x : α × ℝ => (a x.1, x.2)
  refine .of_map j.toSitedFieldEmbedding (((t γ).trans (Config.equiv_of_ker (funext fun x => ?_))).trans (t γ').symm)
  have : ∀ᶠ i in τ.𝒰, y.rows (j.num.comp γ) (y.framed b.sec) (a x.1, x.2) i = y.rows (j.num.comp γ') (y.framed b.sec) (a x.1, x.2) i := gen.mono fun i gen => by
    have u u : (b.sec i u (a x.1)).map γ = (b.sec i u (a x.1)).map γ' := Submonoid.closure_induction (motive := fun F _ => (F (a x.1)).map γ = (F (a x.1)).map γ')
      (by rintro _ ⟨z, h, rfl⟩; exact MvPowerSeries.ext fun d => RingHom.eqOn_field_closure e (m z h _ d)) (by simp) (by simp +contextual) (gen u)
    have u k : (y.framed b.sec i k (a x.1)).map γ = (y.framed b.sec i k (a x.1)).map γ' := by
      simp only [framed, pull, Abelian.Germ.map_pull, Abelian.Germ.map_ofMatrix, u, show y.frame.map γ = y.frame.map γ' from Matrix.ext fun p q => e (frame (p, q) (by simp))]
    ext d k; exact if_congr .rfl congr(j.num (coeff d $(u k))) rfl
  exact (Controls.of_rows (this.mono fun _ e r => .inr ⟨r, congr($e r).symm⟩)).rowKer_le.antisymm (Controls.of_rows (this.mono fun _ e r => .inr ⟨r, congr($e r)⟩)).rowKer_le

theorem excess_ker_le (h : 0 < w) (a) (z : 0 ≤ ν) (l : ν ≤ ν') :
    exc ((y.family W γ w).ker (a, ν)) ((y.family W γ w).ker (a, ν')) ≤ (ν' - ν) * ν' ^ (card ι - 1) / (w ^ card ι * y.size) := by
  obtain ⟨b, R, f, e⟩ := y.exists_family_eq W h
  rw [excess_of_ge₂ (y.ker_anti W γ w a l), size, ← mul_assoc, ← Torus.vol_smul, e]
  exact y.sub_le_of_tendsto (b.sized h) z l fun ν => f.tendsto_rk (b.low (a, ν))

variable {W} {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {R : Chart κ} (f : IsFull W R)
include f

theorem _root_.SteinbergForms.Theta.IsFull.admissibleCommonKer_bot {U} (h : ∀ᶠ i in τ.𝒰, U i = ⊥) : admissibleCommonKer W γ R U = ⊥ :=
  rk_eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq (f.tendsto_rk ⟨_, adm_map (Rat.castHom _) .one, by simpa [-Rat.coe_castHom] using h⟩) tendsto_const_nhds
    (h.mono fun _ e => by simp [e]))

variable {y} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {X : Matrix ι ι ℂ} {H : τ → Matrix ι ι ℂ} {F : ∀ i, κ i → V → MvPowerSeries ι Qbar} (m : Monomials A Λ H F)
  (sec : ∀ᶠ i in τ.𝒰, ∀ u, F i u ∈ A.Θ y.Λ (H i)) (c : Classes A y.Λ X H) (size : Sized κ (card ι) v) (h : 0 < w)
include m sec c size h

theorem inside [Finite α] (l : (w • y.pol - X).PosDef) (p : Option α → V × ℝ) :
    ((Config.ofSubspaces W γ R (y.vanishingCombinations F)).comap p).Inside ((y.family W γ w).comap p) (v / A.vol y.Λ (w • y.pol)) := by
  obtain ⟨_, K, _, _, _, _, ⟨j⟩⟩ := HasAdic.out (W := W)
  obtain ⟨b, Q, q, e⟩ := y.exists_adic_eq K (j.num.comp γ) h
  refine .of_map j.toSitedFieldEmbedding (.congr ?_ ((y.map_family W γ j h).symm.comap p))
  rw [Config.map_comap, m.map_config y j γ f, e]
  exact b.inside h q ⟨sec.mono fun _ h u => ⟨_, h u, rfl⟩, m.mild_framed y _⟩ c l size (j.full f) p

theorem count_monomials [Finite α] (indep : ∀ᶠ i in τ.𝒰, LinearIndependent Qbar (F i)) (l : (w • y.pol - X).PosSemidef) (p : α → V × ℝ) (Y) :
    ((y.family W γ w).comap p).count Y - v / A.vol y.Λ (w • y.pol) * ((Config.ofSubspaces W γ R (y.vanishingCombinations F)).comap p).count Y ∈ Set.Icc 0 (1 - v / A.vol y.Λ (w • y.pol)) := by
  obtain ⟨b, Q, q, e⟩ := y.exists_family_eq W h
  have both a : ∀ᶠ t : ℝ in 𝓝[>] w, ∃ d, ((Config.ofSubspaces W γ R (y.vanishingCombinations F)).comap (Option.elim · a p)).Inside d (v / A.vol y.Λ (t • y.pol)) ∧
      ((y.family W γ w).comap (Option.elim · a p)).Inside d (A.vol y.Λ (w • y.pol) / A.vol y.Λ (t • y.pol)) := eventually_nhdsWithin_of_forall fun t (k : w < t) =>
    have d := sub_smul t w y.pol ▸ y.posDef.smul (sub_pos.2 k)
    ⟨_, inside γ f m sec c size (h.trans k) (by simpa using d.add_posSemidef l) _, e γ ▸ inside γ q b.monomials b.mem (b.classes h) (b.sized h) (h.trans k) d _⟩
  obtain ⟨ν, z⟩ := c.exists_eventually_kernels_eq_bot h.le l sec indep 0
  obtain ⟨ν', z'⟩ := b.exists_bot h 0
  have s := Config.Inside.squeeze (y.tendsto_div_vol h _) (y.tendsto_div_vol h _) (both (0, ν)) (f.admissibleCommonKer_bot γ z) Y
  have t := Config.Inside.squeeze (y.tendsto_div_vol h _) (y.tendsto_div_vol h _) ((both (0, ν')).mono fun _ => .imp fun _ => .symm) (e γ ▸ q.admissibleCommonKer_bot γ z') Y
  simp only [div_self (b.sized h).1.ne', Config.comap_comap, Option.elim_some] at s t
  constructor <;> linarith

end SteinbergForms.Theta.Polarised
