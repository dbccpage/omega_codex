import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.FrameCopies
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.VanishingSections

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem Numbers.Ordered.chain {ν : Numbers} (o : ν.Ordered) :
    2 ≤ ν.Θ ∧ ν.Θ ≤ ν.θ ∧ ν.m = 4 * ν.θ ∧ 2 * ν.m ≤ ν.d ∧ ν.d ≤ ν.n ∧ 2 * ν.n ≤ ν.A ∧ 0 ≤ ν.ε ∧ ν.ε ≤ 1 :=
  ⟨o.two_le, by unfold θ; nlinarith [o.two_le], rfl, o.m_le, o.d_le, o.n_le, (inv_nonneg.2 (o.m_le.trans' (by unfold m θ; positivity))).trans o.ε_mem.1, o.ε_mem.2⟩

def Kit.Data.Begins {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit.Data K P) (ν : Numbers) (M : Amb K P) (S : Set Site) (W : K.Mod Unit) : Prop :=
  ∀ (a : 𝒦.Thinning ν true M S W) (b : 𝒦.Thinning ν false (M * a.G.Q) a.S a.W) T Γ,
    IsSample (𝒦.admissibleTestSubmodules (M * a.G.Q * b.G.Q) (b.S ∪ T)) b.S T b.W Γ (ν.n * (M * a.G.Q * b.G.Q).rank) →
      ∃ r : 𝒦.TwistedBlockData ν, r.amb = M * a.G.Q * b.G.Q ∧ r.second.S ∪ r.T = b.S ∪ T ∧ r.Γ = Γ

namespace BoundedHeightData
variable (𝒮 : BoundedHeightData 𝓛) {F V Q : Form 𝓛} {P U : Set Site} {ν : Numbers} {W : MainLog → 𝓛.K.Mod Unit} {k : ℕ}

structure Stage (ν : Numbers) (U : Set Site) (k : ℕ) (F : Form 𝓛) (P : Set Site) (W : MainLog → 𝓛.K.Mod Unit) : Prop where
  built : 𝒮.Built F
  numbers : F.gen = 2 ∧ F.count = 11
  deg : F.deg true + F.deg false ≤ 3 * ν.A
  disjoint : Disjoint U (F.sites ∪ P)
  isNeutralQuotientLattice₂ : IsNeutralQuotientLattice F P (𝒮.M ^ (k + 1)) W

variable (o : ν.Ordered) (large : 99 * ν.A ≤ 𝒮.H) (c : U.Countable)
include o large c

theorem exists_equation (cut : 𝒮.IsCut true ν.A (ν.n + ν.m) V Q) (i) (_ : Q.sites ⊆ U) : ∃ F P g, 𝒮.Built F ∧ (F.gen = 1 ∧ F.count = 4) ∧
    F.deg true + F.deg false ≤ ν.A ∧ Disjoint U (F.sites ∪ P) ∧ IsNeutralQuotientLattice (F * Q) P (𝒮.M ^ (37 * 36)) g ∧ 𝓛.Likely (9 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 →
      ∀ G : (𝒦.withError 𝒮.η).Cut true ν.A (ν.n + ν.m), G.V = V.amb u → G.Q = Q.amb u →
        ∃ e : Kit.Data.Equation _ ν G i, e.amb = F.amb u ∧ e.S ∪ e.T = F.sites ∪ P ∧ e.g = g u := by
  obtain ⟨_, _, _, _, _, _, -⟩ := o.chain
  have := cut.subset; have nV := cut.numbers
  obtain ⟨N, n, dN, nN⟩ := 𝒮.exists_built_count_eq_three (g := 1) (by simp) (fun k => (if k = i then ν.n else ν.d) - if k then ν.d - ν.m else 0)
    (fun k => by constructor <;> split_ifs <;> linarith) c
  obtain ⟨F, f, dF, nF⟩ := 𝒮.exists_built_count_eq_one (A := ν.d - ν.m) true ⟨by linarith, by linarith⟩ (c.union n.valid.countable)
  replace c := (c.union n.valid.countable).union f.valid.countable
  have b := n.mul f (by simp [nN, nF]); have bV := b.mul cut.built (by simp [nN, nV]); have bQ := b.mul_cut cut
  have deg : (N * F).deg i = ν.n ∧ (N * F).deg (!i) = ν.d := by cases i <;> simp [nN, nF]
  have tot : (N * F).deg true + (N * F).deg false ≤ ν.A := by cases i <;> simp only [not] at deg <;> linarith
  have t : ν.θ ∈ Icc 1 𝒮.H := ⟨by linarith, by linarith⟩
  obtain ⟨P₁, I₁, d₁, c₁, h₁⟩ := 𝒮.exists_vanishing true bV.valid bV.made (by simp [nN, nF, nV]) c t
  obtain ⟨P₂, I₂, d₂, c₂, h₂⟩ := 𝒮.exists_vanishing false bV.valid bV.made (by simp [nN, nF, nV]) (c.union c₁.countable) t
  obtain ⟨P, _, d, -, ⟨B, fits, rfl⟩, h⟩ := 𝒮.exists_solves (n := 5) bV.valid bQ.valid (by simpa [nN, nF, nV] using bV.made) (by simp [nN, nF, nV])
    (bQ.valid.isNeutralQuotientLattice_const (pow_pos 𝒮.M_pos 37).le) ((c₁.sup c₂ (by sites)).mono 𝒮.add_le_pow) (inf_le_inf_left _ cut.le)
    (mul_le_mul_of_nonneg_left cut.rank b.valid.rank_pos.le) (𝒮.le_pow _) c t
  obtain ⟨T, Γ, cT, dT, fits', -, k⟩ := 𝒮.exists_sample fits bQ.valid c le_rfl
  rw [← pow_mul] at fits'
  refine ⟨_, _, _, b, by simp [nN, nF], tot, by sites, ⟨_, fits', rfl⟩, (((h₁.and h₂).and h).of_le (le_of_eq (by ring))).mono fun u ⟨⟨h₁, h₂⟩, h⟩ 𝒦 good G eV eQ => ?_⟩
  obtain ⟨ew, eγ, eH, -⟩ := 𝒮.parametersEq good
  obtain ⟨rank, share, general⟩ := k u
  replace general := general 𝒦 good
  have late := bV.late good (by simp [nN]); have := fits.disjoint; have := fits.lies u
  have size : ((N * F * V).amb u).size + 2 * ν.θ + 9 ≤ 𝒦.H := by simp [Amb.size, Amb.tot, nV, nN.2.1, nF.2.1] at tot ⊢; linarith
  exact ⟨{
    N := N.amb u, F := F.amb u, late := n.late good (by simp [nN]), plain := f.plain good, gen := nN.1, gen' := nF.1, count := by simp [nN, nF]
    disjoint := by sites, rod := by simp [nF], deg_false_eq_zero := by simp [nF], deg := deg.1, deg' := deg.2, I k := bif k then I₁ u else I₂ u
    vanishing k := by rw [eV]; cases k; exacts [h₂ 𝒦 good late size, h₁ 𝒦 good late size]
    B := B.at u, solves := by rw [eV, eQ]; exact h 𝒦 good ⟨late, by rw [← Amb.size]; linarith⟩ rfl rfl rfl
    S := (N * F).sites ∪ P, T, countable := b.valid.countable.union fits.countable, subset := subset_union_left, apart := by rw [eQ]; sites
    lies := by rw [eQ]; sites, g := B.d u (neutralLat 𝓛 Γ), countable' := cT, apart' := by rw [eQ]; sites, le := general.le, lies' := by rw [eQ]; sites [general.lies]
    rank := by rw [eQ]; exact rank
    share m := by rw [eQ]; exact share _ (by simp [ew]) _ (eH ▸ m)
    share' m := by rw [eQ]; exact share _ (by simp [eγ]) _ (eH ▸ m) }, rfl, union_assoc .., rfl⟩

variable {𝒮} in
theorem Stage.exists_thinning (s : 𝒮.Stage ν U k F P W) (i) : ∃ Q P' W', 𝒮.Stage ν U (36 * k + 35) (F * Q) P' W' ∧ 𝓛.Likely (3 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 →
    ∀ {M S₀ W₀}, M = F.amb u → S₀ = F.sites ∪ P → W₀ = W u →
      ∃ t : (𝒦.withError 𝒮.η).Thinning ν i M S₀ W₀, M * t.G.Q = (F * Q).amb u ∧ t.S = (F * Q).sites ∪ P' ∧ t.W = W' u := by
  obtain ⟨_, _, _, _, _, _, -⟩ := o.chain
  obtain ⟨f, nF, tot, d, w⟩ := s
  obtain ⟨V, Q, cut, dQ⟩ := 𝒮.exists_cut (A := ν.A) (w := ν.d) i ⟨by linarith, by linarith⟩ (by linarith) ((c.union f.valid.countable).union w.countable)
  have := cut.subset; have nV := cut.numbers; have := w.disjoint
  have bV := f.mul cut.built (by simp [nF, nV]); have bQ := f.mul_cut cut
  obtain ⟨P', W', d', l, w', h⟩ := 𝒮.exists_solves (n := 12) (θ := ν.Θ) bV.valid bQ.valid (by simpa [nF, nV] using bV.made) (by simp [nF, nV])
    ((w.mul cut.valid (by sites)).congr (union_comm ..) (inf_comm ..).le) (bot_lattice_family_small (pow_pos 𝒮.M_pos _).le) (inf_le_inf_left _ cut.le)
    (mul_le_mul_of_nonneg_left cut.rank f.valid.rank_pos.le) (𝒮.le_pow _) (c.union bQ.valid.countable) ⟨by linarith, by linarith⟩
  refine ⟨Q, P', W', ⟨bQ, by simp [nF, nV], by simpa [nV], by sites, w'.mono (le_of_eq (by ring))⟩, h.mono ?_⟩
  rintro u h 𝒦 good _ _ _ rfl rfl rfl
  obtain ⟨G, eV, eQ⟩ := cut.cut good
  refine ⟨⟨G, by rw [eQ]; sites, W' u, ?_, _, bQ.valid.countable.union w'.countable, by rw [eQ]; sites, w'.lies u⟩, congrArg _ eQ, rfl, rfl⟩
  rw [eV, eQ]
  exact h 𝒦 good ⟨bV.late good (by simp [nF]), by cases i <;> simp [Amb.tot, nV, nF, (𝒮.parametersEq good).2.2.1] <;> linarith⟩ rfl rfl (mul_comm ..)

theorem exists_stage : ∃ F P W, 𝒮.Stage ν U 47987 F P W ∧
    𝓛.Likely (27 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 → (𝒦.withError 𝒮.η).Begins ν (F.amb u) (F.sites ∪ P) (W u) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := o.chain
  obtain ⟨V, Q, cut, dQ⟩ := 𝒮.exists_cut (A := ν.A) (w := ν.n + ν.m) true ⟨by linarith, by linarith⟩ (by linarith) c
  have cU := c.union cut.valid.countable; have nV := cut.numbers
  obtain ⟨F₁, P₁, g₁, f₁, n₁, t₁, d₁, c₁, h₁⟩ := 𝒮.exists_equation o large cU cut true subset_union_right
  replace cU := cU.union (f₁.valid.countable.union c₁.countable)
  obtain ⟨F₂, P₂, g₂, f₂, n₂, t₂, d₂, c₂, h₂⟩ := 𝒮.exists_equation o large cU cut false (by sites)
  replace cU := cU.union (f₂.valid.countable.union c₂.countable)
  obtain ⟨N, n, dN, nN⟩ := 𝒮.exists_built_count_eq_three (g := 2) (by simp) (fun _ => ν.ε) (fun _ => ⟨‹_›, by linarith⟩) cU
  replace cU := cU.union n.valid.countable
  have := c₁.disjoint; have := c₂.disjoint
  have b := ((n.mul f₁ (by simp [nN, n₁])).mul f₂ (by simp [nN, n₂])).mul_cut cut
  have nM : (N * F₁ * F₂ * Q).gen = 2 ∧ (N * F₁ * F₂ * Q).count = 11 := by simp [nN, n₁, n₂, nV]
  have ok : (N * F₁ * F₂ * Q).gen ∈ Icc 1 9 ∧ (N * F₁ * F₂ * Q).count ≤ 26 := by simp only [nM]; simp
  have t : ν.Θ ∈ Icc 1 𝒮.H := ⟨by linarith, by linarith⟩
  obtain ⟨P₃, I₁, d₃, c₃, h₃⟩ := 𝒮.exists_vanishing true b.valid b.made ok cU t
  obtain ⟨P₄, I₂, d₄, c₄, h₄⟩ := 𝒮.exists_vanishing false b.valid b.made ok (cU.union c₃.countable) t
  replace c₁ := (c₁.mul (n.valid.mul f₂.valid (by sites)) (by sites)).congr (G := N * F₁ * F₂ * Q) (by simp only [Form.mul_sites]; ac_rfl) (by simp only [Form.mul_N]; order)
  replace c₂ := (c₂.mul (n.valid.mul f₁.valid (by sites)) (by sites)).congr (G := N * F₁ * F₂ * Q) (by simp only [Form.mul_sites]; ac_rfl) (by simp only [Form.mul_N]; order)
  obtain ⟨P, W, d, l, w, h₅⟩ := 𝒮.exists_solves b.valid b.valid b.made ok ((c₁.sup c₄ (by sites)).mono 𝒮.add_le_pow) ((c₂.sup c₃ (by sites)).mono 𝒮.add_le_pow) le_rfl le_rfl
    (𝒮.le_pow _) (c.union b.valid.countable) t
  rw [← pow_mul] at w
  refine ⟨_, P, W, ⟨b, nM, by simp [nN, nV]; linarith, by sites, w⟩, ((h₁.and (h₂.and (h₃.and (h₄.and h₅)))).of_le (le_of_eq (by ring))).mono ?_⟩
  rintro u ⟨h₁, h₂, h₃, h₄, h₅⟩ 𝒦 good
  obtain ⟨G, eV, eQ⟩ := cut.cut good
  obtain ⟨⟨u₁, e₁⟩, u₂, e₂⟩ := And.intro (h₁ 𝒦 good G eV eQ) (h₂ 𝒦 good G eV eQ)
  obtain ⟨p, eS, eM, m₁, m₂⟩ : ∃ p : (𝒦.withError 𝒮.η).Pair ν, p.sites = Q.sites ∪ (F₁.sites ∪ P₁) ∪ (F₂.sites ∪ P₂) ∧ p.amb (N.amb u) = (N * F₁ * F₂ * Q).amb u ∧
      p.multiples (N.amb u) true = (N * F₂).L * g₁ u ∧ p.multiples (N.amb u) false = (N * F₁).L * g₂ u :=
    ⟨⟨G, fun | true => u₁ | false => u₂, by simp only [e₁, e₂]; sites⟩, by
      simp only [Kit.Data.Pair.sites, Kit.Data.Pair.amb, Kit.Data.Pair.multiples, not, e₁, e₂, eQ]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [← eM]
  intro first second T Γ sample
  have late := b.late good ok.1.1
  have size : ((N * F₁ * F₂ * Q).amb u).size + 2 * ν.Θ + 9 ≤ 𝒦.H := by simp [Amb.size, Amb.tot, nV, nN, n₁, n₂, (𝒮.parametersEq good).2.2.1]; linarith
  exact ⟨{
    p, N := N.amb u, late := n.late good (by simp [nN]), gen := nN.1, count := by simp [nN], deg := by simp [nN], disjoint := by rw [eS]; sites
    I k := bif k then I₁ u else I₂ u
    vanishing k := by rw [eM]; cases k; exacts [h₄ 𝒦 good late size, h₃ 𝒦 good late size]
    W := W u
    solves := by rw [eM, m₁, m₂]; exact h₅ 𝒦 good ⟨late, by rw [← Amb.size]; linarith⟩ (mul_one _) (mul_one _) (mul_one _)
    S := _, countable := b.valid.countable.union w.countable, subset := by rw [eS]; sites, lies := w.lies u, first, second, T, Γ, sample }, rfl, rfl, rfl⟩

theorem exists_construction_height_le : ∃ (F : Form 𝓛) (c : Cheap 𝓛) (P : Set Site), Disjoint U (F.sites ∪ P) ∧ F.Valid ∧ c.Fits F P (𝒮.M ^ (1333 * 36 ^ 3)) ∧ c.N ⊓ c.Z = ⊥ ∧
    Made 𝒮.H 𝒮.base 𝒮.rod 2 11 F.sys ∧ 𝓛.Likely (99 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 →
      (𝒦.Late (F.amb u) ∧ F.gen = 2 ∧ (F.amb u).tot + F.count ≤ 𝒮.H / 4) ∧
        ∃ r : (𝒦.withError 𝒮.η).TwistedBlockData ν, r.amb = F.amb u ∧ r.second.S ∪ r.T = F.sites ∪ P ∧ r.Γ = c.at u := by
  obtain ⟨_, _, _, _, _, _, -⟩ := o.chain
  obtain ⟨F₀, _, _, s, h⟩ := 𝒮.exists_stage o large c
  obtain ⟨Q₁, _, _, s, h₁⟩ := s.exists_thinning o large c true
  obtain ⟨Q₂, P, _, s, h₂⟩ := s.exists_thinning o large c false
  generalize F₀ * Q₁ * Q₂ = F at s h₂
  obtain ⟨f, nF, tot, dF, B, fits, rfl⟩ := s
  obtain ⟨T, Γ, -, dT, fits', z, k⟩ := 𝒮.exists_sample (ρ := ν.n * F.rank) fits f.valid c (le_mul_of_one_le_left f.valid.rank_pos.le (by linarith))
  rw [show 36 * (36 * 47987 + 35) + 35 + 1 = 1333 * 36 ^ 3 by norm_num] at fits'
  refine ⟨F, _, P ∪ T, by sites, f.valid, fits', z, by simpa only [nF] using f.made,
    ((h.and (h₁.and h₂)).of_le (by simp only [← add_div]; gcongr; exacts [𝒮.M_pos.le, by norm_num])).mono fun u ⟨h, h₁, h₂⟩ 𝒦 good =>
      ⟨⟨f.late good (by simp [nF]), nF.1, by simp [Amb.tot, nF]; linarith⟩, ?_⟩⟩
  obtain ⟨first, a₁, a₂, a₃⟩ := h₁ 𝒦 good rfl rfl rfl
  obtain ⟨second, a₁, a₂, a₃⟩ := h₂ 𝒦 good a₁ a₂ a₃
  have := h 𝒦 good first second T (B.d u (neutralLat 𝓛 Γ))
  rw [a₁, a₂, a₃] at this
  rw [← union_assoc]
  exact this ⟨(k u).2.2 𝒦 good, (k u).1⟩

end BoundedHeightData

variable (𝓛) in
theorem hasRecipes : HasUniformConstruction 𝓛 := ⟨_, fun 𝒮 _ o l _ c => 𝒮.exists_construction_height_le o l c⟩

end RankTwoForms.Lift
