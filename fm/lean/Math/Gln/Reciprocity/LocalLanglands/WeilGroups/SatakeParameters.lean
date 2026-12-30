import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf oneI)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Dict
variable {k : Fld} [NumberField k]

theorem sph_ae (G : Glob) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  have h : ∀ π : CF k, ∀ᶠ v in cofinite, (π.f.loc v).Sph := fun π => by
    by_cases e : Nonempty (AutomorphicTensorProduct.Pl k)
    · exact (G k _ π.f e.some π.2).2.2.2.2.2.2.2.2.2.2.2.2
    · exact Eventually.of_forall fun v => (e ⟨v⟩).elim
  exact ((Filter.eventually_all_finset A.toFinset).2 fun π _ => h π).mono fun v hv π hπ => hv π (Multiset.mem_toFinset.2 hπ)

theorem card_satake_eq_rank₄ (G : Glob) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) : (satI A v).card = AutomorphicTensorProduct.rank A := by
  unfold satI AutomorphicTensorProduct.rank
  rw [Multiset.card_bind]
  refine congrArg _ (Multiset.map_congr rfl fun π hπ => ?_)
  obtain ⟨α, -, e⟩ := ((G k _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (s π hπ)).1
  simp [e]

theorem half_of (q a : ℝ) (hq : 1 < q) (h : (q ^ a) ^ 2 < q) : a < 1 / 2 := by
  have h0 : 0 < q := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le] at h
  have := (Real.rpow_lt_rpow_left_iff hq).1 (h.trans_eq (Real.rpow_one q).symm)
  push_cast at this; linarith

theorem one_lt_qv₄ (v : AutomorphicTensorProduct.Pl k) : 1 < SymplecticTransfer.qv v := by
  obtain ⟨-, -, h1, h2⟩ := LocalCoefficients.wlf.weil.phi (ptV k v)
  rw [h2] at h1
  unfold SymplecticTransfer.qv
  exact_mod_cast h1

theorem sat_dual (G : Glob) (E : LocalExponentBounds) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl k)
    (hs : (π.loc v).Sph) : AutomorphicTensorProduct.sat (π.dual.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map conj := by
  obtain ⟨-, -, -, hdm, -, h6, -, -, -, h10, -⟩ := G k n π v hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := G k n π.dual v hn
  obtain ⟨Z, h1, h2⟩ := (h10 hs).2
  obtain ⟨b, b'⟩ := (E k n π v hn hu).1 hs
  have h3 : ∀ z ∈ Z, -z.re < 1 / 2 ∧ z.re < 1 / 2 := fun z hz => by
    have hq := one_lt_qv₄ v
    have hq0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
    have hm : (SymplecticTransfer.qv v : ℂ) ^ (-z) ∈ AutomorphicTensorProduct.sat (π.loc v) := h1 ▸ Multiset.mem_map_of_mem _ hz
    obtain ⟨b1, b2⟩ := b _ hm
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0] at b1
    rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hq0, ← Real.rpow_neg hq0.le] at b2
    have c1 := half_of _ _ hq b1
    have c2 := half_of _ _ hq b2
    simp only [Complex.neg_re, neg_neg] at c1 c2
    exact ⟨c1, c2⟩
  have hsupp : supp (AutomorphicTensorProduct.localComponentClass π.dual v) = (Z.map Neg.neg).map fun z => BaseChangeAndInduction.ch (nu _ z) := by
    rw [h6, support_classDual (by rw [hdm]; exact hn), h2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, classDual_character, nu_neg]
  obtain ⟨-, hsat⟩ := h11 _ hsupp fun a ha c hc => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hc
    have c1 := h3 z hz; have c2 := h3 z' hz'
    simp only [Complex.sub_re, Complex.neg_re]
    rw [abs_lt]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  rw [b', hsat, h1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; exact Complex.cpow_neg _ _

theorem satake_dual_eq_map_conj (G : Glob) (E : LocalExponentBounds) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) :
    satI (dualI A) v = (satI A v).map conj := by
  unfold satI dualI
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π hπ => sat_dual G E π.f π.2 (u π hπ) v (s π hπ)

theorem unit_dual {A : Isob k} (u : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (dualI A) := fun ρ hρ => by
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hρ
  exact (LocalCoefficients.cusps k _ π.f).2.2.2.2.2.1 (u π hπ)

theorem tens_psum (s t : Multiset ℂ) (m : ℕ) : ((AutomorphicTensorProduct.tens s t).map (· ^ m)).sum = (s.map (· ^ m)).sum * (t.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.tens]
  | cons a s ih =>
    have : AutomorphicTensorProduct.tens (a ::ₘ s) t = t.map (a * ·) + AutomorphicTensorProduct.tens s t := by simp [AutomorphicTensorProduct.tens]
    rw [this, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons, add_mul, Multiset.map_map,
      ← Multiset.sum_map_mul_left]
    simp [mul_pow, Multiset.sum_map_mul_left]

theorem bind_univ {α β : Type} {r : ℕ} (g : Fin r → α) (f : α → Multiset β) : (Finset.univ.val.map g).bind f = ∑ i, f (g i) := by
  rw [Multiset.bind_map]; rfl

theorem up (U : RamanujanSelberg.Up) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : ∃ Y : RamanujanSelberg.RealIsobaricSum k, Y.Unitary ∧ Y.r = A.card ∧ Y.rank = AutomorphicTensorProduct.rank A ∧
    (∀ v, SphI A v → Y.HasIsobaricSatakeParameters v (satI A v)) ∧ ∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (A.bind fun π => π.f.inf τ) := by
  obtain ⟨r, g, rfl⟩ : ∃ (r : ℕ) (g : Fin r → CF k), A = Finset.univ.val.map g := by
    induction A using Quotient.inductionOn with
    | h l => exact ⟨l.length, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  have m : ∀ i, g i ∈ Finset.univ.val.map g := fun i => Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  choose f h1 h2 h3 using fun i => U k ⟨(g i).1, (g i).2, u _ (m i)⟩
  refine ⟨⟨r, f, fun _ => 0⟩, fun _ => rfl, by simp, ?_, fun v s => ⟨_, fun i => h2 i v (s _ (m i)), ?_⟩, fun τ => ⟨_, fun i => h3 i τ, ?_⟩⟩
  · unfold AutomorphicTensorProduct.rank RamanujanSelberg.RealIsobaricSum.rank
    rw [Multiset.map_map]
    exact Finset.sum_congr rfl fun i _ => h1 i
  · unfold satI
    rw [bind_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    rfl
  · rw [bind_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_zero, add_zero, Multiset.map_id']

theorem down (U : RamanujanSelberg.Dn) (Y : RamanujanSelberg.RealIsobaricSum k) (u : Y.Unitary) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ v a, Y.HasIsobaricSatakeParameters v a → satI A v = a := by
  choose π h1 h2 h3 using fun i => U k (Y.f i)
  refine ⟨Finset.univ.val.map fun i => (⟨(π i).1, (π i).2.1⟩ : CF k), fun ρ hρ => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hρ
    exact (π i).2.2
  · rintro v a ⟨b, hb, rfl⟩
    unfold satI
    rw [bind_univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u i, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    exact (h2 i v _ (hb i)).2

theorem rank_one (π : Cusp k (Fin 1)) (u : π.Unitary) : ∃ χ : Hecke k, UH χ ∧ π = χ.cusp := by
  obtain ⟨χ, h, -⟩ := LocalCoefficients.gl1.2 k π
  refine ⟨χ, ?_, Subtype.ext h⟩
  have cc : π.IsCC χ := h.isCentralCharacter_of_isChar
  obtain ⟨z, hz, hc⟩ := u
  obtain ⟨⟨t, ht⟩, -⟩ := (LocalCoefficients.habs k).2 χ
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((cc φ p _ g).symm.trans (hc φ p 1 g))
  have r0 : t = 0 := by
    have := ht (aI 1)
    rw [a, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, ← Real.exp_mul, Complex.norm_exp] at this
    simpa [hz, AutomorphicRepresentationsGL.dK_pos.ne'] using this.symm
  intro x
  rw [ht, r0, Real.rpow_zero]

end Dict
end LocalLanglandsTheory
