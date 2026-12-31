import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Values
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Algebraicity
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Rationality

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Filter Topology Finset
open GaussianFoundations.Ideles (Idele primeClass atFin)

variable {τ σ : Scale} {F E : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L k : Lin} [World L] [Tensor k] [Complete k] [IsRich k] {𝒱 : Ultrafilter ℕ} {Q : Embedding 𝔩 E} {𝓦 : Wide τ F L} {hat : Point (FieldUltrapower 𝒱 L) k}
  {emb : PartialFieldEmb (Integers.constants L) k} {C : Curve k (Shift 𝔩) (Away 𝔩)} {𝒜 : Adic σ E k} {r : σ → ℤ}

variable (𝔩) in
theorem idele_mul_atFin (x : Idele F) : idele (toGL 𝔩 x) * atFin 𝔩 (Ideles.fin 𝔩 x) = x := by
  have e (y : (𝔩.adicCompletion F)ˣ) : toGL 𝔩 (atFin 𝔩 y) = 1 := Units.ext <| (proj_eq_iff.2 ⟨(Ideles.arch_eq_one_iff.2 fun _ => Ideles.inf_atFin _).trans (map_one _).symm,
    fun w n => by rw [← Ideles.fin_eq_ev, Ideles.fin_ne n]; rfl⟩).trans (map_one _)
  exact idele_ext (v := 𝔩) (by simp [e]) (by rw [Units.val_mul, map_mul, ev_idele, one_mul, ← Ideles.fin_eq_ev, Ideles.fin_self]; rfl)

theorem class_principal (a : Fˣ) : (idele (principal 𝔩 a) : Cl F) = (atFin 𝔩 (Ideles.fin 𝔩 (Ideles.diag a)) : Cl F)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((QuotientGroup.eq_one_iff _).2 ⟨a, (idele_mul_atFin 𝔩 _).symm⟩)

namespace Setting
variable [Boxes] (S : Setting 𝓦 hat emb C) (line : IsLine Q 𝒜 r C)

theorem exists_isTheta_one : ∃ O, ∀ j : ℤ, IsTheta C emb S.μ (height 𝔩 S.real) 1 S.gain (S.R ∪ S.dial.sites) O S.B fun v => S.Θ v (primeClass 𝔩 ^ j) 1 :=
  (S.exists_isTheta 1).imp fun _ h j => by
    simpa only [one_smul, map_one, div_one, QuotientGroup.mk_one, one_mul, Set.ofPred_mem_eq] using h j 1 one_pos

include line

theorem eq_of_same (𝒲 : Ultrafilter ℕ) {u : Cl F} (h : ∀ Φ, IsFormula Φ → Tendsto (fun j : ℕ =>
    rk (Φ fun v : S.B => S.Θ v (primeClass 𝔩 ^ j * u) 1) - rk (Φ fun v => S.Θ v (primeClass 𝔩 ^ j) 1)) 𝒲 (𝓝 0)) : ∃ x, u = atFin 𝔩 x := by
  obtain ⟨t, x, unit, rfl⟩ : ∃ (t : (Away 𝔩)ˣ) (x : (𝔩.adicCompletion F)ˣ), ‖x.1‖ = 1 ∧ (idele t : Cl F) * atFin 𝔩 x = u :=
    let ⟨x, n, e⟩ := exists_idele 𝔩 u; ⟨toGL 𝔩 x, Ideles.fin 𝔩 x, n, by rw [← QuotientGroup.mk_mul, idele_mul_atFin, e]⟩
  obtain ⟨O, a⟩ := S.exists_isTheta_one
  obtain ⟨O', b⟩ := S.exists_isTheta t
  obtain ⟨γ, e⟩ := two_lines 𝒲 (A' := fun j v => S.Θ v (idele t * primeClass 𝔩 ^ (j : ℤ)) 1) line t (fun j => a j) (fun j => b j 1 one_pos) S.marking S.lt
    (S.marking.pull t).pos fun J x Φ i f => by
      simpa only [← mul_assoc, S.Θ_unit (i _) one_pos unit, zpow_natCast, mul_comm _ (idele t : Cl F)] using h _ (f.comp fun j => ⟨x j, i j⟩)
  obtain ⟨γ, rfl⟩ : ∃ γ, t = principal 𝔩 γ := ⟨.mk0 γ fun z => by simp [z] at e, Units.ext e⟩
  exact ⟨_⁻¹ * x, by rw [class_principal, map_mul, map_inv]; rfl⟩

end Setting

theorem Design.eventually_legs [Sheaves L] [Places L] [Integers.Large L] [Boxes] [HasFlows] [Squares] (S : Design 𝔩 𝓦) (le : (𝒱 : Filter ℕ) ≤ atTop)
    (Θ : Integers.Theta L) : ∀ᶠ N in covers Θ, ∀ A : Artin N.1 F, (A.IsTrue N.2 fun 𝔭 => 𝓦.div (some 𝔭)) →
      (∀ v ∈ S.B, Flows N.2 A.group (S.V v)) ∧ TwoLegs N.2 A.rel 𝒱 (primeClass 𝔩 ^ ·) fun (v : S.B) c => S.V v c 1 := by
  obtain ⟨I, cI, dense⟩ := S.exists_dense
  have := cI.to_subtype
  have t := tendsto_pow 𝔩
  have t₁ : Tendsto (fun m : ℕ => primeClass 𝔩 ^ m) atTop (fine F) := by simpa using t 1
  filter_upwards [HasFlows.out Θ 𝓦 S.dial (fun p : S.B × Cl F => S.P.line p.2.out (Away.adele p.1.1))
    (S.P.countable_line.mono (by rintro _ ⟨p, rfl⟩; exact ⟨(p.2.out, Away.adele p.1.1), rfl⟩))
    fun p => ⟨by simpa [Ideles.site] using S.unmarked p.1.2, fun _ => S.P.class_mark S.off _⟩,
    Squares.out Θ (V := fun v : I => S.V v) le t₁ fun v => Boxes.isBox 𝓦 _ _ S.off (S.unmarked v.1.2)] with ⟨Z, N⟩ flows legs A true
  have all := flows A true
  exact ⟨fun v b => ⟨fun c => all.mem (⟨v, b⟩, c), fun z m c => all.act z m (⟨v, b⟩, c)⟩,
    Maass.Legs.Theta.twoLegs_of_dense (legs A true ⟨fun p => all.mem (p.1, p.2), fun z m p => all.act z m (p.1, p.2)⟩) S.finite.countable
      (fun v => S.on_V v.2 one_pos) fun v ε e => (dense v ε e).imp fun _ h c => (((t c).eventually h).mono fun _ h => h 1 one_pos).filter_mono le⟩

end SteinbergRankThree.Line.Theta
